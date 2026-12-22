from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import re
from time import monotonic


def row_counts(width, max_height, max_order):
    """Return counts by (height, order) for shapes with this exact width."""
    row_options = []
    for mask in range(1, 1 << width):
        columns = tuple(i for i in range(width) if mask & (1 << i))
        sides = (1 if columns[0] == 0 else 0) | (2 if columns[-1] == width - 1 else 0)
        row_options.append((columns, sides))

    @lru_cache(maxsize=100_000)
    def advance(frontier, columns):
        live = {label for label in frontier if label}
        if live != ({frontier[i] for i in columns} - {0}):
            return None

        parent = list(range(width + 1))

        def root(index):
            while parent[index] != index:
                parent[index] = parent[parent[index]]
                index = parent[index]
            return index

        previous_column = -2
        leftmost = {}
        for column in columns:
            index = column + 1
            if previous_column + 1 == column:
                parent[index] = root(previous_column + 1)
            label = frontier[column]
            if label in leftmost:
                parent[root(index)] = root(leftmost[label])
            elif label:
                leftmost[label] = index
            previous_column = column

        names = {}
        result = [0] * width
        for column in columns:
            representative = root(column + 1)
            result[column] = names.setdefault(representative, len(names) + 1)
        return tuple(result)

    initial = ((0,) * width, 0, 0)
    current = Counter({initial: 1})
    result = Counter()
    for height in range(1, max_height + 1):
        following = Counter()
        for (frontier, sides, order), multiplicity in current.items():
            for columns, row_sides in row_options:
                next_order = order + len(columns)
                if next_order > max_order:
                    continue
                next_frontier = advance(frontier, columns)
                if next_frontier is not None:
                    following[next_frontier, sides | row_sides, next_order] += multiplicity
        current = following
        for (frontier, sides, order), multiplicity in current.items():
            if sides == 3 and max(frontier) == 1:
                result[height, order] += multiplicity
    return result


def cell_counts(width, max_height, max_order):
    """Count tight rectangles by scanning one cell at a time."""
    @lru_cache(maxsize=200_000)
    def decisions(frontier, column):
        up = frontier[column]
        left = frontier[column - 1] if column else 0
        empty = list(frontier)
        empty[column] = 0
        if up and up not in empty:
            empty_choice = None
        else:
            empty_choice = normalize_labels(empty)

        filled = list(frontier)
        if left and up:
            filled = [left if label == up else label for label in filled]
        filled[column] = left or up or (max(frontier) + 1)
        return empty_choice, normalize_labels(filled)

    def normalize_labels(frontier):
        names = {}
        return tuple(names.setdefault(label, len(names) + 1) if label else 0
                     for label in frontier)

    empty = (0,) * width
    current = Counter({(empty, 0, 0): 1})
    result = Counter()
    for height in range(1, max_height + 1):
        for column in range(width):
            following = Counter()
            side = (1 if column == 0 else 0) | (2 if column == width - 1 else 0)
            for (frontier, sides, order), multiplicity in current.items():
                empty_choice, filled_choice = decisions(frontier, column)
                if empty_choice is not None:
                    following[empty_choice, sides, order] += multiplicity
                if order < max_order:
                    following[filled_choice, sides | side, order + 1] += multiplicity
            current = following

        current.pop((empty, 0, 0), None)
        for (frontier, sides, order), multiplicity in current.items():
            if sides == 3 and max(frontier) == 1:
                result[height, order] += multiplicity
    return result



def direct_counts(width, height):
    """Exhaust all subsets of a small box and check the original conditions."""
    box = tuple((x, y) for x in range(width) for y in range(height))
    counts = Counter()
    for order in range(1, len(box) + 1):
        for cells in combinations(box, order):
            xs, ys = zip(*cells)
            if (min(xs), max(xs), min(ys), max(ys)) != (0, width - 1, 0, height - 1):
                continue
            unreached = set(cells[1:])
            pending = [cells[0]]
            while pending:
                x, y = pending.pop()
                for neighbor in ((x - 1, y), (x + 1, y), (x, y - 1), (x, y + 1)):
                    if neighbor in unreached:
                        unreached.remove(neighbor)
                        pending.append(neighbor)
            if not unreached:
                counts[order] += 1
    return counts


def fixed_counts(max_order):
    counts = Counter()
    for width in range(1, (max_order + 1) // 2 + 1):
        # Each cell after the first can enlarge the sum of the box dimensions
        # by at most one, so every connected n-cell shape has w + h - 1 <= n.
        max_height = max_order + 1 - width
        for (height, order), multiplicity in cell_counts(width, max_height, max_order).items():
            if height >= width:
                counts[order] += multiplicity * (1 if width == height else 2)
        print(f"width={width} completed", flush=True)
    return counts


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("max_order", type=int)
    parser.add_argument("target", type=Path)
    args = parser.parse_args()
    start = monotonic()
    try:
        for width, height in ((1, 1), (2, 1), (2, 3), (3, 3), (3, 4), (4, 4)):
            recurrence = Counter({order: count for (h, order), count in
                                  row_counts(width, height, width * height).items()
                                  if h == height})
            by_cell = Counter({order: count for (h, order), count in
                               cell_counts(width, height, width * height).items()
                               if h == height})
            direct = direct_counts(width, height)
            assert recurrence == by_cell == direct, (width, height, recurrence, by_cell, direct)
            print(f"box={width}x{height} subsets={2**(width*height)} connected_tight={sum(direct.values())}")
        table = args.target.read_text().split("def published37", 1)[1].split(
            "def wishpool_target_prop", 1)[0]
        published = [int(fixed) for fixed, _, _ in re.findall(
            r"\((\d+),\s*(\d+),\s*(\d+)\)", table)]
        assert len(published) == 72
        if not 1 <= args.max_order <= len(published):
            parser.error("max_order must be between 1 and 72")
        actual = fixed_counts(args.max_order)
        for order in range(1, args.max_order + 1):
            expected = published[order - 1]
            assert actual[order] == expected, (order, actual[order], expected)
            print(f"order={order} fixed={actual[order]}")
        print("reason=all requested orders and six direct box checks completed")
    finally:
        print(f"elapsed_seconds={monotonic() - start:.3f}")
