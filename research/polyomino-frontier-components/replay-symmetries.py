from pathlib import Path
from time import monotonic
import re
import sys


def normalize(shape):
    x0 = min(x for x, _ in shape)
    y0 = min(y for _, y in shape)
    return tuple(sorted((x - x0, y - y0) for x, y in shape))


def rotations(shape):
    for _ in range(4):
        yield normalize(shape)
        shape = [(y, -x) for x, y in shape]


def grow(shapes):
    larger = set()
    for shape in shapes:
        occupied = set(shape)
        boundary = {(x + dx, y + dy) for x, y in shape
                    for dx, dy in ((0, 1), (1, 0), (0, -1), (-1, 0))}
        for cell in boundary - occupied:
            larger.add(normalize((*shape, cell)))
    return larger


def classes(shapes, free):
    remaining = set(shapes)
    orbit_sizes = {}
    while remaining:
        shape = min(remaining) if len(remaining) < 4 else next(iter(remaining))
        orbit = set(rotations(shape))
        if free:
            orbit.update(rotations([(-x, y) for x, y in shape]))
        assert orbit <= remaining
        remaining.difference_update(orbit)
        orbit_sizes[len(orbit)] = orbit_sizes.get(len(orbit), 0) + 1
    return orbit_sizes


start = monotonic()
try:
    text = Path(sys.argv[1]).read_text()
    table = text.split("def published37", 1)[1].split("def wishpool_target_prop", 1)[0]
    published = [tuple(map(int, row)) for row in re.findall(r"\((\d+),\s*(\d+),\s*(\d+)\)", table)]
    assert len(published) == 72
    shapes = {((0, 0),)}
    for n in range(1, 11):
        one = classes(shapes, False)
        free = classes(shapes, True)
        counts = (len(shapes), sum(one.values()), sum(free.values()))
        assert sum(size * many for size, many in one.items()) == len(shapes)
        assert sum(size * many for size, many in free.items()) == len(shapes)
        assert counts == published[n - 1]
        print(f"order={n} counts={counts}")
        if n < 10:
            shapes = grow(shapes)
    print(f"Order 10 free orbit sizes and counts: {sorted(free.items())}.")
    print("Stopping reason: all three columns checked through order ten.")
finally:
    print(f"Elapsed seconds: {monotonic() - start:.3f}")
