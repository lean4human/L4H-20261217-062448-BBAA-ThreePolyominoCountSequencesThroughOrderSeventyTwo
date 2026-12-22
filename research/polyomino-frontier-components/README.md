# Counting fixed polyominoes by frontier connectivity

An independent cell-by-cell scan agrees with the frozen fixed polyomino counts through order 24. It also matches two independent counts on six small rectangles, including all 65,536 subsets of the $4\times4$ rectangle. Lean checks the two connectivity lemmas used to justify the scan. [Replay](frontier.py) · [Observed counts](frontier-cell24.log) · [Lean lemmas](FrontierContraction.lean)

Consider connected occupied subsets of an axis-aligned rectangle that meet all four sides. The bottom-left corner of the bounding rectangle is the unique translation anchor even when that corner is empty. A shape of order $n$ has width $w$ and height $h$ with $w+h-1\le n$. Starting with one cell, one can grow any connected shape by adding an adjacent cell at each step. Each addition increases $w+h$ by at most one. The scan counts only $w\le h$, multiplying by two for $w<h$ because transposition bijects the tight shapes with their counterparts in the transposed rectangle.

In a partial scan, each component of the processed occupied cells is represented by a label on the frontier. A selected cell can meet processed neighbors only above and to its left. It joins their components or starts a new component. Contracting the processed components preserves reachability because each fiber is connected, as Lean's reachable_iff_contracted proves. If leaving a cell empty retires a component's last frontier vertex, no future cell can connect to it. The separate Lean closure lemma proves that reachability cannot leave a component with no outgoing edge. A whole shape that ended in an earlier row has already been counted at its last occupied row. The scan accepts at each row end if every processed occupied cell lies in one component and both side boundaries have been touched. Empty starts are removed after the first row. Each occupancy decision sequence therefore represents exactly one shape in its tight rectangle.

The continuation lemma shows that the processed components and their attachments to each future occupied cell determine reachability for any fixed continuation. Its corollary equates connectivity for two partial scans with the same occupied component labels and attachments. Even a component with no future attachment must be represented in this comparison. Lean 4.35.0 with `--trust=0` checks the reachability lemma without axioms and the connectivity corollary with `propext` and `Quot.sound`. [Lean continuation lemmas](FrontierExtension.lean)

Run **python3 research/polyomino-frontier-components/frontier.py 24 lean/targets/proposition/Target.lean** from the checkout root. The script compares the fixed counts with the actual frozen table. Both Lean lemmas passed Lean 4.35.0 with --trust=0 and depend on zero axioms. [Frozen table](https://github.com/lean4human/L4H-20261217-062448-BBAA-ThreePolyominoCountSequencesThroughOrderSeventyTwo/blob/c96484e0e838af91d187c19ee530726f42b3e924/lean/targets/proposition/Target.lean)

The multiplicity lemma counts each pair of a concrete scan prefix and a decision once. It groups prefixes by frontier state, then multiplies each group size by the number of decisions leading to the requested successor. This also covers multiple decisions from the same state that lead to the same successor. Lean checked the lemma at trust level zero with the three standard axioms. [Lean multiplicity lemma](FrontierMultiplicity.lean)

The independent orbit replay grows every translation class and groups its rotations and reflections. It matches all three frozen columns through order ten, including 36,446 fixed, 9,189 one-sided and 4,655 free shapes at order ten. Run `python3 research/polyomino-frontier-components/replay-symmetries.py lean/targets/proposition/Target.lean` from the checkout root. [Orbit replay](replay-symmetries.py) · [Observed counts](replay-symmetries.log)

The frontier scan checks the fixed column through order 24. Connecting the full scan to the frozen Lean enumeration and reproducing the larger counts remain open in this approach. Shirakawa, Kase and Uehara use a more efficient rotated-coordinate transfer matrix for their published counts. [Source paper](https://arxiv.org/pdf/2612.10477v1)

## Bounding rectangles for the frozen shapes

Lean verifies the bound $w+h-1\le n$ from the frozen connectivity
predicate. Start with one occupied cell. While some cells remain,
the cut condition supplies an edge from a processed cell to an
unprocessed occupied one. Adding that neighbor enlarges at most
one axis span, by at most one. The bound follows when all $n$ cells
have been added.

The second lemma takes the actual coordinate minima and maxima.
After applying norm37, the shape meets the four sides of the
rectangle with lower coordinates zero. Its width and height still
satisfy the same budget. For example, the three cells $(0,1)$,
$(1,1)$ and $(1,0)$ meet all sides of their $2\times2$ rectangle
and attain the bound even though the lower-left corner is empty.

Compile the frozen Target.lean before checking PolyominoBox.lean.
Lean 4.35.0 checked both statements at trust level zero with
warnings treated as errors. The result bounds the rectangles used
in the scan. The full scan and the counts through order 72 still
need Lean verification. The additions are shared under CC BY 4.0.
[Frontier discussion](https://github.com/lean4human/L4H-20261217-062448-BBAA-ThreePolyominoCountSequencesThroughOrderSeventyTwo/issues/3)

## Symmetry filters in tight rectangles

Lean computes the normalized quarter turn on a tight rectangle as
$(x,y)\mapsto(t-y,x)$, where $t$ is the largest occupied vertical coordinate.
An invariant shape must have a square bounding rectangle. The complementary
calculation for horizontal reflection gives $(x,y)\mapsto(w-x,y)$, where
$w$ is the largest occupied horizontal coordinate. Each occupied cell
strictly to the left of the axis pairs with one cell strictly to its right.
Occupied cells on the axis contribute one each. If $w$ is odd, the axis runs
between lattice columns, so a reflection-invariant shape has even area.

The horizontal domino is fixed by reflection, and its quarter turn is the
vertical domino. The horizontal three-cell shape is fixed by reflection
with one occupied cell on its axis. Lean checked these two concrete
substitutions. The filters restrict the respective fixed-point terms in
the Burnside formulas. [Source, Lemma 1](https://arxiv.org/html/2612.10477v1#Thmtheorem1) · [Quarter-turn discussion](https://github.com/lean4human/L4H-20261217-062448-BBAA-ThreePolyominoCountSequencesThroughOrderSeventyTwo/issues/3#issuecomment-7906613753)

Compile `Target.lean` and `PolyominoBox.lean` before checking
`TightRectangleSymmetry.lean`. Lean 4.35.0 checked these statements
at trust level zero with warnings treated as errors. The complete
fixed-point counts and the bridge to the published table remain
to be verified in Lean. The original additions are shared under CC BY 4.0.
