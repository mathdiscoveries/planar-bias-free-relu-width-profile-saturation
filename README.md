# Planar Bias-Free ReLU Width-Profile Saturation (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

This Lean 4 formalization studies angular linear-sector counts of arbitrary-width deep bias-free
planar ReLU networks on the unit circle $S^1$. For depth $L = d + 1 \ge 2$ and positive widths
$(n_1, \dots, n_L) = (w(0), \dots, w(d))$, the universal upper bound is
$2 n_1 \prod_{j=2}^L (n_j + 1)$. Parity is paid only at layer $1$. For a canonical first layer, with
strictly increasing slopes $t_1 < \dots < t_{n_1}$ and signs $s_i = \pm 1$, saturation holds (unconstrained
or robustly on an ambient open neighborhood of rank-two centers) if and only if $n_1$ is even with
at least three even cyclic sign-change gaps $E(s) \ge 3$, every intermediate width satisfies
$n_j \ge 4$, and the final width satisfies $n_L \ge 2$. The package also formalizes all-depth
uniform-radius recurrent weight tying for every recurrent width $w \ge 4$ when the first layer
satisfies this condition, the layerwise rank-one
barrier, the local convexity-decomposition barrier for $m \le 3$ hinges, and exact robustly
attained bounds for all four single-bottleneck narrow-width regimes ($n_L = 1$ and intermediate
$n_j \in \{1, 2, 3\}$), for a first layer with $n_1$ even and $E(s) \ge 3$ and other widths at the
thresholds above.

## Scope and Verified Claims

This package proves all **17 of 17** compared theorems unconditionally under their stated
assumptions in pure-kernel Lean 4 (`0` `sorry` outside `Challenge.lean`, `0` `native_decide`,
`0` external proof hypotheses, and standard Lean 4 axioms `propext`, `Classical.choice`, and
`Quot.sound` only). All 17 statements are declared in `Challenge.lean`, exported identically
under `pp.all` in `Solution.lean`, listed in `comparator.json`, and audited in
`PlanarReluRobustTiedSectorSaturation/Verify.lean`:

1. `PlanarReluRobustTiedSectorSaturation.planar_sector_saturation`: For every depth
   $L = d + 1 \ge 2$, positive width profile $w(0), \dots, w(d)$, strictly increasing slopes $t$, and $\pm 1$ signs
   $s$: (1) finiteness of break points and the universal bound `sectors ≤ fullBound w d`;
   (2) equivalence (`List.TFAE`) of the combinatorial and width criterion `(W)`, unconstrained
   saturation `(U)`, and robust ambient saturation around rank-two centers `(R)`; (3) when
   `Qualifies` holds, the greatest achievable sector count in each of the four single-bottleneck
   narrow-width regimes, under the conditions on the other widths in items 7 to 10; and (4) for every recurrent width $k \ge 4$, equivalence of `Qualifies`
   with all-depth uniform-radius robust saturation using a rank-two entry center and a single
   rank-two recurrent center.
2. `PlanarReluRobustTiedSectorSaturation.widths_only_classification`: For every depth
   $L = d + 1 \ge 2$ and positive width profile $w(0), \dots, w(d)$, there exists a pairwise non-parallel real first
   layer $A$, unconstrained matrices $W$, and readout $c$ saturating `fullBound w d` if and only
   if $w(0)$ is even with $w(0) \ge 6$, $w(j) \ge 4$ for all $1 \le j < d$, and $w(d) \ge 2$.
3. `PlanarReluRobustTiedSectorSaturation.marks_and_gaps`: For every positive $n$ and $\pm 1$ signs
   $s$: odd mark count $1 \le m \le n$, existence and uniqueness of each cyclic gap in
   $\{1, \dots, n\}$, gap sum equal to $n$, `evenGaps ≥ 3 → 6 ≤ n`, oddness of `evenGaps` for
   even $n$, and, at $n = 6$, `evenGaps ≥ 3` exactly for the gap tuple $(2, 2, 2)$.
4. `PlanarReluRobustTiedSectorSaturation.single_matrix_tying`: For a canonical first layer of
   positive width $n$: attaining $2 n (n + 1)^d$ sectors at some depth $L = d + 1 \ge 2$ with a single
   tied $n \times n$ matrix $W$ forces $n$ even, $n \ge 6$, and `Qualifies`; conversely,
   `Qualifies` implies all-depth uniform-radius robust saturation around a single rank-two matrix
   $W \in \mathbb{R}^{n \times n}$.
5. `PlanarReluRobustTiedSectorSaturation.recurrent_tying_free_last_width`: For a canonical first
   layer of positive width $n$, recurrent width $k \ge 4$, and final width $m \ge 2$, `Qualifies`
   holds if and only if there exist rank-two centers $W_{\mathrm{in}}, W_{\mathrm{rec}},
   W_{\mathrm{out}}$, readout $c^*$, and depth-independent radius $\varepsilon > 0$ attaining
   $2 n (k + 1)^{e + 1} (m + 1)$ sectors for every $e \ge 0$ under independent ambient
   perturbations within $\varepsilon$.
6. `PlanarReluRobustTiedSectorSaturation.rank_one_barrier`: For depth $L = d + 1 \ge 2$, positive widths,
   canonical first layer $(t, s)$, and layer index $j < d$: $\operatorname{rank}(W_j) \le 1$
   forces `sectors ≤ 4 w 0 ∏_{i ≠ j} (w (i + 1) + 1)`; hence saturation with $w(j + 1) \ge 2$
   requires $\operatorname{rank}(W_j) \ge 2$.
7. `PlanarReluRobustTiedSectorSaturation.last_width_one`: For depth $e + 2$ ($e \ge 0$) and
   $w(e + 1) = 1$, every canonical-first-layer network has at most
   $3 w(0) \prod_{i < e} (w(i + 1) + 1)$ sectors ($3/4$ of `fullBound`); whenever `Qualifies`
   holds and $w(j) \ge 4$ for $1 \le j \le e$, this bound is robustly attained around centers with
   rank $2$ for the weight matrices `W 0, …, W (e - 1)` and rank $1$ for `W e`.
8. `PlanarReluRobustTiedSectorSaturation.intermediate_width_one`: For depth $L = d + 1 \ge 3$ and
   $w(q + 1) = 1$ ($q + 1 < d$), every canonical-first-layer network has at most
   $3 w(0) \prod_{i < q} (w(i + 1) + 1)$ sectors independently of later widths; whenever
   `Qualifies` holds and $w(j) \ge 4$ for $1 \le j \le q$, this bound is robustly attained on an
   ambient open neighborhood of centers.
9. `PlanarReluRobustTiedSectorSaturation.intermediate_width_two`: For depth $L = d + 1 \ge 3$ and
   $w(q + 1) = 2$ ($q + 1 < d$), every canonical-first-layer network has at most
   $2 w(0) \big(\prod_{i < q} (w(i + 1) + 1)\big) \big(2 + \prod_{q < i < d} (w(i + 1) + 1)\big)$
   sectors; whenever `Qualifies` holds, all other intermediate widths are $\ge 4$, and
   $w(d) \ge 2$, this bound is robustly attained around rank-two centers.
10. `PlanarReluRobustTiedSectorSaturation.intermediate_width_three`: For depth $L = d + 1 \ge 3$ and
    $w(q + 1) = 3$ ($q + 1 < d$), every canonical-first-layer network has at most
    $4 w(0) \big(\prod_{i < q} (w(i + 1) + 1)\big) \big(1 + \prod_{q < i < d} (w(i + 1) + 1)\big)$
    sectors; whenever `Qualifies` holds, all other intermediate widths are $\ge 4$, and
    $w(d) \ge 2$, this bound is robustly attained around rank-two centers.
11. `PlanarReluRobustTiedSectorSaturation.convexity_barrier`: On any closed arc of $S^1$ of angular
    length in $(0, \pi)$, for $1 \le m \le 3$ linear forms $\ell_i$ and weights $u_i$, any finite
    partition into closed sub-arcs on each of which every $\ell_i$ has constant weak sign has at most
    $m - 1$ sub-arcs with strictly opposite signs of `hingeSum u l` at their two endpoints; when $m = 3$, no four strictly increasing angles in the arc have strictly
    alternating signs of `hingeSum u l`.
12. `PlanarReluRobustTiedSectorSaturation.alternation_with_four_hinges`: For every $m \ge 4$ and
    any closed arc of $S^1$ of angular length in $(0, \pi)$, there exist $m$ linear forms $\ell_i$,
    weights $u_i$, and strictly increasing partition angles from $\alpha$ to $\beta$ such that the
    $i$-th interior angle is the only zero of $\ell_i$ on the arc, with strictly
    opposite signs of `hingeSum u l` at the endpoints of all $m + 1$ sub-arcs.
13. `PlanarReluRobustTiedSectorSaturation.canonical_first_layer`: Any real $n \times 2$ first
    layer $A$ with nonzero, pairwise non-parallel rows reduces to canonical form via a rotation of
    $\mathbb{R}^2$, neuron permutation, and positive row rescaling absorbed into the columns of
    $W_2$, preserving the rank of $W_2$ and, at every depth $L \ge 2$, sector counts.
14. `PlanarReluRobustTiedSectorSaturation.arbitrary_first_layer`: For every depth
    $L = d + 1 \ge 2$, positive width profile, and arbitrary real first layer $A$: finiteness of break points and
    `sectors ≤ fullBound w d`; `A.rank ≤ 1` forces `sectors ≤ 2` and `4 ≤ fullBound w d`;
    `A.rank = 2` with `¬ NonParallel A` forces at most $2 w(0) - 2$ first-layer break points and
    `sectors + 2 ∏_{i < d} (w (i + 1) + 1) ≤ fullBound w d`; and `¬ NonParallel A` implies strict
    inequality `sectors < fullBound w d`.
15. `PlanarReluRobustTiedSectorSaturation.depth_one_sectors`: At depth $1$, for every width
    $n \ge 1$, every canonical first layer $(t, s)$ (strictly increasing slopes $t$, signs
    $s_i = \pm 1$) and readout $c$ with all $c_i \ne 0$ gives `sectors = 2 n`.
16. `PlanarReluRobustTiedSectorSaturation.network_regularity`: Continuity on $\mathbb{R}^2$ and
    positive homogeneity of degree $1$ for every `generalNet` and canonical `net` at every depth
    $L = d + 1 \ge 1$.
17. `PlanarReluRobustTiedSectorSaturation.sectors_eq_maximal_arcs`: For every continuous
    $f : \mathbb{R}^2 \to \mathbb{R}$ with finitely many break points on $S^1$,
    `sectors f` is the number of maximal connected subsets of $S^1$ on which $f$ agrees with a
    single linear form.

## Layout

- `Challenge.lean`, `Solution.lean`, `comparator.json`: Palomar specification, proof export, and
  comparator configuration (`Challenge.lean` definitions are identical to
  `PlanarReluRobustTiedSectorSaturation/Defs.lean`).
- `PlanarReluRobustTiedSectorSaturation/Defs.lean`: Core network, break-point, sector-count,
  sign-mark, gap, robust-attainment, and tying definitions.
- `PlanarReluRobustTiedSectorSaturation/Local.lean`: 1D piecewise-affine/hinge break counting and
  subdivision inequalities.
- `PlanarReluRobustTiedSectorSaturation/Marks.lean`: Antiperiodic marks, cyclic gaps, and
  `marks_and_gaps`.
- `PlanarReluRobustTiedSectorSaturation/Circle.lean`: Circle/arc geometry, first-layer canonical
  reduction (`canonical_first_layer`), `depth_one_sectors`, and `network_regularity`.
- `PlanarReluRobustTiedSectorSaturation/MaximalArcs.lean`: Equivalence of break-point count and
  maximal linear-arc count (`sectors_eq_maximal_arcs`).
- `PlanarReluRobustTiedSectorSaturation/Convexity.lean`: Local convexity-decomposition barrier
  (`convexity_barrier`), unified parity-free hinge profile $H_m$, and
  `alternation_with_four_hinges`.
- `PlanarReluRobustTiedSectorSaturation/Alternation.lean`: First-layer alternation lemma (all
  $n_1 \ge 1$).
- `PlanarReluRobustTiedSectorSaturation/AngleCycle.lean`: Cyclic angle partitions, tails of a
  network, and the bound on break points by a sum over arcs.
- `PlanarReluRobustTiedSectorSaturation/UpperBounds.lean`: `arbitrary_first_layer`,
  `rank_one_barrier`, necessity of `Qualifies` for saturation, the universal bound, and narrow-width upper bounds for
  $n_L = 1$ and intermediate $n_j \in \{1, 2\}$.
- `PlanarReluRobustTiedSectorSaturation/WidthThreeBound.lean`: Intermediate width-$3$ upper bound
  and necessity `(U) → (W)`.
- `PlanarReluRobustTiedSectorSaturation/LayerStep.lean`: Rectangular one-step uniform-margin lemma
  ($m \ge 4$) and rank-two final-layer non-merging lemma ($m \ge 2$).
- `PlanarReluRobustTiedSectorSaturation/AltCycle.lean`: Inductive propagation through intermediate
  layers, alternating cycles, and full-width/tied lower bounds.
- `PlanarReluRobustTiedSectorSaturation/Pieces.lean`: Gluing pieces of a one-dimensional path at
  break points.
- `PlanarReluRobustTiedSectorSaturation/TailSpec.lean`: Inductive 1D tail propagation and
  frozen-path witnesses for narrow-width constructions.
- `PlanarReluRobustTiedSectorSaturation/CycleCount.lean`: Lower bounds for the break points around a
  cycle from the breaks on its arcs.
- `PlanarReluRobustTiedSectorSaturation/NarrowLayers.lean`: Rank-two centers of width two and three in
  front of the later layers.
- `PlanarReluRobustTiedSectorSaturation/NarrowOneTwo.lean`: Robust attainment for $n_L = 1$,
  intermediate $n_j = 1$, and intermediate $n_j = 2$.
- `PlanarReluRobustTiedSectorSaturation/NarrowThree.lean`: Robust attainment for intermediate
  $n_j = 3$ at every position.
- `PlanarReluRobustTiedSectorSaturation/Main.lean`: Assembly of `planar_sector_saturation`,
  `widths_only_classification`, `single_matrix_tying`, and `recurrent_tying_free_last_width`.
- `PlanarReluRobustTiedSectorSaturation/Sanity.lean`: Non-vacuity witnesses and affirmative and
  negative definition tests.
- `PlanarReluRobustTiedSectorSaturation/Verify.lean`: `#print axioms` audit for all 17 compared
  theorems and every other public theorem of the library.
- `sources/lean-proof.md`: The written proof step by step, with the Lean theorem for each lemma and the
  places where the Lean proof takes another route.
- `sources/proof.md`: The written proof from which the formalization started. Its Section 7 reports
  5,933 finite checks by a Python program, which is not part of this package. No theorem here uses
  them. The equal-width case (`single_matrix_tying`) was the unpublished first version of this work.
- `sources/litsearch.md`: The log of the first literature search. The searches were repeated on
  26 December 2026 (UTC). On that day Google Scholar was not available, because the daily limit of
  the search service was reached. CORE refused four requests and answered two. Semantic Scholar
  refused a keyword search and answered two requests for lists of citing papers.

## Prior Work and Antecedents

- Thiago Serra, Christian Tjandraatmadja, and Srikumar Ramalingam, *Bounding and Counting Linear
  Regions of Deep Neural Networks*, `arXiv:1711.02114`.
- Gerlind Plonka, Yannick Riebe, and Yurii Kolomoitsev, *Spline Representation and Redundancies of
  One-Dimensional ReLU Neural Network Models*, `arXiv:2207.14609`.
- Kevin K. Chen, *The Upper Bound on Knots in Neural Networks*, `arXiv:1611.09448`.
- Jan Holstermann, *On the Expressive Power of Neural Networks*, `arXiv:2306.00145`.
- Yedi Zhang, Andrew Saxe, and Peter E. Latham, *When Are Bias-Free ReLU Networks Effectively
  Linear Networks?*, `arXiv:2406.12615`.
- Matus Telgarsky, *Benefits of depth in neural networks*, `arXiv:1602.04485`.
- Liwen Zhang, Gregory Naitzat, and Lek-Heng Lim, *Tropical Geometry of Deep Neural Networks*,
  `arXiv:1805.07091`.
- Yaoying Fu, *Toric geometry of ReLU neural networks*, `arXiv:2509.05894`.
- Guido Montúfar, Yue Ren, and Leon Zhang, *Sharp bounds for the number of regions of maxout
  networks and vertices of Minkowski sums*, `arXiv:2104.08135`.
- Jamie Simon, *[A complete characterization of the expressivity of shallow, bias-free ReLU
  networks](https://jamiesimon.io/blog/the-expressivity-of-shallow-relu-nets/)*.
- Bálint Daróczy, *[Gaussian Perturbations in ReLU Networks and the Arrangement of Activation
  Regions](https://doi.org/10.3390/math10071123)*, *Mathematics* 10(7), 1123 (2022).
- Boris Hanin and David Rolnick, *Complexity of Linear Regions in Deep Networks*,
  `arXiv:1901.09021`.
- Magnus Hansson and Christoffer Olsson, *Feedforward neural networks with ReLU activation
  functions are linear splines*, Lund University Bachelor Thesis (2017).
- Ingrid Daubechies, Ronald DeVore, Simon Foucart, Boris Hanin, and Guergana Petrova, *Nonlinear
  Approximation and (Deep) ReLU Networks*, `arXiv:1905.02199`.
- Raman Arora, Amitabh Basu, Poorya Mianjy, and Anirbit Mukherjee, *Understanding Deep Neural
  Networks with Rectified Linear Units*, `arXiv:1611.01491`. The counting step of its Lemma D.5,
  adapted here to arcs of the circle, gives the universal upper bound in part (1) of
  `planar_sector_saturation` and part (1) of `arbitrary_first_layer`. This bound is not claimed as a
  contribution here.
- Qiang Hu and Hao Zhang, *Nearly-Tight Bounds on Linear Regions of Piecewise Linear Neural
  Networks*, `arXiv:1810.13192`.
- Peter Hinz, *Using activation histograms to bound the number of affine regions in ReLU
  feed-forward neural networks*, `arXiv:2103.17174`.
- Alexis Goujon, Arian Etemadi, and Michael Unser, *On the Number of Regions of Piecewise Linear
  Neural Networks*, `arXiv:2206.08615`.
- Kathryn A. Lindsey, *The Geometry of Limits in ReLU Network Function Spaces*, `arXiv:2610.33779`.
- Ye Su and Yong Liu, *Tight Asymptotic Bounds on the Maximum Number of Linear Regions of
  Piecewise-Linear Kolmogorov-Arnold networks*, `arXiv:2611.07973`.

## Verification

```sh
lake build PlanarReluRobustTiedSectorSaturation Solution
lake env lean PlanarReluRobustTiedSectorSaturation/Verify.lean
```

Companion archive page:
https://mathdiscoveries.org/results/planar-bias-free-relu-width-profile-saturation

Note: `READER_CHECKSUMS.json` lists shipped files whose bytes differ from the audited source file: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source. Where there is a folder `paper/`, its own `README.md` names the files there that are copies.
