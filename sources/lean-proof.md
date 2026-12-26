# The Lean proof beside the written proof

This file goes through `sources/proof.md` from start to end and names, for each lemma and each
separate argument, the Lean theorem that proves it, or the one that replaces it where the Lean proof
takes another route. Every Lean name is in the namespace `PlanarReluRobustTiedSectorSaturation`. The
file `comparator.json` lists the compared theorems.

*Proved* means that the theorem states the step, up to the numbering below. *Replaced* means that
Lean proves something weaker or different that is enough for the claims, and the last column says what.

## Numbering

The text counts rays, rows and knots from `1`, Lean from `0`. The width `n_j` is `w (j - 1)` and the
matrix `W_j` is `W (j - 2)`. "Index `k`" below means the layer of width `w k`, the text's layer `k + 1`.

## Where the Lean proof takes another route

**The filtration `Z_1 ⊂ … ⊂ Z_L`.** The text collects all possible break points on the circle. For most
upper bounds Lean counts along one segment at a time.

- `brk F u v` is the set of points strictly between `u` and `v` near which the real function `F` is not
  affine. `Few F u v N` says that this set is finite and cuts the interval into at most `N` pieces.
- `UB G N` says that the function `G` of a layer output has at most `N` affine pieces along every path
  that is affine on a closed interval. A layer of width `m` in front of `G` changes `N` into at most
  `(m + 1) * N` (`UB.layer`), and into at most `2 * N` if its rank is at most one
  (`UB.layer_rank_le_one`).
- `breakPoints_bound_of_arcs` adds the counts over the arcs between the first-layer rays. A ray and one
  of the arcs beside it together give at most as many break points as that arc has pieces.

The points of the circle themselves are used for the last width one. `exists_hiddenLayer_angleSet`
gives a finite set of angles with the size and the linearity that the text proves for `Z_j`.

**The invariant `P(j)`.** `AltCycle h v ξ M` is a cyclic list of `M` directions with the properties in
Proposition 5.1: two neighbouring arcs together are shorter than `π`, `h` is affine on each chord,
and, for `ξ > 0`, `normCoord v (h p)` alternates in sign with absolute value at least `ξ`.
`altCycle_firstLayer` and `altCycle_prefix` give such a list with `ξ > 0`. It does not say that the
list contains every point of `Z_j`. That is not needed: the list gives lower bounds, and equality
follows from the upper bounds.

**Sections 6.3 and 6.4.** Lean has one argument for a narrow layer of width two or three.

- `SegGood T v ξ N` describes a readout `T` behind a layer. For nonnegative nonzero vectors, `T` equals
  a linear functional with positive value where `normCoord v` is at most `-ξ`, and another one where it
  is at least `ξ`. Every segment from the first region to the second has at least `N - 1` breaks. Near
  each end of the segment `T` equals the functional of that end, and this functional is negative
  somewhere on the segment.
- `tailSpec_exists` gives this for the layers after the narrow one, with `N = ∏ (n_r + 1)` over these
  layers. There is at least one such layer, the last has width at least `2`, and the others have width
  at least `4`. It uses the centers of Sections 4.2 and 4.3, any margin `ξ > 0`, and any input vector
  that has both positive and negative entries and no zero entry: the theorem assumes
  `0 < vmin_k ≤ |v_k i|` for every `i`.
- `narrowStep_two` and `narrowStep_three` put the narrow layer in front. They change `N` into `N + 2` and
  into `2 * N + 2`.
- `segGood_cycle` multiplies by the number of arcs: at least `M * N` break points for a cycle of `M`
  directions, if the function on the plane is positively homogeneous with finitely many break points.
- `robustAt_of_bridge` joins the three parts and compares the count with the upper bound.

Write `x` for `normCoord v`, the coordinate before the narrow layer, and `β = ξ / 5`.

- Width two: in units of `|v| · z` the rows of the center are `β - x` and `β + x`. These are the text's
  two rows in the other order, up to a positive factor, with the threshold `ξ / 5` in place of `ξ / 4`.
- Width three: the rows are `-x`, `x + β` and `3 (x - β)`, and the next coordinate uses the vector
  `(-1, 1, -1)` with the margin `1 / 4`. It is `-1` up to the first knot, rises to `1` at the second
  knot, stays there up to the third knot, and falls to at most `-1/3` where `x ≥ ξ`. So a segment
  crosses the next coordinate twice. The next layer is then the usual center of Section 4.2 or 4.3 for
  that vector. No special matrix after the narrow layer is needed, and the same center serves the last
  intermediate position (the text's Case A) and all earlier ones (Case B).

**The later layers in Section 6.2** are handled together with Section 6.1 in `robustAt_width_one`: the
narrow layer is one hinge, and later weights near `1` multiply it by a positive constant.

## Section 1

| Step of the text | Status | Lean theorem and what it says |
|---|---|---|
| Identity (1.0) | proved | `cramer_id` |
| Remark (a), first layer of rank at most one | proved | `generalNet_rank_le_one`: finitely many break points and at most `2` sectors. The bound `4 ≤ 2 n₁ ∏ (n_j + 1)` is in `arbitrary_first_layer`, part 2 |
| Remark (b), rank two with a zero row or a parallel or antiparallel pair | proved | `arbitrary_first_layer`, part 3, by `generalNet_rank_two_bound`. The estimates `4 ≤ \|Z_1^*\|` and arcs shorter than `π` are steps inside the proof of the latter |
| Remark (c), reduction to the canonical form | proved | `canonical_first_layer`: rotation, permutation, positive scales, the absorbed weights with the same rank of the first matrix, and equal sector counts at every depth `L ≥ 2`. The passage from one open neighbourhood to another is not stated. No claim uses it, since the robustness claims are for a canonical first layer |
| Depth `L = 1` | proved | `depth_one_sectors` |
| Special case `n₁ = 1` | proved | `generalNet_rank_le_one`, applied inside the theorems for the upper bounds |
| Rays, `r_{k+n₁} = -r_k` and `r_{k+2n₁} = r_k` | proved | `ray_add_n`, `ray_add_two_n` |
| Inequality (1.1) | proved | `det2_ray_pos` |
| (1.2), a ray between two others | proved | the identity `cramer_id` with the three positive determinants from `det2_ray_pos` |
| Order of the unit rays, arcs shorter than `π` | replaced | `unitRay_injOn`, `det2_unitRay_pos` and `unitCircle_eq_rays_union_arcs`: the `2 n₁` unit rays are distinct, neighbours have a positive determinant, and the rays and the open arcs between neighbours cover the circle. That two neighbouring arcs together are shorter than `π` is part of `altCycle_firstLayer` |
| (1.3), signs of the forms `L_k` on the cones | replaced | `coneSign_spec`: each of `L_1, …, L_{n₁}` has a constant weak sign on each cone, given by `coneSign`. `coneSign_succ_diff`: from one cone to the next exactly one of these signs changes |
| `h_1` is linear on each cone | proved | `firstLayer_affOn_chord`, on the chord between neighbouring unit rays |
| Marks: odd number, sum of the distances, parity of `E(s)`, `n₁ ≥ 6` | proved | `marks_and_gaps` |
| The two forms of "alternating" | proved | `alternating_iff_exists_eta` |
| Filtration `Z_j` | replaced | see above; `UB`, `Few`, and `exists_hiddenLayer_angleSet` for `n₁ ≥ 2` |
| Lemma 1.1(1) | replaced | `AffOn.exists_cuts` for one layer on one interval, `UB.layer` for the number of pieces, `exists_hiddenLayer_angleSet` for all layers on the circle |
| Lemma 1.1(2), equality | replaced | `UB.layer_on`, second part: if some row does not have strictly opposite signs at the two ends of an interval, the layer gives at most `m * N` pieces instead of `(m + 1) * N`. The converse direction and the distinctness of the zeros are not stated and not used |
| Lemma 1.1(3) | replaced | `UB.layer_rank_le_one`: a factor `2` in the number of pieces along every affine path |
| Corollary 1.2(1) | proved | `net_finite_and_le_fullBound` |
| Corollary 1.2(2) | proved | `rank_one_barrier`, by `UB_tailFrom_rank_le_one` |
| Corollary 1.2(3) | replaced | `qualifies_of_saturation`: saturation implies that `n₁` is even with `E(s) ≥ 3`. Inside the proof the first row of `W_2` is shown to be alternating. The other rows are not needed |
| The two descriptions of `N(f)` | proved | `sectors_eq_maximal_arcs`, for every continuous `f` with finitely many break points |

## Section 2

| Step of the text | Status | Lean theorem and what it says |
|---|---|---|
| No alternating vector for `n₁ = 1, 2` | proved | `exists_alternating_iff`, whose proof treats these two cases first |
| (2.1) | proved | `phi_sub_and_add` |
| (2.2) | proved | `UForm_succ_sub`, `AForm_succ_sub`, `AForm_add_n` |
| (2.3) | proved | `AForm_eq_linOfValues` |
| Lemma 2.1 (Mark Identity) | proved | `mark_identity`, with the marks in `{0, …, n₁ - 1}` as representatives |
| Lemma 2.2 (Interpolation) | proved | `exists_evenPart_eq` |
| Lemma 2.3 (Kink Signs) | proved | `kink_signs` for the inequality. The alternating signs of the entries are stated for one suitable vector, in `exists_normalized_alternating` |
| Proposition 2.4, the equivalence | proved | `exists_alternating_iff`. Its proof contains (2.4), (2.5), (2.6) and the three cases of the text |
| Proposition 2.4, the choice `B = 0` | proved | `exists_alternating_oddPart_eq_zero` |
| Remark on Farkas certificates | not formalized | the remark gives two general formulas for nonnegative dual vectors, one for odd `n₁ ≥ 3` and one for even `n₁ ≥ 4` with `E(s) = 1`. No Lean theorem states these formulas. That no alternating vector exists in these cases is proved without them, in `exists_alternating_iff` |

## Section 3

| Step of the text | Status | Lean theorem and what it says |
|---|---|---|
| Lemma 3.1 | proved | `convexity_barrier`, both parts. `no_four_alternation_three_hinges` is part 2 for affine functions on the line |
| Lemma 3.2 (Rank-One Preservation Fact) | replaced | `Few.of_single_coord_homog`: along an affine path on which at most one coordinate is nonzero, and that one is nonnegative, a positively homogeneous function has a single affine piece |
| Proposition 3.3(1) | proved | `last_width_one_ub`, with the same count of positive, negative and zero points |
| Proposition 3.3(2) | proved | `intermediate_width_one_ub` |
| Proposition 3.3(3) | proved | `UB.layer_width_two` on one arc, `intermediate_width_two_ub` on the circle |
| Proposition 3.3(4), the numbers `B_r` | proved | `widthThreeB_eq`, `widthThreeB_odd`, `widthThreeB_ge3` |
| Proposition 3.3(4), the induction `(I_r)`, `(II_r)` | replaced | `width_three_live_bound`: at most `B_r` pieces on the live interval, and if there are exactly `B_r`, one matrix describes the layer output on the first and on the last piece. `(II_r)` is a step inside its proof, by `no_four_alternation_three_hinges` |
| Proposition 3.3(4), the bound | proved | `UB_layer_width_three` on one arc, `intermediate_width_three_ub` on the circle |
| Table of exact bounds | proved | `last_width_one`, `intermediate_width_one`, `intermediate_width_two`, `intermediate_width_three` |
| Corollary 3.4 | proved | `necessity_U_imp_W` |

## Section 4

| Step of the text | Status | Lean theorem and what it says |
|---|---|---|
| Lemma 4.1 (H1) | proved | `HProf_le_zero` |
| Lemma 4.1 (H2) | proved | `HProf_at_knot`; with knots counted from `0` the value is `(-1)^k` |
| Lemma 4.1 (H3) | proved | `HProf_ge_last` |
| Lemma 4.1 (H4), (H5) | proved | `HProf_lipschitz_and_bounds` |
| Theorem 2(I.3) | proved | `alternation_with_four_hinges` |
| The radius in Section 4.2 | replaced | the theorems assume `ε ≤ v_min / (4 ‖v_out‖₁)`, the second form of the radius in the text. The first form, a minimum of two terms, is not stated |
| Lemma 4.2(1) | proved | `stepCenter_rank_two` |
| Lemma 4.2(2) and (4.1) | proved | `stepMargin_pointwise`. The estimates (4.2) are steps inside its proof |
| Lemma 4.2(3) | proved | `stepMargin_arc` for the zeros, their order and the margins at the knots; `stepMargin_pointwise` for the margins at the two ends; `normCoord_chord_strictMono` for the monotone coordinate |
| Lemma 4.3(1) | proved | `finalCenter_rank_two` |
| Lemma 4.3(2) | proved | `finalLayer_pointwise` |
| Lemma 4.3(3), interior knots | proved | `finalLayer_arc_breaks`: `m` distinct breaks on each segment |
| Lemma 4.3(3), old break points | proved | `mem_breakPoints_of_two_cones`, applied inside `altCycle_final_lower` |
| Lemma 4.3(3), the count | replaced | `altCycle_final_lower`: at least `(m + 1) * M` break points for a cycle of `M` directions, if the break points are finitely many. Finiteness and the other inequality come from `net_finite_and_le_fullBound` |

## Section 5

| Step of the text | Status | Lean theorem and what it says |
|---|---|---|
| Proposition 5.1, base case | proved | `altCycle_firstLayer`, for the vector of `exists_normalized_alternating` |
| Proposition 5.1, inductive step | proved | `altCycle_step`; the new directions are listed by `exists_refined_angles` |
| Proposition 5.1, all layers | replaced | `altCycle_prefix`: a cycle of `2 n₁ ∏ (n_r + 1)` directions with the properties of `P(j)`, for all weights within one common radius of rank-two centers. It does not say that the list is all of `Z_j` |
| Theorem 1(II), (W), (U), (R) | proved | `planar_sector_saturation`, part 2 |
| Corollary 1 | proved | `widths_only_classification`, by `canonical_first_layer`, `necessity_U_imp_W` and `exists_qualifying_signs` |
| Corollary 1, parity of `E(s)` and the distances `(2, 2, 2)` | proved | `marks_and_gaps` |
| The sign vector `(+, +, -, -, +, …, +)` | replaced | `exists_qualifying_signs`: for every even `n₁ ≥ 6` some sign vector has `E(s) ≥ 3`. Its proof uses this vector. The value `E(s) = 3` and the distances of this vector are not stated |
| Theorem 1(III.1) | proved | `planar_sector_saturation`, part 4 |
| Non-merging at the readout | replaced | `altCycle_readout_lower`: at least `M` break points for a cycle of `M` directions, if the break points are finitely many. Equality comes from `net_finite_and_le_fullBound` |
| Theorem 1(III.2) | proved | `single_matrix_tying`; that the width equals `n₁` is the type of the matrix |
| Theorem 1(III.3) | proved | `recurrent_tying_free_last_width` |

## Section 6

| Step of the text | Status | Lean theorem and what it says |
|---|---|---|
| Section 6.1, break points of one hinge | replaced | `altCycle_single_hinge_lower`: at least `M / 2 + M` break points for a cycle of `M` directions, if the break points are finitely many. The row may differ from `v` by less than `ξ v_min / 2` in each entry, half of what the text allows |
| Section 6.1, the claim | proved | `last_width_one`, by `robustAt_width_one` and `last_width_one_ub` |
| Section 6.2 | proved | `intermediate_width_one`, by `robustAt_width_one` and `intermediate_width_one_ub`. All later center entries are `1`, as in the text |
| Section 6.3, center and radius | replaced | `narrowStep_two`, with the rows given above and its own radius |
| Section 6.3, structure of `Z_j` and `h_j`, the dead arcs | replaced | `segGood_two`: with the narrow layer in front, a readout that satisfies `SegGood` with `N` satisfies it with `N + 2` |
| Section 6.3, propagation through layers `j + 1, …, L` | replaced | `tailSpec_exists`, by induction on the number of layers |
| Section 6.3, non-merging inside `J_2` and at its end points | replaced | `segGood_two` for the two knots; for the points inside, the proof of `tailSpec_exists`, by `PieceGood.join` and `PieceGood.chain` |
| Section 6.3, non-merging at the old points | replaced | `vertex_mem_breakPoints`, applied inside `segGood_cycle` |
| Section 6.3, the claim | proved | `intermediate_width_two`, by `robustAt_of_bridge` |
| Section 6.4, Case A, center, values at the knots, cuts and non-merging | replaced | `narrowStep_three`, `segGood_three` and `segGood_cycle`, with the rows given above |
| Section 6.4, Case B, the bridge, the identities for `φ_x` and `F`, (6.1) to (6.4) | replaced | the same center as in Case A, followed by the usual centers from `tailSpec_exists`. The identities and estimates of the text are not needed |
| Section 6.4, Case B, knots, margins and propagation | replaced | `segGood_three`: the count `N` of the later layers becomes `2 * N + 2` |
| Section 6.4, Case B, non-merging | replaced | `segGood_three` for the three knots, `segGood_cycle` for the old points; for the points of later layers, the proof of `tailSpec_exists`, by `PieceGood.join` and `PieceGood.chain` |
| Section 6.4, the claim | proved | `intermediate_width_three`, by `robustAt_of_bridge` |

## Section 7

Section 7 reports finite computations with examples. No lemma or claim rests on them, and they are not
formalized. `Sanity.lean` contains separate tests of the definitions.
