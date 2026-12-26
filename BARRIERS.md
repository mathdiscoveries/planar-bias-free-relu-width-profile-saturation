# Formalization Status (`PlanarReluRobustTiedSectorSaturation`)

**Remaining barriers: 0 of 17 compared theorems. External hypotheses: 0.**

All 17 compared theorems declared in `Challenge.lean`, exported in `Solution.lean`, and listed
in `comparator.json` are proved unconditionally in pure-kernel Lean 4 (`0` `sorry` outside
`Challenge.lean`, `0` `native_decide`, `0` external proof hypotheses, and standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]` only).

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed
> the proof.

## Status of the 17 compared theorems

`PlanarReluRobustTiedSectorSaturation/Verify.lean` prints the kernel axioms of all 17 compared
theorems outside any section. Every proved library theorem depends exclusively on
`[propext, Classical.choice, Quot.sound]`.

| # | Compared theorem | Status | Proof module |
|---|---|---|---|
| 1 | `planar_sector_saturation` | proved (unconditional) | `Main` |
| 2 | `widths_only_classification` | proved (unconditional) | `Main` |
| 3 | `marks_and_gaps` | proved (unconditional) | `Marks` |
| 4 | `single_matrix_tying` | proved (unconditional) | `Main` |
| 5 | `recurrent_tying_free_last_width` | proved (unconditional) | `Main` |
| 6 | `rank_one_barrier` | proved (unconditional) | `UpperBounds` |
| 7 | `last_width_one` | proved (unconditional) | `NarrowOneTwo` |
| 8 | `intermediate_width_one` | proved (unconditional) | `NarrowOneTwo` |
| 9 | `intermediate_width_two` | proved (unconditional) | `NarrowOneTwo` |
| 10 | `intermediate_width_three` | proved (unconditional) | `NarrowThree` (`WidthThreeBound` + `NarrowLayers` + `NarrowOneTwo`) |
| 11 | `convexity_barrier` | proved (unconditional) | `Convexity` |
| 12 | `alternation_with_four_hinges` | proved (unconditional) | `Convexity` |
| 13 | `canonical_first_layer` | proved (unconditional) | `Circle` |
| 14 | `arbitrary_first_layer` | proved (unconditional) | `UpperBounds` |
| 15 | `depth_one_sectors` | proved (unconditional) | `Circle` |
| 16 | `network_regularity` | proved (unconditional) | `Circle` |
| 17 | `sectors_eq_maximal_arcs` | proved (unconditional) | `MaximalArcs` |
