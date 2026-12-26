# Search log

> This package omits the external script described here.

Claim: Width-Profile Classification and Narrow-Width Bounds for Planar Bias-Free ReLU Sector Saturation
Role: novelty.
Written with the external script (the literature-search skill).

## Budget

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-25T02:16:58Z | arxiv |  |  | all:"bias-free" AND all:"ReLU" AND all:"linear regions" | 0 | 0 | records/20261225T021658Z-arxiv-all-bias-free-and-all-relu-and-all-linea.json |
| 2026-12-25T02:16:59Z | hexagon |  |  | bias-free ReLU networks maximal linear regions planar homogeneous | 0 | 0 | records/20261225T021659Z-hexagon-bias-free-relu-networks-maximal-linear-r.json |
| 2026-12-25T02:17:02Z | oeis |  |  | ReLU linear regions | 0 | 0 | records/20261225T021702Z-oeis-relu-linear-regions.json |
| 2026-12-25T02:17:01Z | datacite |  |  | Serra AND (conjecture OR ReLU OR linear regions) | 1638 | 10 | records/20261225T021701Z-datacite-serra-and-conjecture-or-relu-or-linear-r.json |
| 2026-12-25T02:17:17Z | scholar |  | novelty | univariate free knot linear splines maximal knots ReLU without biases sign changes |  | 10 | records/20261225T021717Z-scholar-univariate-free-knot-linear-splines-maxi.json |
| 2026-12-25T02:17:18Z | core |  | novelty | Minkowski sums Newton polytopes ReLU networks linear regions vertices | 10323612 | 10 | records/20261225T021718Z-core-minkowski-sums-newton-polytopes-relu-net.json |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | arxiv | arXiv:1711.02114 | Bounding and Counting Linear Regions of Deep Neural Networks | relative | Thm 7, “nl ≥ 3 rectified linear units at each layer l, and an input of dimension 1.” Exact affine product on a line. |
| C2 | arxiv | arXiv:2207.14609 | Spline Representation and Redundancies of One-Dimensional ReLU Neural Network Models | relative | Abstract, “with one, two or three hidden layers can represent CPL spline functions with K arbitrarily prescribed knots”. Eq. (1) allows affine terms. |
| C3 | arxiv | arXiv:1611.09448 | The Upper Bound on Knots in Neural Networks | relative | Thm 2, “If ni ≥ 3 for i = 1, . . . , l − 1 and nl ≥ 2, then the upper bound (1) is tight.” Scalar input with biases. |
| C4 | arxiv | arXiv:2306.00145 | On the Expressive Power of Neural Networks | relative | Thm 1.8, “Consider a neural network with n0 = 1 and ni ≥ 2 for i = 1, 2, . . . , L.” Definition 1.1 allows affine maps. |
| C5 | arxiv | arXiv:2406.12615 | When Are Bias-Free ReLU Networks Effectively Linear Networks? | relative | Thm 1, “h(x) is linear and g(x) is a positively homogeneous even function”. One hidden layer plus readout. |
| C6 | arxiv | arXiv:1602.04485 | Benefits of depth in neural networks | relative | Thm 1.1, “4 + d distinct parameters”. Approximation separation by repeated folding, no optimal angular count. |
| C7 | arxiv | arXiv:1805.07091 | Tropical Geometry of Deep Neural Networks | relative | Thm 6.3, “at most” the product of binomial sums through d over hidden layers of width at least d. General upper bound. |
| C8 | scholar | scholar:Toric geometry of relu neural networks | Toric geometry of ReLU neural networks | relative | Thm 3, “reduced ReLU representation of a function realizable by an unbiased shallow ReLU neural network”. Rational shallow realization, arXiv:2509.05894. |
| C9 | core | arXiv:2104.08135 | Sharp bounds for the number of regions of maxout networks and vertices of Minkowski sums | relative | Thm 3.12, “Moreover, these bounds are asymptotically sharp.” Biasless maxout product includes a central arrangement factor per layer. |
| C10 | web | https://jamiesimon.io/blog/the-expressivity-of-shallow-relu-nets/ | A complete characterization of the expressivity of shallow, bias-free ReLU networks | relative | Prop 2, “if and only if it has the linear-plus-even form”. Shallow approximation with variable width. |
| C11 | web | https://www.mdpi.com/2227-7390/10/7/1123 | Gaussian Perturbations in ReLU Networks and the Arrangement of Activation Regions | relative | Abstract, “suggest tangent sensitivity in order to characterise the stability of gradient updates”. Different robustness objective. |
| C12 | arxiv | arXiv:1901.09021 | Complexity of Linear Regions in Deep Networks | relative | Abstract, “at initialization, the average number of regions along any one-dimensional subspace grows linearly”. Average case. |
| C13 | scholar | https://lup.lub.lu.se/luur/download?func=downloadFile&recordOId=8929048&fileOId=8929050 | Feedforward neural networks with ReLU activation functions are linear splines | relative | Abstract, “an upper bound can be derived for the number of knots”. Spline knot counting. |
| C14 | scholar | arXiv:1905.02199 | Nonlinear Approximation and (Deep) ReLU Networks | relative | Abstract, “limits itself to studying the approximation of univariate functions by ReLU networks”. Approximation classes. |

## Unavailable

## Not searched
 
- Paywalled print-only monographs, private drafts and unindexed seminar notes were outside this screen. Search result lists were sampled. Direct Scholar page access failed for the toric title. Its full arXiv PDF was read instead.

<!-- every source not reached: books in print, paywalled sources, sites that refused -->

## Restatements

A. Univariate spline theory. Use the two charts ±(1,u), keeping the positive radial multiplier. The initial paired hinges are [±s_i(u−t_i)]₊ at arbitrary distinct ordered knots. At each subsequent stage take n_j positive parts of shared linear combinations without constants, then a common scalar linear combination. Glue the ends at the two vertical directions and count actual changes of linear form cyclically (one for none). For every L≥2 the maximum reaches 2n₁∏_{j≥2}(1+n_j) iff n₁ is even, at least three cyclic runs between flips under s_{i+n₁}=−s_i have even length, interior widths ≥4 and last ≥2.

B. Polyhedral geometry. Start with ordered pairs of support functions of segments [0,s_i(−t_i,1)] and the origin. Implement each signed sum by Minkowski sums with absolute weights, swapping components for negative weights. Replace (P,Q) by (conv(P∪Q),Q) for each rectification. Count directions where exposed faces have different tangential lengths in the final pair after signed readout (minimum count one). Search lead for a general extremal theorem about polygon operations subject to this shared circuit and the same equality conditions as A.

Both formulations retain arbitrary real coefficients. Equality must also be possible on open entrywise boxes around rank-two matrices after stage one, including readout perturbations. One radius works for all depths with common recurrent center of any width ≥4, separate entry and optional final width ≥2, or common entry too when widths coincide. For P=2n₁∏_{2≤r<j}(1+n_r), D=∏_{r>j}(1+n_r), test caps 3P/2 at width one including terminal, P(2+D) and 2P(1+D) at interior widths two and three. Require robust equality with admissible first layer and otherwise admissible widths (only prefix needed for one, terminal one has rank one). Also screen for rank-one cap 2PD and local sign variation on a chart.

- A, Scholar via Serper, “univariate free knot linear splines maximal knots ReLU without biases sign changes”. Ten returned. C13 treats spline knots with adjustable biases and C14 treats approximation. No paired-chart equality result located.
- B, CORE, “Minkowski sums Newton polytopes ReLU networks linear regions vertices”. Ten returned. C9 is the closest general theorem. Other results include unrestricted polytope sums without the network constraints.

## Statement comparisons

The seven supplied arXiv PDFs and the toric paper (located by exact title after the Scholar link failed) were screened before the topical searches.

- C1–C4 and C13. A scalar chart gives a useful upper-bound comparison. C1 Thm 7 requires every hidden width ≥3. C3 Thm 2 permits terminal width two. These counts use one plus the knot count on a line. C4 Thm 1.8 gives 1 + Σ_i n_i ∏_{j<i}(n_j + 1_{n_j>2}) for scalar input and all widths ≥2. Thus width two contributes a factor two to later increments and width three contributes four. The target instead has 2+D or 2(1+D) per incoming sector, and also covers width one. Free affine offsets at successive stages cannot be assumed in either shared chart. C2 even allows a direct input term. None of these constructions establishes compatible sign changes on antipodal rays or retention of breaks after readout.
- C5, C8 and C10. The linear odd part constrains combinations of the first hinges. It gives no criterion here for alternating values at all prescribed rays. C8 Thm 3 reduces rational shallow representations, with directions chosen for a given function. This leaves arbitrary real fixed slopes and the deeper extremal problem open.
- C7 Thm 6.3 uses sums through input dimension two, with a width floor and a linear output. C9 Thm 3.12 is closer. Set each maxout rank to two for max(0,linear), a restriction of general two-form maxout. With preceding widths ≥2 the effective dimension is two and the biasless factor is (n_l−1)+1+n_l = 2n_l at every stage. Only the first factor matches in general. Prop 3.11 uses even (n_l−1)/(n−1) in the biasless construction, which for n=2 selects odd hidden widths before the last. Its lower bound does not give the target equality. Maxout rank counts alternatives per unit, unlike matrix rank here.
- C6 gives depth separation with few distinct parameters. It does not enforce maximal sector growth at every depth or independent perturbations in one fixed box. C11 and C12 address sensitivity and typical counts. No candidate located gives the local homogeneous sign barrier together with sharp propagation, the conditional narrow-width attainments, or the three tying guarantees. The subdivision bound and folding idea alone have clear precedents. This screen concerns the combined statement and does not certify each lemma as new or verify the proof.

## Supplemental web queries

- "bias-free" "linear regions" ReLU maximum homogeneous planar sectors circle
- "without biases" ReLU maximal number linear regions dimension two cones deep networks
- "ReLU" "linear regions" weight sharing recurrent maximum number folding knots rank low rank
- "bias-free" ReLU saturation sectors sign gaps first layer angular linear regions homogeneous networks
- "linear regions" "biasless" neural networks number ReLU conical regions maximum without bias
- "linear regions" "homogeneous ReLU" number maximal cones ReLU hyperplane arrangements bias free expressivity
- univariate ReLU exact maximum knots narrow layers width two bottleneck number pieces 2026
- "ReLU" circle sign changes alternating linear regions zero crossings bias-free sawtooth folding networks tied weights depth
