# From the manuscript to the Lean declarations

The numbering refers to the [English manuscript](main.pdf). The principal declaration is [Polygon.Riesz.manuscript_theorem](../Polygon/Manuscript.lean). Read the exact types and axiom lists in the [verification report](../audit/verification.txt), generated from [Audit.lean](../Audit.lean).

The formalization uses real triples for points, with squared Euclidean distance defined explicitly. It excludes the vertices from the critical set. Real exponentiation and Fréchet differentiation are total functions in Lean, so the statements include the domain conditions and the required differentiability assertions. In the tables below, unqualified names belong to `Polygon.Riesz`. Names beginning with `Polygon.` are fully qualified.

## Results

| Manuscript | Formal statement | Source |
| --- | --- | --- |
| Theorem 1.1 | `manuscript_theorem` proves all conclusions simultaneously for every real exponent in the stated interval | [Manuscript](../Polygon/Manuscript.lean) |
| Corollary 1.2 | `coulomb_gradient`, `Polygon.coulomb_polygon`, `Polygon.placed_polygon` | [Bounds](../Polygon/Bounds.lean), [Polygon](../Polygon.lean), [Similarity](../Polygon/Similarity.lean) |
| Lemma 2.1 | `angular_lemma` covers all angles and all vertex and midpoint rays | [Manuscript](../Polygon/Manuscript.lean), [PolarSigns](../Polygon/PolarSigns.lean) |
| Lemma 3.1 | `transfer_kernel` for every positive nonincreasing kernel on the positive half-line | [GAbel](../Polygon/GAbel.lean) |
| Proposition 3.2 | `operator_abel` and `Q_operator` | [Operator](../Polygon/Operator.lean) |
| Lemma 4.1 | `Polygon.ratio_pos` and `Polygon.ratio_strictMonoOn` for every real parameter greater than two | [Ratio](../Polygon/Ratio.lean) |

## Definitions and identities

| Paper | Lean | Source |
| --- | --- | --- |
| (1.1) | `potential`, `Critical`, `Polygon.distSq`, `Polygon.vertex` | [General](../Polygon/General.lean), [Riesz](../Riesz.lean), [Space](../Polygon/Space.lean) |
| (2.1) | `barycenter` with positive weights, `polygon_interior` with strict side inequalities, `normal_stationary` | [LocalAnalysis](../Polygon/LocalAnalysis.lean), [Manuscript](../Polygon/Manuscript.lean) |
| (2.2) | `potential_ray`, `polar_change` | [PolarSigns](../Polygon/PolarSigns.lean), [Operator](../Polygon/Operator.lean) |
| (2.3)–(2.4) | `C`, `abel`, `abel_moments`, `F_abel` and the integrability proofs | [GMoments](../Polygon/GMoments.lean), [Manuscript](../Polygon/Manuscript.lean), [Operator](../Polygon/Operator.lean) |
| (2.5) | `Polygon.poisson_series` includes absolute convergence. `Polygon.g_formula` gives the closed form | [Fourier](../Polygon/Fourier.lean), [Poisson](../Polygon/Poisson.lean) |
| Proof of Lemma 2.1 | `angular_representation`, `profile_decay`, `integrated_profile`, `Polygon.vertex_product`, `Polygon.vertex_log_derivative`, `vertex_pos` | [Profile](../Polygon/Profile.lean), [ProfileDecay](../Polygon/ProfileDecay.lean), [Fourier](../Polygon/Fourier.lean), [GInside](../Polygon/GInside.lean) |
| (2.6) and the endpoint signs | `center_expansion` gives a cubic error bound for each direction on the interval from zero to one half. `near_center` and `midpoint_deriv` give the two signs | [LocalAnalysis](../Polygon/LocalAnalysis.lean) |
| (3.1)–(3.2) | `transfer_kernel` assumes the order property and integrability of the translated products. Separate measurability of the unweighted function is unnecessary. `transfer'` specializes the result to power kernels | [GAbel](../Polygon/GAbel.lean) |
| (3.3)–(3.4) | `U`, `W`, `U_pot`, `op`, `W_operator` | [General](../Polygon/General.lean), [GRadial](../Polygon/GRadial.lean), [Operator](../Polygon/Operator.lean) |
| (3.5)–(3.6) | `Q`, `Q_operator`, `op_sum`, `operator_abel`, `Q_decay` | [General](../Polygon/General.lean), [Operator](../Polygon/Operator.lean), [Bounds](../Polygon/Bounds.lean) |
| (4.1)–(4.2) | `Q_formula`, `Polygon.hyperbolic_quotient`, `Polygon.a_decr`, `R_inc` | [GHyper](../Polygon/GHyper.lean), [Hyper](../Polygon/Hyper.lean), [HMono](../Polygon/HMono.lean), [GSign](../Polygon/GSign.lean) |
| (4.3) | `Q_step`, `W_sign`, `W_negative_tail`, `W_root_neg` | [GSign](../Polygon/GSign.lean), [Bounds](../Polygon/Bounds.lean), [GUnique](../Polygon/GUnique.lean) |

## Critical points and Hessian

- [GCount](../Polygon/GCount.lean) proves existence, uniqueness, the set identity and finite cardinality. [Segment](../Polygon/Segment.lean) uses the midpoint of actual adjacent vertices, with the final index wrapping around.
- [Gradient](../Polygon/Gradient.lean) identifies the derivatives via the Euclidean pairing. [Riesz](../Riesz.lean) proves differentiability of the derivative and injectivity of the resulting map into the dual space.
- [PolarSigns](../Polygon/PolarSigns.lean) proves `stationary_W_deriv`, `apothem_radial_neg` and `apothem_angle_pos`. [Hessian](../Polygon/Hessian.lean) identifies the radial, unit tangential and vertical entries, symmetry and vanishing mixed terms. [Bounds](../Polygon/Bounds.lean) computes `center_quadratic` for an arbitrary vector.
- [Inertia](../Polygon/Inertia.lean) defines `HasMorseIndex` using real submodules. [Hessian](../Polygon/Hessian.lean) proves `center_index`, `apothem_index` and `morse_index`. The lower bounds exhibit negative definite subspaces and the upper bounds apply to every such subspace.

Several auxiliary statements are proved independently of the shortest dependency path to the main theorem. For instance, the formal count can use the finite geometric sum directly, while the Fourier expansion is checked separately. The correspondence concerns mathematical statements in the English manuscript. Lean does not check natural-language exposition, attribution, priority, or the contents of cited works.
