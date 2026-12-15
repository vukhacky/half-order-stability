# Completed Lean targets and their scope

**Source availability:** this catalog describes the historical completed targets
of the full prepared snapshot. All nine entry files are browsable, but their
full generated-source dependencies are not yet published. The separate
37-module foundation subset and its build instructions are described in
[PUBLICATION.md](PUBLICATION.md) and [README.md](README.md).

The release records completed theorems and completed reductions. The unrestricted
half-order conjecture remains open in this formalization. In particular, no
unconditional proof of `HalfOrder.HalfOrderClaim` or
`HalfOrder.HalfOrderRhoClaim` is supplied by these targets.

The noise convention is `p = (1 - ρ) / 2`. The Boolean cube carries the uniform
measure, and balance means `avg (indicator f) = 1 / 2`.

## All correlations with at most twelve active coordinates

The main entry is `Finite12Full53`, with namespace
`HalfOrder.SortedChord52.Certified12`.

| Declaration | Completed statement |
| --- | --- |
| `all_rho` | `ActiveRhoClaim 12`: for every ambient dimension, every balanced Boolean function with at most twelve active coordinates, and every `0 ≤ ρ ≤ 1`, the half-order gap is nonnegative. Equality holds exactly when `ρ = 0`, `ρ = 1`, or the function is a signed dictator. |
| `paper` | The same statement written directly as the one-sided square-root noise inequality, with the exact equality clause. |
| `strict` | Strict positivity for a non-dictator in the interior `0 < ρ < 1`, with the same active-coordinate bound. |
| `hellinger` | The balanced Hellinger inequality and the same equality classification, with at most twelve active coordinates. |
| `bounded_dimension` | The corresponding result when the ambient dimension itself is at most twelve. |
| `restriction_tree` | The result for functions with a proof of `RestrictionTree 12 f`. The definition of this tree is part of the source. |
| `compact_margin` | A uniform positive gap on an interior compact correlation interval for balanced non-dictators with at most twelve active coordinates. |
| `near_checked` | The dimension-independent `NearClaim` on the specified near-endpoint flip-probability range. |
| `endpoint_rate`, `uniform_rate` | The exact propositions `Near.Rate52.Estimate` and `Near.Rate52.UniformRate 12`; their quantitative definitions are in the source. |
| `global_reduction` | An equivalence reducing the unrestricted conjecture to exclusion of the specified global critical configurations. It does not exclude those configurations. |

The definition of `ActiveRhoClaim` is in `LeafClaims52`. Its active-coordinate
hypothesis must not be omitted when describing `all_rho`. The result permits
arbitrarily many inactive ambient coordinates.

The historical record for this module is
[`receipts/Finite12Full53.json`](receipts/Finite12Full53.json).

## Completed reductions and local certificates

| Module and declaration | Exact scope and limitation |
| --- | --- |
| `Walsh12Full53`: `HalfOrder.SortedChord52.Certified12.hit_full`, `hit_distance`, `tree_distance` | Extends the all-correlation inequalities to `Hit 12 f`, meaning that a set of at most twelve coordinates meets every nonzero Walsh coefficient's support, including the empty-set coefficient in the vanishing test. The latter forces balance. Gives a positive constant independent of ambient dimension for the stated spectral/distance rates and certified restriction trees. `dimension13` treats a balanced thirteen-variable function with a vanishing first-order coefficient. |
| `Holder12Full53`: `HalfOrder.SortedChord52.Certified12.Holder53.constants`, `mass_reduction` | A positive dimension-independent neighborhood radius around `RestrictionTree 12` functions, using the combined linear and Hölder perturbation estimates. The mass extension applies to balanced functions with a sufficiently small Walsh projection on a set of at least `n - 12` coordinates. The large-mass critical obstruction remains in the final equivalence; its exclusion is not proved. |
| `Critical12Narrow53`: `HalfOrder.Contact.Extension53.Certified12.reduction` | A completed equivalence between `HalfOrderClaim` and exclusion of `NarrowCritical 12`. `first_failure` produces such a critical configuration from failure of the conjecture. The configuration has at least thirteen active coordinates; its correlation lies strictly between `1801/2000` and `1 - 2(4473/100000)^2`. The critical configurations have not all been excluded. |
| `Assemble54B`: `HalfOrder.Middle.TransitionRelease.Batch54B.closed`, `solved_count`, `pending_count` | The exact aggregate has 446 closed charts out of 1,144, with 698 remaining. Its 156 added indices are a subset of the previous residual set. `iff_remaining` is a proved equivalence between the new residual proposition and `Remaining51`. `product` still takes a proof of the residual proposition as an explicit argument. |
| `PilotBoxObstruction54`: `HalfOrder.Middle.N51.Coupled54.PolynomialBonus54.Data.PB54D2Pilot.Qualified.explicit_box_obstruction54` | Contradiction for an original `.up50b` product-interior observation with mean in `[496093/1000000, 1/2]`, height in `[72767/1000000, 74415/1000000]`, and influence between `(31/32)(175/1024 - m/8)` and `175/1024 - m/8`. This is a proper sub-box; it does not close chart 1050. |
| `UnbalancedConcavity54`: `HalfOrder.UnbalancedBase54.singleton_nine_all_bands_unconditional54` | Strict positivity of the original profile cost for a nine-variable function whose dual true set has cardinality one, on each of the four specified noise bands. There is no remaining concavity premise. This is one unbalanced family, not the entire dimension-nine base or the unrestricted Tsallis conjecture. |
| `UnbalancedNineG2Up513StripFast54`: `HalfOrder.UnbalancedBase54.NineG2Up513.leaf_strip_positive_fast54` | Strict positivity of the original profile cost on the full `.up513` band `[1/500, 1/200]` for the exact lower/upper support masks in the source, with dual true-set cardinality at most four. The lower mask has three points, so the admissible cardinalities are three or four. This is one non-singleton leaf and one noise band. |
| `Coupled54.QuarticMultiplierPilot54`: `HalfOrder.Middle.N51.Coupled54.Quartic54.Pilot54.kernel_at_least_ten54` | An exact kernel lower bound at `m = 31/64`, `H = 17191/200000`, for `y ∈ [7/16, 15/32]`, `u² ∈ [361/1024, 25/64]`, and the explicit gain/radical constraints in the theorem. It does not close chart 1051. |

The exact hypotheses are authoritative in the Lean declarations. Local positive
volume certificates, individual leaves, and general implication theorems are
completed mathematical results, but they are not substitutes for the remaining
universal hypotheses.

Each module has a separate sanitized evidence record in `receipts/`. These
records distinguish historical ordinary source compilation from historical
source elaboration using grouped imported declarations. See
[`VERIFICATION.md`](VERIFICATION.md) for the validation boundary.
