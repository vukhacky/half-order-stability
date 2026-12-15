# Lean release status

**Completed components, 14 December 2026.** The unrestricted all-dimension
half-order conjecture remains open in this formalization. The entry points below
contain completed proofs with the stated hypotheses.

**Current GitHub availability, 15 December 2026:** 74 browsable source modules
are published, including a dependency-closed foundation subset of 37 modules.
The nine theorem entry files below are present, but their generated-source
dependencies are not yet published. They cannot be rebuilt from this checkout
alone. See [PUBLICATION.md](PUBLICATION.md).

## Theorem entry sources and historical scope

| Module | Principal completed declarations | Scope |
| --- | --- | --- |
| `Finite12Full53` | `HalfOrder.SortedChord52.Certified12.all_rho`, `paper`, `hellinger` | Every correlation `0 ≤ ρ ≤ 1`, every balanced Boolean function with at most twelve active coordinates, arbitrary ambient dimension. Equality holds exactly at the endpoints or for signed dictators. |
| `Walsh12Full53` | `HalfOrder.SortedChord52.Certified12.hit_full`, `hit_distance`, `dimension13` | Walsh-support and certified restriction-tree extensions; includes the balanced dimension-thirteen case with a vanishing first-order Walsh coefficient. |
| `Holder12Full53` | `HalfOrder.SortedChord52.Certified12.Holder53.constants`, `mass_reduction` | Dimension-independent neighborhoods and a small Walsh-projection-mass extension. The large-mass critical case remains in the reduction. |
| `Critical12Narrow53` | `HalfOrder.Contact.Extension53.Certified12.reduction`, `first_failure` | A proved characterization of the remaining first-contact obstruction, requiring at least thirteen active coordinates. |
| `Assemble54B` | `HalfOrder.Middle.TransitionRelease.Batch54B.closed`, `solved_count`, `pending_count`, `iff_remaining` | Exact aggregate: **446 of 1,144 charts closed; 698 remain**. The residual implication retains its explicit hypothesis. |
| `PilotBoxObstruction54` | `HalfOrder.Middle.N51.Coupled54.PolynomialBonus54.Data.PB54D2Pilot.Qualified.explicit_box_obstruction54` | A complete obstruction on the exact rational proper sub-box stated in the source. |
| `UnbalancedConcavity54` | `HalfOrder.UnbalancedBase54.singleton_nine_all_bands_unconditional54` | One unbalanced nine-variable singleton family across all four specified bands, with no remaining concavity premise. |
| `UnbalancedNineG2Up513StripFast54` | `HalfOrder.UnbalancedBase54.NineG2Up513.leaf_strip_positive_fast54` | One exact non-singleton support leaf across the full `[1/500, 1/200]` flip-probability band. |
| `Coupled54.QuarticMultiplierPilot54` | `HalfOrder.Middle.N51.Coupled54.Quartic54.Pilot54.kernel_at_least_ten54` | A completed local kernel lower bound with the explicit physical constraints in the theorem. |

The first column gives Lean module names. In rows listing several short theorem
names, the displayed namespace applies to all of them. The local unbalanced
results do not prove the unrestricted order-1/2 Tsallis conjecture. The pilot
sub-boxes do not close their containing charts.

## Evidence and rebuild boundary

The sources are pinned to **Lean 4.19.0** and Mathlib commit
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. The complete prepared source snapshot has
26,879 modules and no unresolved project imports. The currently published
foundation manifest instead covers 37 modules, with all local imports present.

Source and archived object hashes were checked against successful historical
receipts. The first four entries used source elaboration and kernel readback
with imported historical declarations; the later entries used ordinary Lean
compilation with existing imports. Recorded axiom checks permit only
`propext`, `Classical.choice`, and `Quot.sound`.

**A fresh clean compilation of the entire prepared dependency closure has not
been performed for this release.** Hash verification and static source scans
are reported separately from Lean compilation. Thirteen historical curvature
dependencies were restored from checked logical records before the new
unbalanced targets were compiled; their original sources were not recompiled
in that historical restoration.

The current foundation build path compiles its local dependencies from source.
The nine theorem targets require the unpublished generated sources. See
`TARGETS.md` for exact scope, `VERIFICATION.md` for the validation methods, and
`historical-evidence-index.json` for the hash-bound receipt extracts.
