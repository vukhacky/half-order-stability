# Lean sources and completed components

**Current availability: 15 December 2026, from the 14 December source snapshot.**

This update publishes 74 browsable Lean modules and historical checking records.
A subset of 37 foundation modules has all local source dependencies present.
The generated-source archives needed to rebuild the nine theorem entry points
are not yet published. See [PUBLICATION.md](PUBLICATION.md) for the exact
availability boundary and the distinction between the two source manifests.

The full unrestricted formalization of Theorem 1.1 remains unfinished in this
snapshot. The historical twelve-active-coordinate result and local unbalanced
results retain the hypotheses recorded in [TARGETS.md](TARGETS.md).

## Check the published foundation sources

Use Python 3.11 or later. From the repository root:

```sh
cd lean
python3 build.py --manifest published-source-manifest.json --check-sources
python3 build.py --manifest published-source-manifest.json --dry-run --out .plan-published
```

These commands check the 37 source hashes and local import closure, and write a
compilation plan. **They do not invoke Lean.** The subset consists of the
35 `HalfOrder.Cert` modules, `HalfOrder.Spec`, and `SortedChord52`.
None of the nine theorem entry points below is a target of this subset.

## Compile the foundation subset

With `elan` installed, use the checked-in Lean 4.19.0 toolchain and dependency
manifest. Mathlib is pinned to commit
`c44e0c8ee63ca166450922a373c7409c5d26b00b`, with its transitive dependencies.
From this directory:

```sh
elan toolchain install leanprover/lean4:v4.19.0
lake exe cache get
python3 build.py --manifest published-source-manifest.json --out .replay-published --workers 1
```

The script compiles the local foundation modules from source in dependency
order and writes module logs, receipts, and `result.json`. Use a fresh output
directory for a clean build. Add `--axiom` with a fully qualified declaration
name to request its transitive axiom report; only `propext`, `Classical.choice`,
and `Quot.sound` are permitted. Without that option, the final report explicitly
states that no separate axiom audit was requested.

No fresh Lean compilation was performed during this publication. The successful
source-integrity check is separate from successful Lean compilation.

## Theorem entry sources: generated dependencies pending

The following source files record historically completed proofs and reductions.
Their full local dependencies are not present in this update, so they cannot
be rebuilt from this checkout alone. [STATUS.md](STATUS.md) and
[VERIFICATION.md](VERIFICATION.md) describe the recorded checks and their limits.

| Module | Completed scope |
| --- | --- |
| [Finite12Full53](Finite12Full53.lean) | All correlations, at most twelve active coordinates, equality classification, and balanced Hellinger consequences. |
| [Walsh12Full53](Walsh12Full53.lean) | Walsh-support and restriction-tree extensions, including the stated thirteen-dimensional case. |
| [Holder12Full53](Holder12Full53.lean) | Perturbation neighborhoods, a small projection-mass extension, and an explicit residual reduction. |
| [Critical12Narrow53](Critical12Narrow53.lean) | A proved reduction to the remaining first-contact configurations. |
| [Assemble54B](Assemble54B.lean) | Exact aggregation of 446 closed charts out of 1,144; the residual hypothesis retains the remaining 698. |
| [PilotBoxObstruction54](PilotBoxObstruction54.lean) | An obstruction on the exact proper rational sub-box specified in the theorem. |
| [UnbalancedConcavity54](UnbalancedConcavity54.lean) | The nine-variable singleton family on all four specified bands. |
| [UnbalancedNineG2Up513StripFast54](UnbalancedNineG2Up513StripFast54.lean) | One specified non-singleton support leaf on the full `[1/500, 1/200]` flip-probability band. |
| [Coupled54.QuarticMultiplierPilot54](Coupled54/QuarticMultiplierPilot54.lean) | A local kernel lower bound under the explicit physical constraints. |


Completed reductions retain their stated hypotheses. The local unbalanced and
pilot-box results do not establish an unrestricted Tsallis formalization or
close their containing transition charts.

## Complete prepared snapshot

The full prepared snapshot has 26,879 modules, including 26,805 generated or
dependency sources assigned to 41 logical archives and 460 byte parts.
`source-manifest.json`, the eight files in `source-hashes/`, and `archives.json`
preserve the complete source-hash inventory and archive layout. These counts
describe that prepared snapshot, not the number of sources available in the
current checkout. The generated archives will require a subsequent publication.

Until those sources are available, `unpack.py`, the default full-source
`build.py --check-sources`, and builds of the nine theorem entry targets will
stop on missing data. Use `published-source-manifest.json` for the available
foundation subset.

## Packaging-tool checks

```sh
python3 tests/test_release_scripts.py
```

These offline checks exercise the import parser, hash and dependency checks,
archive extraction, compiler supervision, and resumption. Their compiler
fixtures are explicit stubs; passing them is not a Lean proof check.
