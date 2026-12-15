# Verification status and reproducibility

## Current source availability

The GitHub update of 15 December 2026 contains 74 browsable source modules,
including 37 foundation modules with all local imports present. Their hashes
and import graph were checked. No Lean compiler was invoked for this update.
The generated sources needed by the nine theorem entry targets are not yet
published, so the historical target checks below cannot currently be reproduced
from this checkout alone. See [PUBLICATION.md](PUBLICATION.md).

The full-snapshot packaging checks and historical Lean checks below have a
different scope from current GitHub source availability.

## What was checked for this release

The supplied target sources were matched byte for byte to successful historical
Lean compilation receipts. The corresponding archived object hashes were also
checked, together with the receipt, log, and checkpoint-manifest hashes. For the
four targets using the custom source replay driver, the driver and kernel-report
hashes were checked as well.

This release-time check reads archived bytes and recorded results. **It is not a
new clean compilation of the complete project dependency graph.** The evidence
JSON therefore records both `lean_invoked: false` and
`fresh_clean_source_rebuild: false` for the release-time operation.

The public JSON files are sanitized extracts, not byte-identical copies of the
original receipts. Each extract retains the original receipt's SHA-256 and its
relative archive member name, along with the mathematical scope, source and
object hashes, and relevant recorded checks. Host-specific command paths have
been omitted. The digest of the sanitized JSON is not the digest of the original
receipt.

## Pinned environment

- Lean: `leanprover/lean4:v4.19.0`.
- Mathlib: commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
- The project manifest pins the transitive Lake dependencies.
- The permitted axiom set in the recorded audits is `propext`,
  `Classical.choice`, and `Quot.sound`.

The mathematical sources use ordinary proof terms and kernel decision
procedures. A `decide +kernel` certificate asks Lean's kernel to reduce the exact
finite computation. Numerical witness searches and archive hash checks do not
establish the corresponding Lean proposition by themselves.

## Historical source replay for the twelve-coordinate theorem

`Finite12Full53`, `Walsh12Full53`, `Holder12Full53`, and `Critical12Narrow53`
were elaborated from their ordinary Lean source by `SourceReplay52.lean`.
The driver loaded pinned external
dependencies together with existing project objects and grouped historical
declarations. It then processed the source, checked each newly exported theorem
again with the kernel, wrote the new module, and compared the serialized
declarations on readback.

The hash-bound reports record:

- Trust level zero.
- Source elaboration and extension loading enabled.
- The target absent before source processing and present among the new theorem
  declarations afterward.
- Preserved import headers and equal serialized declaration records.
- A valid test theorem accepted and an ill-typed declaration of `False`
  rejected.
- Transitive axiom collection over all new theorem declarations, with only the
  three permitted axioms and no missing visited dependency.

There are sixteen new theorem declarations, including one private auxiliary
declaration, in `Finite12Full53`, ten in `Walsh12Full53`, four in
`Holder12Full53`, and six in `Critical12Narrow53`. Their historical
peak resident memory was about 5 GiB. This describes the recorded root checks,
not a resource guarantee for a clean build of their much larger dependency
closure.

An imported theorem is reused during this procedure. Checking a new theorem
that uses it does not independently recompile its original proof source.
Consequently these records must not be described as a fresh source build of
every imported project module.

## Ordinary compilation of the later targets

The remaining target receipts record successful ordinary `lean -o` compilation
with existing imported objects. The source hashes were unchanged during their
recorded runs. The printed transitive axiom reports for the named exported
declarations contain only the permitted axioms. The JSON records identify
precisely which declarations were printed.

The commands used one Lean worker and an increased stack. The later arithmetic
checks also used `exponentiation.threshold=4096`. The build procedure should
retain the recorded toolchain and adequate resource settings; large arithmetic
modules are not small interactive examples.

## Historical curvature dependencies

The unbalanced singleton and non-singleton targets use the curvature
certificate. Before their ordinary source compilation, thirteen existing
curvature modules were reconstructed as ordinary object files from stored
logical declarations. The historical audit compared imports, names, and
`ConstantInfo` records, including theorem values. It matched source hashes and
reported structural equality of the retained logical declarations.

This restoration did not recompile those thirteen original sources, and it did
not count as a new mathematical result. The release-time check independently
matched their archived source and restored-object hashes. The details are in
[`curvature-restoration.json`](curvature-restoration.json).

## Requirements for a full theorem rebuild

Once all generated source archives are published, a clean local-project
rebuild must compile every module in the selected import
closure from its published `.lean` source, in dependency order, using the pinned
Lean and external dependencies. The generated certificate sources belong to
that closure just as the hand-written lemmas do. A public rebuild should use a
fresh output directory and should not import historical project `.olean`
files, grouped logical bundles, or private workspace paths.

Successful compilation should be followed by an axiom audit of the declared
public targets. An archive integrity check or a static source-marker scan is a
different operation and must be reported separately. Rebuilt object bytes can
differ from historical object bytes because of serialization and path details;
the theorem statements, completed kernel checks, and permitted axiom sets are
the relevant proof-verification criteria.

The historical receipts support the completed statements listed in
[`TARGETS.md`](TARGETS.md). They do not establish the unrestricted conjecture,
remove the 698 remaining charts, or turn a local unbalanced family into a
universal Tsallis theorem.
