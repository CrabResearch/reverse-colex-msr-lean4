# reverse-colex-msr-lean4

Lean 4 (`v4.34.1`) pure-Mathlib formalization for *Reverse-Colex Minimal-Shift-Register Universal Cycles* (Concept DOI `10.5281/zenodo.22678269`).

- **Toolchain**: `leanprover/lean4:v4.34.1`
- **Dependencies**: `mathlib` (`d13f23b723b8a846827a245b89c10fc7d3f11612`) only.
- **Verify root**: `ReverseColexMsr.VerifyRoot`
- **Audited endpoints** (`ReverseColexMsr/AxiomAudit.lean`):
  - `Proofs.ReverseColexMsr.RC_ASM.rc_prop_successor`
  - `Proofs.ReverseColexMsr.RC_ASM.rc_cor_source`
  - `Proofs.ReverseColexMsr.RC_ASM.rc_lem_charge_and_walk`
  - `Proofs.ReverseColexMsr.RC_ASM.rc_cor_barrier`
  - `Proofs.ReverseColexMsr.RC_ASM.barrier_example`
  - `Proofs.ReverseColexMsr.RC_ASM.counterexample`
  - `Proofs.ReverseColexMsr.RC_ASM.rc_main`
- **Permitted axioms**: strictly `[propext, Classical.choice, Quot.sound]`.
