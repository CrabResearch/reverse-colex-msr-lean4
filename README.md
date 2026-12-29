# Reverse-colex minimal-shift-register universal cycles

[The paper](https://doi.org/10.5281/zenodo.22678269) asks how to arrange the
length-(N − 1) prefixes of rotations of selected weight-W necklaces so that
each distinct prefix occurs exactly once as a window of a cycle. The construction concatenates the shortest repeating
blocks of selected necklaces in reverse colexicographic order.

## What the generator needs

For a nonempty transfer-closed family, Theorem 1.1 proves that the cycle
exists. Its running-time claim assumes a membership test that uses linear
time and working space. In [the RAM proof](Proofs/ReverseColexMsr/RC_B2_ManuscriptIndexCostAndWorkspace.lean),
`manuscript_ram` connects the traversal to the cycle and successor rule.
With word length N, output length L, at most tN steps per membership call,
R registers and S scratch words, it uses at most (6t + 14)L blocks and
N + R + S + 4 writable words. The program is fixed in `rc_b2_main`.
Read-only input data are counted separately. Arithmetic on integer
coordinates and indices has unit cost. The output is streamed.

Two families have explicit tests.

* For all necklaces, `all_index_free` needs no membership data. With positive
  weight it uses at most 20L blocks and N + 4 writable words. At weight zero
  it emits one zero.
* For [prefix bounds](Proofs/ReverseColexMsr/RC_B3_BarrierProgramAndLinearRam.lean),
  `rc_cor_barrier_ram` uses the N − 1 supplied bounds directly. The cost
  including initialization is at most 51L blocks, with N + 7 writable
  words and 2N + 8 words including the input.

Neither generator requires a precomputed tree. The separate
[indexed traversal](Proofs/ReverseColexMsr/RC_B1_RamAlgorithmAndLinearSpace.lean)
illustrates why the size and construction cost of a tree index matter.

## Verification

Use Lean `v4.34.1` and the Mathlib revision pinned in `lake-manifest.json`.
Run these commands from the repository root.

```sh
lake exe cache get
lake build ReverseColexMsr.VerifyRoot
lake env lean --trust=0 ReverseColexMsr/AxiomAudit.lean
lake env leanchecker --fresh ReverseColexMsr.VerifyRoot
```

[The audit file](ReverseColexMsr/AxiomAudit.lean) lists the declarations to check.
The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
The Lean files here use Mathlib and this project's modules. The accompanying
NOTICE records upstream credits for the broader research workspace.
