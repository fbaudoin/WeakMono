# WeakMono

Lean 4 formalization accompanying *Weak monotonicity, critical exponents, and Gagliardo–Nirenberg inequalities on weighted graphs* by Patricia Alonso Ruiz, Fabrice Baudoin, and Li Chen.

The [certificate audit](WeakMono_certificate_audit.md) identifies the results in the 25 November 2026 manuscript, links them to Lean declarations, and records the scope of the certificates and their mathematical inputs.

## Build and check

Install [Lean with elan](https://lean-lang.org/install/). From the repository root, run

```sh
lake exe cache get
lake build
lake env lean WeakMono/Basic.lean
lake env lean WeakMonoDraftCertificates.lean
```

[WeakMono/Basic.lean](WeakMono/Basic.lean) contains the main formalization. [WeakMonoDraftCertificates.lean](WeakMonoDraftCertificates.lean) contains the supplementary certificates. The last two commands print their axiom dependencies. The Lean toolchain and the Mathlib revision are recorded in `lean-toolchain` and `lake-manifest.json`.
