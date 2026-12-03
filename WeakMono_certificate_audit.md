# Lean certificate audit

**Patricia Alonso Ruiz, Fabrice Baudoin, and Li Chen**  
*Weak monotonicity, critical exponents, and Gagliardo–Nirenberg inequalities on weighted graphs*  
Manuscript of 25 November 2026

The theorem numbers below refer to this manuscript. The main formalization is [`WeakMono/Basic.lean`](WeakMono/Basic.lean). The supplementary results are in [`WeakMono/Certificates.lean`](WeakMono/Certificates.lean). The tables identify the conclusions checked by Lean, the additional hypotheses in the corresponding declarations, and any restrictions on their domains.

## Theorems A–D

| Manuscript result | Lean declarations | Scope |
| --- | --- | --- |
| **Theorem A**, Proposition 4.1 and Theorem 4.4 — universal heat weak monotonicity and one-scale estimates | [`thmA_weakMonotone_uniform`](WeakMono/Basic.lean#L3376), [`thmA_propP_uniform`](WeakMono/Basic.lean#L3395), [`besov_eq_gradNorm`](WeakMono/Basic.lean#L3163), [`NH_one`](WeakMono/Basic.lean#L1028) | The two-scale constant depends only on $p$ and the diagonal lower bound, and the one-scale constant depends only on $p$. For $1\le p\le2$, Lean proves the two-scale estimate under (LB), and the one-scale estimate and Besov–gradient equality without (LB). For $p>2$, both estimates take [`NPSSBound p`](WeakMono/Basic.lean#L3199) as an input. The $p=2$ identity uses the manuscript’s normalization $2\mathcal E(f,f)=\lVert\nabla_2 f\rVert_2^2$. |
| **Theorem B**, Theorems 4.6 and 4.13 — estimates from weak Bakry–Émery regularity | [`WeakBE.edgeSmoothing`](WeakMono/Basic.lean#L3732), [`thmB_propP`](WeakMono/Basic.lean#L4857), [`thmB_propP_one`](WeakMono/Basic.lean#L4875), [`heat_weakMonotone_beta`](WeakMono/Basic.lean#L7774) | Lean proves the one-scale estimate from edge smoothing and the two-scale estimate from weak Bakry–Émery regularity with (LB) and (SG). At $p=1$ the proof uses edge smoothing directly. At $p=2$ the result follows from Theorem A since $\beta_2=1/2$. For $1<p<2$ the proof assumes [`RieszThorinHyp`](WeakMono/Basic.lean#L4326), a finite weighted interpolation statement. |
| **Theorem C**, Theorem 5.3 — strong recurrence and $\kappa=d_w-d_f$ | [`wBE_of_poisson`](WeakMono/Basic.lean#L7882), [`thmC_weakMonotone`](WeakMono/Basic.lean#L7941) | The weak Bakry–Émery exponent is proved from [`LocalPoissonEst`](WeakMono/Basic.lean#L7869) and [`TemporalReg`](WeakMono/Basic.lean#L7876), the conclusions of Lemma 5.6 and Proposition 5.5. The deduction of these inputs from the graph hypotheses is outside the certificate, including the resistance estimates of Proposition 5.4. The interior range of the weak monotonicity conclusion also uses interpolation. |
| **Theorem D**, Theorem 6.2 — ball weak monotonicity | [`ball_weakMonotone`](WeakMono/Basic.lean#L5759) | Lean proves the stated estimate from the positive lower bound on vertex masses and two-sided volume growth, for real radii $r\ge s\ge1$ and finite $p\ge1$. The exponent is $\sigma_p=1+(d_f-1)/p$. |

The finite reversible-chain moment bound in Theorem A is [Naor–Peres–Schramm–Sheffield, Theorem 4.5](https://web.math.princeton.edu/~naor/homepage%20files/Mtype.pdf). The resistance and temporal inputs in the manuscript’s proof of Theorem C use [Barlow–Coulhon–Kumagai](https://t-kumagai.w.waseda.jp/bckrev.pdf) and [Feneuil, Proposition 2.6](https://arxiv.org/abs/1505.07001).

## Auxiliary results and applications

| Manuscript result | Lean declarations | Scope |
| --- | --- | --- |
| **Theorem 2.6 and Corollary 2.7** — abstract Gagliardo–Nirenberg, Sobolev and Nash inequalities | [`gn_of_P`](WeakMono/Basic.lean#L10918), [`gn_critical`](WeakMono/Basic.lean#L11998), [`gn_of_P_super`](WeakMono/Basic.lean#L12042), [`nash_of_P`](WeakMono/Basic.lean#L12404) | The estimates are split by regime and endpoint. The weak-monotonicity versions are stated uniformly over the reference scale. Some real-valued formulations make finiteness of the norms explicit. |
| **Corollary 2.8** — critical exponential and logarithmic estimates | [`trudinger`](WeakMono/Basic.lean#L12975), [`critical_logarithmic`](WeakMono/Basic.lean#L12851) | The exponential estimate takes positivity of the denominator as an explicit premise. For a nonzero supported function with finite energy this positivity follows from the logarithmic estimate. |
| **Corollary 2.10** — kernel perimeter | [`kernel_isoperimetry`](WeakMono/Basic.lean#L12359), [`sobolev_one_iff_perimeter`](WeakMono/Basic.lean#L12379) | The forward isoperimetric estimate includes the critical endpoint. The Lean equivalence between Sobolev and perimeter estimates assumes uniformly positive atom masses and finite $q>1$, so it covers a restricted form of the final assertion. |
| **Lemmas 4.9, 4.10 and 4.12** — bridge identity and operator bounds | [`bridge_identity_of_supp`](WeakMono/Basic.lean#L4249), [`bridge_L2_s_tsum`](WeakMono/Basic.lean#L4284), [`bridge_Lq_s`](WeakMono/Basic.lean#L7244) | The pairing identity has a finite-support hypothesis on one input in the available forms. The $L^2$ and interpolated $L^q$ estimates use finitely supported test functions. The weak-monotonicity conclusions in Theorem B still apply to all $\ell^p$ data. |
| **Proposition 5.1** — weak Bakry–Émery from sub-Gaussian estimates | [`wBE_of_harnack`](WeakMono/Basic.lean#L8648) | Lean checks the oscillation argument under the parabolic Harnack hypothesis. The implication from the manuscript’s graph hypotheses to that Harnack inequality is an external input. |
| **Theorem 6.3 and Proposition 7.2** — heat–ball comparison | [`ball_heat_comparison`](WeakMono/Basic.lean#L6844), [`heat_weakMonotone_sigma`](WeakMono/Basic.lean#L6853), [`critical_comparison`](WeakMono/Basic.lean#L6918), [`critB_eq_dw_mul_critH`](WeakMono/Basic.lean#L17910) | Lean proves the comparison at $r=n^{1/d_w}$, heat weak monotonicity with exponent $\sigma_p/d_w$, and the transfer of admissible exponents under (LB) and (SG). |
| **Definition 7.1 and Proposition 7.3** — critical exponents and comparison in $p$ | [`critH`](WeakMono/Basic.lean#L14650), [`critB`](WeakMono/Basic.lean#L14653), [`critB_p_comparison`](WeakMono/Basic.lean#L19029), [`critB_eq_coe_critBReal`](WeakMono/Basic.lean#L14667), [`critB_eq_top_of_no_admissible`](WeakMono/Basic.lean#L14660) | `critB` implements the manuscript’s value $+\infty$ for an empty admissibility set. It agrees with the real infimum when an admissible exponent exists. The comparison at $q<p$ includes empty ball admissibility. Heat admissibility always holds at exponent one, by [`draft_heat_propP_one`](WeakMono/Certificates.lean#L223). |
| **Proposition 7.4** — cutoff lower bound | [`draft_critical_cutoffs`](WeakMono/Certificates.lean#L158) | Lean proves the lower bound with the manuscript’s lower volume-growth hypothesis. Local finiteness supplies finiteness of individual balls. The conclusion uses the extended-real ball exponent and therefore includes empty admissibility. |
| **Theorem 7.5 and Corollary 7.6** — bounds and sharp exponents | [`critB_bounds_of_edgeLB`](WeakMono/Basic.lean#L17726), [`critical_two_and_limit`](WeakMono/Basic.lean#L14709), [`heat_lower_beta`](WeakMono/Basic.lean#L9273), [`critical_dw_df_one_of_poisson`](WeakMono/Basic.lean#L9339) | The $p=2$ values and the limits as $p\to\infty$ follow in Lean. The universal upper bound for $p>2$ and the weak Bakry–Émery improvement for $1<p<2$ use the respective inputs from Theorems A and B. The formula for $d_w=d_f+1$ uses the weak Bakry–Émery input supplied conditionally by Theorem C. |
| **Proposition 7.8** — finite-set perimeter tests | [`propP_one_iff_perimeter`](WeakMono/Basic.lean#L18916), [`ballAdmissible_one_iff_perimeter`](WeakMono/Basic.lean#L19069), [`alpha_one_of_bounded_perimeter`](WeakMono/Basic.lean#L13736) | The Lean equivalences assume $\inf_x m(x)>0$, an additional hypothesis for the first two assertions of the proposition. The bounded-perimeter application under (LB) and (SG) has a uniform mass lower bound. |
| **Propositions 7.9 and 7.10** — stability under tensor powers and rough isometries | [`critH_tpow`](WeakMono/Basic.lean#L19249), [`critB_tpow`](WeakMono/Basic.lean#L19270), [`crit_roughIsometry`](WeakMono/Basic.lean#L18104), [`critB_roughIsometry_edge`](WeakMono/Basic.lean#L18118) | The certificates use the simultaneous-update tensor kernel for all finite tensor powers and cover both rough-isometry regimes in Proposition 7.10. |
| **Theorem 8.1 and Examples 8.3–8.5** — Cayley graphs, Vicsek graphs, the gasket and the carpet | [`cayley_WM`](WeakMono/Basic.lean#L16853), [`cayley_ball_twoScale`](WeakMono/Basic.lean#L17890), [`critical_vicsek_type`](WeakMono/Basic.lean#L17934), [`critical_gasket_type_one`](WeakMono/Basic.lean#L17958) | The Cayley-graph results take the Gaussian and weak Bakry–Émery estimates as inputs. The fractal results check the deductions from geometric and heat-kernel hypotheses. The constructions and the verification of those hypotheses for the named fractal graphs remain outside the certificate. |
| **Corollary 8.2, Proposition 8.6 and Corollary 8.7** — strongly recurrent graphs and their products | [`linfty_gn_heat_ellp`](WeakMono/Basic.lean#L14265), [`tpow_product`](WeakMono/Basic.lean#L19219), [`draft_product_sobolev`](WeakMono/Certificates.lean#L208), [`nash_tpow`](WeakMono/Basic.lean#L19373) | The graph and product inequalities use the base weak Bakry–Émery or edge-smoothing input and, where needed, interpolation. The supplement proves positivity of the product Sobolev denominator throughout the stated nonexceptional range. |

## Conventions that affect the comparison

- Conductances, vertex masses, closed graph balls, gradient and perimeter use the manuscript’s normalizations. The [sub-Gaussian condition](WeakMono/Basic.lean#L718) uses the sum of the kernels at consecutive times for its lower bound.
- [`PropP`](WeakMono/Basic.lean#L103) compares each time with time one. [`WeakMonotone`](WeakMono/Basic.lean#L109) compares two arbitrary positive integer times, with a constant independent of the function and the times. The ball estimate in Theorem D is stated separately for real radii.

The Besov–gradient comparison at the start of §8.2 invokes Theorem C. Its Lean derivation uses (LB), as in the statement of Corollary 8.2.

## Reproducing the checks

Keep [`lean-toolchain`](lean-toolchain), [`lakefile.toml`](lakefile.toml), and [`lake-manifest.json`](lake-manifest.json) with the sources. The checked configuration uses Lean `v4.36.0-rc2` and Mathlib commit `6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b`. Run the following from the repository root. The first command fetches Mathlib’s compiled dependencies.

```sh
lake exe cache get
lake build
lake env lean WeakMono/Basic.lean
lake env lean WeakMono/Certificates.lean
```

`lake build` checks both modules, and `import WeakMono` exposes their declarations. The last two commands print the embedded `#print axioms` checks. The reported axioms are `propext`, `Classical.choice`, and `Quot.sound`. Mathematical inputs such as `NPSSBound` and `LocalPoissonEst` appear as hypotheses in the declarations that use them. The axiom output alone does not establish those hypotheses.
