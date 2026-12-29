import WeakMono.BallPerimeter
import WeakMono.CayleyExamples
import WeakMono.Coupling
import WeakMono.Poisson
import WeakMono.UniformInequalities

/-!
# Theorems A–D

The four theorems of the introduction, stated with the hypotheses of the paper. In every
statement the constant is chosen before the graph, so it depends only on the displayed
parameters; this is the convention of the paper. Versions on a fixed graph, with the hypotheses
in the form `∃ C, …`, are `WeightedGraph.thmB_propP`, `WeightedGraph.thmB_weakMonotone`,
`WeightedGraph.wBE_strong_recurrence` and `WeightedGraph.thmC_weakMonotone_of_subGaussian`.
The definitions are in `WeakMono.Basic.Averaging` and `WeakMono.Basic.WeightedGraph`:

* `WeightedGraph`: a locally finite graph with symmetric conductances, loops allowed;
* `G.m`, `G.heatK`: the vertex measure and the heat kernel;
* `G.NH p n f`, `G.Bfun p r f`, `G.gradNorm p f`: the functionals `𝒩^H_{p,n}(f)` and
  `ℬ_{p,r}(f)`, and the norm `‖∇_p f‖_p`;
* `G.DiagLB ε`, `G.VolGrowth df`, `G.SubGaussian df dw`, `G.WeakBE dw κ`: the conditions
  (LB), `(V_{d_f})`, `(SG_{d_f,d_w})` and `(wBE(κ))`;
* `PropP`, `WeakMonotone`: the property `P(p,α)` and weak monotonicity `(WM_{p,α})`;
* the suffix `With`, as in `G.SubGaussianWith df dw c₁ c₂ c₃ c₄`: the same condition with its
  constants displayed.
-/

open scoped NNReal ENNReal

namespace WeakMono.Main

/-- Theorem A under (LB): `(WM_{p,1/min(p,2)})` for `1 ≤ p < ∞`. The constant depends only on
`p` and on the constant in (LB). -/
theorem A_weakMonotone {p : ℝ} (hp : 1 ≤ p) (ε : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V), G.DiagLB ε →
      WeakMonotoneWith G.m G.heatK p (1 / min p 2) C :=
  WeightedGraph.thmA_weakMonotone_uniform hp ε

/-- Theorem A without (LB): `P(p,α)` for every `α ≥ 1/min(p,2)`. The constant depends only
on `p`. -/
theorem A_propP {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V) (α : ℝ), 1 / min p 2 ≤ α →
      PropPWith G.m G.heatK p α C :=
  WeightedGraph.thmA_propP_uniform hp

/-- Theorem A, last statement: `‖f‖_{p,α} = ‖∇_p f‖_p` for `1 ≤ p ≤ 2` and `α ≥ 1/p`. -/
theorem A_identity {V : Type} [DecidableEq V] (G : WeightedGraph V) {p α : ℝ} (hp₁ : 1 ≤ p)
    (hp₂ : p ≤ 2) (hα : 1 / p ≤ α) (f : V → ℝ) (hf : MemEllp G.m p f) :
    besov G.m G.heatK p α f = G.gradNorm p f :=
  G.besov_eq_gradNorm hp₁ hp₂ hα f hf

/-- Theorem B, first part: (wBE(κ)) implies `P(p,β_p(κ))` for `1 ≤ p ≤ 2`. The constant depends
only on `p`, `κ`, `d_w` and the constant `CB` in (wBE(κ)). Neither (LB) nor the sub-Gaussian
estimates are assumed. -/
theorem B_propP {dw κ : ℝ} (hdw : 2 ≤ dw) (hκ₀ : 0 < κ) (hκ : κ < dw) (CB : ℝ) {p : ℝ}
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    ∃ C : ℝ≥0, ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V), G.WeakBEWith dw κ CB →
      PropPWith G.m G.heatK p (beta p κ dw) C := by
  obtain ⟨C, H⟩ := WeightedGraph.thmB_propP_uniform hdw hκ₀ hκ (max CB 0) hp₁ hp₂
  exact ⟨C, fun V _ G hBE => H V G (WeightedGraph.WeakBEWith.edgeSmoothing G (by linarith) hBE)⟩

/-- Theorem B, second part: under (LB), `(SG_{d_f,d_w})` and (wBE(κ)), `(WM_{p,β_p(κ)})` holds
for `1 ≤ p ≤ 2`. The constant depends only on `p`, `κ`, `d_f`, `d_w` and the constants in the
three hypotheses. -/
theorem B_weakMonotone {df dw c₁ c₂ c₃ c₄ : ℝ} (hdf : 0 < df) (hdw : 2 ≤ dw) (h₁ : 0 < c₁)
    (h₂ : 0 < c₂) (h₃ : 0 < c₃) (h₄ : 0 < c₄) {ε : ℝ≥0} (hε : 0 < ε) {κ : ℝ} (hκ₀ : 0 < κ)
    (hκ : κ < dw) (CB : ℝ) {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    ∃ C : ℝ≥0, ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V), G.Connected → G.DiagLB ε →
      G.SubGaussianWith df dw c₁ c₂ c₃ c₄ → G.WeakBEWith dw κ CB →
      WeakMonotoneWith G.m G.heatK p (beta p κ dw) C :=
  WeightedGraph.thmB_weakMonotone_uniform hdf hdw h₁ h₂ h₃ h₄ hε hκ₀ hκ CB hp₁ hp₂

/-- Theorem C, first part: under (LB) and `(SG_{d_f,d_w})` with `d_f < d_w`, (wBE(d_w - d_f))
holds. The constant depends only on the exponents and the constants in the hypotheses. The
paper also assumes `1 ≤ d_f`, which is not needed. -/
theorem C_weakBakryEmery {df dw c₁ c₂ c₃ c₄ : ℝ} (hdf : 0 < df) (hdw : 2 ≤ dw) (h₁ : 0 < c₁)
    (h₂ : 0 < c₂) (h₃ : 0 < c₃) (h₄ : 0 < c₄) {ε : ℝ≥0} (hε : 0 < ε) (hrec : df < dw) :
    ∃ C : ℝ, ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V), G.Connected → G.DiagLB ε →
      G.SubGaussianWith df dw c₁ c₂ c₃ c₄ → G.WeakBEWith dw (dw - df) C :=
  WeightedGraph.thmC_wBE_uniform hdf hdw h₁ h₂ h₃ h₄ hε hrec

/-- Theorem C, second part: `(WM_{p,β_p(d_w-d_f)})` for `1 ≤ p ≤ 2`, with a constant that depends
only on `p`, the exponents and the constants in the hypotheses. -/
theorem C_weakMonotone {df dw c₁ c₂ c₃ c₄ : ℝ} (hdf : 0 < df) (hdw : 2 ≤ dw) (h₁ : 0 < c₁)
    (h₂ : 0 < c₂) (h₃ : 0 < c₃) (h₄ : 0 < c₄) {ε : ℝ≥0} (hε : 0 < ε) (hrec : df < dw) {p : ℝ}
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    ∃ C : ℝ≥0, ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V), G.Connected → G.DiagLB ε →
      G.SubGaussianWith df dw c₁ c₂ c₃ c₄ →
      WeakMonotoneWith G.m G.heatK p (beta p (dw - df) dw) C :=
  WeightedGraph.thmC_weakMonotone_uniform hdf hdw h₁ h₂ h₃ h₄ hε hrec hp₁ hp₂

/-- Theorem D: under `(V_{d_f})` and a lower bound on the vertex masses,
`r^{-σ_p} ℬ_{p,r}(f) ≤ C s^{-σ_p} ℬ_{p,s}(f)` for real `r ≥ s ≥ 1`. The constant depends only
on `p`, `d_f`, the mass bound and the volume constants. -/
theorem D_ball {df : ℝ} (hdf : 0 < df) {m₀ cV CV : ℝ≥0} (hm₀ : 0 < m₀) (hcV : 0 < cV) {p : ℝ}
    (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V), G.Connected →
      (∀ x, m₀ ≤ G.m x) →
      (∀ x (r : ℝ), 1 ≤ r → (cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df) ≤ G.Vol x r ∧
        G.Vol x r ≤ (CV : ℝ≥0∞) * ENNReal.ofReal (r ^ df)) →
      ∀ f : V → ℝ, MemEllp G.m p f → ∀ r s : ℝ, 1 ≤ s → s ≤ r →
        ENNReal.ofReal (s ^ sigma p df) * G.Bfun p r f ≤
          C * ENNReal.ofReal (r ^ sigma p df) * G.Bfun p s f :=
  WeightedGraph.ball_weakMonotone_uniform hdf hm₀ hcV hp

end WeakMono.Main
