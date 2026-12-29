import WeakMono.Consequences
import WeakMono.UniformInequalities

/-!
# Uniform functional inequalities on graphs

Theorem 2.6 and Corollary 8.2 on graphs that satisfy (LB) and the sub-Gaussian estimates. The
constants are chosen before the graph: they depend only on `p`, the exponents and the constants
in the hypotheses.
-/

open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace WeakMono

/-- `‖f‖_p ≤ m(A)^{1/p} ‖f‖_∞` for functions supported in `A`. -/
theorem ellpNorm_le_atomMass_mul_supNorm {V : Type} (μ : V → ℝ≥0) {p : ℝ} (hp : 0 < p)
    {f : V → ℝ} {A : Set V} (hf : ∀ x, f x ≠ 0 → x ∈ A) :
    ellpNorm μ p f ≤ atomMass μ A ^ (1 / p) * supNorm f := by
  have h : ∑' x, ENNReal.ofReal |f x| ^ p * (μ x : ℝ≥0∞) ≤ supNorm f ^ p * atomMass μ A := by
    rw [atomMass, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x => ?_
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      gcongr
      exact le_iSup (fun y => ENNReal.ofReal |f y|) x
    · have h0 : f x = 0 := by
        by_contra h
        exact hx (hf x h)
      simp [h0, hp]
  calc ellpNorm μ p f ≤ (supNorm f ^ p * atomMass μ A) ^ (1 / p) := by
        unfold ellpNorm
        gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp.ne', ENNReal.rpow_one, mul_comm]

/-- Weak monotonicity with reference time one is `P(p,α)`, with the same constant. -/
theorem WeakMonotoneWith.propPWith {V : Type} {μ : V → ℝ≥0} {k : ℕ → V → V → ℝ≥0∞} {p α : ℝ}
    {C : ℝ≥0} (h : WeakMonotoneWith μ k p α C) : PropPWith μ k p α C := by
  intro f hf n hn
  simpa using h f hf n 1 le_rfl hn

namespace WeightedGraph

/-- The standing assumptions of Section 2.2 for the heat kernel, with constants that depend only
on the constants in (LB) and (SG). -/
theorem kernelBounds_uniform {df dw c₁ : ℝ} (hdf : 0 < df) (hdw : 2 ≤ dw) (h1 : 0 < c₁) {ε : ℝ≥0}
    (hε : 0 < ε) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V) (c₂ c₃ c₄ : ℝ),
      0 < c₂ → 0 < c₃ → 0 < c₄ → G.DiagLB ε → G.SubGaussianWith df dw c₁ c₂ c₃ c₄ →
        KernelBounds G.m G.heatK (df / dw) c₁ m₀ := by
  obtain ⟨m₀, hm₀, hm⟩ := mass_lower_uniform (df := df) hdw h1 hε
  refine ⟨m₀, by exact_mod_cast hm₀, ?_⟩
  intro V _ G c₂ c₃ c₄ h2 h3 h4 hLB hSG
  refine ⟨G.heatK_isAveraging, fun n hn x y => ?_, fun x => ?_⟩
  · rw [heatK, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    refine (hSG.1 n hn x y).trans (mul_le_of_le_one_right (by positivity) ?_)
    rw [Real.exp_le_one_iff]
    have : 0 ≤ ((G.dist x y : ℝ) / (n : ℝ) ^ (1 / dw)) ^ (dw / (dw - 1)) := by positivity
    nlinarith
  · exact_mod_cast hm V G c₂ c₃ c₄ hLB hSG x

/-- The Gagliardo–Nirenberg inequalities of Theorem 2.6 for the heat kernel: under (LB), (SG)
and `P(p,α)`, `‖f‖_a ≤ C ‖f‖_b^{1-θ} ‖∇_p f‖_p^θ` with
`1/a = θ(1/p - α d_w/d_f) + (1-θ)/b`. -/
theorem gagliardoNirenberg_uniform {df dw c₁ c₂ c₃ c₄ : ℝ} (hdf : 0 < df) (hdw : 2 ≤ dw)
    (h1 : 0 < c₁) (h2 : 0 < c₂) (h3 : 0 < c₃) (h4 : 0 < c₄) {ε : ℝ≥0} (hε : 0 < ε)
    {p α θ : ℝ} {a b : ℝ≥0∞} (CP : ℝ≥0) (hp : 1 ≤ p) (hα : 0 < α) (ha : 0 < a) (hb : 0 < b)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hrel : 1 / a.toReal = θ * (1 / p - α / (df / dw)) + (1 - θ) / b.toReal)
    (hc : p * α = df / dw → 1 < p → a ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V),
      G.Connected → G.DiagLB ε → G.SubGaussianWith df dw c₁ c₂ c₃ c₄ →
      PropPWith G.m G.heatK p α CP → ∀ f : V → ℝ, MemEllp G.m p f →
        normAtExponent G.m a f ≤ C * normAtExponent G.m b f ^ (1 - θ) * G.gradNorm p f ^ θ := by
  obtain ⟨m₀, hm₀, hK⟩ := kernelBounds_uniform hdf hdw h1 hε
  obtain ⟨C, hC, H⟩ := abstract_gagliardoNirenberg_uniform_space (CP := CP) hp hα
    (show 0 < df / dw by positivity) h1 hm₀ ha hb hθ hθ₁ hrel hc
  refine ⟨C, hC, ?_⟩
  intro V _ G hconn hLB hSG hP f hf
  have := G.countable_of_connected hconn
  have h := H V G.m G.heatK (hK V G c₂ c₃ c₄ h2 h3 h4 hLB hSG) hP f hf
  rwa [show Nfun G.m G.heatK p 1 f = G.gradNorm p f from G.NH_one (by linarith) f] at h

/-! ### Corollary 8.2 -/

private theorem beta_strong {df dw p : ℝ} (hdw : 2 ≤ dw) (hp : 1 ≤ p) :
    beta p (dw - df) dw = (df + (p - 1) * (dw - df)) / (p * dw) := by
  have hp0 : p ≠ 0 := by positivity
  have hw0 : dw ≠ 0 := by positivity
  unfold beta
  field_simp
  ring

/-- Corollary 8.2: `‖f‖_∞ ≤ C ‖f‖_p^{1-θ} ‖∇_p f‖_p^θ` with
`θ = d_f/(d_f + (p-1)(d_w - d_f))`, for `1 ≤ p ≤ 2`. At `p = 1` the exponent is `θ = 1`. -/
theorem linfty_strongly_recurrent_uniform {df dw c₁ c₂ c₃ c₄ : ℝ} (hdf : 0 < df) (hdw : 2 ≤ dw)
    (h1 : 0 < c₁) (h2 : 0 < c₂) (h3 : 0 < c₃) (h4 : 0 < c₄) {ε : ℝ≥0} (hε : 0 < ε)
    (hrec : df < dw) {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V),
      G.Connected → G.DiagLB ε → G.SubGaussianWith df dw c₁ c₂ c₃ c₄ →
      ∀ f : V → ℝ, MemEllp G.m p f →
        supNorm f ≤ C * ellpNorm G.m p f ^ (1 - df / (df + (p - 1) * (dw - df))) *
          G.gradNorm p f ^ (df / (df + (p - 1) * (dw - df))) := by
  have hp0 : 0 < p := by linarith
  have hw0 : 0 < dw := by linarith
  have hκ : 0 ≤ (p - 1) * (dw - df) := mul_nonneg (by linarith) (by linarith)
  have hD : 0 < df + (p - 1) * (dw - df) := by linarith
  have hβ := beta_strong (df := df) hdw hp₁
  obtain ⟨CW, HW⟩ := thmC_weakMonotone_uniform hdf hdw h1 h2 h3 h4 hε hrec hp₁ hp₂
  obtain ⟨C, hC, H⟩ := gagliardoNirenberg_uniform (a := ⊤) (b := ENNReal.ofReal p)
    (θ := df / (df + (p - 1) * (dw - df))) (α := beta p (dw - df) dw) hdf hdw h1 h2 h3 h4 hε CW
    hp₁ (by rw [hβ]; positivity) ENNReal.zero_lt_top (by simpa using hp0) (by positivity)
    ((div_le_one hD).mpr (by linarith))
    (by
      rw [ENNReal.toReal_top, ENNReal.toReal_ofReal hp0.le, hβ]
      field_simp
      ring)
    (fun h hp => by
      rw [hβ, show p * ((df + (p - 1) * (dw - df)) / (p * dw)) =
        (df + (p - 1) * (dw - df)) / dw by field_simp, div_left_inj' hw0.ne'] at h
      have : 0 < (p - 1) * (dw - df) := mul_pos (by linarith) (by linarith)
      linarith)
  refine ⟨C, hC, ?_⟩
  intro V _ G hconn hLB hSG f hf
  have h := H V G hconn hLB hSG (HW V G hconn hLB hSG).propPWith f hf
  rwa [normAtExponent_top, normAtExponent_ofReal _ hp0.le] at h

/-- The Nash inequality of Corollary 8.2: `‖f‖_p ≤ C ‖f‖_1^{1-η} ‖∇_p f‖_p^η` with
`η = (p-1)d_f/(p d_f + (p-1)(d_w - d_f))`, for `1 < p ≤ 2` and `f ∈ ℓ¹`. -/
theorem nash_strongly_recurrent_uniform {df dw c₁ c₂ c₃ c₄ : ℝ} (hdf : 0 < df) (hdw : 2 ≤ dw)
    (h1 : 0 < c₁) (h2 : 0 < c₂) (h3 : 0 < c₃) (h4 : 0 < c₄) {ε : ℝ≥0} (hε : 0 < ε)
    (hrec : df < dw) {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V),
      G.Connected → G.DiagLB ε → G.SubGaussianWith df dw c₁ c₂ c₃ c₄ →
      ∀ f : V → ℝ, MemEllp G.m 1 f →
        ellpNorm G.m p f ≤
          C * ellpNorm G.m 1 f ^ (1 - (p - 1) * df / (p * df + (p - 1) * (dw - df))) *
            G.gradNorm p f ^ ((p - 1) * df / (p * df + (p - 1) * (dw - df))) := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < p - 1 := by linarith
  have hw0 : 0 < dw := by linarith
  have hκ : 0 < (p - 1) * (dw - df) := mul_pos hq (by linarith)
  have hD : 0 < p * df + (p - 1) * (dw - df) := by positivity
  have hβ := beta_strong (df := df) hdw hp₁.le
  obtain ⟨m₀, hm₀, hK⟩ := kernelBounds_uniform hdf hdw h1 hε
  obtain ⟨CW, HW⟩ := thmC_weakMonotone_uniform hdf hdw h1 h2 h3 h4 hε hrec hp₁.le hp₂
  obtain ⟨C, hC, H⟩ := gagliardoNirenberg_uniform (a := ENNReal.ofReal p) (b := 1)
    (θ := (p - 1) * df / (p * df + (p - 1) * (dw - df))) (α := beta p (dw - df) dw) hdf hdw
    h1 h2 h3 h4 hε CW hp₁.le (by rw [hβ]; positivity) (by simpa using hp0) one_pos (by positivity)
    ((div_le_one hD).mpr (by nlinarith))
    (by
      rw [ENNReal.toReal_one, ENNReal.toReal_ofReal hp0.le, hβ]
      field_simp
      ring)
    (fun _ _ => ENNReal.ofReal_ne_top)
  refine ⟨C, hC, ?_⟩
  intro V _ G hconn hLB hSG f hf
  have := G.countable_of_connected hconn
  have h := H V G hconn hLB hSG (HW V G hconn hLB hSG).propPWith f
    (memEllp_of_memEllp_one hp₁.le hm₀ (hK V G c₂ c₃ c₄ h2 h3 h4 hLB hSG).mass hf)
  rwa [normAtExponent_ofReal _ hp0.le, show normAtExponent G.m 1 f = ellpNorm G.m 1 f by
    simp [normAtExponent]] at h

/-- The supported inequality of Corollary 8.2: for `1 ≤ p ≤ 2` and `f = 0` outside a set `A` of
finite mass, `‖f‖_p ≤ C m(A)^{(d_f + (p-1)(d_w - d_f))/(p d_f)} ‖∇_p f‖_p`. -/
theorem supported_strongly_recurrent_uniform {df dw c₁ c₂ c₃ c₄ : ℝ} (hdf : 0 < df)
    (hdw : 2 ≤ dw) (h1 : 0 < c₁) (h2 : 0 < c₂) (h3 : 0 < c₃) (h4 : 0 < c₄) {ε : ℝ≥0} (hε : 0 < ε)
    (hrec : df < dw) {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V),
      G.Connected → G.DiagLB ε → G.SubGaussianWith df dw c₁ c₂ c₃ c₄ →
      ∀ (f : V → ℝ) (A : Set V), (∀ x, f x ≠ 0 → x ∈ A) → atomMass G.m A < ⊤ →
        ellpNorm G.m p f ≤
          C * atomMass G.m A ^ ((df + (p - 1) * (dw - df)) / (p * df)) * G.gradNorm p f := by
  have hp0 : 0 < p := by linarith
  have hw0 : 0 < dw := by linarith
  have hκ : 0 ≤ (p - 1) * (dw - df) := mul_nonneg (by linarith) (by linarith)
  have hβ := beta_strong (df := df) hdw hp₁
  have hτ : beta p (dw - df) dw / (df / dw) - 1 / p = (p - 1) * (dw - df) / (p * df) := by
    rw [hβ]
    field_simp
    ring
  obtain ⟨m₀, hm₀, hK⟩ := kernelBounds_uniform hdf hdw h1 hε
  obtain ⟨CW, HW⟩ := thmC_weakMonotone_uniform hdf hdw h1 h2 h3 h4 hε hrec hp₁ hp₂
  obtain ⟨C, hC, H⟩ := abstract_supported_uniform_space (CP := CW) (δ := df / dw)
    (α := beta p (dw - df) dw) hp₁ (by rw [hβ]; positivity) (by positivity)
    (by
      rw [hβ, show p * ((df + (p - 1) * (dw - df)) / (p * dw)) =
        (df + (p - 1) * (dw - df)) / dw by field_simp]
      rcases hp₁.eq_or_lt with rfl | hp
      · right
        simp
      · left
        gcongr
        have : 0 < (p - 1) * (dw - df) := mul_pos (by linarith) (by linarith)
        linarith) h1 hm₀
  refine ⟨C, hC, ?_⟩
  intro V _ G hconn hLB hSG f A hf hA
  have := G.countable_of_connected hconn
  have h := H V G.m G.heatK (hK V G c₂ c₃ c₄ h2 h3 h4 hLB hSG) (HW V G hconn hLB hSG).propPWith
    f A hf hA
  rw [hτ, show Nfun G.m G.heatK p 1 f = G.gradNorm p f from G.NH_one hp0 f] at h
  calc ellpNorm G.m p f ≤ atomMass G.m A ^ (1 / p) * supNorm f :=
        ellpNorm_le_atomMass_mul_supNorm G.m hp0 hf
    _ ≤ atomMass G.m A ^ (1 / p) *
          (C * atomMass G.m A ^ ((p - 1) * (dw - df) / (p * df)) * G.gradNorm p f) := by gcongr
    _ = C * (atomMass G.m A ^ (1 / p) * atomMass G.m A ^ ((p - 1) * (dw - df) / (p * df))) *
          G.gradNorm p f := by ring
    _ = _ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
        congr 3
        field_simp

end WeightedGraph

end WeakMono
