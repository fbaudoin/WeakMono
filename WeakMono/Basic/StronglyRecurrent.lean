import WeakMono.Basic.RoughIsometry

/-!
# Strongly recurrent graphs

The identity `α_p^B = d_w α_p^H`, the bounds for strongly recurrent graphs, Kanai rough isometries
and the inequalities of Corollary 8.2 on `ℓ^p`.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

namespace WeightedGraph

section FractalExamples

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

open scoped Pointwise in
/-- Under (LB) and (SG_{d_f,d_w}): `α_p^B = d_w α_p^H` (Proposition 7.2). -/
theorem critB_eq_dw_mul_critH (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) {p : ℝ} (hp : 1 ≤ p) : G.critB p = ((dw * G.critH p : ℝ) : EReal) := by
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  have hset : {a : ℝ | 0 ≤ a ∧ G.BallAdmissible p a} =
      dw • {α : ℝ | 0 ≤ α ∧ PropP G.m G.heatK p α} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨ha, hA⟩
      refine ⟨a / dw, ⟨div_nonneg ha hdw0.le, ?_⟩, mul_div_cancel₀ a hdw0.ne'⟩
      rw [G.critical_comparison hconn hLB hSG hp (div_nonneg ha hdw0.le),
        mul_div_cancel₀ a hdw0.ne']
      exact hA
    · rintro ⟨α, ⟨hα, hP⟩, rfl⟩
      exact ⟨mul_nonneg hdw0.le hα, (G.critical_comparison hconn hLB hSG hp hα).mp hP⟩
  rw [G.critB_eq_coe_critBReal
    ⟨sigma p df, sigma_nonneg hp hSG.1, G.ballAdmissible_sigma hconn hLB hSG hp⟩]
  unfold critBReal critH
  rw [hset, Real.sInf_smul_of_nonneg hdw0.le, smul_eq_mul]

/-- Vicsek-type graphs (Section 8.3, `eq:critical-Vicsek`), abstract form:
under (LB), (SG_{d_f,d_w}) and the cutoff functions of the Vicsek example,
`α_p^H = σ_p/d_w` and `α_p^B = σ_p = (d_f + p - 1)/p`, both attained, with weak monotonicity
of both families at these exponents. -/
theorem critical_vicsek_type [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) {p : ℝ} (hp : 1 ≤ p) {c Cc : ℝ} (hc : 0 < c)
    (hCc : 0 < Cc)
    (hcut : ∀ K : ℝ, ∃ R : ℝ, K ≤ R ∧ 1 ≤ R ∧ ∃ (f : V → ℝ) (S : Finset V),
      (∀ x, f x ≠ 0 → x ∈ S) ∧ ∑ x ∈ S, (G.m x : ℝ) ≤ Cc * R ^ df ∧
      c * R ^ df ≤ ∑ x ∈ S, |f x| ^ p * (G.m x : ℝ) ∧
      G.gradNorm p f ≤ ENNReal.ofReal (Cc * R ^ (df / p - sigma p df))) :
    WeakMonotone G.m G.heatK p (sigma p df / dw) ∧ G.critH p = sigma p df / dw ∧
      G.BallAdmissible p (sigma p df) ∧ G.critB p = sigma p df ∧
      ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m p f → ∀ r s : ℝ, 1 ≤ s → s ≤ r →
        ENNReal.ofReal (s ^ sigma p df) * G.Bfun p r f ≤
          C * ENNReal.ofReal (r ^ sigma p df) * G.Bfun p s f := by
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  obtain ⟨hWM, hlow⟩ := G.critical_of_cutoffs hconn hLB hSG hp hc hCc hcut
  have hσ0 : 0 ≤ sigma p df / dw := div_nonneg (sigma_nonneg hp hSG.1) hdw0.le
  have hH : G.critH p = sigma p df / dw :=
    le_antisymm (G.critH_le hσ0 hWM.propP) (G.le_critH hσ0 hWM.propP hlow)
  refine ⟨hWM, hH, G.ballAdmissible_sigma hconn hLB hSG hp, ?_,
    G.ball_weakMonotone hconn hSG.1 (G.mass_lower_of_SG hLB hSG) (G.volGrowth_of_SG hLB hSG) hp⟩
  rw [G.critB_eq_dw_mul_critH hconn hLB hSG hp, hH, mul_div_cancel₀ _ hdw0.ne']

/-- Proposition 7.8, last assertion, with the perimeter bound written as a bound on
`‖∇_1 1_{A_j}‖_1 = 2 Per(A_j)` and with `sup_j m(A_j) = ∞`: `α_1^H = d_f/d_w` and `α_1^B = d_f`,
both attained. -/
theorem critical_one_of_bounded_gradient (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) (A : ℕ → Finset V)
    (hA : ∀ K : ℝ, ∃ j, K ≤ ∑ x ∈ A j, (G.m x : ℝ))
    (hPer : ∃ B : ℝ, ∀ j, G.gradNorm 1 (fun x => if x ∈ A j then 1 else 0) ≤ ENNReal.ofReal B) :
    PropP G.m G.heatK 1 (df / dw) ∧ G.critH 1 = df / dw ∧
      G.BallAdmissible 1 df ∧ G.critB 1 = df := by
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  obtain ⟨hP, hlow⟩ := G.alpha_one_of_bounded_perimeter hconn hLB hSG A hA hPer
  have h0 : 0 ≤ df / dw := div_nonneg hSG.1.le hdw0.le
  have hH : G.critH 1 = df / dw := le_antisymm (G.critH_le h0 hP) (G.le_critH h0 hP hlow)
  have hB : G.BallAdmissible 1 df := by
    have h := (G.critical_comparison hconn hLB hSG le_rfl h0).mp hP
    rwa [mul_div_cancel₀ _ hdw0.ne'] at h
  refine ⟨hP, hH, hB, ?_⟩
  rw [G.critB_eq_dw_mul_critH hconn hLB hSG le_rfl, hH, mul_div_cancel₀ _ hdw0.ne']

theorem beta_nonneg_of_le_two {p κ dw : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hdw0 : 0 < dw)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ dw) : 0 ≤ beta p κ dw := by
  unfold beta
  have hp0 : 0 < p := by linarith
  have hθ0 : 0 ≤ κ / dw := div_nonneg hκ0 hdw0.le
  have hθ1 : κ / dw ≤ 1 := by rw [div_le_one hdw0]; exact hκ
  have ht1 : 1 ≤ 2 / p := by rw [le_div_iff₀ hp0]; linarith
  have ht2 : 2 / p ≤ 2 := by rw [div_le_iff₀ hp0]; linarith
  have hinv : 1 / p = (2 / p) / 2 := by ring
  rw [hinv]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hθ1)]

/-- Strongly recurrent graphs, `1 ≤ p ≤ 2` (the gasket and carpet examples): under (LB),
(SG_{d_f,d_w}) with `d_f < d_w`, and (wBE(κ)), `κ = d_w - d_f`,
`1/2 ≤ α_p^H ≤ β_p(κ)` with `β_p(κ)` admissible, and `α_p^B = d_w α_p^H`. -/
theorem critical_strongly_recurrent_le_two [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) (hfw : df < dw)
    (hwBE : G.WeakBE dw (dw - df)) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    PropP G.m G.heatK p (beta p (dw - df) dw) ∧ 1 / 2 ≤ G.critH p ∧
      G.critH p ≤ beta p (dw - df) dw ∧ G.critB p = ((dw * G.critH p : ℝ) : EReal) := by
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  have hβ0 := beta_nonneg_of_le_two hp1 hp2 hdw0 (by linarith : (0 : ℝ) ≤ dw - df)
    (by linarith [hSG.1])
  have hP := (G.heat_weakMonotone_beta hconn hLB hSG hSG.2.1 (by linarith) (by linarith [hSG.1])
    hwBE hp1 hp2).propP
  exact ⟨hP, G.le_critH hβ0 hP (fun b hb hPb => G.heat_lower_half hconn hLB hSG hp1 hp2 hb hPb),
    G.critH_le hβ0 hP, G.critB_eq_dw_mul_critH hconn hLB hSG hp1⟩

/-- `eq:critical-strongly-recurrent-large-p`: under (LB), (SG_{d_f,d_w}) and (wBE(κ)),
`κ = d_w - d_f ≥ 0`, for `2 ≤ p < ∞`:
`max{1/d_w, β_p(κ)} ≤ α_p^H ≤ min{1/2, (d_f + p - 1)/(p d_w)}`. -/
theorem critical_strongly_recurrent_ge_two [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) (hfw : df ≤ dw)
    (hwBE : G.WeakBE dw (dw - df)) {p : ℝ} (hp : 2 ≤ p) :
    max (1 / dw) (beta p (dw - df) dw) ≤ G.critH p ∧
      G.critH p ≤ min (1 / 2) (sigma p df / dw) := by
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  have hp1 : 1 ≤ p := by linarith
  have hσ0 : 0 ≤ sigma p df / dw := div_nonneg (sigma_nonneg hp1 hSG.1) hdw0.le
  have hσP := (G.heat_weakMonotone_sigma hconn hLB hSG hp1).propP
  have hhalf : PropP G.m G.heatK p (1 / 2) := by
    have h := (G.thmA_weakMonotone hp1 hLB).propP
    rwa [min_eq_right hp] at h
  refine ⟨G.le_critH hσ0 hσP (fun b hb hPb => max_le
      (G.inv_dw_le_of_propP hconn hLB hSG hp1 hb hPb)
      (G.heat_lower_beta hconn hLB hSG (by linarith) hwBE hp hb hPb)),
    le_min (G.critH_le (by norm_num) hhalf) (G.critH_le hσ0 hσP)⟩

end FractalExamples

section Kanai

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- A rough isometry in the sense of Kanai: `A⁻¹ d(x,y) - B ≤ d'(Φx,Φy) ≤ A d(x,y) + B`,
and every vertex of `V'` lies within `D₀` of `Φ(V)`. -/
structure IsRoughIsometry {V' : Type} (G' : WeightedGraph V') (Φ : V → V') (A B D₀ : ℝ) :
    Prop where
  one_le : 1 ≤ A
  nonneg : 0 ≤ B
  dense_nonneg : 0 ≤ D₀
  up : ∀ x y, (G'.dist (Φ x) (Φ y) : ℝ) ≤ A * G.dist x y + B
  low : ∀ x y, (G.dist x y : ℝ) / A - B ≤ G'.dist (Φ x) (Φ y)
  dense : ∀ x', ∃ x, (G'.dist x' (Φ x) : ℝ) ≤ D₀

omit [DecidableEq V] in
/-- A rough isometry has a coarse inverse (Kanai): there are `Ψ` and `B₁` such that
`(Φ, Ψ)` is a coarse-inverse pair with constants `A`, `B₁`. -/
theorem IsRoughIsometry.exists_pair {V' : Type} [DecidableEq V'] {G' : WeightedGraph V'}
    (hconn' : G'.Connected) {Φ : V → V'} {A B D₀ : ℝ} (h : G.IsRoughIsometry G' Φ A B D₀) :
    ∃ (Ψ : V' → V) (B₁ : ℝ), G.IsRoughIsomPair G' Φ Ψ A B₁ := by
  choose Ψ hΨ using h.dense
  have hA := h.one_le
  have hB := h.nonneg
  have hD := h.dense_nonneg
  have hA0 : 0 < A := by linarith
  have hlow : ∀ x y, (G.dist x y : ℝ) ≤ A * ((G'.dist (Φ x) (Φ y) : ℝ) + B) := fun x y => by
    have h1 := h.low x y
    have h2 : (G.dist x y : ℝ) / A ≤ G'.dist (Φ x) (Φ y) + B := by linarith
    rwa [div_le_iff₀ hA0, mul_comm] at h2
  have tri : ∀ a b c : V', (G'.dist a c : ℝ) ≤ G'.dist a b + G'.dist b c := fun a b c => by
    exact_mod_cast G'.dist_triangle hconn' a b c
  have hsym : ∀ a b : V', (G'.dist a b : ℝ) = G'.dist b a := fun a b => by
    exact_mod_cast G'.dist_comm' a b
  obtain ⟨B₁, hB₁⟩ : ∃ B₁ : ℝ, B₁ = A * (2 * D₀ + B) + B := ⟨_, rfl⟩
  have hAp : 1 * (2 * D₀ + B) ≤ A * (2 * D₀ + B) :=
    mul_le_mul_of_nonneg_right hA (by linarith)
  have hB₁0 : 0 ≤ B₁ := by linarith
  have hB₁2 : 2 * D₀ + B ≤ B₁ := by linarith
  have hAB₁ : 1 * B₁ ≤ A * B₁ := mul_le_mul_of_nonneg_right hA hB₁0
  have hmid : ∀ x' y', (G'.dist (Φ (Ψ x')) (Φ (Ψ y')) : ℝ) ≤ G'.dist x' y' + 2 * D₀ :=
    fun x' y' => by
      have h1 := tri (Φ (Ψ x')) x' (Φ (Ψ y'))
      have h2 := tri x' y' (Φ (Ψ y'))
      have h3 := hΨ x'
      have h4 := hΨ y'
      rw [hsym (Φ (Ψ x')) x'] at h1
      linarith
  have hmid' : ∀ x' y', (G'.dist x' y' : ℝ) ≤ G'.dist (Φ (Ψ x')) (Φ (Ψ y')) + 2 * D₀ :=
    fun x' y' => by
      have h1 := tri x' (Φ (Ψ x')) y'
      have h2 := tri (Φ (Ψ x')) (Φ (Ψ y')) y'
      have h3 := hΨ x'
      have h4 := hΨ y'
      rw [hsym (Φ (Ψ y')) y'] at h2
      linarith
  refine ⟨Ψ, B₁, ⟨hA, hB₁0, fun x y => ?_, fun x y => ?_, fun x' y' => ?_, fun x' y' => ?_,
    fun x => ?_, fun x' => ?_⟩⟩
  · linarith [h.up x y]
  · calc (G.dist x y : ℝ) ≤ A * ((G'.dist (Φ x) (Φ y) : ℝ) + B) := hlow x y
      _ ≤ A * ((G'.dist (Φ x) (Φ y) : ℝ) + B₁) :=
          mul_le_mul_of_nonneg_left (by linarith) hA0.le
  · calc (G.dist (Ψ x') (Ψ y') : ℝ) ≤ A * ((G'.dist (Φ (Ψ x')) (Φ (Ψ y')) : ℝ) + B) := hlow _ _
      _ ≤ A * ((G'.dist x' y' : ℝ) + 2 * D₀ + B) :=
          mul_le_mul_of_nonneg_left (by linarith [hmid x' y']) hA0.le
      _ = A * G'.dist x' y' + A * (2 * D₀ + B) := by ring
      _ ≤ A * G'.dist x' y' + B₁ := by linarith
  · have h1 := hmid' x' y'
    have h2 := h.up (Ψ x') (Ψ y')
    calc (G'.dist x' y' : ℝ) ≤ A * G.dist (Ψ x') (Ψ y') + B + 2 * D₀ := by linarith
      _ ≤ A * G.dist (Ψ x') (Ψ y') + A * B₁ := by linarith
      _ = A * ((G.dist (Ψ x') (Ψ y') : ℝ) + B₁) := by ring
  · have h1 := hlow x (Ψ (Φ x))
    have h2 := hΨ (Φ x)
    have h3 : A * ((G'.dist (Φ x) (Φ (Ψ (Φ x))) : ℝ) + B) ≤ A * (2 * D₀ + B) :=
      mul_le_mul_of_nonneg_left (by linarith) hA0.le
    linarith
  · exact (hΨ x').trans (by linarith)

/-- Proposition 7.10 for Kanai rough isometries, (LB)+(SG) case. -/
theorem crit_roughIsometry {V' : Type} [DecidableEq V'] {G' : WeightedGraph V'}
    (hconn : G.Connected) (hconn' : G'.Connected) {ε ε' : ℝ≥0} (hLB : G.DiagLB ε)
    (hLB' : G'.DiagLB ε') {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hSG' : G'.SubGaussian df dw) {Φ : V → V'} {A B D₀ : ℝ}
    (h : G.IsRoughIsometry G' Φ A B D₀) {p : ℝ} (hp : 1 ≤ p) :
    (∀ α : ℝ, 0 ≤ α → (G.BallAdmissible p α ↔ G'.BallAdmissible p α)) ∧
      (∀ α : ℝ, 0 ≤ α → (PropP G.m G.heatK p α ↔ PropP G'.m G'.heatK p α)) ∧
      G.critB p = G'.critB p ∧ G.critH p = G'.critH p := by
  obtain ⟨Ψ, B₁, hpair⟩ := IsRoughIsometry.exists_pair G hconn' h
  exact ⟨fun α hα => G.ballAdmissible_roughIsom_iff hconn hconn' hLB hLB' hSG hSG' hpair hp hα,
    fun α hα => G.propP_roughIsom_iff hconn hconn' hLB hLB' hSG hSG' hpair hp hα,
    G.crit_roughIsom hconn hconn' hLB hLB' hSG hSG' hpair hp⟩

/-- Proposition 7.10 for Kanai rough isometries, (p₀)+(V_{d_f}) case. -/
theorem critB_roughIsometry_edge {V' : Type} [DecidableEq V'] {G' : WeightedGraph V'}
    (hconn : G.Connected) (hconn' : G'.Connected) {ε ε' : ℝ≥0} (hE : G.EdgeLB ε)
    (hE' : G'.EdgeLB ε') {df : ℝ} (hdf : 0 < df) (hV : G.VolGrowth df) (hV' : G'.VolGrowth df)
    {Φ : V → V'} {A B D₀ : ℝ} (h : G.IsRoughIsometry G' Φ A B D₀) {p : ℝ} (hp : 1 ≤ p) :
    (∀ α : ℝ, 0 ≤ α → (G.BallAdmissible p α ↔ G'.BallAdmissible p α)) ∧
      G.critB p = G'.critB p := by
  obtain ⟨Ψ, B₁, hpair⟩ := IsRoughIsometry.exists_pair G hconn' h
  exact ⟨fun α hα => G.ballAdmissible_roughIsom_iff_edge hconn hconn' hE hE' hdf hV hV' hpair hp hα,
    G.critB_roughIsom_edge hconn hconn' hE hE' hdf hV hV' hpair hp⟩

end Kanai

section HeatEllp

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- `eq:strongly-recurrent-Nash` for `f ∈ ℓ¹` (no `ℓ^p` hypothesis: `ℓ¹ ⊂ ℓ^p` since
`inf m > 0`). -/
theorem nash_heat_sr_ellp_one {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) (hdfw : df < dw) (hES : G.EdgeSmoothing ((dw - df) / dw))
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : V → ℝ, MemEllp G.m 1 f →
      (ellpNorm G.m p f).toReal ≤
        C * (G.gradNorm p f).toReal ^ ((p - 1) * df / (p * df + (p - 1) * (dw - df))) *
          (ellpNorm G.m 1 f).toReal ^ (1 - (p - 1) * df / (p * df + (p - 1) * (dw - df))) := by
  obtain ⟨C, hC0, hC⟩ := G.nash_heat_sr_ellp hLB hSG hdfw hES hp1 hp2
  obtain ⟨m₀, hm₀, hmle⟩ := G.mass_lower_of_SG hLB hSG
  exact ⟨C, hC0, fun f hf1 => hC f (memEllp_of_memEllp_one (m := G.m) hp1.le
    (by exact_mod_cast hm₀ : (0 : ℝ) < m₀) (fun x => by exact_mod_cast hmle x) hf1) hf1⟩

/-- `eq:strongly-recurrent-L2-Nash`: `‖f‖_2^{2+2d_w/d_f} ≤ C ‖∇_2 f‖_2^2 ‖f‖_1^{2d_w/d_f}`
for `f ∈ ℓ¹` (`‖∇_2 f‖_2^2` is the Dirichlet form `𝓔(f,f)` up to the normalising factor). -/
theorem nash_L2_sr {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hdfw : df < dw) (hES : G.EdgeSmoothing ((dw - df) / dw)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : V → ℝ, MemEllp G.m 1 f →
      (ellpNorm G.m 2 f).toReal ^ (2 + 2 * dw / df) ≤
        C * (G.gradNorm 2 f).toReal ^ (2 : ℝ) * (ellpNorm G.m 1 f).toReal ^ (2 * dw / df) := by
  have hdf : 0 < df := hSG.1
  have hdf0 : df ≠ 0 := hdf.ne'
  have hdw0 : 0 < dw := by linarith
  have hs0 : df + dw ≠ 0 := (by linarith : (0 : ℝ) < df + dw).ne'
  obtain ⟨C, hC0, hC⟩ := G.nash_heat_sr_ellp_one hLB hSG hdfw hES (p := 2) (by norm_num)
    le_rfl
  have hq0 : 0 ≤ 2 + 2 * dw / df := by positivity
  refine ⟨C ^ (2 + 2 * dw / df), Real.rpow_nonneg hC0 _, fun f hf => ?_⟩
  have h := hC f hf
  have es : 2 * df + (2 - 1) * (dw - df) = df + dw := by ring
  have e1 : (2 - 1) * df / (2 * df + (2 - 1) * (dw - df)) * (2 + 2 * dw / df) = 2 := by
    rw [es]
    field_simp
    ring
  have e2 : (1 - (2 - 1) * df / (2 * df + (2 - 1) * (dw - df))) * (2 + 2 * dw / df) =
      2 * dw / df := by
    rw [es]
    field_simp
    ring
  calc (ellpNorm G.m 2 f).toReal ^ (2 + 2 * dw / df)
      ≤ (C * (G.gradNorm 2 f).toReal ^ ((2 - 1) * df / (2 * df + (2 - 1) * (dw - df))) *
          (ellpNorm G.m 1 f).toReal ^ (1 - (2 - 1) * df / (2 * df + (2 - 1) * (dw - df)))) ^
            (2 + 2 * dw / df) := Real.rpow_le_rpow ENNReal.toReal_nonneg h hq0
    _ = C ^ (2 + 2 * dw / df) * (G.gradNorm 2 f).toReal ^ (2 : ℝ) *
          (ellpNorm G.m 1 f).toReal ^ (2 * dw / df) := by
        rw [Real.mul_rpow (mul_nonneg hC0 (Real.rpow_nonneg ENNReal.toReal_nonneg _))
            (Real.rpow_nonneg ENNReal.toReal_nonneg _),
          Real.mul_rpow hC0 (Real.rpow_nonneg ENNReal.toReal_nonneg _),
          ← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul ENNReal.toReal_nonneg, e1, e2]

/-- `eq:strongly-recurrent-Faber-Krahn`: `‖f‖_2^2 ≤ C m(Ω)^{d_w/d_f} ‖∇_2 f‖_2^2` for
`supp f ⊆ Ω` finite. -/
theorem faber_krahn_sr {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hdfw : df < dw) (hES : G.EdgeSmoothing ((dw - df) / dw)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : V → ℝ) (F : Finset V), (∀ y, f y ≠ 0 → y ∈ F) →
      G.gradNorm 2 f ≠ ⊤ →
      ∑ y ∈ F, |f y| ^ (2 : ℝ) * (G.m y : ℝ) ≤
        C * (∑ y ∈ F, (G.m y : ℝ)) ^ (dw / df) * (G.gradNorm 2 f).toReal ^ (2 : ℝ) := by
  have hdf0 : df ≠ 0 := hSG.1.ne'
  obtain ⟨C, hC0, hC⟩ := G.supported_heat_sr hLB hSG hdfw hES (p := 2) (by norm_num) le_rfl
  refine ⟨C ^ (2 : ℝ), Real.rpow_nonneg hC0 _, fun f F hF hg => ?_⟩
  have h := hC f F hF hg
  have hS0 : 0 ≤ ∑ y ∈ F, |f y| ^ (2 : ℝ) * (G.m y : ℝ) :=
    Finset.sum_nonneg fun y _ => by positivity
  have hM0 : 0 ≤ ∑ y ∈ F, (G.m y : ℝ) := Finset.sum_nonneg fun y _ => by positivity
  have e : (df + (2 - 1) * (dw - df)) / (2 * df) * 2 = dw / df := by
    field_simp
    ring
  calc ∑ y ∈ F, |f y| ^ (2 : ℝ) * (G.m y : ℝ)
      = ((∑ y ∈ F, |f y| ^ (2 : ℝ) * (G.m y : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
        rw [← Real.rpow_mul hS0, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
    _ ≤ (C * (∑ y ∈ F, (G.m y : ℝ)) ^ ((df + (2 - 1) * (dw - df)) / (2 * df)) *
          (G.gradNorm 2 f).toReal) ^ (2 : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hS0 _) h (by norm_num)
    _ = C ^ (2 : ℝ) * (∑ y ∈ F, (G.m y : ℝ)) ^ (dw / df) * (G.gradNorm 2 f).toReal ^ (2 : ℝ) := by
        rw [Real.mul_rpow (mul_nonneg hC0 (Real.rpow_nonneg hM0 _)) ENNReal.toReal_nonneg,
          Real.mul_rpow hC0 (Real.rpow_nonneg hM0 _), ← Real.rpow_mul hM0, e]

/-- Heat kernel version of `linfty_of_P_super`: under (LB), (SG_{d_f,d_w}) and `P(p,α)`
with `pα > d_f/d_w`, `‖f‖_∞ ≤ C ‖∇_p f‖_p^θ ‖f‖_b^{1-θ}` for `f ∈ ℓ^p ∩ ℓ^b`. -/
theorem linfty_heat_super_ellp {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) {p α b : ℝ} (hp : 1 ≤ p) (hα : 0 < α)
    (hsup : df / dw < p * α) (hP : PropP G.m G.heatK p α) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : V → ℝ, MemEllp G.m p f → MemEllp G.m b f → ∀ x,
      |f x| ≤ C * (G.gradNorm p f).toReal ^
          (p * (df / dw) / (p * (df / dw) + b * (p * α - df / dw))) *
        (ellpNorm G.m b f).toReal ^
          (1 - p * (df / dw) / (p * (df / dw) + b * (p * α - df / dw))) := by
  obtain ⟨m₀, hm₀, hmle⟩ := G.mass_lower_of_SG hLB hSG
  obtain ⟨c₁, hc₁, hU⟩ := G.heatK_ultra hSG
  have hδ : 0 < df / dw := div_pos hSG.1 (by linarith [hSG.2.1])
  obtain ⟨C, hC0, hC⟩ := linfty_of_P_super (m := G.m) (k := G.heatK) G.heatK_isAveraging hp hα
    hδ hsup hb hc₁ hU (by exact_mod_cast hm₀ : (0 : ℝ) < m₀) (fun x => by exact_mod_cast hmle x)
    hP
  refine ⟨C, hC0, fun f hf hfb x => ?_⟩
  have hp0 : 0 < p := by linarith
  have hN : Nfun G.m G.heatK p 1 f ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hf.ne) (G.NH_le_two_ellpNorm hp 1 f)
  have h := hC f hf hfb hN x
  rwa [show Nfun G.m G.heatK p 1 f = G.gradNorm p f from G.NH_one hp0 f] at h

end HeatEllp

end WeightedGraph
end WeakMono
