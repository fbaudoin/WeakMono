import WeakMono.Basic.HeatInequalities

/-!
# Critical exponents

Definition 7.1, and the values at `p = 2` and the limits in Theorem 7.5.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

namespace WeightedGraph

variable {V : Type} (G : WeightedGraph V) [DecidableEq V]

/-- The heat kernel critical exponent `α_p^H = inf {α ≥ 0 : P(p, α)}` (Definition 7.1). -/
noncomputable def critH (p : ℝ) : ℝ := sInf {α : ℝ | 0 ≤ α ∧ PropP G.m G.heatK p α}

/-- The ball critical exponent of Definition 7.1 `α_p^B`, with `inf ∅ = +∞`. -/
noncomputable def critB (p : ℝ) : EReal :=
  sInf ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 0 ≤ a ∧ G.BallAdmissible p a})

/-- The real infimum of the ball admissibility set. Use `critB` for the empty-set convention. -/
noncomputable def critBReal (p : ℝ) : ℝ := sInf {a : ℝ | 0 ≤ a ∧ G.BallAdmissible p a}

omit [DecidableEq V] in
theorem critB_eq_top_of_no_admissible {p : ℝ}
    (h : ¬ ∃ a : ℝ, 0 ≤ a ∧ G.BallAdmissible p a) : G.critB p = ⊤ := by
  have hempty : {a : ℝ | 0 ≤ a ∧ G.BallAdmissible p a} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun a ha => h ⟨a, ha⟩
  simp [critB, hempty]

omit [DecidableEq V] in
theorem critB_eq_coe_critBReal {p : ℝ} (h : ∃ a : ℝ, 0 ≤ a ∧ G.BallAdmissible p a) :
    G.critB p = (G.critBReal p : EReal) := by
  symm
  exact Monotone.map_csInf_of_continuousAt continuous_coe_real_ereal.continuousAt
    (fun _ _ hle => EReal.coe_le_coe hle) h ⟨0, fun _ ha => ha.1⟩

omit [DecidableEq V] in
theorem critB_congr {W : Type} {H : WeightedGraph W} {p : ℝ}
    (h : ∀ a : ℝ, 0 ≤ a → (G.BallAdmissible p a ↔ H.BallAdmissible p a)) :
    G.critB p = H.critB p := by
  have hset : {a : ℝ | 0 ≤ a ∧ G.BallAdmissible p a} = {a : ℝ | 0 ≤ a ∧ H.BallAdmissible p a} :=
    Set.ext fun a => and_congr_right (h a)
  simp only [critB, hset]

theorem critH_le {p α : ℝ} (hα : 0 ≤ α) (hP : PropP G.m G.heatK p α) : G.critH p ≤ α :=
  csInf_le ⟨0, fun _ ha => ha.1⟩ ⟨hα, hP⟩

theorem le_critH {p α L : ℝ} (hα : 0 ≤ α) (hP : PropP G.m G.heatK p α)
    (hlow : ∀ β : ℝ, 0 ≤ β → PropP G.m G.heatK p β → L ≤ β) : L ≤ G.critH p :=
  le_csInf ⟨α, hα, hP⟩ fun β hβ => hlow β hβ.1 hβ.2

omit [DecidableEq V] in
theorem critB_le {p a : ℝ} (ha : 0 ≤ a) (hA : G.BallAdmissible p a) : G.critB p ≤ (a : EReal) :=
  sInf_le ⟨a, ⟨ha, hA⟩, rfl⟩

omit [DecidableEq V] in
theorem le_critB {p : ℝ} {L : EReal}
    (hlow : ∀ b : ℝ, 0 ≤ b → G.BallAdmissible p b → L ≤ (b : EReal)) : L ≤ G.critB p := by
  apply le_sInf
  rintro _ ⟨b, ⟨hb, hA⟩, rfl⟩
  exact hlow b hb hA

theorem sigma_nonneg {p df : ℝ} (hp : 1 ≤ p) (hdf : 0 < df) : 0 ≤ sigma p df := by
  unfold sigma
  have hp0 : 0 < p := by linarith
  have : -1 < (df - 1) / p := by
    rw [lt_div_iff₀ hp0]
    linarith
  linarith

/-- `eq:critical-two-and-limit`: under (LB) and (SG_{d_f,d_w}),
`α_2^H = 1/2`, `α_2^B = d_w/2` (both attained), `α_p^H → 1/d_w` and `α_p^B → 1` as `p → ∞`. -/
theorem critical_two_and_limit [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) :
    (WeakMonotone G.m G.heatK 2 (1 / 2) ∧ G.critH 2 = 1 / 2) ∧
    (G.BallAdmissible 2 (dw / 2) ∧ G.critB 2 = ((dw / 2 : ℝ) : EReal)) ∧
    Filter.Tendsto G.critH Filter.atTop (nhds (1 / dw)) ∧
    Filter.Tendsto G.critB Filter.atTop (nhds 1) := by
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  have hdf : 0 < df := hSG.1
  have hWM2 : WeakMonotone G.m G.heatK 2 (1 / 2) := by
    have h := G.thmA_weakMonotone (by norm_num : (1 : ℝ) ≤ 2) hLB
    rwa [min_self] at h
  have hlow2 : ∀ β : ℝ, 0 ≤ β → PropP G.m G.heatK 2 β → 1 / 2 ≤ β := fun β hβ hP =>
    G.heat_lower_half hconn hLB hSG (by norm_num) le_rfl hβ hP
  have hB2 : G.BallAdmissible 2 (dw / 2) := by
    have h := (G.critical_comparison hconn hLB hSG (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hWM2.propP
    rwa [show dw * (1 / 2) = dw / 2 by ring] at h
  have hlowB : ∀ p : ℝ, 1 ≤ p → ∀ L : ℝ, (∀ β : ℝ, 0 ≤ β → PropP G.m G.heatK p β → L ≤ β) →
      ∀ b : ℝ, 0 ≤ b → G.BallAdmissible p b → dw * L ≤ b := by
    intro p hp L hL b hb hA
    have hA' : G.BallAdmissible p (dw * (b / dw)) := by rwa [mul_div_cancel₀ _ hdw0.ne']
    have h := hL (b / dw) (div_nonneg hb hdw0.le)
      ((G.critical_comparison hconn hLB hSG hp (div_nonneg hb hdw0.le)).mpr hA')
    rw [le_div_iff₀ hdw0] at h
    linarith
  -- admissibility at `σ_p/d_w` and `σ_p`
  have hσH : ∀ p : ℝ, 1 ≤ p → PropP G.m G.heatK p (sigma p df / dw) := fun p hp =>
    (G.heat_weakMonotone_sigma hconn hLB hSG hp).propP
  have hσB : ∀ p : ℝ, 1 ≤ p → G.BallAdmissible p (sigma p df) := by
    intro p hp
    have h := (G.critical_comparison hconn hLB hSG hp
      (div_nonneg (sigma_nonneg hp hdf) hdw0.le)).mp (hσH p hp)
    rwa [mul_div_cancel₀ _ hdw0.ne'] at h
  have hsig : Filter.Tendsto (fun p : ℝ => sigma p df) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun p : ℝ => (df - 1) / p) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    have h2 := h1.const_add 1
    simp only [add_zero] at h2
    exact h2
  refine ⟨⟨hWM2, le_antisymm (G.critH_le (by norm_num) hWM2.propP)
      (G.le_critH (by norm_num) hWM2.propP hlow2)⟩,
    ⟨hB2, le_antisymm (G.critB_le (by positivity) hB2)
      (G.le_critB fun b hb hB => by
        have h := hlowB 2 (by norm_num) (1 / 2) hlow2 b hb hB
        rw [show dw * (1 / 2) = dw / 2 by ring] at h
        exact EReal.coe_le_coe h)⟩, ?_, ?_⟩
  · have hup : Filter.Tendsto (fun p : ℝ => sigma p df / dw) Filter.atTop (nhds (1 / dw)) :=
      hsig.div_const dw
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with p hp
      exact G.le_critH (div_nonneg (sigma_nonneg hp hdf) hdw0.le) (hσH p hp)
        (fun β hβ hP => G.inv_dw_le_of_propP hconn hLB hSG hp hβ hP)
    · filter_upwards [Filter.eventually_ge_atTop 1] with p hp
      exact G.critH_le (div_nonneg (sigma_nonneg hp hdf) hdw0.le) (hσH p hp)
  · have hsigE : Filter.Tendsto (fun p : ℝ => (sigma p df : EReal)) Filter.atTop (nhds 1) := by
      simpa [Function.comp_def] using continuous_coe_real_ereal.continuousAt.tendsto.comp hsig
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsigE ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with p hp
      exact G.le_critB fun b _ hA => by
        simpa using EReal.coe_le_coe
          (G.one_le_of_ballAdmissible hconn hdf (G.volGrowth_of_SG hLB hSG) hp hA)
    · filter_upwards [Filter.eventually_ge_atTop 1] with p hp
      exact G.critB_le (sigma_nonneg hp hdf) (hσB p hp)

end WeightedGraph

end WeakMono
