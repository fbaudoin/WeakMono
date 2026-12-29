import WeakMono.Basic.LocalPoincare
import WeakMono.Basic.LazyCayleyGraph

/-!
# Rough isometries

Proposition 7.10 for a map with a coarse inverse.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

namespace WeightedGraph

section RoughIsom

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

omit [DecidableEq V] in
theorem m_le_Vol (x : V) {r : ℝ} (hr : 0 ≤ r) : (G.m x : ℝ≥0∞) ≤ G.Vol x r := by
  rw [G.Vol_eq_tsum]
  refine le_trans (le_of_eq ?_) (le_tsum _ x)
  rw [ite_eq_left (by rw [dist_self']; push_cast; exact hr)]

omit [DecidableEq V] in
/-- `ℬ_{p,r}` as a weighted pair sum. -/
theorem Bfun_rpow_pair {p : ℝ} (hp : 0 < p) (r : ℝ) (u : V → ℝ) :
    G.Bfun p r u ^ p = ∑' x, ∑' y, ENNReal.ofReal |u x - u y| ^ p *
      ((G.m x : ℝ≥0∞) / G.Vol x r * (if (G.dist x y : ℝ) ≤ r then (G.m y : ℝ≥0∞) else 0)) := by
  rw [G.Bfun_rpow p r hp]
  refine tsum_congr fun x => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  split_ifs <;> ring

theorem wsum2_Lp_le {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (w : ι → ι → ℝ≥0∞) (a b c : ι → ι → ℝ)
    (h : ∀ x y, |a x y| ≤ |b x y| + |c x y|) :
    (∑' x, ∑' y, ENNReal.ofReal |a x y| ^ p * w x y) ^ (1 / p) ≤
      (∑' x, ∑' y, ENNReal.ofReal |b x y| ^ p * w x y) ^ (1 / p) +
        (∑' x, ∑' y, ENNReal.ofReal |c x y| ^ p * w x y) ^ (1 / p) := by
  have e : ∀ F : ι → ι → ℝ, ∑' x, ∑' y, ENNReal.ofReal |F x y| ^ p * w x y =
      ∑' q : ι × ι, ENNReal.ofReal |F q.1 q.2| ^ p * w q.1 q.2 := fun F =>
    tsum_tsum_eq_prod (fun x y => ENNReal.ofReal |F x y| ^ p * w x y)
  rw [e a, e b, e c]
  exact wsum_Lp_le (ι := ι × ι) hp _ _ _ _ (fun q => h q.1 q.2)

omit [DecidableEq V] in
/-- Minkowski's inequality for `ℬ_{p,r}`. -/
theorem Bfun_add_le {p : ℝ} (hp : 1 ≤ p) (r : ℝ) (u v : V → ℝ) :
    G.Bfun p r (u + v) ≤ G.Bfun p r u + G.Bfun p r v := by
  have hp0 : 0 < p := by linarith
  have hroot : ∀ w : V → ℝ, G.Bfun p r w = (G.Bfun p r w ^ p) ^ (1 / p) := fun w => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  rw [hroot (u + v), hroot u, hroot v, G.Bfun_rpow_pair hp0, G.Bfun_rpow_pair hp0,
    G.Bfun_rpow_pair hp0]
  exact wsum2_Lp_le hp (fun x y => (G.m x : ℝ≥0∞) / G.Vol x r *
    (if (G.dist x y : ℝ) ≤ r then (G.m y : ℝ≥0∞) else 0))
    (fun x y => (u + v) x - (u + v) y) (fun x y => u x - u y) (fun x y => v x - v y)
    (fun x y => by
      show |(u + v) x - (u + v) y| ≤ |u x - u y| + |v x - v y|
      calc |(u + v) x - (u + v) y| = |(u x - u y) + (v x - v y)| := by
            simp only [Pi.add_apply]; congr 1; ring
        _ ≤ _ := abs_add_le _ _)

omit [DecidableEq V] in
/-- `ℬ_{p,r}(u) ≤ C ‖u‖_p` under `(V_{d_f})`, uniformly in `r ≥ 1`. -/
theorem Bfun_le_ellp {df : ℝ} (hV : G.VolGrowth df) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : V → ℝ) (r : ℝ), 1 ≤ r → G.Bfun p r u ≤ C * ellpNorm G.m p u := by
  have hp0 : 0 < p := by linarith
  obtain ⟨cV, CV, hcV, hVol⟩ := hV
  have hcV0 : (cV : ℝ≥0∞) ≠ 0 := by exact_mod_cast hcV.ne'
  set K : ℝ≥0∞ := 2 ^ (p - 1) * (1 + (CV : ℝ≥0∞) / cV) with hK
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith)
    (by norm_num)) (ENNReal.add_ne_top.mpr ⟨by norm_num, ENNReal.div_ne_top ENNReal.coe_ne_top
      hcV0⟩)
  refine ⟨K ^ (1 / p), ENNReal.rpow_ne_top_of_nonneg (by positivity) hKt, fun u r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hV0 : ∀ x, G.Vol x r ≠ 0 := fun x => by
    have := (hVol x r hr).1
    exact (lt_of_lt_of_le (ENNReal.mul_pos hcV0 (by simpa using Real.rpow_pos_of_pos hr0 df))
      this).ne'
  have hVt : ∀ x, G.Vol x r ≠ ⊤ := fun x => ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) (hVol x r hr).2
  have hpow : G.Bfun p r u ^ p ≤ K * ellpNorm G.m p u ^ p := by
    rw [G.Bfun_rpow_pair hp0, ellpNorm_rpow _ hp0]
    set w : V → V → ℝ≥0∞ := fun x y => (G.m x : ℝ≥0∞) / G.Vol x r *
      (if (G.dist x y : ℝ) ≤ r then (G.m y : ℝ≥0∞) else 0) with hw
    have h1 : ∀ x y, ENNReal.ofReal |u x - u y| ^ p * w x y ≤
        2 ^ (p - 1) * (ENNReal.ofReal |u x| ^ p * w x y + ENNReal.ofReal |u y| ^ p * w x y) := by
      intro x y
      have := rpow_sub_le_two hp (u x) (u y) 0
      simp only [sub_zero] at this
      calc ENNReal.ofReal |u x - u y| ^ p * w x y
          ≤ 2 ^ (p - 1) * (ENNReal.ofReal |u x| ^ p + ENNReal.ofReal |u y| ^ p) * w x y :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
    have hsum1 : ∑' x, ∑' y, ENNReal.ofReal |u x| ^ p * w x y =
        ∑' x, ENNReal.ofReal |u x| ^ p * (G.m x : ℝ≥0∞) := by
      refine tsum_congr fun x => ?_
      rw [ENNReal.tsum_mul_left]
      congr 1
      simp only [hw]
      rw [ENNReal.tsum_mul_left, ← G.Vol_eq_tsum, ENNReal.div_mul_cancel (hV0 x) (hVt x)]
    have hsum2 : ∑' x, ∑' y, ENNReal.ofReal |u y| ^ p * w x y ≤
        (CV : ℝ≥0∞) / cV * ∑' x, ENNReal.ofReal |u x| ^ p * (G.m x : ℝ≥0∞) := by
      rw [tsum_comm, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun y => ?_
      rw [ENNReal.tsum_mul_left]
      have hb : ∑' x, w x y ≤ (CV : ℝ≥0∞) / cV * (G.m y : ℝ≥0∞) := by
        have hle : ∀ x, w x y ≤ ((cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df))⁻¹ *
            (if (G.dist y x : ℝ) ≤ r then (G.m x : ℝ≥0∞) else 0) * G.m y := by
          intro x
          simp only [hw]
          rw [G.dist_comm' x y]
          split_ifs
          · rw [div_eq_mul_inv]
            calc (G.m x : ℝ≥0∞) * (G.Vol x r)⁻¹ * (G.m y : ℝ≥0∞)
                = (G.Vol x r)⁻¹ * (G.m x : ℝ≥0∞) * G.m y := by ring
              _ ≤ ((cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df))⁻¹ * (G.m x : ℝ≥0∞) * G.m y := by
                  gcongr
                  exact (hVol x r hr).1
          · simp
        calc ∑' x, w x y ≤ ∑' x, ((cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df))⁻¹ *
              (if (G.dist y x : ℝ) ≤ r then (G.m x : ℝ≥0∞) else 0) * G.m y :=
              tsum_le_tsum hle
          _ = ((cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df))⁻¹ * G.Vol y r * G.m y := by
              rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ← G.Vol_eq_tsum]
          _ ≤ ((cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df))⁻¹ *
              ((CV : ℝ≥0∞) * ENNReal.ofReal (r ^ df)) * G.m y := by
              gcongr
              exact (hVol y r hr).2
          _ = (CV : ℝ≥0∞) / cV * (G.m y : ℝ≥0∞) := by
              have h0 : ENNReal.ofReal (r ^ df) ≠ 0 := by
                simpa using Real.rpow_pos_of_pos hr0 df
              rw [ENNReal.mul_inv (Or.inl hcV0) (Or.inl ENNReal.coe_ne_top), div_eq_mul_inv]
              calc (cV : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (r ^ df))⁻¹ *
                    ((CV : ℝ≥0∞) * ENNReal.ofReal (r ^ df)) * G.m y
                  = (CV : ℝ≥0∞) * (cV : ℝ≥0∞)⁻¹ *
                    ((ENNReal.ofReal (r ^ df))⁻¹ * ENNReal.ofReal (r ^ df)) * G.m y := by ring
                _ = _ := by rw [ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, mul_one]
      calc ENNReal.ofReal |u y| ^ p * ∑' x, w x y
          ≤ ENNReal.ofReal |u y| ^ p * ((CV : ℝ≥0∞) / cV * (G.m y : ℝ≥0∞)) := by gcongr
        _ = _ := by ring
    calc ∑' x, ∑' y, ENNReal.ofReal |u x - u y| ^ p * w x y
        ≤ ∑' x, ∑' y, 2 ^ (p - 1) *
            (ENNReal.ofReal |u x| ^ p * w x y + ENNReal.ofReal |u y| ^ p * w x y) :=
          tsum_le_tsum fun x => tsum_le_tsum fun y => h1 x y
      _ = 2 ^ (p - 1) * (∑' x, ∑' y, ENNReal.ofReal |u x| ^ p * w x y +
            ∑' x, ∑' y, ENNReal.ofReal |u y| ^ p * w x y) := by
          rw [← tsum_add, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun x => ?_
          rw [← tsum_add, ← ENNReal.tsum_mul_left]
      _ ≤ 2 ^ (p - 1) * (∑' x, ENNReal.ofReal |u x| ^ p * (G.m x : ℝ≥0∞) +
            (CV : ℝ≥0∞) / cV * ∑' x, ENNReal.ofReal |u x| ^ p * (G.m x : ℝ≥0∞)) := by
          rw [hsum1]
          gcongr
      _ = K * ∑' x, ENNReal.ofReal |u x| ^ p * (G.m x : ℝ≥0∞) := by rw [hK]; ring
  calc G.Bfun p r u = (G.Bfun p r u ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ (K * ellpNorm G.m p u ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hpow (by positivity)
    _ = K ^ (1 / p) * ellpNorm G.m p u := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

theorem tsum_comp_le {α β : Type*} [DecidableEq β] (Φ : α → β) (h : β → ℝ≥0∞) (Fib : ℝ≥0∞)
    (hFib : ∀ b, ∑' a, (if Φ a = b then (1 : ℝ≥0∞) else 0) ≤ Fib) :
    ∑' a, h (Φ a) ≤ Fib * ∑' b, h b := by
  calc ∑' a, h (Φ a) = ∑' a, ∑' b, (if Φ a = b then (1 : ℝ≥0∞) else 0) * h b := by
        refine tsum_congr fun a => ?_
        rw [tsum_eq_single (Φ a) (fun b hb => by simp [Ne.symm hb])]
        simp
    _ = ∑' b, (∑' a, if Φ a = b then (1 : ℝ≥0∞) else 0) * h b := by
        rw [tsum_comm]
        exact tsum_congr fun b => ENNReal.tsum_mul_right
    _ ≤ ∑' b, Fib * h b := tsum_le_tsum fun b => mul_le_mul_of_nonneg_right (hFib b) zero_le
    _ = Fib * ∑' b, h b := ENNReal.tsum_mul_left

omit [DecidableEq V] in
/-- Bounded fibres: if `Φ x = Φ y` forces `d(x,y) ≤ D`, the fibres of `Φ` have at most
`V(D)/m_*` points. -/
theorem fiber_le {df : ℝ} (hV : G.VolGrowth df) {m₀ : ℝ≥0} (hm₀ : 0 < m₀)
    (hm : ∀ x, m₀ ≤ G.m x) {β : Type*} [DecidableEq β] (Φ : V → β) {D : ℝ} (hD : 1 ≤ D)
    (hΦ : ∀ x y, Φ x = Φ y → (G.dist x y : ℝ) ≤ D) :
    ∃ Fib : ℝ≥0∞, Fib ≠ ⊤ ∧ ∀ b, ∑' x, (if Φ x = b then (1 : ℝ≥0∞) else 0) ≤ Fib := by
  obtain ⟨cV, CV, hcV, hVol⟩ := hV
  have hm0 : (m₀ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm₀.ne'
  refine ⟨(CV : ℝ≥0∞) * ENNReal.ofReal (D ^ df) / m₀, ENNReal.div_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hm0, fun b => ?_⟩
  by_cases hb : ∃ x₀, Φ x₀ = b
  · obtain ⟨x₀, hx₀⟩ := hb
    have hle : ∀ x, (if Φ x = b then (1 : ℝ≥0∞) else 0) ≤
        (if (G.dist x₀ x : ℝ) ≤ D then (G.m x : ℝ≥0∞) else 0) / m₀ := by
      intro x
      by_cases hx : Φ x = b
      · rw [ite_eq_left hx, ite_eq_left (hΦ x₀ x (hx₀.trans hx.symm))]
        rw [ENNReal.le_div_iff_mul_le (Or.inl hm0) (Or.inl ENNReal.coe_ne_top), one_mul]
        exact_mod_cast hm x
      · rw [ite_eq_right hx]
        exact zero_le
    calc ∑' x, (if Φ x = b then (1 : ℝ≥0∞) else 0)
        ≤ ∑' x, (if (G.dist x₀ x : ℝ) ≤ D then (G.m x : ℝ≥0∞) else 0) / m₀ := tsum_le_tsum hle
      _ = G.Vol x₀ D / m₀ := by
          rw [G.Vol_eq_tsum]
          simp only [div_eq_mul_inv]
          rw [ENNReal.tsum_mul_right]
      _ ≤ (CV : ℝ≥0∞) * ENNReal.ofReal (D ^ df) / m₀ := by
          gcongr
          exact (hVol x₀ D hD).2
  · push Not at hb
    have : ∑' x, (if Φ x = b then (1 : ℝ≥0∞) else 0) = 0 :=
      tsum_eq_zero_iff.mpr fun x => ite_eq_right (hb x)
    rw [this]
    exact zero_le

/-- `ℓ^p` sums over `V` bound `ℓ^p` sums of compositions, under bounded fibres. -/
theorem ellp_comp_le {V' : Type} [DecidableEq V'] (G' : WeightedGraph V') {df : ℝ}
    (hV : G.VolGrowth df) (hV' : G'.VolGrowth df) {m₀ : ℝ≥0} (hm₀ : 0 < m₀)
    (hm : ∀ x, m₀ ≤ G.m x) (Ψ : V' → V) {D : ℝ} (hD : 1 ≤ D)
    (hΨ : ∀ x y, Ψ x = Ψ y → (G'.dist x y : ℝ) ≤ D) {m₀' : ℝ≥0} (hm₀' : 0 < m₀')
    (hm' : ∀ x, m₀' ≤ G'.m x) {p : ℝ} (hp : 0 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f : V → ℝ,
      ellpNorm G'.m p (f ∘ Ψ) ≤ K * ellpNorm G.m p f := by
  obtain ⟨Fib, hFt, hFib⟩ := G'.fiber_le hV' hm₀' hm' Ψ hD hΨ
  obtain ⟨cV', CV', hcV', hVol'⟩ := hV'
  have hm0 : (m₀ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm₀.ne'
  set K₀ : ℝ≥0∞ := (CV' : ℝ≥0∞) * Fib / m₀ with hK₀
  have hK₀t : K₀ ≠ ⊤ := ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hFt) hm0
  refine ⟨K₀ ^ (1 / p), ENNReal.rpow_ne_top_of_nonneg (by positivity) hK₀t, fun f => ?_⟩
  have hmup : ∀ x', (G'.m x' : ℝ≥0∞) ≤ CV' := fun x' => by
    have h1 := G'.m_le_Vol x' (zero_le_one)
    have h2 := (hVol' x' 1 le_rfl).2
    rw [Real.one_rpow, ENNReal.ofReal_one, mul_one] at h2
    exact h1.trans h2
  have hpow : ellpNorm G'.m p (f ∘ Ψ) ^ p ≤ K₀ * ellpNorm G.m p f ^ p := by
    rw [ellpNorm_rpow _ hp, ellpNorm_rpow _ hp]
    calc ∑' x', ENNReal.ofReal |(f ∘ Ψ) x'| ^ p * (G'.m x' : ℝ≥0∞)
        ≤ ∑' x', (CV' : ℝ≥0∞) * ENNReal.ofReal |f (Ψ x')| ^ p := tsum_le_tsum fun x' => by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hmup x') zero_le
      _ = (CV' : ℝ≥0∞) * ∑' x', ENNReal.ofReal |f (Ψ x')| ^ p := ENNReal.tsum_mul_left
      _ ≤ (CV' : ℝ≥0∞) * (Fib * ∑' x, ENNReal.ofReal |f x| ^ p) := by
          gcongr
          exact tsum_comp_le Ψ (fun x => ENNReal.ofReal |f x| ^ p) Fib hFib
      _ ≤ (CV' : ℝ≥0∞) * (Fib * ∑' x, ENNReal.ofReal |f x| ^ p * ((G.m x : ℝ≥0∞) / m₀)) := by
          gcongr with x
          have : (1 : ℝ≥0∞) ≤ (G.m x : ℝ≥0∞) / m₀ := by
            rw [ENNReal.le_div_iff_mul_le (Or.inl hm0) (Or.inl ENNReal.coe_ne_top), one_mul]
            exact_mod_cast hm x
          calc ENNReal.ofReal |f x| ^ p = ENNReal.ofReal |f x| ^ p * 1 := (mul_one _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_left this zero_le
      _ = K₀ * ∑' x, ENNReal.ofReal |f x| ^ p * (G.m x : ℝ≥0∞) := by
          simp only [div_eq_mul_inv, hK₀, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun x => by ring
  calc ellpNorm G'.m p (f ∘ Ψ) = (ellpNorm G'.m p (f ∘ Ψ) ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    _ ≤ (K₀ * ellpNorm G.m p f ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hpow (by positivity)
    _ = K₀ ^ (1 / p) * ellpNorm G.m p f := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp.ne', ENNReal.rpow_one]

omit [DecidableEq V] in
theorem m_le_of_VolGrowth {df : ℝ} (hV : G.VolGrowth df) :
    ∃ M : ℝ≥0, ∀ x, (G.m x : ℝ≥0∞) ≤ M := by
  obtain ⟨cV, CV, hcV, hVol⟩ := hV
  refine ⟨CV, fun x => ?_⟩
  have h1 := G.m_le_Vol x (zero_le_one)
  have h2 := (hVol x 1 le_rfl).2
  rw [Real.one_rpow, ENNReal.ofReal_one, mul_one] at h2
  exact h1.trans h2

theorem tsum_comp2_le {α β : Type*} [DecidableEq β] (Φ : α → β) (F : β → β → ℝ≥0∞)
    (Fib : ℝ≥0∞) (hFib : ∀ b, ∑' a, (if Φ a = b then (1 : ℝ≥0∞) else 0) ≤ Fib) :
    ∑' a, ∑' a', F (Φ a) (Φ a') ≤ Fib * Fib * ∑' b, ∑' b', F b b' := by
  calc ∑' a, ∑' a', F (Φ a) (Φ a') ≤ ∑' a, Fib * ∑' b', F (Φ a) b' :=
        tsum_le_tsum fun a => tsum_comp_le Φ (F (Φ a)) Fib hFib
    _ = Fib * ∑' a, ∑' b', F (Φ a) b' := ENNReal.tsum_mul_left
    _ ≤ Fib * (Fib * ∑' b, ∑' b', F b b') :=
        mul_le_mul_of_nonneg_left (tsum_comp_le Φ (fun b => ∑' b', F b b') Fib hFib) zero_le
    _ = _ := (mul_assoc _ _ _).symm

theorem ofReal_affine_rpow_le {A B r a : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 1 ≤ r)
    (ha : 0 ≤ a) :
    ENNReal.ofReal ((A * r + B) ^ a) ≤ ENNReal.ofReal ((A + B) ^ a) * ENNReal.ofReal (r ^ a) := by
  have hr0 : 0 ≤ r := by linarith
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _), ← Real.mul_rpow (by linarith) hr0]
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (add_nonneg (mul_nonneg hA hr0) hB) (by nlinarith) ha)

omit [DecidableEq V] in
/-- Transfer of ball averaged functionals along a coarsely Lipschitz map with bounded fibres
(`eq:BL-pair-sum` and bounded fibres): `ℬ^G_{p,r}(g ∘ Φ) ≤ K ℬ^{G'}_{p,Ar+B}(g)`. -/
theorem Bfun_comp_le {V' : Type} [DecidableEq V'] (G' : WeightedGraph V') {df : ℝ}
    (hdf : 0 ≤ df) (hV : G.VolGrowth df) (hV' : G'.VolGrowth df) {m₀ : ℝ≥0} (hm₀ : 0 < m₀)
    (hm : ∀ x, m₀ ≤ G.m x) {m₀' : ℝ≥0} (hm₀' : 0 < m₀') (hm' : ∀ x, m₀' ≤ G'.m x)
    (Φ : V → V') {A B : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hup : ∀ x y, (G'.dist (Φ x) (Φ y) : ℝ) ≤ A * G.dist x y + B)
    {D : ℝ} (hD : 1 ≤ D) (hΦ : ∀ x y, Φ x = Φ y → (G.dist x y : ℝ) ≤ D) {p : ℝ} (hp : 0 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (g : V' → ℝ) (r : ℝ), 1 ≤ r →
      G.Bfun p r (g ∘ Φ) ≤ K * G'.Bfun p (A * r + B) g := by
  obtain ⟨Fib, hFt, hFib⟩ := G.fiber_le hV hm₀ hm Φ hD hΦ
  obtain ⟨M, hM⟩ := G.m_le_of_VolGrowth hV
  obtain ⟨cV, CV, hcV, hVol⟩ := hV
  obtain ⟨cV', CV', hcV', hVol'⟩ := hV'
  have hc0 : (cV : ℝ≥0∞) ≠ 0 := by exact_mod_cast hcV.ne'
  have hc0' : (cV' : ℝ≥0∞) ≠ 0 := by exact_mod_cast hcV'.ne'
  have h00 : (m₀' : ℝ≥0∞) * m₀' ≠ 0 := mul_ne_zero (by exact_mod_cast hm₀'.ne')
    (by exact_mod_cast hm₀'.ne')
  have h0t : (m₀' : ℝ≥0∞) * m₀' ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
  set K₀ : ℝ≥0∞ := (cV : ℝ≥0∞)⁻¹ * ((CV' : ℝ≥0∞) * ENNReal.ofReal ((A + B) ^ df)) *
    (((M : ℝ≥0∞) * M) * (Fib * Fib) * ((m₀' : ℝ≥0∞) * m₀')⁻¹) with hK₀
  have hK₀t : K₀ ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc0)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top))
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
        ENNReal.coe_ne_top) (ENNReal.mul_ne_top hFt hFt)) (ENNReal.inv_ne_top.mpr h00))
  refine ⟨K₀ ^ (1 / p), ENNReal.rpow_ne_top_of_nonneg (by positivity) hK₀t, fun g r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  set R : ℝ := A * r + B with hRdef
  have hR1 : 1 ≤ R := by nlinarith
  have hR0 : 0 < R := by linarith
  obtain ⟨F, hF⟩ : ∃ F : V' → V' → ℝ≥0∞, ∀ a b, F a b =
      if (G'.dist a b : ℝ) ≤ R then ENNReal.ofReal |g a - g b| ^ p else 0 :=
    ⟨_, fun _ _ => rfl⟩
  -- Step 1
  have h1 : G.Bfun p r (g ∘ Φ) ^ p ≤ ((cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df))⁻¹ *
      G.Xfun p r (g ∘ Φ) := G.Bfun_rpow_le hp (fun x => (hVol x r hr).1) _
  -- Step 2
  have h2 : G.Xfun p r (g ∘ Φ) ≤ ((M : ℝ≥0∞) * M) * ∑' x, ∑' y, F (Φ x) (Φ y) := by
    rw [Xfun, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun y => ?_
    by_cases hxy : (G.dist x y : ℝ) ≤ r
    · have hd : (G'.dist (Φ x) (Φ y) : ℝ) ≤ R :=
        (hup x y).trans (by
          rw [hRdef]
          linarith [mul_le_mul_of_nonneg_left hxy (by linarith : (0 : ℝ) ≤ A)])
      rw [ite_eq_left hxy, hF, ite_eq_left hd, mul_comm ((M : ℝ≥0∞) * M)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul' (hM x) (hM y)) zero_le
    · rw [ite_eq_right hxy]
      exact zero_le
  -- Step 3
  have h3 := tsum_comp2_le Φ F Fib hFib
  -- Step 4
  have hmm : ∀ a b, (1 : ℝ≥0∞) ≤ ((m₀' : ℝ≥0∞) * m₀')⁻¹ * ((G'.m a : ℝ≥0∞) * G'.m b) := by
    intro a b
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl h00) (Or.inl h0t), one_mul]
    exact mul_le_mul' (by exact_mod_cast hm' a) (by exact_mod_cast hm' b)
  have h4 : ∑' a, ∑' b, F a b ≤ ((m₀' : ℝ≥0∞) * m₀')⁻¹ * G'.Xfun p R g := by
    rw [Xfun, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun b => ?_
    rw [hF]
    split_ifs with hab
    · calc ENNReal.ofReal |g a - g b| ^ p = ENNReal.ofReal |g a - g b| ^ p * 1 := (mul_one _).symm
        _ ≤ ENNReal.ofReal |g a - g b| ^ p *
            (((m₀' : ℝ≥0∞) * m₀')⁻¹ * ((G'.m a : ℝ≥0∞) * G'.m b)) :=
          mul_le_mul_of_nonneg_left (hmm a b) zero_le
        _ = _ := by ring
    · simp
  -- Step 5
  have hV0 : ∀ x, G'.Vol x R ≠ 0 := fun x => by
    have hpos : 0 < (cV' : ℝ≥0∞) * ENNReal.ofReal (R ^ df) :=
      ENNReal.mul_pos hc0' (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR0 _)).ne'
    exact (lt_of_lt_of_le hpos (hVol' x R hR1).1).ne'
  have h5 : G'.Xfun p R g ≤ ((CV' : ℝ≥0∞) * ENNReal.ofReal (R ^ df)) * G'.Bfun p R g ^ p :=
    G'.Xfun_le_Bfun hp (fun x => (hVol' x R hR1).2)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hV0 g
  -- Step 6: constants
  have hx0 : ENNReal.ofReal (r ^ df) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr0 _)).ne'
  have hxt : ENNReal.ofReal (r ^ df) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hRle : ENNReal.ofReal (R ^ df) ≤ ENNReal.ofReal ((A + B) ^ df) * ENNReal.ofReal (r ^ df) :=
    ofReal_affine_rpow_le (by linarith) hB hr hdf
  have hLU : ((cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df))⁻¹ * ((CV' : ℝ≥0∞) * ENNReal.ofReal (R ^ df))
      ≤ (cV : ℝ≥0∞)⁻¹ * ((CV' : ℝ≥0∞) * ENNReal.ofReal ((A + B) ^ df)) := by
    calc ((cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df))⁻¹ * ((CV' : ℝ≥0∞) * ENNReal.ofReal (R ^ df))
        = (cV : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (r ^ df))⁻¹ *
            ((CV' : ℝ≥0∞) * ENNReal.ofReal (R ^ df)) := by
          rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.coe_ne_top)]
      _ ≤ (cV : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (r ^ df))⁻¹ *
            ((CV' : ℝ≥0∞) * (ENNReal.ofReal ((A + B) ^ df) * ENNReal.ofReal (r ^ df))) := by
          gcongr
      _ = (cV : ℝ≥0∞)⁻¹ * ((CV' : ℝ≥0∞) * ENNReal.ofReal ((A + B) ^ df)) *
            ((ENNReal.ofReal (r ^ df))⁻¹ * ENNReal.ofReal (r ^ df)) := by ring
      _ = _ := by rw [ENNReal.inv_mul_cancel hx0 hxt, mul_one]
  have hpow : G.Bfun p r (g ∘ Φ) ^ p ≤ K₀ * G'.Bfun p R g ^ p := by
    calc G.Bfun p r (g ∘ Φ) ^ p
        ≤ ((cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df))⁻¹ * (((M : ℝ≥0∞) * M) * ((Fib * Fib) *
            (((m₀' : ℝ≥0∞) * m₀')⁻¹ * (((CV' : ℝ≥0∞) * ENNReal.ofReal (R ^ df)) *
              G'.Bfun p R g ^ p)))) := by
          refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) zero_le)
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) zero_le
          refine mul_le_mul_of_nonneg_left (h4.trans ?_) zero_le
          exact mul_le_mul_of_nonneg_left h5 zero_le
      _ = (((cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df))⁻¹ *
            ((CV' : ℝ≥0∞) * ENNReal.ofReal (R ^ df))) *
            (((M : ℝ≥0∞) * M) * (Fib * Fib) * ((m₀' : ℝ≥0∞) * m₀')⁻¹) *
              G'.Bfun p R g ^ p := by ring
      _ ≤ K₀ * G'.Bfun p R g ^ p := by
          rw [hK₀]
          gcongr
  calc G.Bfun p r (g ∘ Φ) = (G.Bfun p r (g ∘ Φ) ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    _ ≤ (K₀ * G'.Bfun p R g ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hpow (by positivity)
    _ = K₀ ^ (1 / p) * G'.Bfun p R g := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp.ne', ENNReal.rpow_one]

omit [DecidableEq V] in
/-- `‖f - f ∘ T‖_p ≤ K ℬ_{p,R}(f)` when `T` moves points by at most `R`. -/
theorem ellp_sub_comp_le {df : ℝ} (hV : G.VolGrowth df) {m₀ : ℝ≥0} (hm₀ : 0 < m₀)
    (hm : ∀ x, m₀ ≤ G.m x) (T : V → V) {R : ℝ} (hR : 1 ≤ R)
    (hT : ∀ x, (G.dist x (T x) : ℝ) ≤ R) {p : ℝ} (hp : 0 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f : V → ℝ,
      ellpNorm G.m p (fun x => f x - f (T x)) ≤ K * G.Bfun p R f := by
  obtain ⟨cV, CV, hcV, hVol⟩ := hV
  have hm0 : (m₀ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm₀.ne'
  have hc0 : (cV : ℝ≥0∞) ≠ 0 := by exact_mod_cast hcV.ne'
  set U : ℝ≥0∞ := (CV : ℝ≥0∞) * ENNReal.ofReal (R ^ df) with hU
  have hUt : U ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  set K₀ : ℝ≥0∞ := U * (m₀ : ℝ≥0∞)⁻¹ with hK₀
  have hK₀t : K₀ ≠ ⊤ := ENNReal.mul_ne_top hUt (ENNReal.inv_ne_top.mpr hm0)
  refine ⟨K₀ ^ (1 / p), ENNReal.rpow_ne_top_of_nonneg (by positivity) hK₀t, fun f => ?_⟩
  have hR0 : 0 < R := by linarith
  have hV0 : ∀ x, G.Vol x R ≠ 0 := fun x => by
    have hpos : 0 < (cV : ℝ≥0∞) * ENNReal.ofReal (R ^ df) :=
      ENNReal.mul_pos hc0 (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR0 _)).ne'
    exact (lt_of_lt_of_le hpos (hVol x R hR).1).ne'
  have hpow : ellpNorm G.m p (fun x => f x - f (T x)) ^ p ≤ K₀ * G.Bfun p R f ^ p := by
    rw [ellpNorm_rpow _ hp, G.Bfun_rpow p R hp, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x => ?_
    dsimp only
    have h1 : (1 : ℝ≥0∞) ≤ U / G.Vol x R := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (hV0 x)) (Or.inr hUt), one_mul]
      exact (hVol x R hR).2
    have h2 : (1 : ℝ≥0∞) ≤ (G.m (T x) : ℝ≥0∞) / m₀ := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hm0) (Or.inl ENNReal.coe_ne_top), one_mul]
      exact_mod_cast hm (T x)
    calc ENNReal.ofReal |f x - f (T x)| ^ p * (G.m x : ℝ≥0∞)
        = ENNReal.ofReal |f x - f (T x)| ^ p * (G.m x : ℝ≥0∞) * 1 * 1 := by ring
      _ ≤ ENNReal.ofReal |f x - f (T x)| ^ p * (G.m x : ℝ≥0∞) * (U / G.Vol x R) *
            ((G.m (T x) : ℝ≥0∞) / m₀) := mul_le_mul' (mul_le_mul' le_rfl h1) h2
      _ = K₀ * ((G.m x : ℝ≥0∞) / G.Vol x R *
            (ENNReal.ofReal |f x - f (T x)| ^ p * (G.m (T x) : ℝ≥0∞))) := by
          simp only [div_eq_mul_inv, hK₀]
          ring
      _ ≤ K₀ * ((G.m x : ℝ≥0∞) / G.Vol x R * ∑' y, if (G.dist x y : ℝ) ≤ R then
            ENNReal.ofReal |f x - f y| ^ p * (G.m y : ℝ≥0∞) else 0) := by
          gcongr
          refine le_trans ?_ (le_tsum _ (T x))
          rw [ite_eq_left (hT x)]
  calc ellpNorm G.m p (fun x => f x - f (T x))
      = (ellpNorm G.m p (fun x => f x - f (T x)) ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    _ ≤ (K₀ * G.Bfun p R f ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hpow (by positivity)
    _ = K₀ ^ (1 / p) * G.Bfun p R f := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- Under (LB) and (SG), `σ_p` is admissible for the ball averaged functionals. -/
theorem ballAdmissible_sigma (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) {p : ℝ} (hp : 1 ≤ p) : G.BallAdmissible p (sigma p df) := by
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  have h := (G.critical_comparison hconn hLB hSG hp
    (div_nonneg (sigma_nonneg hp hSG.1) hdw0.le)).mp
    (G.heat_weakMonotone_sigma hconn hLB hSG hp).propP
  rwa [mul_div_cancel₀ _ hdw0.ne'] at h

/-- A rough isometry in the sense of Kanai, recorded as a pair of coarse inverses
`Φ : V → V'`, `Ψ : V' → V` with common constants `A ≥ 1`, `B ≥ 0`. -/
structure IsRoughIsomPair {V' : Type} (G' : WeightedGraph V') (Φ : V → V') (Ψ : V' → V)
    (A B : ℝ) : Prop where
  one_le : 1 ≤ A
  nonneg : 0 ≤ B
  up : ∀ x y, (G'.dist (Φ x) (Φ y) : ℝ) ≤ A * G.dist x y + B
  low : ∀ x y, (G.dist x y : ℝ) ≤ A * ((G'.dist (Φ x) (Φ y) : ℝ) + B)
  up' : ∀ x y, (G.dist (Ψ x) (Ψ y) : ℝ) ≤ A * G'.dist x y + B
  low' : ∀ x y, (G'.dist x y : ℝ) ≤ A * ((G.dist (Ψ x) (Ψ y) : ℝ) + B)
  inv : ∀ x, (G.dist x (Ψ (Φ x)) : ℝ) ≤ B
  inv' : ∀ x, (G'.dist x (Φ (Ψ x)) : ℝ) ≤ B

omit [DecidableEq V] in
theorem IsRoughIsomPair.symm' {V' : Type} {G' : WeightedGraph V'} {Φ : V → V'} {Ψ : V' → V}
    {A B : ℝ} (h : G.IsRoughIsomPair G' Φ Ψ A B) : G'.IsRoughIsomPair G Ψ Φ A B :=
  ⟨h.one_le, h.nonneg, h.up', h.low', h.up, h.low, h.inv', h.inv⟩

omit [DecidableEq V] in
theorem IsRoughIsomPair.fiber {V' : Type} [DecidableEq V'] {G' : WeightedGraph V'} {Φ : V → V'} {Ψ : V' → V}
    {A B : ℝ} (h : G.IsRoughIsomPair G' Φ Ψ A B) :
    ∀ x y, Φ x = Φ y → (G.dist x y : ℝ) ≤ A * B + 1 := fun x y hxy => by
  have h1 := h.low x y
  rw [hxy, G'.dist_self'] at h1
  push_cast at h1
  linarith

/-- Proposition 7.10 (the (LB)+(SG) case): ball admissibility transfers along
rough isometries between graphs with the same `d_f`, `d_w`. -/
theorem ballAdmissible_of_roughIsom {V' : Type} [DecidableEq V'] {G' : WeightedGraph V'}
    (hconn : G.Connected) (hconn' : G'.Connected) {ε ε' : ℝ≥0} (hLB : G.DiagLB ε)
    (hLB' : G'.DiagLB ε') {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hSG' : G'.SubGaussian df dw) {Φ : V → V'} {Ψ : V' → V} {A B : ℝ}
    (h : G.IsRoughIsomPair G' Φ Ψ A B) {p α : ℝ} (hp : 1 ≤ p) (hα : 0 ≤ α)
    (hadm : G'.BallAdmissible p α) : G.BallAdmissible p α := by
  have hp0 : 0 < p := by linarith
  have hdf : 0 < df := hSG.1
  have hA := h.one_le
  have hB := h.nonneg
  have hV := G.volGrowth_of_SG hLB hSG
  have hV' := G'.volGrowth_of_SG hLB' hSG'
  obtain ⟨m₀, hm₀, hm⟩ := G.mass_lower_of_SG hLB hSG
  obtain ⟨m₀', hm₀', hm'⟩ := G'.mass_lower_of_SG hLB' hSG'
  have hD : (1 : ℝ) ≤ A * B + 1 := by nlinarith
  have hΦf := h.fiber
  have hΨf := (h.symm').fiber
  obtain ⟨Kt, hKt, htr⟩ :=
    G.Bfun_comp_le G' hdf.le hV hV' hm₀ hm hm₀' hm' Φ hA hB h.up hD hΦf hp0
  obtain ⟨Kt', hKt', htr'⟩ :=
    G'.Bfun_comp_le G hdf.le hV' hV hm₀' hm' hm₀ hm Ψ hA hB h.up' hD hΨf hp0
  obtain ⟨Ke, hKe, hell⟩ := G.ellp_comp_le G' hV hV' hm₀ hm Ψ hD hΨf hm₀' hm' hp0
  have hR0 : (1 : ℝ) ≤ max 1 B := le_max_left _ _
  obtain ⟨Ka, hKa, happ⟩ := G.ellp_sub_comp_le hV hm₀ hm (fun x => Ψ (Φ x)) hR0
    (fun x => (h.inv x).trans (le_max_right _ _)) hp0
  obtain ⟨Kb, hKb, hBl⟩ := G.Bfun_le_ellp hV hp
  obtain ⟨Cσ, hσ⟩ := G.ballAdmissible_sigma hconn hLB hSG hp
  obtain ⟨Cc, hc⟩ := G'.ball_heat_comparison hconn' hLB' hSG' hp
  obtain ⟨Ca, hCa⟩ := hadm
  set K1 : ℝ≥0∞ := Kb * Ka * Cσ * ENNReal.ofReal ((max 1 B) ^ sigma p df) with hK1
  set K2 : ℝ≥0∞ := Kt * Ca * ENNReal.ofReal ((A + B) ^ α) * Cc * Kt' * Cσ *
    ENNReal.ofReal ((A * 1 + B) ^ sigma p df) with hK2
  have hK1t : K1 ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hKb hKa)
    ENNReal.coe_ne_top) ENNReal.ofReal_ne_top
  have hK2t : K2 ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hKt ENNReal.coe_ne_top)
      ENNReal.ofReal_ne_top) ENNReal.coe_ne_top) hKt') ENNReal.coe_ne_top) ENNReal.ofReal_ne_top
  refine ⟨(K1 + K2).toNNReal, fun f hf r hr => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.mpr ⟨hK1t, hK2t⟩)]
  have hgm : MemEllp G'.m p (f ∘ Ψ) :=
    lt_of_le_of_lt (hell f) (ENNReal.mul_ne_top hKe hf.ne).lt_top
  have hsplit : f = (fun x => f x - f (Ψ (Φ x))) + (f ∘ Ψ) ∘ Φ := by
    funext x
    simp only [Pi.add_apply, Function.comp_apply, sub_add_cancel]
  have hX : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (r ^ α) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hr hα)
  have hT1 : G.Bfun p r (fun x => f x - f (Ψ (Φ x))) ≤ K1 * G.gradNorm p f := by
    calc G.Bfun p r (fun x => f x - f (Ψ (Φ x)))
        ≤ Kb * ellpNorm G.m p (fun x => f x - f (Ψ (Φ x))) := hBl _ r hr
      _ ≤ Kb * (Ka * G.Bfun p (max 1 B) f) := mul_le_mul_of_nonneg_left (happ f) zero_le
      _ ≤ Kb * (Ka * (Cσ * ENNReal.ofReal ((max 1 B) ^ sigma p df) * G.gradNorm p f)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hσ f hf _ hR0) zero_le) zero_le
      _ = K1 * G.gradNorm p f := by rw [hK1]; ring
  have hgrad : G'.gradNorm p (f ∘ Ψ) ≤
      Cc * (Kt' * (Cσ * ENNReal.ofReal ((A * 1 + B) ^ sigma p df) * G.gradNorm p f)) := by
    have h1 := (hc (f ∘ Ψ) 1 le_rfl).2
    rw [G'.NH_one hp0] at h1
    simp only [Nat.cast_one, Real.one_rpow] at h1
    calc G'.gradNorm p (f ∘ Ψ) ≤ Cc * G'.Bfun p 1 (f ∘ Ψ) := h1
      _ ≤ Cc * (Kt' * G.Bfun p (A * 1 + B) f) :=
          mul_le_mul_of_nonneg_left (htr' f 1 le_rfl) zero_le
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hσ f hf _ (by linarith)) zero_le) zero_le
  have hT2 : G.Bfun p r ((f ∘ Ψ) ∘ Φ) ≤ K2 * ENNReal.ofReal (r ^ α) * G.gradNorm p f := by
    calc G.Bfun p r ((f ∘ Ψ) ∘ Φ) ≤ Kt * G'.Bfun p (A * r + B) (f ∘ Ψ) := htr (f ∘ Ψ) r hr
      _ ≤ Kt * (Ca * ENNReal.ofReal ((A * r + B) ^ α) * G'.gradNorm p (f ∘ Ψ)) :=
          mul_le_mul_of_nonneg_left (hCa _ hgm _ (by nlinarith)) zero_le
      _ ≤ Kt * (Ca * (ENNReal.ofReal ((A + B) ^ α) * ENNReal.ofReal (r ^ α)) *
            (Cc * (Kt' * (Cσ * ENNReal.ofReal ((A * 1 + B) ^ sigma p df) *
              G.gradNorm p f)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul' (mul_le_mul_of_nonneg_left
            (ofReal_affine_rpow_le (by linarith) hB hr hα) zero_le) hgrad) zero_le
      _ = K2 * ENNReal.ofReal (r ^ α) * G.gradNorm p f := by rw [hK2]; ring
  calc G.Bfun p r f = G.Bfun p r ((fun x => f x - f (Ψ (Φ x))) + (f ∘ Ψ) ∘ Φ) :=
        congrArg (G.Bfun p r) hsplit
    _ ≤ G.Bfun p r (fun x => f x - f (Ψ (Φ x))) + G.Bfun p r ((f ∘ Ψ) ∘ Φ) :=
        G.Bfun_add_le hp r _ _
    _ ≤ K1 * G.gradNorm p f + K2 * ENNReal.ofReal (r ^ α) * G.gradNorm p f := add_le_add hT1 hT2
    _ ≤ K1 * ENNReal.ofReal (r ^ α) * G.gradNorm p f +
          K2 * ENNReal.ofReal (r ^ α) * G.gradNorm p f :=
        add_le_add (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right zero_le hX)
          zero_le) le_rfl
    _ = (K1 + K2) * ENNReal.ofReal (r ^ α) * G.gradNorm p f := by ring

/-- Proposition 7.10: admissible ball exponents coincide. -/
theorem ballAdmissible_roughIsom_iff {V' : Type} [DecidableEq V'] {G' : WeightedGraph V'}
    (hconn : G.Connected) (hconn' : G'.Connected) {ε ε' : ℝ≥0} (hLB : G.DiagLB ε)
    (hLB' : G'.DiagLB ε') {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hSG' : G'.SubGaussian df dw) {Φ : V → V'} {Ψ : V' → V} {A B : ℝ}
    (h : G.IsRoughIsomPair G' Φ Ψ A B) {p α : ℝ} (hp : 1 ≤ p) (hα : 0 ≤ α) :
    G.BallAdmissible p α ↔ G'.BallAdmissible p α :=
  ⟨fun hG => G'.ballAdmissible_of_roughIsom hconn' hconn hLB' hLB hSG' hSG h.symm' hp hα hG,
   fun hG' => G.ballAdmissible_of_roughIsom hconn hconn' hLB hLB' hSG hSG' h hp hα hG'⟩

/-- Proposition 7.10: admissible heat exponents coincide. -/
theorem propP_roughIsom_iff {V' : Type} [DecidableEq V'] {G' : WeightedGraph V'}
    (hconn : G.Connected) (hconn' : G'.Connected) {ε ε' : ℝ≥0} (hLB : G.DiagLB ε)
    (hLB' : G'.DiagLB ε') {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hSG' : G'.SubGaussian df dw) {Φ : V → V'} {Ψ : V' → V} {A B : ℝ}
    (h : G.IsRoughIsomPair G' Φ Ψ A B) {p α : ℝ} (hp : 1 ≤ p) (hα : 0 ≤ α) :
    PropP G.m G.heatK p α ↔ PropP G'.m G'.heatK p α := by
  have hdw0 : 0 < dw := by linarith [hSG.2.1]
  rw [G.critical_comparison hconn hLB hSG hp hα, G'.critical_comparison hconn' hLB' hSG' hp hα]
  exact G.ballAdmissible_roughIsom_iff hconn hconn' hLB hLB' hSG hSG' h hp
    (mul_nonneg hdw0.le hα)

/-- Proposition 7.10: the critical exponents coincide. -/
theorem crit_roughIsom {V' : Type} [DecidableEq V'] {G' : WeightedGraph V'}
    (hconn : G.Connected) (hconn' : G'.Connected) {ε ε' : ℝ≥0} (hLB : G.DiagLB ε)
    (hLB' : G'.DiagLB ε') {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hSG' : G'.SubGaussian df dw) {Φ : V → V'} {Ψ : V' → V} {A B : ℝ}
    (h : G.IsRoughIsomPair G' Φ Ψ A B) {p : ℝ} (hp : 1 ≤ p) :
    G.critB p = G'.critB p ∧ G.critH p = G'.critH p := by
  constructor
  · exact G.critB_congr fun _ ha =>
      G.ballAdmissible_roughIsom_iff hconn hconn' hLB hLB' hSG hSG' h hp ha
  · unfold critH
    congr 1
    ext a
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨ha, hA⟩ => ⟨ha, (G.propP_roughIsom_iff hconn hconn' hLB hLB' hSG hSG'
      h hp ha).mp hA⟩, fun ⟨ha, hA⟩ => ⟨ha, (G.propP_roughIsom_iff hconn hconn' hLB
      hLB' hSG hSG' h hp ha).mpr hA⟩⟩

/-! ### The `(p₀)` case of Proposition 7.10 -/

omit [DecidableEq V] in
theorem eq_or_adj_of_dist_le_one (hconn : G.Connected) {x y : V} (h : (G.dist x y : ℝ) ≤ 1) :
    x = y ∨ G.toSimpleGraph.Adj x y := by
  have h' : G.dist x y ≤ 1 := by exact_mod_cast h
  rcases (by omega : G.dist x y = 0 ∨ G.dist x y = 1) with h0 | h1
  · exact Or.inl ((hconn.preconnected x y).dist_eq_zero_iff.mp h0)
  · exact Or.inr (SimpleGraph.dist_eq_one_iff_adj.mp h1)

omit [DecidableEq V] in
theorem edgeLB_mass {ε : ℝ≥0} (hE : G.EdgeLB ε) {x y : V} (h : G.toSimpleGraph.Adj x y) :
    ε * G.m y ≤ G.c x y := by
  have h1 := hE.2 y x h.symm
  rw [trans, le_div_iff₀ (G.m_pos y)] at h1
  rw [G.symm x y]
  exact h1

/-- Remark 3.4: under `(p₀)` and `(V_{d_f})`, `inf m > 0`. -/
theorem mass_lower_of_edgeLB (hconn : G.Connected) {ε : ℝ≥0} (hE : G.EdgeLB ε) {df : ℝ}
    (hV : G.VolGrowth df) : ∃ m₀ : ℝ≥0, 0 < m₀ ∧ ∀ x, m₀ ≤ G.m x := by
  obtain ⟨cV, CV, hcV, hVol⟩ := hV
  refine ⟨cV * ε / (ε + 1), div_pos (mul_pos hcV hE.1) (by positivity), fun x => ?_⟩
  have hkey : (ε : ℝ≥0∞) * G.Vol x 1 ≤ (ε : ℝ≥0∞) * G.m x + G.m x := by
    rw [G.Vol_eq_tsum, ← ENNReal.tsum_mul_left]
    calc ∑' y, (ε : ℝ≥0∞) * (if (G.dist x y : ℝ) ≤ 1 then (G.m y : ℝ≥0∞) else 0)
        ≤ ∑' y, ((ε : ℝ≥0∞) * (if y = x then (G.m x : ℝ≥0∞) else 0) +
            (G.m x : ℝ≥0∞) * (G.trans x y : ℝ≥0∞)) := by
          refine tsum_le_tsum fun y => ?_
          split_ifs with hd hyx
          · subst hyx
            exact le_self_add
          · rcases G.eq_or_adj_of_dist_le_one hconn hd with hxy | hadj
            · exact absurd hxy.symm hyx
            · rw [mul_zero, zero_add]
              have h1 := G.edgeLB_mass hE hadj
              have h2 : G.m x * G.trans x y = G.c x y := by
                unfold trans
                rw [mul_comm]
                exact div_mul_cancel₀ _ (G.m_pos x).ne'
              rw [← h2] at h1
              have h1' := ENNReal.coe_le_coe.mpr h1
              push_cast at h1'
              exact h1'
          · simp
          · simp
      _ = (ε : ℝ≥0∞) * G.m x + G.m x := by
          rw [tsum_add, ENNReal.tsum_mul_left, tsum_ite_eq, ENNReal.tsum_mul_left,
            G.tsum_trans, mul_one]
  have hlow : (cV : ℝ≥0∞) ≤ G.Vol x 1 := by
    have := (hVol x 1 le_rfl).1
    rwa [Real.one_rpow, ENNReal.ofReal_one, mul_one] at this
  have h3 : ((ε * cV : ℝ≥0) : ℝ≥0∞) ≤ (((ε + 1) * G.m x : ℝ≥0) : ℝ≥0∞) := by
    push_cast
    calc (ε : ℝ≥0∞) * cV ≤ ε * G.Vol x 1 := mul_le_mul_of_nonneg_left hlow zero_le
      _ ≤ ε * G.m x + G.m x := hkey
      _ = (ε + 1) * G.m x := by ring
  have h4 : ε * cV ≤ (ε + 1) * G.m x := ENNReal.coe_le_coe.mp h3
  rw [div_le_iff₀ (by positivity)]
  calc cV * ε = ε * cV := mul_comm _ _
    _ ≤ (ε + 1) * G.m x := h4
    _ = G.m x * (ε + 1) := mul_comm _ _

omit [DecidableEq V] in
/-- Under `(p₀)`: `ℬ_{p,1}(f) ≤ C ‖∇_p f‖_p`. -/
theorem Bfun_one_le_gradNorm (hconn : G.Connected) {ε : ℝ≥0} (hE : G.EdgeLB ε) {p : ℝ}
    (hp : 0 < p) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, G.Bfun p 1 f ≤ C * G.gradNorm p f := by
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hE.1.ne'
  have hK₀t : (ε : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hε0
  refine ⟨((ε : ℝ≥0∞)⁻¹) ^ (1 / p), ENNReal.rpow_ne_top_of_nonneg (by positivity) hK₀t,
    fun f => ?_⟩
  have hpow : G.Bfun p 1 f ^ p ≤ (ε : ℝ≥0∞)⁻¹ * G.gradNorm p f ^ p := by
    rw [G.Bfun_rpow p 1 hp, gradNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
      ENNReal.rpow_one, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x => ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun y => ?_
    have hmV : (G.m x : ℝ≥0∞) / G.Vol x 1 ≤ 1 :=
      ENNReal.div_le_of_le_mul (by rw [one_mul]; exact G.m_le_Vol x zero_le_one)
    split_ifs with hd
    · rcases G.eq_or_adj_of_dist_le_one hconn hd with hxy | hadj
      · subst hxy
        simp [ENNReal.zero_rpow_of_pos hp]
      · have hmy : (G.m y : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ * G.c x y := by
          rw [← ENNReal.div_eq_inv_mul,
            ENNReal.le_div_iff_mul_le (Or.inl hε0) (Or.inl ENNReal.coe_ne_top), mul_comm]
          exact_mod_cast G.edgeLB_mass hE hadj
        calc (G.m x : ℝ≥0∞) / G.Vol x 1 * (ENNReal.ofReal |f x - f y| ^ p * G.m y)
            ≤ 1 * (ENNReal.ofReal |f x - f y| ^ p * ((ε : ℝ≥0∞)⁻¹ * G.c x y)) :=
              mul_le_mul' hmV (mul_le_mul_of_nonneg_left hmy zero_le)
          _ = (ε : ℝ≥0∞)⁻¹ * ((G.c x y : ℝ≥0∞) * ENNReal.ofReal |f x - f y| ^ p) := by ring
    · simp
  calc G.Bfun p 1 f = (G.Bfun p 1 f ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    _ ≤ ((ε : ℝ≥0∞)⁻¹ * G.gradNorm p f ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hpow (by positivity)
    _ = ((ε : ℝ≥0∞)⁻¹) ^ (1 / p) * G.gradNorm p f := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- Under `inf m > 0` and `(V_{d_f})`: `‖∇_p g‖_p ≤ C ℬ_{p,1}(g)`. -/
theorem gradNorm_le_Bfun_one {df : ℝ} (hV : G.VolGrowth df) {m₀ : ℝ≥0} (hm₀ : 0 < m₀)
    (hm : ∀ x, m₀ ≤ G.m x) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : V → ℝ, G.gradNorm p g ≤ C * G.Bfun p 1 g := by
  obtain ⟨cV, CV, hcV, hVol⟩ := hV
  have hm0 : (m₀ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm₀.ne'
  set K₀ : ℝ≥0∞ := (CV : ℝ≥0∞) * (m₀ : ℝ≥0∞)⁻¹ with hK₀
  have hK₀t : K₀ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.inv_ne_top.mpr hm0)
  refine ⟨K₀ ^ (1 / p), ENNReal.rpow_ne_top_of_nonneg (by positivity) hK₀t, fun g => ?_⟩
  have hV1 : ∀ x, G.Vol x 1 ≤ CV := fun x => by
    have h2 := (hVol x 1 le_rfl).2
    rwa [Real.one_rpow, ENNReal.ofReal_one, mul_one] at h2
  have hV0 : ∀ x, G.Vol x 1 ≠ 0 := fun x =>
    (lt_of_lt_of_le (by exact_mod_cast G.m_pos x) (G.m_le_Vol x zero_le_one)).ne'
  have hVt : ∀ x, G.Vol x 1 ≠ ⊤ := fun x => ne_top_of_le_ne_top ENNReal.coe_ne_top (hV1 x)
  have hpow : G.gradNorm p g ^ p ≤ K₀ * G.Bfun p 1 g ^ p := by
    rw [gradNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
      G.Bfun_rpow p 1 hp, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x => ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun y => ?_
    by_cases hc : G.c x y = 0
    · rw [hc]
      simp
    · have hd : (G.dist x y : ℝ) ≤ 1 := by exact_mod_cast G.dist_le_one_of_c_ne_zero hc
      rw [ite_eq_left hd]
      have hcm : (G.c x y : ℝ≥0∞) ≤ G.m x := by
        have hy : y ∈ G.nbr x := by
          by_contra hy
          exact hc (G.c_eq_zero x y hy)
        have := Finset.single_le_sum (f := fun z => G.c x z) (fun z _ => zero_le) hy
        exact ENNReal.coe_le_coe.mpr this
      have h2 : (1 : ℝ≥0∞) ≤ (G.m y : ℝ≥0∞) / m₀ := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hm0) (Or.inl ENNReal.coe_ne_top), one_mul]
        exact_mod_cast hm y
      have hmx : (G.m x : ℝ≥0∞) ≤ K₀ * ((G.m x : ℝ≥0∞) / G.Vol x 1 * G.m y) := by
        calc (G.m x : ℝ≥0∞) = (G.m x : ℝ≥0∞) / G.Vol x 1 * G.Vol x 1 :=
              (ENNReal.div_mul_cancel (hV0 x) (hVt x)).symm
          _ ≤ (G.m x : ℝ≥0∞) / G.Vol x 1 * CV := mul_le_mul_of_nonneg_left (hV1 x) zero_le
          _ ≤ (G.m x : ℝ≥0∞) / G.Vol x 1 * CV * ((G.m y : ℝ≥0∞) / m₀) :=
              le_mul_of_one_le_right zero_le h2
          _ = _ := by
              simp only [div_eq_mul_inv, hK₀]
              ring
      calc (G.c x y : ℝ≥0∞) * ENNReal.ofReal |g x - g y| ^ p
          ≤ K₀ * ((G.m x : ℝ≥0∞) / G.Vol x 1 * G.m y) * ENNReal.ofReal |g x - g y| ^ p :=
            mul_le_mul_of_nonneg_right (hcm.trans hmx) zero_le
        _ = K₀ * ((G.m x : ℝ≥0∞) / G.Vol x 1 * (ENNReal.ofReal |g x - g y| ^ p * G.m y)) := by
            ring
  calc G.gradNorm p g = (G.gradNorm p g ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    _ ≤ (K₀ * G.Bfun p 1 g ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hpow (by positivity)
    _ = K₀ ^ (1 / p) * G.Bfun p 1 g := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- Under `(p₀)` and `(V_{d_f})` (Theorem D at `s = 1`): `ℬ_{p,R}(f) ≤ C_R ‖∇_p f‖_p`. -/
theorem Bfun_fixed_of_edgeLB (hconn : G.Connected) {ε : ℝ≥0} (hE : G.EdgeLB ε) {df : ℝ}
    (hdf : 0 < df) (hV : G.VolGrowth df) {p : ℝ} (hp : 1 ≤ p) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, MemEllp G.m p f → G.Bfun p R f ≤ C * G.gradNorm p f := by
  obtain ⟨Cw, hCw⟩ := G.ball_weakMonotone hconn hdf (G.mass_lower_of_edgeLB hconn hE hV) hV hp
  obtain ⟨Ce, hCe, hBe⟩ := G.Bfun_one_le_gradNorm hconn hE (by linarith : (0 : ℝ) < p)
  refine ⟨Cw * ENNReal.ofReal (R ^ sigma p df) * Ce, ENNReal.mul_ne_top (ENNReal.mul_ne_top
    ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hCe, fun f hf => ?_⟩
  have h := hCw f hf R 1 le_rfl hR
  rw [Real.one_rpow, ENNReal.ofReal_one, one_mul] at h
  calc G.Bfun p R f ≤ Cw * ENNReal.ofReal (R ^ sigma p df) * G.Bfun p 1 f := h
    _ ≤ Cw * ENNReal.ofReal (R ^ sigma p df) * (Ce * G.gradNorm p f) :=
        mul_le_mul_of_nonneg_left (hBe f) zero_le
    _ = _ := by ring

/-- The core of Proposition 7.10: `inf m > 0`, `(V_{d_f})` on both graphs and a
fixed-scale bound `ℬ_{p,R} ≲_R ‖∇_p ·‖_p` on `G` transfer ball admissibility from `G'` to `G`. -/
theorem ballAdmissible_of_roughIsom_core {V' : Type} [DecidableEq V'] {G' : WeightedGraph V'}
    {df : ℝ} (hdf : 0 ≤ df) (hV : G.VolGrowth df) (hV' : G'.VolGrowth df)
    {m₀ : ℝ≥0} (hm₀ : 0 < m₀) (hm : ∀ x, m₀ ≤ G.m x) {m₀' : ℝ≥0} (hm₀' : 0 < m₀')
    (hm' : ∀ x, m₀' ≤ G'.m x) {p : ℝ} (hp : 1 ≤ p)
    (hfix : ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ f : V → ℝ, MemEllp G.m p f → G.Bfun p R f ≤ C * G.gradNorm p f)
    {Φ : V → V'} {Ψ : V' → V} {A B : ℝ} (h : G.IsRoughIsomPair G' Φ Ψ A B) {α : ℝ}
    (hα : 0 ≤ α) (hadm : G'.BallAdmissible p α) : G.BallAdmissible p α := by
  have hp0 : 0 < p := by linarith
  have hA := h.one_le
  have hB := h.nonneg
  have hD : (1 : ℝ) ≤ A * B + 1 := by nlinarith
  have hΦf := h.fiber
  have hΨf := (h.symm').fiber
  obtain ⟨Kt, hKt, htr⟩ :=
    G.Bfun_comp_le G' hdf hV hV' hm₀ hm hm₀' hm' Φ hA hB h.up hD hΦf hp0
  obtain ⟨Kt', hKt', htr'⟩ :=
    G'.Bfun_comp_le G hdf hV' hV hm₀' hm' hm₀ hm Ψ hA hB h.up' hD hΨf hp0
  obtain ⟨Ke, hKe, hell⟩ := G.ellp_comp_le G' hV hV' hm₀ hm Ψ hD hΨf hm₀' hm' hp0
  have hR0 : (1 : ℝ) ≤ max 1 B := le_max_left _ _
  obtain ⟨Ka, hKa, happ⟩ := G.ellp_sub_comp_le hV hm₀ hm (fun x => Ψ (Φ x)) hR0
    (fun x => (h.inv x).trans (le_max_right _ _)) hp0
  obtain ⟨Kb, hKb, hBl⟩ := G.Bfun_le_ellp hV hp
  obtain ⟨C1, hC1t, hC1⟩ := hfix (max 1 B) hR0
  obtain ⟨C2, hC2t, hC2⟩ := hfix (A * 1 + B) (by linarith)
  obtain ⟨Cg, hCgt, hCg⟩ := G'.gradNorm_le_Bfun_one hV' hm₀' hm' hp0
  obtain ⟨Ca, hCa⟩ := hadm
  set K1 : ℝ≥0∞ := Kb * Ka * C1 with hK1
  set K2 : ℝ≥0∞ := Kt * Ca * ENNReal.ofReal ((A + B) ^ α) * Cg * Kt' * C2 with hK2
  have hK1t : K1 ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hKb hKa) hC1t
  have hK2t : K2 ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hKt ENNReal.coe_ne_top) ENNReal.ofReal_ne_top)
      hCgt) hKt') hC2t
  refine ⟨(K1 + K2).toNNReal, fun f hf r hr => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.mpr ⟨hK1t, hK2t⟩)]
  have hgm : MemEllp G'.m p (f ∘ Ψ) :=
    lt_of_le_of_lt (hell f) (ENNReal.mul_ne_top hKe hf.ne).lt_top
  have hsplit : f = (fun x => f x - f (Ψ (Φ x))) + (f ∘ Ψ) ∘ Φ := by
    funext x
    simp only [Pi.add_apply, Function.comp_apply, sub_add_cancel]
  have hX : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (r ^ α) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hr hα)
  have hT1 : G.Bfun p r (fun x => f x - f (Ψ (Φ x))) ≤ K1 * G.gradNorm p f := by
    calc G.Bfun p r (fun x => f x - f (Ψ (Φ x)))
        ≤ Kb * ellpNorm G.m p (fun x => f x - f (Ψ (Φ x))) := hBl _ r hr
      _ ≤ Kb * (Ka * G.Bfun p (max 1 B) f) := mul_le_mul_of_nonneg_left (happ f) zero_le
      _ ≤ Kb * (Ka * (C1 * G.gradNorm p f)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC1 f hf) zero_le) zero_le
      _ = K1 * G.gradNorm p f := by rw [hK1]; ring
  have hgrad : G'.gradNorm p (f ∘ Ψ) ≤ Cg * (Kt' * (C2 * G.gradNorm p f)) := by
    calc G'.gradNorm p (f ∘ Ψ) ≤ Cg * G'.Bfun p 1 (f ∘ Ψ) := hCg _
      _ ≤ Cg * (Kt' * G.Bfun p (A * 1 + B) f) :=
          mul_le_mul_of_nonneg_left (htr' f 1 le_rfl) zero_le
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC2 f hf) zero_le) zero_le
  have hT2 : G.Bfun p r ((f ∘ Ψ) ∘ Φ) ≤ K2 * ENNReal.ofReal (r ^ α) * G.gradNorm p f := by
    calc G.Bfun p r ((f ∘ Ψ) ∘ Φ) ≤ Kt * G'.Bfun p (A * r + B) (f ∘ Ψ) := htr (f ∘ Ψ) r hr
      _ ≤ Kt * (Ca * ENNReal.ofReal ((A * r + B) ^ α) * G'.gradNorm p (f ∘ Ψ)) :=
          mul_le_mul_of_nonneg_left (hCa _ hgm _ (by nlinarith)) zero_le
      _ ≤ Kt * (Ca * (ENNReal.ofReal ((A + B) ^ α) * ENNReal.ofReal (r ^ α)) *
            (Cg * (Kt' * (C2 * G.gradNorm p f)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul' (mul_le_mul_of_nonneg_left
            (ofReal_affine_rpow_le (by linarith) hB hr hα) zero_le) hgrad) zero_le
      _ = K2 * ENNReal.ofReal (r ^ α) * G.gradNorm p f := by rw [hK2]; ring
  calc G.Bfun p r f = G.Bfun p r ((fun x => f x - f (Ψ (Φ x))) + (f ∘ Ψ) ∘ Φ) :=
        congrArg (G.Bfun p r) hsplit
    _ ≤ G.Bfun p r (fun x => f x - f (Ψ (Φ x))) + G.Bfun p r ((f ∘ Ψ) ∘ Φ) :=
        G.Bfun_add_le hp r _ _
    _ ≤ K1 * G.gradNorm p f + K2 * ENNReal.ofReal (r ^ α) * G.gradNorm p f := add_le_add hT1 hT2
    _ ≤ K1 * ENNReal.ofReal (r ^ α) * G.gradNorm p f +
          K2 * ENNReal.ofReal (r ^ α) * G.gradNorm p f :=
        add_le_add (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right zero_le hX)
          zero_le) le_rfl
    _ = (K1 + K2) * ENNReal.ofReal (r ^ α) * G.gradNorm p f := by ring

/-- Theorem 7.5, upper half of `eq:critical-ball-bounds`: under (p₀) and
(V_{d_f}), `σ_p = 1 + (d_f - 1)/p` is admissible for the ball averaged functionals (Theorem D at
`s = 1` and `ℬ_{p,1} ≲ ‖∇_p ·‖_p`). -/
theorem ballAdmissible_sigma_of_edgeLB (hconn : G.Connected) {ε : ℝ≥0} (hE : G.EdgeLB ε)
    {df : ℝ} (hdf : 0 < df) (hV : G.VolGrowth df) {p : ℝ} (hp : 1 ≤ p) :
    G.BallAdmissible p (sigma p df) := by
  obtain ⟨Cw, hCw⟩ := G.ball_weakMonotone hconn hdf (G.mass_lower_of_edgeLB hconn hE hV) hV hp
  obtain ⟨Ce, hCe, hBe⟩ := G.Bfun_one_le_gradNorm hconn hE (by linarith : (0 : ℝ) < p)
  refine ⟨((Cw : ℝ≥0∞) * Ce).toNNReal, fun f hf r hr => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.coe_ne_top hCe)]
  have h := hCw f hf r 1 le_rfl hr
  rw [Real.one_rpow, ENNReal.ofReal_one, one_mul] at h
  calc G.Bfun p r f ≤ Cw * ENNReal.ofReal (r ^ sigma p df) * G.Bfun p 1 f := h
    _ ≤ Cw * ENNReal.ofReal (r ^ sigma p df) * (Ce * G.gradNorm p f) :=
        mul_le_mul_of_nonneg_left (hBe f) zero_le
    _ = (Cw : ℝ≥0∞) * Ce * ENNReal.ofReal (r ^ sigma p df) * G.gradNorm p f := by ring

/-- `eq:critical-ball-bounds`: under (p₀) and (V_{d_f}), `1 ≤ α_p^B ≤ σ_p`. -/
theorem critB_bounds_of_edgeLB [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0} (hE : G.EdgeLB ε)
    {df : ℝ} (hdf : 0 < df) (hV : G.VolGrowth df) {p : ℝ} (hp : 1 ≤ p) :
    1 ≤ G.critB p ∧ G.critB p ≤ sigma p df := by
  have hσ := G.ballAdmissible_sigma_of_edgeLB hconn hE hdf hV hp
  have hσ0 : 0 ≤ sigma p df := sigma_nonneg hp hdf
  refine ⟨G.le_critB fun b _ hb => ?_, G.critB_le hσ0 hσ⟩
  simpa using EReal.coe_le_coe (G.one_le_of_ballAdmissible hconn hdf hV hp hb)

/-- Proposition 7.10, the `(p₀)` case: if `G`, `G'` satisfy `(p₀)` and
`(V_{d_f})` with the same `d_f`, rough isometries preserve ball admissibility. -/
theorem ballAdmissible_roughIsom_iff_edge {V' : Type} [DecidableEq V'] {G' : WeightedGraph V'}
    (hconn : G.Connected) (hconn' : G'.Connected) {ε ε' : ℝ≥0} (hE : G.EdgeLB ε)
    (hE' : G'.EdgeLB ε') {df : ℝ} (hdf : 0 < df) (hV : G.VolGrowth df) (hV' : G'.VolGrowth df)
    {Φ : V → V'} {Ψ : V' → V} {A B : ℝ} (h : G.IsRoughIsomPair G' Φ Ψ A B) {p α : ℝ}
    (hp : 1 ≤ p) (hα : 0 ≤ α) : G.BallAdmissible p α ↔ G'.BallAdmissible p α := by
  obtain ⟨m₀, hm₀, hm⟩ := G.mass_lower_of_edgeLB hconn hE hV
  obtain ⟨m₀', hm₀', hm'⟩ := G'.mass_lower_of_edgeLB hconn' hE' hV'
  exact ⟨fun hG => G'.ballAdmissible_of_roughIsom_core hdf.le hV' hV hm₀' hm' hm₀ hm hp
      (fun R hR => G'.Bfun_fixed_of_edgeLB hconn' hE' hdf hV' hp hR) h.symm' hα hG,
    fun hG' => G.ballAdmissible_of_roughIsom_core hdf.le hV hV' hm₀ hm hm₀' hm' hp
      (fun R hR => G.Bfun_fixed_of_edgeLB hconn hE hdf hV hp hR) h hα hG'⟩

/-- Proposition 7.10, the `(p₀)` case: `α_p^B(G) = α_p^B(G')`. -/
theorem critB_roughIsom_edge {V' : Type} [DecidableEq V'] {G' : WeightedGraph V'}
    (hconn : G.Connected) (hconn' : G'.Connected) {ε ε' : ℝ≥0} (hE : G.EdgeLB ε)
    (hE' : G'.EdgeLB ε') {df : ℝ} (hdf : 0 < df) (hV : G.VolGrowth df) (hV' : G'.VolGrowth df)
    {Φ : V → V'} {Ψ : V' → V} {A B : ℝ} (h : G.IsRoughIsomPair G' Φ Ψ A B) {p : ℝ}
    (hp : 1 ≤ p) : G.critB p = G'.critB p :=
  G.critB_congr fun _ ha =>
    G.ballAdmissible_roughIsom_iff_edge hconn hconn' hE hE' hdf hV hV' h hp ha

/-- Heat kernel weak monotonicity `(WM_{p,α})` gives the two-scale ball inequality
`s^{d_w α} ℬ_{p,r}(f) ≤ C r^{d_w α} ℬ_{p,s}(f)` for real `r ≥ s ≥ 1`, under (LB) and (SG)
(the argument in the proof of Theorem 8.1, with `n = ⌈r^{d_w}⌉`, `k = ⌊s^{d_w}⌋`). -/
theorem ball_twoScale_of_heatWM (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) {p α : ℝ} (hp : 1 ≤ p) (hα : 0 ≤ α)
    (hW : WeakMonotone G.m G.heatK p α) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, MemEllp G.m p f → ∀ r s : ℝ, 1 ≤ s → s ≤ r →
      ENNReal.ofReal (s ^ (dw * α)) * G.Bfun p r f ≤
        C * ENNReal.ofReal (r ^ (dw * α)) * G.Bfun p s f := by
  have hp0 : 0 < p := by linarith
  have hdw : 2 ≤ dw := hSG.2.1
  have hdw0 : 0 < dw := by linarith
  obtain ⟨Cc, hc⟩ := G.ball_heat_comparison hconn hLB hSG hp
  obtain ⟨Cb, hCb⟩ := G.Bfun_le_Bfun (G.volGrowth_of_SG hLB hSG) hp0
  obtain ⟨Cw, hCw⟩ := hW
  set K : ℝ≥0∞ := ENNReal.ofReal (2 ^ α) * Cb * Cc * Cw * ENNReal.ofReal (2 ^ α) * Cc * Cb with hK
  have hKt : K ≠ ⊤ := by
    rw [hK]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)
        ENNReal.coe_ne_top) ENNReal.coe_ne_top) ENNReal.ofReal_ne_top) ENNReal.coe_ne_top)
      ENNReal.coe_ne_top
  refine ⟨K, hKt, fun f hf r s hs hsr => ?_⟩
  have hr : 1 ≤ r := hs.trans hsr
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have h2le : (2 : ℝ) ^ (1 / dw) ≤ 2 :=
    calc (2 : ℝ) ^ (1 / dw) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one hdw0]; linarith)
      _ = 2 := Real.rpow_one 2
  -- the large time `n`
  set n := ⌈r ^ dw⌉₊ with hn
  have hrdw : 1 ≤ r ^ dw := Real.one_le_rpow hr hdw0.le
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by
    rw [hn]; exact (Nat.ceil_pos.mpr (by linarith)).ne')
  have hn_ge : r ^ dw ≤ n := Nat.le_ceil _
  have hn_le : (n : ℝ) ≤ 2 * r ^ dw := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ r ^ dw)
    rw [← hn] at this
    linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hρ1 : r ≤ (n : ℝ) ^ (1 / dw) := by
    calc r = (r ^ dw) ^ (1 / dw) := by
          rw [← Real.rpow_mul hr0.le, mul_one_div_cancel hdw0.ne', Real.rpow_one]
      _ ≤ (n : ℝ) ^ (1 / dw) := Real.rpow_le_rpow (by positivity) hn_ge (by positivity)
  have hρ2 : (n : ℝ) ^ (1 / dw) ≤ 2 * r := by
    calc (n : ℝ) ^ (1 / dw) ≤ (2 * r ^ dw) ^ (1 / dw) :=
          Real.rpow_le_rpow hn0.le hn_le (by positivity)
      _ = 2 ^ (1 / dw) * r := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hr0.le,
            mul_one_div_cancel hdw0.ne', Real.rpow_one]
      _ ≤ 2 * r := by gcongr
  have hnα : (n : ℝ≥0∞) ^ α ≤ ENNReal.ofReal (2 ^ α) * ENNReal.ofReal (r ^ (dw * α)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) hα]
    apply ENNReal.ofReal_le_ofReal
    calc (n : ℝ) ^ α ≤ (2 * r ^ dw) ^ α := Real.rpow_le_rpow hn0.le hn_le hα
      _ = 2 ^ α * r ^ (dw * α) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hr0.le]
  -- the small time `k`
  set k := ⌊s ^ dw⌋₊ with hk
  have hsdw : 1 ≤ s ^ dw := Real.one_le_rpow hs hdw0.le
  have hk1 : 1 ≤ k := by
    rw [hk]
    exact Nat.le_floor (by exact_mod_cast hsdw)
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk_le : (k : ℝ) ≤ s ^ dw := Nat.floor_le (by linarith)
  have hk_ge : s ^ dw ≤ 2 * k := by
    have := Nat.lt_floor_add_one (s ^ dw)
    rw [← hk] at this
    linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hkn : k ≤ n := by
    have : (k : ℝ) ≤ n :=
      calc (k : ℝ) ≤ s ^ dw := hk_le
        _ ≤ r ^ dw := Real.rpow_le_rpow hs0.le hsr hdw0.le
        _ ≤ n := hn_ge
    exact_mod_cast this
  have hκ1 : (k : ℝ) ^ (1 / dw) ≤ s := by
    calc (k : ℝ) ^ (1 / dw) ≤ (s ^ dw) ^ (1 / dw) :=
          Real.rpow_le_rpow hk0.le hk_le (by positivity)
      _ = s := by rw [← Real.rpow_mul hs0.le, mul_one_div_cancel hdw0.ne', Real.rpow_one]
  have hκ2 : s ≤ 2 * (k : ℝ) ^ (1 / dw) := by
    calc s = (s ^ dw) ^ (1 / dw) := by
          rw [← Real.rpow_mul hs0.le, mul_one_div_cancel hdw0.ne', Real.rpow_one]
      _ ≤ (2 * (k : ℝ)) ^ (1 / dw) := Real.rpow_le_rpow (by positivity) hk_ge (by positivity)
      _ = 2 ^ (1 / dw) * (k : ℝ) ^ (1 / dw) := Real.mul_rpow (by norm_num) hk0.le
      _ ≤ 2 * (k : ℝ) ^ (1 / dw) := by gcongr
  have hκ0 : 1 ≤ (k : ℝ) ^ (1 / dw) := Real.one_le_rpow hk1' (by positivity)
  have hsk : ENNReal.ofReal (s ^ (dw * α)) ≤ ENNReal.ofReal (2 ^ α) * (k : ℝ≥0∞) ^ α := by
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg k) hα,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc s ^ (dw * α) = (s ^ dw) ^ α := Real.rpow_mul hs0.le _ _
      _ ≤ (2 * (k : ℝ)) ^ α := Real.rpow_le_rpow (by positivity) hk_ge hα
      _ = 2 ^ α * (k : ℝ) ^ α := Real.mul_rpow (by norm_num) hk0.le
  have hBr : G.Bfun p r f ≤ Cb * (Cc * G.NH p n f) :=
    (hCb f r _ hr hρ1 hρ2).trans (mul_le_mul_of_nonneg_left (hc f n hn1).1 zero_le)
  have hNk : G.NH p k f ≤ Cc * (Cb * G.Bfun p s f) :=
    (hc f k hk1).2.trans (mul_le_mul_of_nonneg_left (hCb f _ s hκ0 hκ1 hκ2) zero_le)
  have hWM : (k : ℝ≥0∞) ^ α * G.NH p n f ≤ Cw * (n : ℝ≥0∞) ^ α * G.NH p k f :=
    hCw f hf n k hk1 hkn
  calc ENNReal.ofReal (s ^ (dw * α)) * G.Bfun p r f
      ≤ ENNReal.ofReal (2 ^ α) * (k : ℝ≥0∞) ^ α * (Cb * (Cc * G.NH p n f)) :=
        mul_le_mul' hsk hBr
    _ = ENNReal.ofReal (2 ^ α) * Cb * Cc * ((k : ℝ≥0∞) ^ α * G.NH p n f) := by ring
    _ ≤ ENNReal.ofReal (2 ^ α) * Cb * Cc * (Cw * (ENNReal.ofReal (2 ^ α) *
          ENNReal.ofReal (r ^ (dw * α))) * (Cc * (Cb * G.Bfun p s f))) :=
        mul_le_mul_of_nonneg_left (hWM.trans (mul_le_mul' (mul_le_mul_of_nonneg_left hnα
          zero_le) hNk)) zero_le
    _ = K * ENNReal.ofReal (r ^ (dw * α)) * G.Bfun p s f := by rw [hK]; ring

/-- Theorem 8.1, first display, in the abstract Gaussian setting: under (LB),
`(SG_{D,2})` and `(wBE(1))`, `r^{-1} ℬ_{p,r}(f) ≤ C s^{-1} ℬ_{p,s}(f)` for `r ≥ s ≥ 1`. -/
theorem gaussian_ball_twoScale [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {D : ℝ} (hSG : G.SubGaussian D 2) (hwBE : G.WeakBE 2 1) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ, MemEllp G.m p f → ∀ r s : ℝ, 1 ≤ s → s ≤ r →
      ENNReal.ofReal s * G.Bfun p r f ≤ C * ENNReal.ofReal r * G.Bfun p s f := by
  obtain ⟨C, hCt, hC⟩ := G.ball_twoScale_of_heatWM hconn hLB hSG hp (by norm_num)
    (G.gaussian_WM hconn hLB hSG hwBE hp).1
  refine ⟨C, hCt, fun f hf r s hs hsr => ?_⟩
  have h := hC f hf r s hs hsr
  rwa [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at h

end RoughIsom

end WeightedGraph
end WeakMono
