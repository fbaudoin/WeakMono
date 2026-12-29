import WeakMono.Basic.TensorProduct

/-!
# Local Poincaré inequalities

The remark after Corollary 7.6: a local Poincaré inequality with matching cutoffs gives the ball
critical exponent.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

namespace WeightedGraph

section Poincare

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- Local Poincaré inequality `eq:critical-local-Poincare`, in the (weaker) form with an
arbitrary constant `a` in place of the ball mean `f_B`:
`∑_{z ∈ B(w,r)} |f(z) - a|^p m(z) ≤ C r^{pσ} ∑_{z ∈ B(w,Ar)} |∇_p f(z)|^p m(z)`. -/
def LocalPoincare (p σ A : ℝ) : Prop :=
  ∃ CP : ℝ, 0 ≤ CP ∧ ∀ (f : V → ℝ) (w : V) (r : ℝ), 1 ≤ r → ∃ a : ℝ,
    ∑' z, (if (G.dist w z : ℝ) ≤ r then ENNReal.ofReal |f z - a| ^ p * (G.m z : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (CP * r ^ (p * σ)) * ∑' z, (if (G.dist w z : ℝ) ≤ A * r then
        ∑' y, (G.c z y : ℝ≥0∞) * ENNReal.ofReal |f z - f y| ^ p else 0)

theorem ite_eq_ind_mul (P : Prop) [Decidable P] (X : ℝ≥0∞) :
    (if P then X else 0) = (if P then 1 else 0) * X := by
  split_ifs <;> simp

theorem rpow_sub_le_two {p : ℝ} (hp : 1 ≤ p) (s t a : ℝ) :
    ENNReal.ofReal |s - t| ^ p ≤
      2 ^ (p - 1) * (ENNReal.ofReal |s - a| ^ p + ENNReal.ofReal |t - a| ^ p) := by
  have hp0 : 0 < p := by linarith
  have h1 : |s - t| ≤ |s - a| + |t - a| := by
    calc |s - t| = |(s - a) + (a - t)| := by congr 1; ring
      _ ≤ |s - a| + |a - t| := abs_add_le _ _
      _ = |s - a| + |t - a| := by rw [abs_sub_comm a t]
  calc ENNReal.ofReal |s - t| ^ p ≤ (ENNReal.ofReal |s - a| + ENNReal.ofReal |t - a|) ^ p := by
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h1) hp0.le
    _ ≤ 2 ^ (p - 1) * (ENNReal.ofReal |s - a| ^ p + ENNReal.ofReal |t - a| ^ p) :=
        ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp

omit [DecidableEq V] in
/-- Proposition 7.4, direct half: under (V_{d_f}), a local Poincaré inequality
with exponent `σ` makes `σ` admissible for the ball averaged functionals. The maximal-net
covering of the paper is replaced by averaging over the centre `w ∈ B(x,r)`. -/
theorem ballAdmissible_of_poincare (hconn : G.Connected) {df : ℝ} (hdf : 0 < df)
    (hV : G.VolGrowth df) {p σ A : ℝ} (hp : 1 ≤ p) (hA : 1 ≤ A) (hP : G.LocalPoincare p σ A) :
    G.BallAdmissible p σ := by
  have hp0 : 0 < p := by linarith
  obtain ⟨cV, CV, hcV, hVol⟩ := hV
  obtain ⟨CP, hCP0, hCP⟩ := hP
  have hcV' : (0 : ℝ) < cV := by exact_mod_cast hcV
  set K : ℝ := (2 : ℝ) ^ p * ((CV : ℝ) / cV) * (CP * 2 ^ (p * σ)) * (CV * (2 * A) ^ df) / cV
    with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨(K ^ (1 / p)).toNNReal, fun f hf r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  choose a ha using fun w => hCP f w (2 * r) (by linarith)
  set I : ℝ → V → V → ℝ≥0∞ := fun s u v => if (G.dist u v : ℝ) ≤ s then 1 else 0 with hI
  have hIsymm : ∀ s u v, I s u v = I s v u := fun s u v => by simp only [hI, G.dist_comm' u v]
  have hImono : ∀ {s t : ℝ}, s ≤ t → ∀ u v, I s u v ≤ I t u v := by
    intro s t hst u v
    simp only [hI]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le | exact absurd (h1.trans hst) h2
  have hItri : ∀ x w y, I r x w * I r x y ≤ I (2 * r) w y * I r y x := by
    intro x w y
    simp only [hI]
    by_cases h1 : (G.dist x w : ℝ) ≤ r
    · by_cases h2 : (G.dist x y : ℝ) ≤ r
      · have t := G.dist_triangle hconn w x y
        rw [G.dist_comm' w x] at t
        have t' : (G.dist w y : ℝ) ≤ G.dist x w + G.dist x y := by exact_mod_cast t
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (by linarith), ite_eq_left (by rw [G.dist_comm']; exact h2)]
      · rw [ite_eq_right h2, mul_zero]
        exact zero_le
    · rw [ite_eq_right h1, zero_mul]
      exact zero_le
  have hVolI : ∀ u s, G.Vol u s = ∑' v, I s u v * (G.m v : ℝ≥0∞) := fun u s => by
    rw [G.Vol_eq_tsum]
    exact tsum_congr fun v => ite_eq_ind_mul _ _
  have hVup : ∀ u (s : ℝ), 1 ≤ s → ∑' v, I s u v * (G.m v : ℝ≥0∞) ≤
      ENNReal.ofReal (CV * s ^ df) := fun u s hs => by
    rw [← hVolI, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    exact (hVol u s hs).2
  have hVlow : ∀ u, ENNReal.ofReal (cV * r ^ df) ≤ ∑' v, I r u v * (G.m v : ℝ≥0∞) := fun u => by
    rw [← hVolI, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    exact (hVol u r hr).1
  -- notation
  set D : V → V → ℝ≥0∞ := fun x y => ENNReal.ofReal |f x - f y| ^ p with hD
  set E : V → V → ℝ≥0∞ := fun w z => ENNReal.ofReal |f z - a w| ^ p with hE
  set g : V → ℝ≥0∞ := fun z => ∑' y, (G.c z y : ℝ≥0∞) * D z y with hg
  set Ψ : ℝ≥0∞ := ∑' w, (G.m w : ℝ≥0∞) * ∑' z, I (2 * r) w z * (E w z * G.m z) with hΨ
  -- the Poincaré step
  have hΨle : Ψ ≤ ENNReal.ofReal (CP * (2 * r) ^ (p * σ)) * ENNReal.ofReal (CV * (A * (2 * r)) ^ df) *
      ∑' z, g z := by
    have hw : ∀ w, ∑' z, I (2 * r) w z * (E w z * G.m z) ≤
        ENNReal.ofReal (CP * (2 * r) ^ (p * σ)) * ∑' z, I (A * (2 * r)) w z * g z := by
      intro w
      calc ∑' z, I (2 * r) w z * (E w z * G.m z)
          = ∑' z, (if (G.dist w z : ℝ) ≤ 2 * r then
              ENNReal.ofReal |f z - a w| ^ p * (G.m z : ℝ≥0∞) else 0) :=
            tsum_congr fun z => (ite_eq_ind_mul _ _).symm
        _ ≤ _ := ha w
        _ = _ := by
            congr 1
            exact tsum_congr fun z => ite_eq_ind_mul _ _
    calc Ψ ≤ ∑' w, (G.m w : ℝ≥0∞) * (ENNReal.ofReal (CP * (2 * r) ^ (p * σ)) *
          ∑' z, I (A * (2 * r)) w z * g z) :=
          tsum_le_tsum fun w => mul_le_mul_of_nonneg_left (hw w) (by positivity)
      _ = ENNReal.ofReal (CP * (2 * r) ^ (p * σ)) *
          ∑' z, g z * ∑' w, I (A * (2 * r)) z w * (G.m w : ℝ≥0∞) := by
          simp_rw [← ENNReal.tsum_mul_left]
          rw [tsum_comm]
          refine tsum_congr fun z => tsum_congr fun w => ?_
          rw [hIsymm _ z w]
          ring
      _ ≤ ENNReal.ofReal (CP * (2 * r) ^ (p * σ)) *
          ∑' z, g z * ENNReal.ofReal (CV * (A * (2 * r)) ^ df) := by
          gcongr with z
          exact hVup z _ (by nlinarith)
      _ = _ := by rw [ENNReal.tsum_mul_right]; ring
  -- the averaging step
  have hX : ENNReal.ofReal (cV * r ^ df) * G.Xfun p r f ≤
      2 ^ p * ENNReal.ofReal (CV * r ^ df) * Ψ := by
    have hXI : G.Xfun p r f = ∑' x, ∑' y, I r x y * (D x y * ((G.m x : ℝ≥0∞) * G.m y)) := by
      unfold Xfun
      exact tsum_congr fun x => tsum_congr fun y => ite_eq_ind_mul _ _
    have hpt : ∀ x y, ENNReal.ofReal (cV * r ^ df) * (I r x y * (D x y * ((G.m x : ℝ≥0∞) * G.m y))) ≤
        2 ^ (p - 1) * (∑' w, I r x w * G.m w * I r x y * G.m x * G.m y * E w x +
          ∑' w, I r x w * G.m w * I r x y * G.m x * G.m y * E w y) := by
      intro x y
      calc ENNReal.ofReal (cV * r ^ df) * (I r x y * (D x y * ((G.m x : ℝ≥0∞) * G.m y)))
          ≤ (∑' w, I r x w * (G.m w : ℝ≥0∞)) * (I r x y * (D x y * ((G.m x : ℝ≥0∞) * G.m y))) :=
            mul_le_mul_of_nonneg_right (hVlow x) (by positivity)
        _ = ∑' w, I r x w * G.m w * I r x y * G.m x * G.m y * D x y := by
            rw [← ENNReal.tsum_mul_right]
            exact tsum_congr fun w => by ring
        _ ≤ ∑' w, I r x w * G.m w * I r x y * G.m x * G.m y *
              (2 ^ (p - 1) * (E w x + E w y)) :=
            tsum_le_tsum fun w => mul_le_mul_of_nonneg_left (rpow_sub_le_two hp _ _ _)
              (by positivity)
        _ = _ := by
            rw [← tsum_add, ← ENNReal.tsum_mul_left]
            exact tsum_congr fun w => by ring
    have hS1 : ∑' x, ∑' y, ∑' w, I r x w * G.m w * I r x y * G.m x * G.m y * E w x ≤
        ENNReal.ofReal (CV * r ^ df) * Ψ := by
      calc ∑' x, ∑' y, ∑' w, I r x w * G.m w * I r x y * G.m x * G.m y * E w x
          = ∑' x, ∑' w, I r x w * G.m w * G.m x * E w x * ∑' y, I r x y * (G.m y : ℝ≥0∞) := by
            refine tsum_congr fun x => ?_
            rw [tsum_comm]
            refine tsum_congr fun w => ?_
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun y => by ring
        _ ≤ ∑' x, ∑' w, I r x w * G.m w * G.m x * E w x * ENNReal.ofReal (CV * r ^ df) := by
            gcongr with x w
            exact hVup x r hr
        _ = ENNReal.ofReal (CV * r ^ df) *
            ∑' w, (G.m w : ℝ≥0∞) * ∑' x, I r w x * (E w x * G.m x) := by
            rw [tsum_comm, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun w => ?_
            rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
            exact tsum_congr fun x => by rw [hIsymm r x w]; ring
        _ ≤ ENNReal.ofReal (CV * r ^ df) * Ψ := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine tsum_le_tsum fun w => mul_le_mul_of_nonneg_left
              (tsum_le_tsum fun x => ?_) (by positivity)
            exact mul_le_mul_of_nonneg_right (hImono (by linarith) w x) (by positivity)
    have hS2 : ∑' x, ∑' y, ∑' w, I r x w * G.m w * I r x y * G.m x * G.m y * E w y ≤
        ENNReal.ofReal (CV * r ^ df) * Ψ := by
      calc ∑' x, ∑' y, ∑' w, I r x w * G.m w * I r x y * G.m x * G.m y * E w y
          ≤ ∑' x, ∑' y, ∑' w, I (2 * r) w y * I r y x * G.m w * G.m x * G.m y * E w y := by
            refine tsum_le_tsum fun x => tsum_le_tsum fun y => tsum_le_tsum fun w => ?_
            calc I r x w * G.m w * I r x y * G.m x * G.m y * E w y
                = (I r x w * I r x y) * (G.m w * G.m x * G.m y * E w y) := by ring
              _ ≤ (I (2 * r) w y * I r y x) * (G.m w * G.m x * G.m y * E w y) :=
                  mul_le_mul_of_nonneg_right (hItri x w y) (by positivity)
              _ = _ := by ring
        _ = ∑' w, ∑' y, I (2 * r) w y * G.m w * G.m y * E w y *
              ∑' x, I r y x * (G.m x : ℝ≥0∞) := by
            rw [tsum_comm]
            calc ∑' y, ∑' x, ∑' w, I (2 * r) w y * I r y x * G.m w * G.m x * G.m y * E w y
                = ∑' y, ∑' w, ∑' x, I (2 * r) w y * I r y x * G.m w * G.m x * G.m y * E w y :=
                  tsum_congr fun y => tsum_comm
              _ = ∑' w, ∑' y, ∑' x, I (2 * r) w y * I r y x * G.m w * G.m x * G.m y * E w y :=
                  tsum_comm
              _ = _ := by
                  refine tsum_congr fun w => tsum_congr fun y => ?_
                  rw [← ENNReal.tsum_mul_left]
                  exact tsum_congr fun x => by ring
        _ ≤ ∑' w, ∑' y, I (2 * r) w y * G.m w * G.m y * E w y * ENNReal.ofReal (CV * r ^ df) := by
            gcongr with w y
            exact hVup y r hr
        _ = ENNReal.ofReal (CV * r ^ df) * Ψ := by
            rw [hΨ, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun w => ?_
            rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
            exact tsum_congr fun y => by ring
    calc ENNReal.ofReal (cV * r ^ df) * G.Xfun p r f
        = ∑' x, ∑' y, ENNReal.ofReal (cV * r ^ df) *
            (I r x y * (D x y * ((G.m x : ℝ≥0∞) * G.m y))) := by
          rw [hXI, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun x => by rw [← ENNReal.tsum_mul_left]
      _ ≤ ∑' x, ∑' y, 2 ^ (p - 1) * (∑' w, I r x w * G.m w * I r x y * G.m x * G.m y * E w x +
            ∑' w, I r x w * G.m w * I r x y * G.m x * G.m y * E w y) :=
          tsum_le_tsum fun x => tsum_le_tsum fun y => hpt x y
      _ = 2 ^ (p - 1) * (∑' x, ∑' y, ∑' w, I r x w * G.m w * I r x y * G.m x * G.m y * E w x +
            ∑' x, ∑' y, ∑' w, I r x w * G.m w * I r x y * G.m x * G.m y * E w y) := by
          rw [← tsum_add, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun x => ?_
          rw [← tsum_add, ← ENNReal.tsum_mul_left]
      _ ≤ 2 ^ (p - 1) * (ENNReal.ofReal (CV * r ^ df) * Ψ + ENNReal.ofReal (CV * r ^ df) * Ψ) := by
          gcongr
      _ = 2 ^ p * ENNReal.ofReal (CV * r ^ df) * Ψ := by
          have h2 : (2 : ℝ≥0∞) ^ p = 2 ^ (p - 1) * 2 ^ (1 : ℝ) := by
            rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
            congr 1
            ring
          rw [h2, ENNReal.rpow_one]
          ring
  -- combine
  have hB := G.Bfun_rpow_le hp0 (L := ENNReal.ofReal (cV * r ^ df)) (fun x => by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    exact (hVol x r hr).1) f
  have hL0 : ENNReal.ofReal (cV * r ^ df) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hXle : G.Xfun p r f ≤ (ENNReal.ofReal (cV * r ^ df))⁻¹ *
      (2 ^ p * ENNReal.ofReal (CV * r ^ df) * Ψ) := by
    calc G.Xfun p r f = (ENNReal.ofReal (cV * r ^ df))⁻¹ *
          (ENNReal.ofReal (cV * r ^ df) * G.Xfun p r f) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hL0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hX (by positivity)
  have hpow : G.Bfun p r f ^ p ≤ ENNReal.ofReal (K * r ^ (p * σ)) * G.gradNorm p f ^ p := by
    rw [G.gradNorm_rpow_eq hp0]
    have hgdef : ∑' x, ∑' y, (G.c x y : ℝ≥0∞) * ENNReal.ofReal |f x - f y| ^ p = ∑' z, g z := rfl
    rw [hgdef]
    refine hB.trans ((mul_le_mul_of_nonneg_left hXle (by positivity)).trans ?_)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hΨle (by positivity)) (by positivity)) (by positivity)).trans
      (le_of_eq ?_)
    have h2p : (2 : ℝ≥0∞) ^ p = ENNReal.ofReal (2 ^ p) := by
      rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0.le]
    rw [h2p, ← ENNReal.ofReal_inv_of_pos (by positivity)]
    simp only [← mul_assoc]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have e1 : (2 * r) ^ (p * σ) = 2 ^ (p * σ) * r ^ (p * σ) :=
      Real.mul_rpow (by norm_num) hr0.le
    have e2 : (A * 2 * r) ^ df = (2 * A) ^ df * r ^ df := by
      rw [show A * 2 * r = (2 * A) * r by ring, Real.mul_rpow (by positivity) hr0.le]
    rw [e1, e2, hK]
    have : (0 : ℝ) < r ^ df := by positivity
    field_simp
  have h := rpow_root_le hp0 (by positivity) hpow
  refine h.trans (le_of_eq ?_)
  rw [Real.mul_rpow hK0 (by positivity), ← Real.rpow_mul hr0.le,
    show p * σ * (1 / p) = σ by field_simp, ENNReal.ofReal_mul (by positivity)]
  rfl

/-- Proposition 7.4, both halves: local Poincaré with exponent `σ` and cutoff
functions as in `eq:critical-cutoffs` give `α_p^B = σ`, attained. -/
theorem critB_eq_of_poincare_cutoffs (hconn : G.Connected) {df : ℝ} (hdf : 0 < df)
    (hV : G.VolGrowth df) {p σ A : ℝ} (hp : 1 ≤ p) (hA : 1 ≤ A) (hσ : 0 ≤ σ)
    (hP : G.LocalPoincare p σ A) {c Cc : ℝ} (hc : 0 < c) (hCc : 0 < Cc)
    (hcut : ∀ K : ℝ, ∃ R : ℝ, K ≤ R ∧ 1 ≤ R ∧ ∃ (f : V → ℝ) (S : Finset V),
      (∀ x, f x ≠ 0 → x ∈ S) ∧ ∑ x ∈ S, (G.m x : ℝ) ≤ Cc * R ^ df ∧
      c * R ^ df ≤ ∑ x ∈ S, |f x| ^ p * (G.m x : ℝ) ∧
      G.gradNorm p f ≤ ENNReal.ofReal (Cc * R ^ (df / p - σ))) :
    G.BallAdmissible p σ ∧ G.critB p = σ := by
  have hB := G.ballAdmissible_of_poincare hconn hdf hV hp hA hP
  exact ⟨hB, le_antisymm (G.critB_le hσ hB) (G.le_critB fun b _ hb =>
    EReal.coe_le_coe (G.le_of_ballAdmissible_of_cutoffs hdf hV hp hb hc hCc hcut))⟩

end Poincare

end WeightedGraph
end WeakMono
