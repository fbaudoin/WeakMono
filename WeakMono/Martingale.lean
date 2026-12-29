import WeakMono.Basic.Averaging
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The finite martingale moment estimate

The squared weighted `Lᵖ` norm grows by at most `(p-1)` times the squared
norm of a conditionally centered increment. A regularized second derivative
proof works for all real `p > 2` and arbitrary nonnegative finite weights.
-/

open scoped BigOperators NNReal

namespace WeakMono

section Moment

variable {ι : Type*} [Fintype ι]

/-- The weighted `Lᵖ` seminorm on a finite sample space. -/
noncomputable def finiteMomentNorm (p : ℝ) (w u : ι → ℝ) : ℝ :=
  (∑ i, w i * |u i|^p)^(1/p)

theorem finiteMomentNorm_nonneg (p : ℝ) (w u : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ finiteMomentNorm p w u := by
  exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (by positivity)) _

private theorem weighted_holder (w U V : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hU : ∀ i, 0 ≤ U i) (hV : ∀ i, 0 ≤ V i) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) :
    ∑ i, w i * U i^a * V i^b ≤ (∑ i, w i*U i)^a * (∑ i, w i*V i)^b := by
  have ha₁ : a < 1 := by linarith
  have hConj : (a⁻¹).HolderConjugate b⁻¹ := by
    rw [Real.holderConjugate_iff, inv_inv,inv_inv]
    exact ⟨(one_lt_inv₀ ha).2 ha₁, hab⟩
  let F := fun i => (w i*U i)^a
  let H := fun i => (w i*V i)^b
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hConj
    (f := F) (g := H) (fun i _ => Real.rpow_nonneg (mul_nonneg (hw i) (hU i)) _)
    (fun i _ => Real.rpow_nonneg (mul_nonneg (hw i) (hV i)) _)
  have hF (i : ι) : F i ^ a⁻¹ = w i*U i := Real.rpow_rpow_inv (mul_nonneg (hw i) (hU i)) ha.ne'
  have hH (i : ι) : H i ^ b⁻¹ = w i*V i := Real.rpow_rpow_inv (mul_nonneg (hw i) (hV i)) hb.ne'
  simp only [hF,hH,one_div,inv_inv] at hh
  refine le_trans (le_of_eq ?_) hh
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [F,H]
  rw [Real.mul_rpow (hw i) (hU i), Real.mul_rpow (hw i) (hV i)]
  have he : w i^a * w i^b = w i := by
    rw [← Real.rpow_add' (hw i) (by linarith : a+b ≠ 0),hab,Real.rpow_one]
  calc
    _ = (w i^a * w i^b) * U i^a * V i^b := by rw [he]
    _ = _ := by ring

private theorem norm_sq_le_of_hasDerivAt {F F' F'' : ℝ → ℝ} {K : ℝ}
    (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : ∀ t, HasDerivAt F' (F'' t) t)
    (hK : ∀ t, F'' t ≤ 2*K) (h₀ : F' 0 = 0) : F 1 ≤ F 0+K := by
  let A := fun t : ℝ => 2*K*t-F' t
  have hA (t : ℝ) : HasDerivAt A (2*K-F'' t) t := by
    change HasDerivAt ((fun t : ℝ => 2*K*t) - F') (2*K-F'' t) t
    simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul (2*K)).sub (hF' t)
  have hmono : Monotone A := monotone_of_hasDerivAt_nonneg hA (fun t => sub_nonneg.mpr (hK t))
  have hnon (t : ℝ) (ht : 0 ≤ t) : 0 ≤ A t := by
    have h := hmono ht
    simpa only [A, mul_zero,h₀,sub_zero] using h
  let B := fun t : ℝ => K*t^2-F t
  have hB (t : ℝ) : HasDerivAt B (A t) t := by
    change HasDerivAt ((fun t : ℝ => K*t^2) - F) (A t) t
    have h := (((hasDerivAt_id t).pow 2).const_mul K).sub (hF t)
    convert h using 1
    · funext z
      simp only [Pi.sub_apply,Pi.pow_apply,id_eq]
    · simp only [A,id_eq,pow_one,Nat.cast_ofNat,Nat.reduceSub,mul_one]
      ring
  have hmono' : MonotoneOn B (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun t _ => (hB t).continuousAt.continuousWithinAt)
    (fun t _ => (hB t).differentiableAt.differentiableWithinAt) (fun t ht => by
      rw [(hB t).deriv]
      exact hnon t (interior_subset ht))
  have h := hmono' (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1))
    (by norm_num : (0 : ℝ) ≤ 1)
  dsimp [B] at h
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_sub,one_pow,mul_one] at h
  linarith

private theorem smoothMoment_sq_add_le {p δ : ℝ} (hp : 2 < p) (hδ : 0 < δ)
    (w u v : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hmean : ∀ φ : ℝ → ℝ, ∑ i, w i * φ (u i) * v i = 0) :
    (δ + ∑ i, w i * ((u i+v i)^2+δ)^(p/2))^(2/p) ≤
      (δ + ∑ i, w i * ((u i)^2+δ)^(p/2))^(2/p) + (p-1)*(finiteMomentNorm p w v)^2 := by
  let X := fun (t : ℝ) i => u i+t*v i
  let Z := fun (t : ℝ) i => X t i ^ 2 + δ
  let S := fun t => δ + ∑ i, w i * Z t i^(p/2)
  let S₁ := fun t => ∑ i, w i * ((p*X t i*v i)*Z t i^(p/2-1))
  let S₂ := fun t => ∑ i, w i * (p*(v i)^2*Z t i^(p/2-1) +
      (p*(p-2))*(X t i)^2*(v i)^2*Z t i^(p/2-2))
  have hp₀ : 0 < p := by linarith
  have hZ (t : ℝ) (i : ι) : 0 < Z t i := by dsimp [Z]; positivity
  have hS (t : ℝ) : 0 < S t :=
    add_pos_of_pos_of_nonneg hδ (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hw i) (Real.rpow_pos_of_pos (hZ t i) _).le)
  have hX' (t : ℝ) (i : ι) : HasDerivAt (fun t => X t i) (v i) t := by
    have h := ((hasDerivAt_id t).mul_const (v i)).const_add (u i)
    simpa [X] using h
  have hZ' (t : ℝ) (i : ι) : HasDerivAt (fun t => Z t i) (2*X t i*v i) t := by
    convert ((hX' t i).pow 2).add_const δ using 1
    norm_num
  have hS' (t : ℝ) : HasDerivAt S (S₁ t) t := by
    apply HasDerivAt.const_add
    apply HasDerivAt.fun_sum
    intro i _
    have h := ((hZ' t i).rpow_const (p := p/2) (Or.inl (hZ t i).ne')).const_mul (w i)
    convert h using 1
    ring
  have hS₁' (t : ℝ) : HasDerivAt S₁ (S₂ t) t := by
    apply HasDerivAt.fun_sum
    intro i _
    have h := ((((hX' t i).const_mul p).mul_const (v i)).mul
      ((hZ' t i).rpow_const (p := p/2-1) (Or.inl (hZ t i).ne'))).const_mul (w i)
    convert h using 1
    rw [show p/2-1-1 = p/2-2 by ring]
    ring
  let F := fun t => S t^(2/p)
  let F₁ := fun t => S₁ t*(2/p)*S t^(2/p-1)
  let F₂ := fun t => S₂ t*(2/p)*S t^(2/p-1) +
    S₁ t^2*(2/p)*(2/p-1)*S t^(2/p-2)
  have hF' (t : ℝ) : HasDerivAt F (F₁ t) t :=
    (hS' t).rpow_const (Or.inl (hS t).ne')
  have hF₁' (t : ℝ) : HasDerivAt F₁ (F₂ t) t := by
    have h := ((hS₁' t).mul_const (2/p)).mul
      ((hS' t).rpow_const (p := 2/p-1) (Or.inl (hS t).ne'))
    convert h using 1
    rw [show 2/p-1-1 = 2/p-2 by ring]
    ring
  have hF₀ : F₁ 0 = 0 := by
    have h₀ : S₁ 0 = 0 := by
      dsimp only [S₁]
      have he (i : ι) : w i * ((p*X 0 i*v i)*Z 0 i^(p/2-1)) =
          w i * (p*(u i)*((u i)^2+δ)^(p/2-1))*v i := by
        simp only [X,Z,zero_mul,add_zero]
        ring
      simp_rw [he]
      exact hmean (fun s => p*s*(s^2+δ)^(p/2-1))
    simp [F₁,h₀]
  let a := (p-2)/p
  let b := 2/p
  have hp₁ : 0 < p-1 := by linarith
  have hp₂ : 0 < p-2 := by linarith
  have ha : 0 < a := div_pos (by linarith) hp₀
  have hb : 0 < b := div_pos (by norm_num) hp₀
  have hab : a+b=1 := by dsimp [a,b]; field_simp; ring
  have hS₂ (t : ℝ) : S₂ t ≤ p*(p-1)*S t^a*(finiteMomentNorm p w v)^2 := by
    have hs (i : ι) : (X t i)^2 * Z t i^(p/2-2) ≤ Z t i^(p/2-1) := by
      calc
        _ ≤ Z t i * Z t i^(p/2-2) := mul_le_mul_of_nonneg_right (by dsimp [Z]; linarith) (by positivity)
        _ = _ := by
          conv_lhs => lhs; rw [← Real.rpow_one (Z t i)]
          rw [← Real.rpow_add (hZ t i)]
          congr 1
          ring
    have hbound : S₂ t ≤ p*(p-1) * (∑ i, w i * Z t i^(p/2-1) * (v i)^2) := by
      dsimp only [S₂]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hh := mul_le_mul_of_nonneg_left (hs i)
        (mul_nonneg (mul_nonneg (hw i) (mul_pos hp₀ hp₂).le) (sq_nonneg (v i)))
      nlinarith only [hh]
    have hholder := weighted_holder w (fun i => Z t i^(p/2)) (fun i => |v i|^p) hw
      (fun i => (Real.rpow_pos_of_pos (hZ t i) _).le) (fun _ => by positivity) ha hb hab
    have hU (i : ι) : (Z t i^(p/2))^a = Z t i^(p/2-1) := by
      rw [← Real.rpow_mul (hZ t i).le]
      congr 1
      dsimp [a]
      field_simp
    have hV (i : ι) : (|v i|^p)^b = (v i)^2 := by
      rw [← Real.rpow_mul (abs_nonneg _), show p*b=2 by dsimp [b]; field_simp,
        Real.rpow_two, sq_abs]
    simp only [hU,hV] at hholder
    have hnorm : (∑ i, w i * |v i|^p)^b = (finiteMomentNorm p w v)^2 := by
      have hsum : 0 ≤ ∑ i, w i*|v i|^p := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (by positivity)
      rw [finiteMomentNorm, ← Real.rpow_two, ← Real.rpow_mul hsum]
      congr 1
      dsimp [b]
      ring
    rw [hnorm] at hholder
    calc
      _ ≤ _ := hbound
      _ ≤ p*(p-1)*((∑ i, w i*Z t i^(p/2))^a*(finiteMomentNorm p w v)^2) :=
        mul_le_mul_of_nonneg_left hholder (by positivity)
      _ ≤ _ := by
        rw [mul_assoc (p*(p-1))]
        apply mul_le_mul_of_nonneg_left _ (mul_pos hp₀ hp₁).le
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact Real.rpow_le_rpow (Finset.sum_nonneg fun i _ =>
          mul_nonneg (hw i) (Real.rpow_pos_of_pos (hZ t i) _).le) (by dsimp only [S]; linarith) ha.le
  have hF₂ (t : ℝ) : F₂ t ≤ 2*((p-1)*(finiteMomentNorm p w v)^2) := by
    have hq : b-1 ≤ 0 := by dsimp [b]; rw [sub_nonpos, div_le_one hp₀]; linarith
    have hneg : S₁ t^2*b*(b-1)*S t^(b-2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hq)
        (Real.rpow_nonneg (hS t).le _)
    have he : S t^a*S t^(b-1) = 1 := by
      rw [← Real.rpow_add (hS t), show a+(b-1)=0 by linarith, Real.rpow_zero]
    change S₂ t*b*S t^(b-1) + S₁ t^2*b*(b-1)*S t^(b-2) ≤ _
    calc
      _ ≤ S₂ t*b*S t^(b-1) := by linarith
      _ ≤ (p*(p-1)*S t^a*(finiteMomentNorm p w v)^2)*b*S t^(b-1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hS₂ t) hb.le)
          (Real.rpow_nonneg (hS t).le _)
      _ = _ := by
        have hpb : p*b=2 := by dsimp [b]; field_simp
        calc
          _ = (p*b)*(p-1)*(finiteMomentNorm p w v)^2*(S t^a*S t^(b-1)) := by ring
          _ = _ := by rw [he,hpb,mul_one]; ring
  have h := norm_sq_le_of_hasDerivAt hF' hF₁' hF₂ hF₀
  simpa only [F,S,Z,X,one_mul,zero_mul,add_zero] using h

end Moment

end WeakMono

namespace WeakMono

open Filter
open scoped Topology

variable {ι : Type*} [Fintype ι]

/-- Adding a conditionally centered increment costs at most `(p-1)` times
its squared `Lᵖ` seminorm. -/
theorem finiteMomentNorm_sq_add_le {p : ℝ} (hp : 2 < p) (w u v : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hmean : ∀ φ : ℝ → ℝ, ∑ i, w i * φ (u i) * v i = 0) :
    (finiteMomentNorm p w (u+v))^2 ≤ (finiteMomentNorm p w u)^2+(p-1)*(finiteMomentNorm p w v)^2 := by
  let F (a : ι → ℝ) (δ : ℝ) := (δ+∑ i, w i*(a i^2+δ)^(p/2))^(2/p)
  have hpow : 0 ≤ 2/p := by positivity
  have hcont (a : ι → ℝ) : Continuous (F a) := by
    dsimp only [F]
    apply Continuous.rpow_const _ (fun _ => Or.inr hpow)
    apply continuous_id.add
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul
      ((continuous_const.add continuous_id).rpow_const (fun _ => Or.inr (by positivity))))
  have he (a : ι → ℝ) : F a 0 = (finiteMomentNorm p w a)^2 := by
    have hh (i : ι) : (a i ^ 2 : ℝ)^(p/2) = |a i|^p := by
      rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
      congr 1
      ring
    have hnn : 0 ≤ ∑ i, w i * |a i|^p := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (by positivity)
    simp only [F,add_zero,zero_add,hh,finiteMomentNorm]
    rw [← Real.rpow_two, ← Real.rpow_mul hnn]
    congr 1
    ring
  have h : F (u+v) 0 ≤ F u 0 + (p-1)*(finiteMomentNorm p w v)^2 := by
    apply le_of_tendsto_of_tendsto (b := 𝓝[Set.Ioi 0] (0 : ℝ))
      (hcont (u+v)).continuousAt.continuousWithinAt
      (((hcont u).continuousAt.continuousWithinAt).add tendsto_const_nhds)
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact smoothMoment_sq_add_le hp hδ w u v hw hmean
  simpa only [he] using h

private theorem finiteMomentNorm_embed {p : ℝ} (hp : 0 < p) (w u : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) : finiteMomentNorm p w u =
      (∑ i, |(w i)^(1/p)*u i|^p)^(1/p) := by
  unfold finiteMomentNorm
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hw i) _)]
  rw [Real.mul_rpow (Real.rpow_nonneg (hw i) _) (abs_nonneg _), ← Real.rpow_mul (hw i),
    one_div_mul_cancel hp.ne',Real.rpow_one]

theorem finiteMomentNorm_add_le {p : ℝ} (hp : 1 ≤ p) (w u v : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    finiteMomentNorm p w (u+v) ≤ finiteMomentNorm p w u + finiteMomentNorm p w v := by
  rw [finiteMomentNorm_embed (by linarith) w (u+v) hw, finiteMomentNorm_embed (by linarith) w u hw,
    finiteMomentNorm_embed (by linarith) w v hw]
  simp only [Pi.add_apply, mul_add]
  exact Real.Lp_add_le Finset.univ (fun i => (w i)^(1/p)*u i) (fun i => (w i)^(1/p)*v i) hp

theorem finiteMomentNorm_smul {p : ℝ} (hp : 0 < p) (w u : ι → ℝ) (c : ℝ) (hw : ∀ i, 0 ≤ w i) :
    finiteMomentNorm p w (c • u) = |c| * finiteMomentNorm p w u := by
  unfold finiteMomentNorm
  simp only [Pi.smul_apply, smul_eq_mul,abs_mul]
  have he : (∑ i, w i*(|c| * |u i|)^p) = |c|^p*(∑ i, w i*|u i|^p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
    ring
  rw [he, Real.mul_rpow (by positivity) (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (by positivity)),
    ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne',Real.rpow_one]

end WeakMono
