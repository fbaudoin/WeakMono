import WeakMono.Temporal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! A finite-propagation wave estimate and the discrete Gaussian off-diagonal bound. -/

open scoped Classical BigOperators NNReal

noncomputable section

namespace WeakMono

private def signAverage (f : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0,i => f i
  | n+1,i => (signAverage f n (i+1)+signAverage f n (i-1))/2

private theorem signAverage_mono {f g : ℤ → ℝ} (h : ∀ i, f i≤g i) (n : ℕ) (i : ℤ) :
    signAverage f n i≤signAverage g n i := by
  induction n generalizing i with
  | zero => exact h i
  | succ n ih =>
    simp only [signAverage]
    linarith [ih (i+1),ih (i-1)]

private theorem signAverage_add (f g : ℤ → ℝ) (n : ℕ) (i : ℤ) :
    signAverage (fun j => f j+g j) n i=signAverage f n i+signAverage g n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [signAverage,ih]; ring

private theorem signAverage_mul (a : ℝ) (f : ℤ → ℝ) (n : ℕ) (i : ℤ) :
    signAverage (fun j => a*f j) n i=a*signAverage f n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [signAverage,ih]; ring

private theorem signAverage_exp (a b : ℝ) (n : ℕ) (i : ℤ) :
    signAverage (fun j => Real.exp (a*(j:ℝ)+b)) n i=Real.exp (a*(i:ℝ)+b)*(Real.cosh a)^n := by
  induction n generalizing i with
  | zero => simp [signAverage]
  | succ n ih =>
    simp only [signAverage,ih,Int.cast_add,Int.cast_sub,Int.cast_one]
    rw [show a*((i:ℝ)+1)+b=(a*(i:ℝ)+b)+a by ring,
      show a*((i:ℝ)-1)+b=(a*(i:ℝ)+b)+(-a) by ring,Real.cosh_eq,pow_succ]
    simp only [Real.exp_add]
    ring

private theorem signAverage_tail {n : ℕ} (hn : 0<n) (d : ℝ) (hd : 0≤d) :
    signAverage (fun j => if d≤|(j:ℝ)| then 1 else 0) n 0≤2*Real.exp (-(d^2)/(2*n)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let a := d/(n:ℝ)
  have ha : 0≤a := by positivity
  have h (j : ℤ) : (if d≤|(j:ℝ)| then 1 else 0) ≤
      Real.exp (a*(j:ℝ)+(-a*d))+Real.exp ((-a)*(j:ℝ)+(-a*d)) := by
    by_cases hj : d≤|(j:ℝ)|
    · rw [ite_eq_left hj]
      by_cases hj' : 0≤(j:ℝ)
      · rw [abs_of_nonneg hj'] at hj
        have hA : 0≤a*(j:ℝ)+(-a*d) := by linarith only [mul_le_mul_of_nonneg_left hj ha]
        exact (Real.one_le_exp_iff.mpr hA).trans (le_add_of_nonneg_right (Real.exp_nonneg _))
      · rw [abs_of_neg (lt_of_not_ge hj')] at hj
        have hA : 0≤(-a)*(j:ℝ)+(-a*d) := by
          have h := mul_le_mul_of_nonneg_left hj ha
          linarith only [h,show a*(-(j:ℝ))= -a*(j:ℝ) by ring]
        exact (Real.one_le_exp_iff.mpr hA).trans (le_add_of_nonneg_left (Real.exp_nonneg _))
    · rw [ite_eq_right hj]
      positivity
  refine (signAverage_mono h n 0).trans ?_
  rw [signAverage_add,signAverage_exp,signAverage_exp,Real.cosh_neg]
  simp only [Int.cast_zero,mul_zero,zero_add]
  have hcosh := pow_le_pow_left₀ (Real.cosh_pos a).le (Real.cosh_le_exp_half_sq a) n
  have he : -a*d+(n:ℝ)*(a^2/2)=-(d^2)/(2*n) := by
    dsimp only [a]
    field_simp
    ring
  calc
    _ ≤ Real.exp (-a*d)*Real.exp (a^2/2)^n + Real.exp (-a*d)*Real.exp (a^2/2)^n :=
      add_le_add (mul_le_mul_of_nonneg_left hcosh (Real.exp_nonneg _))
        (mul_le_mul_of_nonneg_left hcosh (Real.exp_nonneg _))
    _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_add,he]; ring

namespace WeightedGraph

variable {W : Type} [Fintype W] [DecidableEq W] (H : WeightedGraph W)

private theorem Pf_add' (n : ℕ) (u v : W → ℝ) : H.Pf n (u+v)=H.Pf n u+H.Pf n v := by
  funext x
  simp [Pf,mul_add,Finset.sum_add_distrib]

private theorem Pf_smul' (n : ℕ) (a : ℝ) (u : W → ℝ) : H.Pf n (a • u)=a • H.Pf n u := by
  funext x
  unfold Pf
  simp only [Pi.smul_apply,smul_eq_mul]
  simp_rw [mul_left_comm _ a]
  rw [Finset.mul_sum]

omit [DecidableEq W] in
private theorem ip_add_left' (u v w : W → ℝ) : H.ip (u+v) w=H.ip u w+H.ip v w := by
  simp [ip,add_mul,Finset.sum_add_distrib]

omit [DecidableEq W] in
private theorem ip_add_right' (u v w : W → ℝ) : H.ip u (v+w)=H.ip u v+H.ip u w := by
  rw [H.ip_comm u,H.ip_add_left',H.ip_comm v,H.ip_comm w]

private def waveDiff (u : W → ℝ) : W → ℝ := u-H.Pf 2 u

private theorem waveDiff_add (u v : W → ℝ) : H.waveDiff (u+v)=H.waveDiff u+H.waveDiff v := by
  rw [waveDiff,H.Pf_add',waveDiff,waveDiff]
  abel

private theorem waveDiff_Pf (u : W → ℝ) : H.waveDiff (H.Pf 1 u)=H.Pf 1 (H.waveDiff u) := by
  simp [waveDiff,H.Pf_sub,H.Pf_comp]

private theorem ip_waveDiff_comm (u v : W → ℝ) : H.ip (H.waveDiff u) v=H.ip (H.waveDiff v) u := by
  rw [waveDiff,waveDiff,H.ip_sub_left,H.ip_sub_left,H.ip_Pf_left,H.ip_comm v u,H.ip_comm u (H.Pf 2 v)]

private theorem ip_waveDiff_nonneg (u : W → ℝ) : 0≤H.ip (H.waveDiff u) u := by
  rw [waveDiff,H.ip_sub_left,← show H.Pf 1 (H.Pf 1 u)=H.Pf 2 u by rw [H.Pf_comp],H.ip_Pf_left]
  exact sub_nonneg.mpr (H.ip_Pf_contraction 1 u)

private def wave (f : W → ℝ) : ℕ → (W → ℝ) × (W → ℝ)
  | 0 => (f,0)
  | n+1 => let (u,v) := wave f n
           (H.Pf 1 u-H.waveDiff v,u+H.Pf 1 v)

private def waveEnergy (u v : W → ℝ) : ℝ := H.ip u u+H.ip (H.waveDiff v) v

private theorem waveEnergy_step (u v : W → ℝ) :
    H.waveEnergy (H.Pf 1 u-H.waveDiff v) (u+H.Pf 1 v)=H.waveEnergy u v := by
  unfold waveEnergy
  simp only [H.ip_sub_left,H.ip_sub_right,H.waveDiff_add,H.ip_add_left',H.ip_add_right']
  have h₁ : H.ip (H.Pf 1 u) (H.Pf 1 u)+H.ip (H.waveDiff u) u=H.ip u u := by
    rw [waveDiff,H.ip_sub_left,← show H.Pf 1 (H.Pf 1 u)=H.Pf 2 u by rw [H.Pf_comp],H.ip_Pf_left,H.ip_comm u]
    ring
  have h₂ : H.ip (H.waveDiff v) (H.waveDiff v)+H.ip (H.waveDiff (H.Pf 1 v)) (H.Pf 1 v)=
      H.ip (H.waveDiff v) v := by
    rw [H.waveDiff_Pf,H.ip_Pf_left,H.Pf_comp]
    conv_lhs => congr; · rw [waveDiff,H.ip_sub_right]
    simp only [waveDiff]
    ring
  have h₃ : H.ip (H.waveDiff u) (H.Pf 1 v)=H.ip (H.Pf 1 u) (H.waveDiff v) := by
    rw [H.ip_waveDiff_comm,H.waveDiff_Pf,H.ip_Pf_left,H.ip_comm]
  have h₄ : H.ip (H.waveDiff (H.Pf 1 v)) u=H.ip (H.Pf 1 u) (H.waveDiff v) := by
    rw [H.waveDiff_Pf,H.ip_Pf_left,H.ip_comm]
  rw [h₃,h₄,H.ip_comm (H.waveDiff v)]
  linarith only [h₁,h₂]

private theorem wave_energy (n : ℕ) (f : W → ℝ) :
    H.waveEnergy (H.wave f n).1 (H.wave f n).2=H.ip f f := by
  induction n with
  | zero => simp [wave,waveEnergy,ip]
  | succ n ih => simpa only [wave,H.waveEnergy_step] using ih

private def waveCos (n : ℕ) (f : W → ℝ) : W → ℝ := (H.wave f n).1

private theorem waveCos_zero (f : W → ℝ) : H.waveCos 0 f=f := rfl

private theorem waveCos_one (f : W → ℝ) : H.waveCos 1 f=H.Pf 1 f := by
  ext x
  simp [waveCos,wave,waveDiff,Pf]

private theorem waveCos_succ_succ (n : ℕ) (f : W → ℝ) :
    H.waveCos (n+2) f= (2:ℝ) • H.Pf 1 (H.waveCos (n+1) f)-H.waveCos n f := by
  simp only [waveCos,wave,H.Pf_sub,waveDiff,H.Pf_add',H.Pf_comp]
  funext x
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

private theorem waveCos_ip_le (n : ℕ) (f g : W → ℝ) :
    H.ip (H.waveCos n f) g ≤ √(H.ip f f)*√(H.ip g g) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (H.ip_self_nonneg _),Real.sq_sqrt (H.ip_self_nonneg _)]
  have he := H.wave_energy n f
  have hD := H.ip_waveDiff_nonneg (H.wave f n).2
  have h : H.ip (H.waveCos n f) (H.waveCos n f) ≤ H.ip f f := by
    unfold waveEnergy at he
    unfold waveCos
    linarith
  exact (H.ip_cauchy _ _).trans (mul_le_mul_of_nonneg_right h (H.ip_self_nonneg _))

private theorem waveCos_support (φ : W → ℝ) (L : ℝ) (hφ : ∀ x y, H.c x y≠0 → |φ x-φ y|≤1)
    (f : W → ℝ) (hf : ∀ x, L<φ x → f x=0) (n : ℕ) :
    ∀ x, L+n<φ x → H.waveCos n f x=0 := by
  have hP (k : ℕ) (g : W → ℝ) (hg : ∀ x, L+k<φ x → g x=0)
      (x : W) (hx : L+(k+1:ℕ)<φ x) : H.Pf 1 g x=0 := by
    unfold Pf
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases h : H.c x y=0
    · rw [H.transN_one,trans,h,zero_div,NNReal.coe_zero,zero_mul]
    · have h' := (abs_le.mp (hφ x y h)).2
      have hh : L+k<φ y := by push_cast at hx; linarith
      rw [hg _ hh,mul_zero]
  induction n using Nat.twoStepInduction with
  | zero => simpa [waveCos_zero] using hf
  | one => exact fun x hx => (congrFun (H.waveCos_one f) x).trans (hP 0 f (by simpa) x (by simpa using hx))
  | more n h₀ h₁ =>
    intro x hx
    rw [H.waveCos_succ_succ]
    change 2*H.Pf 1 (H.waveCos (n+1) f) x-H.waveCos n f x=0
    rw [hP (n+1) _ h₁ x hx,h₀ x (by push_cast at hx; linarith)]
    norm_num

end WeightedGraph

end WeakMono

namespace WeakMono.WeightedGraph

variable {W : Type} [Fintype W] [DecidableEq W] (H : WeightedGraph W)

private def waveZ (j : ℤ) (f : W → ℝ) : W → ℝ := H.waveCos j.natAbs f

private theorem waveZ_neg (j : ℤ) (f : W → ℝ) : H.waveZ (-j) f=H.waveZ j f := by
  simp [waveZ]

private theorem waveZ_mid (j : ℤ) (f : W → ℝ) :
    (1/2:ℝ) • (H.waveZ (j+1) f+H.waveZ (j-1) f)=H.Pf 1 (H.waveZ j f) := by
  have H₀ (j : ℤ) (h : 0≤j) :
      (1/2:ℝ) • (H.waveZ (j+1) f+H.waveZ (j-1) f)=H.Pf 1 (H.waveZ j f) := by
    by_cases hz : j=0
    · subst j
      change (1/2:ℝ) • (H.waveCos 1 f+H.waveCos 1 f)=H.Pf 1 (H.waveCos 0 f)
      rw [H.waveCos_one,H.waveCos_zero]
      funext x
      simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      ring
    · have hpos : 0<j := by omega
      let k := (j-1).natAbs
      have hk : (k:ℤ)=j-1 := Int.natAbs_of_nonneg (by omega)
      have h₁ : j.natAbs=k+1 := by have H := Int.natAbs_of_nonneg h; omega
      have h₂ : (j+1).natAbs=k+2 := by have H := Int.natAbs_of_nonneg (by omega : 0≤j+1); omega
      simp only [waveZ,h₁,h₂,H.waveCos_succ_succ]
      change (1/2:ℝ) • ((2:ℝ) • H.Pf 1 (H.waveCos (k+1) f)-H.waveCos k f+H.waveCos k f)=_
      funext x
      simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
      ring
  by_cases h : 0≤j
  · exact H₀ j h
  · have hh := H₀ (-j) (by omega)
    rw [show -j+1=-(j-1) by omega,show -j-1=-(j+1) by omega,
      H.waveZ_neg,H.waveZ_neg,H.waveZ_neg,add_comm] at hh
    exact hh

private theorem average_waveZ (f : W → ℝ) (n : ℕ) (j : ℤ) :
    (fun x => signAverage (fun i => H.waveZ i f x) n j)=H.Pf n (H.waveZ j f) := by
  induction n generalizing j with
  | zero => rw [H.Pf_zero]; rfl
  | succ n ih =>
    calc
      _ = (1/2:ℝ) • (H.Pf n (H.waveZ (j+1) f)+H.Pf n (H.waveZ (j-1) f)) := by
        funext x
        simp only [signAverage,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
        rw [congrFun (ih (j+1)) x,congrFun (ih (j-1)) x]
        ring
      _ = _ := by rw [← H.Pf_add',← H.Pf_smul',H.waveZ_mid,H.Pf_comp]

private theorem ip_average_waveZ (f g : W → ℝ) (n : ℕ) (j : ℤ) :
    signAverage (fun i => H.ip (H.waveZ i f) g) n j = H.ip (H.Pf n (H.waveZ j f)) g := by
  rw [← H.average_waveZ]
  unfold ip
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [signAverage,ih]
    rw [← Finset.sum_add_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    ring

private theorem intCast_natAbs_eq_abs (j : ℤ) : (j.natAbs:ℝ)=|(j:ℝ)| := by
  by_cases h : 0≤j
  · rw [abs_of_nonneg (by exact_mod_cast h)]
    exact (congrArg (fun t : ℤ => (t:ℝ)) (Int.natAbs_of_nonneg h))
  · rw [abs_of_neg (by exact_mod_cast (lt_of_not_ge h))]
    have hh := Int.natAbs_of_nonneg (by omega : 0≤-j)
    rw [Int.natAbs_neg] at hh
    simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun t : ℤ => (t:ℝ)) hh

/-- Finite off-diagonal estimate, in bilinear form. -/
theorem Pf_offDiagonal (φ : W → ℝ) (L d : ℝ) (hd : 0≤d)
    (hφ : ∀ x y, H.c x y≠0 → |φ x-φ y|≤1)
    (f g : W → ℝ) (hf : ∀ x, L<φ x → f x=0) (hg : ∀ x, φ x≤L+d → g x=0)
    (n : ℕ) (hn : 0<n) :
    H.ip (H.Pf n f) g ≤ (2*Real.exp (-(d^2)/(2*n)))*√(H.ip f f)*√(H.ip g g) := by
  let A := √(H.ip f f)*√(H.ip g g)
  have hA : 0≤A := by dsimp [A]; positivity
  have h (i : ℤ) : H.ip (H.waveZ i f) g≤A*(if d≤|(i:ℝ)| then 1 else 0) := by
    by_cases h : d≤|(i:ℝ)|
    · rw [ite_eq_left h,mul_one]
      exact H.waveCos_ip_le i.natAbs f g
    · rw [ite_eq_right h,mul_zero]
      have hd' : (i.natAbs:ℝ)≤d := by rw [intCast_natAbs_eq_abs]; linarith
      unfold ip
      have he : (∑ x, H.waveZ i f x*g x*(H.m x:ℝ))=0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : φ x≤L+d
        · rw [hg x hx,mul_zero,zero_mul]
        · rw [show H.waveZ i f x=0 from H.waveCos_support φ L hφ f hf i.natAbs x (by linarith),
            zero_mul,zero_mul]
      exact he.le
  have h' := signAverage_mono h n 0
  rw [H.ip_average_waveZ,signAverage_mul,show H.waveZ 0 f=f from rfl] at h'
  exact h'.trans ((mul_le_mul_of_nonneg_left (signAverage_tail hn d hd) hA).trans_eq (by dsimp [A]; ring))

/-- The norm of the heat operator between two regions separated by a
one-Lipschitz distance label has a Gaussian off-diagonal bound. -/
theorem Pf_offDiagonal_sq (φ : W → ℝ) (L d : ℝ) (hd : 0≤d)
    (hφ : ∀ x y, H.c x y≠0 → |φ x-φ y|≤1)
    (f : W → ℝ) (hf : ∀ x, L<φ x → f x=0) (n : ℕ) (hn : 0<n) :
    let g : W → ℝ := fun x => if L+d<φ x then H.Pf n f x else 0
    √(H.ip g g) ≤ (2*Real.exp (-(d^2)/(2*n)))*√(H.ip f f) := by
  dsimp only
  let g : W → ℝ := fun x => if L+d<φ x then H.Pf n f x else 0
  have hg (x : W) (hx : φ x≤L+d) : g x=0 := ite_eq_right (not_lt.mpr hx)
  have he : H.ip (H.Pf n f) g=H.ip g g := by
    unfold ip
    exact Finset.sum_congr rfl fun x _ => by dsimp only [g]; split_ifs <;> simp
  have h := H.Pf_offDiagonal φ L d hd hφ f g hf hg n hn
  rw [he] at h
  have he' : √(H.ip g g)*√(H.ip g g)=H.ip g g := Real.mul_self_sqrt (H.ip_self_nonneg g)
  change √(H.ip g g) ≤ _
  by_cases H₀ : √(H.ip g g)=0
  · rw [H₀]
    positivity
  · exact le_of_mul_le_mul_right (by rwa [he'])
      (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm H₀))

end WeakMono.WeightedGraph
