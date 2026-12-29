import WeakMono.FiniteL2
import WeakMono.FiniteWave

/-! Gaussian tails from off-diagonal propagation and quadratic smoothing. -/

open scoped Classical BigOperators NNReal

noncomputable section

namespace WeakMono

variable {V : Type} [DecidableEq V]

def outside (φ : V → ℝ) (r : ℝ) (f : V → ℝ) (x : V) : ℝ :=
  if r<φ x then f x else 0

def inside (φ : V → ℝ) (r : ℝ) (f : V → ℝ) (x : V) : ℝ :=
  if φ x≤r then f x else 0

omit [DecidableEq V] in
theorem SupportedOn.outside {F : Finset V} {f : V → ℝ} (hf : SupportedOn f F) (φ : V → ℝ) (r : ℝ) :
    SupportedOn (outside φ r f) F := by
  intro x hx
  exact hf x (fun h => hx (show WeakMono.outside φ r f x=0 by unfold WeakMono.outside; rw [h,ite_self]))

omit [DecidableEq V] in
theorem SupportedOn.inside {F : Finset V} {f : V → ℝ} (hf : SupportedOn f F) (φ : V → ℝ) (r : ℝ) :
    SupportedOn (inside φ r f) F := by
  intro x hx
  exact hf x (fun h => hx (show WeakMono.inside φ r f x=0 by unfold WeakMono.inside; rw [h,ite_self]))

omit [DecidableEq V] in
theorem outside_add (φ : V → ℝ) (r : ℝ) (f g : V → ℝ) :
    outside φ r (f+g)=outside φ r f+outside φ r g := by
  funext x
  simp only [outside,Pi.add_apply,ite_add_ite]
  simp

omit [DecidableEq V] in
theorem inside_add_outside (φ : V → ℝ) (r : ℝ) (f : V → ℝ) :
    inside φ r f+outside φ r f=f := by
  funext x
  simp only [inside,outside,Pi.add_apply]
  by_cases h : φ x≤r <;> simp [h]

namespace WeightedGraph

variable (G : WeightedGraph V)

omit [DecidableEq V] in
theorem Pn_add_functions (n : ℕ) (f g : V → ℝ) : G.Pn n (f+g)=G.Pn n f+G.Pn n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    simp [Pn,ih,mul_add,Finset.sum_add_distrib]

omit [DecidableEq V] in
theorem Pn_sub_functions (n : ℕ) (f g : V → ℝ) : G.Pn n (f-g)=G.Pn n f-G.Pn n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    simp [Pn,ih,mul_sub,Finset.sum_sub_distrib]

/-- Off-diagonal propagation on a locally finite graph with counting mass. -/
theorem Pn_offDiagonal_counting (hm : ∀ x, G.m x=1) (φ : V → ℝ)
    (hφ : ∀ x y, G.c x y≠0 → |φ x-φ y|≤1) {f : V → ℝ} {F : Finset V}
    (hF : SupportedOn f F) (L d : ℝ) (hd : 0≤d) (hf : ∀ x, L<φ x → f x=0)
    {n : ℕ} (hn : 0<n) :
    l2Norm (outside φ (L+d) (G.Pn n f))≤2*Real.exp (-(d^2)/(2*n))*l2Norm f := by
  let D := F.biUnion (G.reachUpTo (n+1))
  let H := G.restrict D
  have hD (x : V) (hx : x∈F) (y : V) (hy : y∈G.reachUpTo (n+1) x) : y∈D :=
    Finset.mem_biUnion.mpr ⟨x,hx,hy⟩
  have hFD : F⊆D := fun x hx => hD x hx x (G.self_mem_reachUpTo _ x)
  have hP : SupportedOn (G.Pn n f) D := (G.Pn_supported f F hF n).mono fun x hx => by
    obtain ⟨y,hy,h⟩ := Finset.mem_biUnion.mp hx
    exact hD y hy x (G.mem_reachUpTo_mono (by omega) h)
  have hφ' (x y : ↥D) (he : H.c x y≠0) : |φ x-φ y|≤1 := by
    by_cases h : (x:V)=(y:V)
    · rw [h,sub_self,abs_zero]; norm_num
    · have h' : H.c x y=G.c x y := by change G.restrictC D x y=_; rw [restrictC,ite_eq_right h]
      exact hφ x y (fun h₀ => he (h'.trans h₀))
  have he : H.Pf n (f ∘ Subtype.val) = (G.Pn n f) ∘ Subtype.val :=
    funext (G.restrict_Pf_eq D F n hD f hF le_rfl)
  have h :=
    H.Pf_offDiagonal_sq (φ ∘ Subtype.val) L d hd hφ' (f ∘ Subtype.val) (fun x hx => hf x hx) n hn
  dsimp only at h
  rw [he,G.restrict_ip_eq_sqNorm hm (hF.mono hFD)] at h
  change √(H.ip ((outside φ (L+d) (G.Pn n f)) ∘ Subtype.val)
    ((outside φ (L+d) (G.Pn n f)) ∘ Subtype.val))≤_ at h
  rw [G.restrict_ip_eq_sqNorm hm (hP.outside φ (L+d))] at h
  exact h

private theorem tail_split (hm : ∀ x, G.m x=1) (φ : V → ℝ)
    (hφ : ∀ x y, G.c x y≠0 → |φ x-φ y|≤1) {f : V → ℝ} {F : Finset V}
    (hF : SupportedOn f F) {m k : ℕ} (hk : 0<k) (r s : ℝ) (hs : s≤r) :
    l2Norm (outside φ r (G.Pn (k+m) f)) ≤
      (2*Real.exp (-((r-s)^2)/(2*k)))*l2Norm (G.Pn m f)+l2Norm (outside φ s (G.Pn m f)) := by
  let u := G.Pn m f
  let v := inside φ s u
  let w := outside φ s u
  let T := F.biUnion (G.reachUpTo m)
  have hu : SupportedOn u T := G.Pn_supported f F hF m
  have hv : SupportedOn v T := hu.inside _ _
  have hw : SupportedOn w T := hu.outside _ _
  have he : G.Pn (k+m) f=G.Pn k v+G.Pn k w := by
    rw [← G.Pn_add_functions,show v+w=u from inside_add_outside φ s u,G.Pn_add_apply]
  have hv' := (G.Pn_supported v T hv k).outside φ r
  have hw' := (G.Pn_supported w T hw k).outside φ r
  rw [he,outside_add]
  refine (l2Norm_add_le hv' hw').trans (add_le_add ?_ ?_)
  · have h := G.Pn_offDiagonal_counting hm φ hφ hv s (r-s) (sub_nonneg.mpr hs)
      (fun x hx => ite_eq_right (not_le.mpr hx)) hk
    rw [show s+(r-s)=r by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_left (l2Norm_cut_le hu (fun x => φ x≤s)) (by positivity))
  · exact (l2Norm_cut_le (G.Pn_supported w T hw k) (fun x => r<φ x)).trans
      (Real.sqrt_le_sqrt (G.sqNorm_Pn_le hm hw k))

private theorem exp_gain {α z c : ℝ} (hα : 0≤α) (h : (α+1)*Real.log 2≤c*z) :
    (2:ℝ)^α*Real.exp (-(c*z))≤1/2 := by
  rw [Real.rpow_def_of_pos (by norm_num),← Real.exp_add,show (1/2:ℝ)=Real.exp (-Real.log 2) by
    rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num]
  exact Real.exp_le_exp.mpr (by linarith)

set_option maxHeartbeats 800000 in
/-- A polynomial L² smoothing estimate and finite-scale initial support
imply an L² Gaussian tail via a two-time split. -/
theorem l2_gaussian_tail (hmass : ∀ x, G.m x=1) (φ : V → ℝ)
    (hφ : ∀ x y, G.c x y≠0 → |φ x-φ y|≤1) {f : V → ℝ} {F : Finset V}
    (hF : SupportedOn f F) {L α A : ℝ} (hL : 0≤L) (hα : 0≤α) (hA : 0<A)
    (hf : ∀ x, L<φ x → f x=0)
    (hs : ∀ n : ℕ, l2Norm (G.Pn n f)≤A*((n+1:ℕ):ℝ)^(-α)) :
    ∃ C : ℝ, C=A*Real.exp (max (L^2) (2048*((α+2)*Real.log 2))/256) ∧
      0<C ∧ ∀ (n : ℕ) (r : ℝ), 0≤r →
      l2Norm (outside φ r (G.Pn n f))≤C*((n+1:ℕ):ℝ)^(-α)*
        Real.exp (-(r^2/((n+1:ℕ):ℝ))/256) := by
  let Z := max (L^2) (2048*((α+2)*Real.log 2))
  have hZ : 0≤Z := (sq_nonneg L).trans (le_max_left _ _)
  let C := A*Real.exp (Z/256)
  have hC : 0<C := by dsimp [C]; positivity
  have hAC : A≤C := le_mul_of_one_le_right hA.le (Real.one_le_exp_iff.mpr (by positivity))
  refine ⟨C,rfl,hC,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hr
    let N := ((n+1:ℕ):ℝ)
    have hN : 0<N := by dsimp [N]; positivity
    let z := r^2/N
    have hz : 0≤z := by dsimp [z]; positivity
    change _ ≤ C*N^(-α)*Real.exp (-z/256)
    by_cases hsmall : z≤Z
    · have hPn := G.Pn_supported f F hF n
      refine ((l2Norm_cut_le hPn (fun x => r<φ x)).trans (hs n)).trans ?_
      change A*N^(-α)≤_
      dsimp only [C]
      rw [mul_right_comm A, mul_assoc,← Real.exp_add]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by linarith))
    by_cases hn : n=0
    · have hLr : L≤r := by
        have h₀ : z=r^2 := by simp [z,N,hn]
        rw [h₀] at hsmall
        exact le_of_sq_le_sq ((le_max_left (L^2) _).trans (lt_of_not_ge hsmall).le) hr
      have he : outside φ r (G.Pn n f)=0 := by
        subst n
        funext x
        dsimp only [Pn,outside,Pi.zero_apply]
        by_cases hx : r<φ x
        · rw [ite_eq_left hx,hf x (hLr.trans_lt hx)]
        · rw [ite_eq_right hx]
      rw [he]
      simpa [l2Norm,sqNorm] using (show 0≤C*N^(-α)*Real.exp (-z/256) by positivity)
    let m := n/2
    let k := n-m
    let s := (7/8:ℝ)*r
    have hm : m<n := by dsimp [m]; omega
    have hk : 0<k := by dsimp [k]; omega
    have hks : k+m=n := by dsimp [k]; omega
    have hk' : (k:ℝ)≤N := by
      have H : k≤n+1 := by dsimp [k]; omega
      dsimp only [N]
      exact_mod_cast H
    have hM : 0<((m+1:ℕ):ℝ) := by positivity
    have hs0 : 0≤s := by dsimp [s]; positivity
    have hsr : s≤r := by dsimp [s]; linarith
    have hM1 : N/2≤((m+1:ℕ):ℝ) := by
      have H : n+1≤2*(m+1) := by dsimp [m]; omega
      exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by dsimp only [N]; exact_mod_cast (by omega : n+1≤(m+1)*2))
    have hM2 : ((m+1:ℕ):ℝ)≤(2/3:ℝ)*N := by
      have H : 3*(m+1)≤2*(n+1) := by dsimp [m]; omega
      have H' : (3:ℝ)*((m+1:ℕ):ℝ)≤2*N := by dsimp only [N]; exact_mod_cast H
      linarith
    have hP : ((m+1:ℕ):ℝ)^(-α)≤2^α*N^(-α) := by
      have h := Real.rpow_le_rpow_of_nonpos (show 0<N/2 by positivity) hM1 (by linarith : -α≤0)
      rw [Real.div_rpow hN.le (by norm_num : (0:ℝ)≤2),Real.rpow_neg (by norm_num : (0:ℝ)≤2),
        div_inv_eq_mul,mul_comm (N^(-α))] at h
      exact h
    have hE1 : Real.exp (-((r-s)^2)/(2*k))≤Real.exp (-(2*z/256)) := by
      apply Real.exp_le_exp.mpr
      have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
      have h := div_le_div_of_nonneg_left (sq_nonneg (r-s)) (by positivity : 0<2*(k:ℝ))
        (mul_le_mul_of_nonneg_left hk' (by norm_num : (0:ℝ)≤2))
      have he : (r-s)^2/(2*N)=2*z/256 := by dsimp only [s,z]; ring
      rw [he] at h
      rwa [neg_div,neg_le_neg_iff]
    have hE2 : Real.exp (-(s^2/((m+1:ℕ):ℝ))/256)≤Real.exp (-((9/8)*z/256)) := by
      apply Real.exp_le_exp.mpr
      have h := div_le_div_of_nonneg_left (sq_nonneg s) hM hM2
      have h' : (9/8)*z≤s^2/((2/3:ℝ)*N) := by
        have he : s^2/((2/3:ℝ)*N)=(147/128)*z := by dsimp only [s,z]; ring
        rw [he]
        exact mul_le_mul_of_nonneg_right (by norm_num : (9/8:ℝ)≤147/128) hz
      have H := h'.trans h
      linarith
    have hlarge : (α+2)*Real.log 2≤z/2048 := by
      linarith only [le_max_right (L^2) (2048*((α+2)*Real.log 2)),lt_of_not_ge hsmall]
    have hGain₁ : (2:ℝ)^(α+1)*Real.exp (-(z/256))≤1/2 := by
      have H : ((α+1)+1)*Real.log 2≤(1/256)*z := by
        have h := Real.log_pos (by norm_num : (1:ℝ)<2)
        nlinarith only [hlarge,hz]
      simpa only [one_div,mul_comm (256:ℝ)⁻¹,← div_eq_mul_inv] using
        (exp_gain (by linarith : 0≤α+1) H)
    have hGain₂ : (2:ℝ)^α*Real.exp (-(z/2048))≤1/2 := by
      have H : (α+1)*Real.log 2≤(1/2048)*z := by
        linarith only [hlarge,Real.log_pos (by norm_num : (1:ℝ)<2)]
      simpa only [one_div,mul_comm (2048:ℝ)⁻¹,← div_eq_mul_inv] using (exp_gain hα H)
    have h1 : 2*Real.exp (-((r-s)^2)/(2*k))*l2Norm (G.Pn m f)≤
        (C*N^(-α)*Real.exp (-z/256))/2 := by
      calc
        _ ≤ 2*Real.exp (-(2*z/256))*(A*(2^α*N^(-α))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hE1 (by norm_num)) ?_ (l2Norm_nonneg _) (by positivity)
          exact (hs m).trans (mul_le_mul_of_nonneg_left hP hA.le)
        _ = A*N^(-α)*Real.exp (-z/256)*((2:ℝ)^(α+1)*Real.exp (-(z/256))) := by
          rw [Real.rpow_add_one (by norm_num)]
          rw [show -(2*z/256) = -z/256+(-(z/256)) by ring,Real.exp_add]
          ring
        _ ≤ _ := by
          have h := mul_le_mul hAC hGain₁ (by positivity : 0≤(2:ℝ)^(α+1)*Real.exp (-(z/256))) hC.le
          nlinarith only [mul_le_mul_of_nonneg_right h (show 0≤N^(-α)*Real.exp (-z/256) by positivity)]
    have h2 : l2Norm (outside φ s (G.Pn m f))≤(C*N^(-α)*Real.exp (-z/256))/2 := by
      calc
        _ ≤ C*((m+1:ℕ):ℝ)^(-α)*Real.exp (-(s^2/((m+1:ℕ):ℝ))/256) := ih m hm s hs0
        _ ≤ C*(2^α*N^(-α))*Real.exp (-((9/8)*z/256)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hP hC.le) hE2 (by positivity) (by positivity)
        _ = C*N^(-α)*Real.exp (-z/256)*(2^α*Real.exp (-(z/2048))) := by
          rw [show -((9/8)*z/256)=-z/256+(-(z/2048)) by ring,Real.exp_add]
          ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hGain₂ (by positivity)).trans_eq (by ring)
    have h := G.tail_split hmass φ hφ hF (m := m) hk r s hsr
    rw [hks] at h
    linarith only [h,h1,h2]

end WeightedGraph

end WeakMono
