import WeakMono.CayleyNash
import WeakMono.HeatTails

/-! Quadratic smoothing and Gaussian tails of Cayley kernel differences. -/

open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace WeakMono.Cayley

variable {Γ : Type} [Group Γ] [DecidableEq Γ]
variable (S : Finset Γ) (hS1 : (1 : Γ)∉S) (hSs : ∀ a∈S, a⁻¹∈S)
variable (hne : S.Nonempty)

abbrev kernelDiff (n : ℕ) (x y : Γ) : Γ → ℝ :=
  kernelRow S hS1 hSs n x-kernelRow S hS1 hSs n y

theorem diff_supported (n : ℕ) (x y : Γ) :
    SupportedOn (kernelDiff S hS1 hSs n x y) ((graph S hS1 hSs).couplingSet n x y) := by
  intro z hz
  by_contra hn
  have hx : z∉(graph S hS1 hSs).reach n x := fun h => hn (Finset.mem_union_left _ h)
  have hy : z∉(graph S hS1 hSs).reach n y := fun h => hn (Finset.mem_union_right _ h)
  exact hz (by
    change kernelRow S hS1 hSs n x z-kernelRow S hS1 hSs n y z=0
    rw [(row_supported S hS1 hSs n x).zero_of_not_mem hx,(row_supported S hS1 hSs n y).zero_of_not_mem hy,sub_self])

include hne in
theorem kernelRow_translate (n : ℕ) (x z : Γ) :
    kernelRow S hS1 hSs n x z=kernelRow S hS1 hSs n 1 (z⁻¹*x) := by
  have h := transN_left S hS1 hSs hne n z⁻¹ z x
  rw [inv_mul_cancel] at h
  change ((graph S hS1 hSs).transN n x z:ℝ)=_
  rw [transN_symm S hS1 hSs hne n x z,← h]

include hne in
theorem sqNorm_diff_le_energy (hconn : (graph S hS1 hSs).Connected) (n : ℕ) (x y : Γ) :
    ENNReal.ofReal (sqNorm (kernelDiff S hS1 hSs n x y))≤
      ENNReal.ofReal (2*(S.card:ℝ)*((graph S hS1 hSs).dist x y:ℝ)^2) *
        ((graph S hS1 hSs).NH 2 1 (kernelRow S hS1 hSs n 1) ^ (2:ℝ)) := by
  let G := graph S hS1 hSs
  let f := kernelRow S hS1 hSs n 1
  let g := x⁻¹*y
  let e : Γ≃Γ := (Equiv.inv Γ).trans (Equiv.mulRight x)
  have h₀ (z : Γ) : e z*g=z⁻¹*y := by
    change (z⁻¹*x)*(x⁻¹*y)=_
    group
  have he (z : Γ) : kernelDiff S hS1 hSs n x y z=f (e z)-f (e z*g) := by
    change kernelRow S hS1 hSs n x z-kernelRow S hS1 hSs n y z=_
    rw [kernelRow_translate S hS1 hSs hne n x z,kernelRow_translate S hS1 hSs hne n y z,h₀]
    rfl
  rw [ofReal_sqNorm (diff_supported S hS1 hSs n x y)]
  simp_rw [he]
  have h := e.tsum_eq (fun z => ENNReal.ofReal ((f z-f (z*g))^2))
  change (∑' z,ENNReal.ofReal ((f (e z)-f (e z*g))^2))≤_
  rw [h,dist_eq_word S hS1 hSs hne x y]
  exact sqSum_translate_le S hS1 hSs hconn g f

include hne in
theorem gradient_l2_smoothing (hconn : (graph S hS1 hSs).Connected) {D : ℝ} (hD : 0<D)
    (hV : (graph S hS1 hSs).VolGrowth D) :
    ∃ B : ℝ, 0<B ∧ ∀ (n : ℕ) (x y : Γ),
      l2Norm (kernelDiff S hS1 hSs n x y)≤
        B*((graph S hS1 hSs).dist x y:ℝ)*((n+1:ℕ):ℝ)^(-D/4-1/2) := by
  let G := graph S hS1 hSs
  obtain ⟨A,hA,hS⟩ := row_l2_smoothing S hS1 hSs hne hconn hD hV
  let α := D/4
  have hα : 0≤α := by dsimp [α]; positivity
  let K := 16*(S.card:ℝ)*A^2*2^(2*α)
  have hSc : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hK : 0<K := by dsimp [K]; positivity
  let B := max (2*A) (√K)
  have hB : 0<B := (by positivity : 0<2*A).trans_le (le_max_left _ _)
  refine ⟨B,hB,fun n x y => ?_⟩
  let N := ((n+1:ℕ):ℝ)
  let d := (G.dist x y:ℝ)
  by_cases hxy : x=y
  · subst y
    simp [kernelDiff,l2Norm,sqNorm]; positivity
  have hd : 1≤d := by
    dsimp only [d]
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (fun hz => hxy (hconn.dist_eq_zero_iff.mp hz)) : 1≤G.dist x y)
  by_cases hn : n=0
  · subst n
    have H := l2Norm_sub_le (row_supported S hS1 hSs 0 x) (row_supported S hS1 hSs 0 y)
    change l2Norm (kernelDiff S hS1 hSs 0 x y)≤B*d*((0+1:ℕ):ℝ)^(-D/4-1/2)
    norm_num only [zero_add,Nat.cast_one,Real.one_rpow,mul_one]
    have hx := hS 0 x
    have hy := hS 0 y
    norm_num at hx hy
    exact H.trans ((by linarith only [hx,hy] : l2Norm (kernelRow S hS1 hSs 0 x) +
      l2Norm (kernelRow S hS1 hSs 0 y)≤2*A).trans ((le_max_left _ _).trans
        (le_mul_of_one_le_right hB.le hd)))
  have hN : 0<N := by dsimp [N]; positivity
  let m := n/2
  let k := n-m
  have hk : 0<k := by dsimp [k,m]; omega
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have he : k+m=n := by dsimp [k,m]; omega
  let f := kernelRow S hS1 hSs m 1
  let E := G.NH 2 1 (kernelRow S hS1 hSs n 1) ^ (2:ℝ)
  have h := G.energy_decay (WeightedGraph.cayley_DiagLB S hS1 hSs hne) f _ (row_supported S hS1 hSs m 1) k
  rw [Pn_row S hS1 hSs hne,he,← G.NH_one (by norm_num)] at h
  have hmG (z : Γ) : G.m z=1 := WeightedGraph.cayley_m S hS1 hSs hne z
  simp only [hmG,NNReal.coe_one,mul_one] at h
  rw [← sqNorm_eq_sum (row_supported S hS1 hSs m 1)] at h
  have hE : E≤ENNReal.ofReal (2*sqNorm f/(k:ℝ)) := by
    have hk0 : (k:ℝ≥0∞)≠0 := by exact_mod_cast hk.ne'
    have hkt : (k:ℝ≥0∞)≠⊤ := by finiteness
    have H₂ := mul_le_mul_right h (k:ℝ≥0∞)⁻¹
    change (k:ℝ≥0∞)⁻¹*((k:ℝ≥0∞)*E) ≤ _ at H₂
    rw [← mul_assoc,ENNReal.inv_mul_cancel hk0 hkt,one_mul,
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_inv_of_pos hk',← ENNReal.ofReal_mul (by positivity)] at H₂
    simpa [f,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using H₂
  have hkN : N≤4*(k:ℝ) := by
    dsimp only [N]
    have h : n+1≤4*k := by dsimp [k,m]; omega
    exact_mod_cast h
  have hmN : N/2≤((m+1:ℕ):ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    dsimp only [N]
    exact_mod_cast (show n+1≤(m+1)*2 by dsimp [m]; omega)
  have hInv : 1/(k:ℝ)≤4/N := (div_le_div_iff₀ hk' hN).mpr (by simpa using hkN)
  have hP : ((m+1:ℕ):ℝ)^(-α)≤2^α*N^(-α) := by
    have h := Real.rpow_le_rpow_of_nonpos (show 0<N/2 by positivity) hmN (neg_nonpos.mpr hα)
    rw [Real.div_rpow hN.le (by norm_num : (0:ℝ)≤2),Real.rpow_neg (by norm_num : (0:ℝ)≤2),
      div_inv_eq_mul,mul_comm (N^(-α))] at h
    exact h
  have hsm : l2Norm f≤A*((m+1:ℕ):ℝ)^(-α) := by simpa only [α,neg_div] using hS m 1
  have hnF : l2Norm f≤A*(2^α*N^(-α)) := hsm.trans (mul_le_mul_of_nonneg_left hP hA.le)
  have hF : sqNorm f≤A^2*2^(2*α)*N^(-2*α) := by
    have h := pow_le_pow_left₀ (l2Norm_nonneg f) hnF 2
    rw [l2Norm_sq,mul_pow,mul_pow,← Real.rpow_two (2^α),← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
      ← Real.rpow_two (N^(-α)),← Real.rpow_mul hN.le,show α*2=2*α by ring,show (-α)*2= -2*α by ring] at h
    rw [mul_assoc]
    exact h
  have hQ : sqNorm (kernelDiff S hS1 hSs n x y)≤K*d^2*N^(-2*α-1) := by
    have h₁ := (sqNorm_diff_le_energy S hS1 hSs hne hconn n x y).trans (mul_le_mul_right hE _)
    change _≤ENNReal.ofReal (2*(S.card:ℝ)*d^2)*ENNReal.ofReal (2*sqNorm f/(k:ℝ)) at h₁
    rw [← ENNReal.ofReal_mul (by positivity)] at h₁
    have hf0 := sqNorm_nonneg f
    have hp : 0≤2*(S.card:ℝ)*d^2*(2*sqNorm f/(k:ℝ)) := by positivity
    have h₂ := (ENNReal.ofReal_le_ofReal_iff hp).mp h₁
    refine h₂.trans ?_
    have h₃ : sqNorm f*(1/(k:ℝ))≤(A^2*2^(2*α)*N^(-2*α))*(4/N) :=
      mul_le_mul hF hInv (by positivity) (by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0≤4*(S.card:ℝ)*d^2 by positivity)
    rw [Real.rpow_sub hN,Real.rpow_one]
    dsimp only [K]
    convert h₄ using 1 <;> ring
  change l2Norm _≤B*d*N^(-D/4-1/2)
  apply le_of_sq_le_sq _ (by positivity)
  rw [l2Norm_sq,mul_pow,mul_pow,← Real.rpow_two (N^_),← Real.rpow_mul hN.le,
    show (-D/4-1/2)*2= -2*α-1 by dsimp [α]; ring]
  refine hQ.trans ?_
  have hB' : K≤B^2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg K) (le_max_right (2*A) (√K)) 2
    rw [Real.sq_sqrt hK.le] at h
    exact h
  gcongr

theorem distance_lipschitz (hconn : (graph S hS1 hSs).Connected) (x : Γ) :
    ∀ y z, (graph S hS1 hSs).c y z≠0 →
      |((graph S hS1 hSs).dist x y:ℝ)-((graph S hS1 hSs).dist x z:ℝ)|≤1 := by
  let G := graph S hS1 hSs
  intro y z h
  have h₀ := G.dist_le_one_of_c_ne_zero h
  have h₁ := G.dist_triangle hconn x y z
  have h₂ := G.dist_triangle hconn x z y
  rw [G.dist_comm' z y] at h₂
  have H₁ : (G.dist x z:ℝ)≤(G.dist x y:ℝ)+(G.dist y z:ℝ) := by exact_mod_cast h₁
  have H₂ : (G.dist x y:ℝ)≤(G.dist x z:ℝ)+(G.dist y z:ℝ) := by exact_mod_cast h₂
  have H₀ : (G.dist y z:ℝ)≤1 := by exact_mod_cast h₀
  exact abs_le.mpr ⟨by linarith,by linarith⟩

include hne in
theorem row_gaussian_tail (hconn : (graph S hS1 hSs).Connected) {D : ℝ} (hD : 0<D)
    (hV : (graph S hS1 hSs).VolGrowth D) :
    ∃ C : ℝ, 0<C ∧ ∀ (n : ℕ) (x : Γ) (r : ℝ), 0≤r →
      l2Norm (outside (fun y => ((graph S hS1 hSs).dist x y:ℝ)) r (kernelRow S hS1 hSs n x))≤
        C*((n+1:ℕ):ℝ)^(-D/4)*Real.exp (-(r^2/((n+1:ℕ):ℝ))/256) := by
  let G := graph S hS1 hSs
  obtain ⟨A,hA,hs⟩ := row_l2_smoothing S hS1 hSs hne hconn hD hV
  refine ⟨A*Real.exp (max (0^2) (2048*((D/4+2)*Real.log 2))/256),by positivity,?_⟩
  intro n x r hr
  let f := kernelRow S hS1 hSs 0 x
  have hf (y : Γ) (hy : 0 < (G.dist x y:ℝ)) : f y=0 := by
    have h : x≠y := fun e => by subst y; simp [G.dist_self'] at hy
    simp [f,WeightedGraph.transN,h]
  obtain ⟨C,rfl,hC,h⟩ := G.l2_gaussian_tail (WeightedGraph.cayley_m S hS1 hSs hne)
    (fun y => (G.dist x y:ℝ)) (distance_lipschitz S hS1 hSs hconn x)
    (row_supported S hS1 hSs 0 x) (show (0:ℝ)≤0 by norm_num) (show 0≤D/4 by positivity) hA hf
    (fun n => by rw [Pn_row S hS1 hSs hne,add_zero,show -(D/4)= -D/4 by ring]; exact hs n x)
  have H := h n r hr
  rwa [Pn_row S hS1 hSs hne,add_zero,show -(D/4)= -D/4 by ring] at H

include hne in
theorem gradient_gaussian_tail (hconn : (graph S hS1 hSs).Connected) {D : ℝ} (hD : 0<D)
    (hV : (graph S hS1 hSs).VolGrowth D) :
    ∃ C : ℝ, 0<C ∧ ∀ (n : ℕ) (x y : Γ), (graph S hS1 hSs).toSimpleGraph.Adj x y →
      ∀ r : ℝ, 0≤r →
      l2Norm (outside (fun z => ((graph S hS1 hSs).dist x z:ℝ)) r (kernelDiff S hS1 hSs n x y))≤
        C*((n+1:ℕ):ℝ)^(-D/4-1/2)*Real.exp (-(r^2/((n+1:ℕ):ℝ))/256) := by
  let G := graph S hS1 hSs
  obtain ⟨A,hA,hg⟩ := gradient_l2_smoothing S hS1 hSs hne hconn hD hV
  let α := D/4+1/2
  refine ⟨A*Real.exp (max ((1:ℝ)^2) (2048*((α+2)*Real.log 2))/256),by positivity,?_⟩
  intro n x y hxy r hr
  let f := kernelDiff S hS1 hSs 0 x y
  have hd : (graph S hS1 hSs).dist x y=1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
  have hP (k : ℕ) : G.Pn k f=kernelDiff S hS1 hSs k x y := by
    dsimp only [f,kernelDiff]
    rw [G.Pn_sub_functions,Pn_row S hS1 hSs hne,Pn_row S hS1 hSs hne,add_zero]
  have hf (z : Γ) (hz : 1 < (G.dist x z:ℝ)) : f z=0 := by
    have h₁ : x≠z := by
      intro h
      subst z
      rw [G.dist_self',Nat.cast_zero] at hz
      linarith
    have h₂ : y≠z := by
      intro h
      subst z
      change 1 < ((graph S hS1 hSs).dist x y:ℝ) at hz
      rw [hd,Nat.cast_one] at hz
      exact (lt_irrefl _ hz)
    change (G.transN 0 x z:ℝ)-(G.transN 0 y z:ℝ)=0
    simp [WeightedGraph.transN,h₁,h₂]
  obtain ⟨C,rfl,hC,h⟩ := G.l2_gaussian_tail (WeightedGraph.cayley_m S hS1 hSs hne)
    (fun z => (G.dist x z:ℝ)) (distance_lipschitz S hS1 hSs hconn x)
    (diff_supported S hS1 hSs 0 x y) (show (0:ℝ)≤1 by norm_num) (show 0≤α by dsimp [α]; positivity) hA hf
    (fun k => by rw [hP,show -α= -D/4-1/2 by dsimp [α]; ring]; simpa [hd] using hg k x y)
  have H := h n r hr
  rwa [hP,show -α= -D/4-1/2 by dsimp [α]; ring] at H

end WeakMono.Cayley
