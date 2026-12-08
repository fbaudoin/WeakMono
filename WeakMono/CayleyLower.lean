import WeakMono.CayleyUpper
import WeakMono.KernelChaining

/-! Near-diagonal lower bounds for the polynomial-growth Cayley walk. -/

open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace WeakMono.Cayley

variable {Γ : Type} [Group Γ] [DecidableEq Γ]
variable (S : Finset Γ) (hS1 : (1 : Γ)∉S) (hSs : ∀ a∈S, a⁻¹∈S)
variable (hne : S.Nonempty)

include hne in
theorem row_sqNorm_eq_diag (n : ℕ) (x : Γ) :
    sqNorm (kernelRow S hS1 hSs n x)=kernelRow S hS1 hSs (n+n) x x := by
  let G := graph S hS1 hSs
  rw [sqNorm_eq_sum (row_supported S hS1 hSs n x)]
  simp_rw [pow_two]
  exact rowPairing_eq S hS1 hSs hne n n x x (G.reach n x) (Finset.Subset.rfl)

include hne in
theorem row_sqNorm_constant (n : ℕ) (x y : Γ) :
    sqNorm (kernelRow S hS1 hSs n x)=sqNorm (kernelRow S hS1 hSs n y) := by
  rw [row_sqNorm_eq_diag S hS1 hSs hne, row_sqNorm_eq_diag S hS1 hSs hne]
  change ((graph S hS1 hSs).transN (n+n) x x:ℝ)=((graph S hS1 hSs).transN (n+n) y y:ℝ)
  have he (z : Γ) : (graph S hS1 hSs).transN (n+n) z z=(graph S hS1 hSs).transN (n+n) 1 1 := by
    simpa using transN_left S hS1 hSs hne (n+n) z 1 1
  rw [he x,he y]

include hne in
theorem row_sqNorm_diff_identity (n : ℕ) (x y : Γ) :
    sqNorm (kernelDiff S hS1 hSs n x y)=
      2*sqNorm (kernelRow S hS1 hSs n x)-2*kernelRow S hS1 hSs (n+n) x y := by
  let G := graph S hS1 hSs
  let F := G.couplingSet n x y
  let f := kernelRow S hS1 hSs n x
  let g := kernelRow S hS1 hSs n y
  have hf : SupportedOn f F := (row_supported S hS1 hSs n x).mono Finset.subset_union_left
  have hg : SupportedOn g F := (row_supported S hS1 hSs n y).mono Finset.subset_union_right
  have hfg := rowPairing_eq S hS1 hSs hne n n x y F Finset.subset_union_left
  change (∑ z ∈ F,f z*g z)=_ at hfg
  rw [sqNorm_eq_sum (diff_supported S hS1 hSs n x y)]
  change (∑ z ∈ F,(f z-g z)^2)=_
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
  rw [← sqNorm_eq_sum hf,← sqNorm_eq_sum hg,hfg,row_sqNorm_constant S hS1 hSs hne n y x]
  ring

include hne in
private theorem diagonal_lower (hconn : (graph S hS1 hSs).Connected) {D : ℝ} (hD : 0<D)
    (hV : (graph S hS1 hSs).VolGrowth D) :
    ∃ c : ℝ, 0<c ∧ ∀ n : ℕ, 1≤n → ∀ x, c*(n:ℝ)^(-(D/2))≤sqNorm (kernelRow S hS1 hSs n x) := by
  let G := graph S hS1 hSs
  obtain ⟨C,hC,hU⟩ := gaussian_upper S hS1 hSs hne hconn hD hV
  obtain ⟨_,CV,_,hVol⟩ := (show G.VolGrowth D from hV)
  have hU' : ∀ n : ℕ, 1≤n → ∀ x y, (G.heatKernel n x y:ℝ)≤C*(n:ℝ)^(-(D/2))*
      Real.exp (-(1/4608)*((G.dist x y:ℝ)/(n:ℝ)^(1/(2:ℝ)))^((2:ℝ)/((2:ℝ)-1))) := by
    simpa only [show (2:ℝ)/(2-1)=2 by norm_num] using hU
  obtain ⟨A,hA,hM⟩ := G.firstMoment_of_upper hD (by norm_num : (2:ℝ)≤2) hC
    (by norm_num : 0<(1/4608:ℝ)) hU' (fun x r hr => (hVol x r hr).2)
  obtain ⟨_,C₀,_,hC₀,hV'⟩ := G.VB_growth_real hconn hV
  let K := max 1 (2*A)
  have hK : 0<K := (by norm_num : (0:ℝ)<1).trans_le (le_max_left _ _)
  let c := (4*C₀*K^D)⁻¹
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨c,hc,fun n hn x => ?_⟩
  let f := kernelRow S hS1 hSs n x
  let F := G.reach n x
  let R := K*(n:ℝ)^(1/(2:ℝ))
  have hR : 1≤R := one_le_mul_of_one_le_of_one_le (le_max_left _ _)
    (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
  have hR' : 0<R := by linarith
  let B := G.ballF ⌊R⌋₊ x
  have hd (z : Γ) (hz : z∉B) : R < (G.dist x z:ℝ) := by
    by_contra hn
    exact hz ((G.mem_ballF hconn).mpr (Nat.le_floor (le_of_not_gt hn)))
  let I := F.filter (fun z => z∉B)
  have hI : ∑ z ∈ I,f z≤1/2 := by
    have H := hM n hn x I
    have h := Finset.sum_le_sum (s := I) (fun z hz =>
      mul_le_mul_of_nonneg_left (hd z (Finset.mem_filter.mp hz).2).le (row_nonneg S hS1 hSs n x z))
    rw [← Finset.sum_mul] at h
    change (∑ z ∈ I,f z)*R≤∑ z ∈ I,f z*(G.dist x z:ℝ) at h
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    have h' := (le_div_iff₀ hR').mpr (h.trans H)
    dsimp only [R] at h'
    have hR₀ : (n:ℝ)^(1/(2:ℝ))≠0 := by positivity
    rw [mul_div_mul_right _ _ hR₀] at h'
    have h₂ : A/K≤1/2 := (div_le_div_iff₀ hK (by norm_num)).mpr (by linarith [le_max_right (1:ℝ) (2*A)])
    linarith
  have hB : 1/2≤∑ z ∈ B,f z := by
    have he : ∑ z ∈ F.filter (fun z => z∈B),f z=∑ z ∈ B,f z := by
      exact Finset.sum_subset (fun z hz => (Finset.mem_filter.mp hz).2)
        (fun z hz hz' => (row_supported S hS1 hSs n x).zero_of_not_mem
          (fun h => hz' (Finset.mem_filter.mpr ⟨h,hz⟩)))
    have hh := Finset.sum_filter_add_sum_filter_not F (fun z => z∈B) f
    rw [he,row_rowSum S hS1 hSs] at hh
    linarith
  have hcs : (∑ z ∈ B,f z)^2≤(B.card:ℝ)*(∑ z ∈ B,f z^2) := by
    have h := WeightedGraph.cs_aux B f (fun _ => 1) (fun z => f z^2)
      (fun _ => by norm_num) (fun _ => by positivity) (fun _ => by simp)
    simpa [nsmul_eq_mul] using h
  have hF : SupportedOn f (B∪F) := (row_supported S hS1 hSs n x).mono Finset.subset_union_right
  have hmass : (B.card:ℝ)≤C₀*R^D := by
    have h := (hV' x R hR).2
    simpa [WeightedGraph.VB,G,WeightedGraph.cayley_m S hS1 hSs hne,B] using h
  have hsum : ∑ z ∈ B,f z^2≤sqNorm f := by
    rw [sqNorm_eq_sum hF]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => sq_nonneg _)
  have hsq : (1/4:ℝ)≤(C₀*R^D)*sqNorm f := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hB 2
    norm_num at h
    exact h.trans (hcs.trans (mul_le_mul hmass hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hRD : R^D=K^D*(n:ℝ)^(D/2) := by
    dsimp only [R]
    rw [Real.mul_rpow hK.le (by positivity),← Real.rpow_mul hn'.le,show 1/(2:ℝ)*D=D/2 by ring]
  rw [hRD] at hsq
  change (4*C₀*K^D)⁻¹*(n:ℝ)^(-(D/2))≤sqNorm f
  rw [Real.rpow_neg hn'.le,← mul_inv_rev,inv_eq_one_div,div_le_iff₀ (by positivity)]
  nlinarith only [hsq]

include hne in
/-- The diagonal lower bound and the energy estimate give a near-diagonal
lower profile at even times. -/
theorem gaussian_near_diagonal (hconn : (graph S hS1 hSs).Connected) {D : ℝ} (hD : 0<D)
    (hV : (graph S hS1 hSs).VolGrowth D) :
    ∃ c ρ : ℝ, 0<c ∧ 0<ρ ∧ ∀ n : ℕ, 1≤n → ∀ x y,
      ((graph S hS1 hSs).dist x y:ℝ)≤ρ*(n:ℝ)^(1/(2:ℝ)) →
      c*(n:ℝ)^(-D/2)≤((graph S hS1 hSs).heatKernel (n+n) x y:ℝ) := by
  let G := graph S hS1 hSs
  obtain ⟨a,ha,hl⟩ := diagonal_lower S hS1 hSs hne hconn hD hV
  obtain ⟨B,hB,hg⟩ := gradient_l2_smoothing S hS1 hSs hne hconn hD hV
  let ρ := √a/B
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  refine ⟨a/2,ρ,by positivity,hρ,fun n hn x y hd => ?_⟩
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hN : (n:ℝ)≤((n+1:ℕ):ℝ) := by push_cast; linarith
  have hP := Real.rpow_le_rpow_of_nonpos hn' hN (by linarith : -D/4-1/2≤0)
  have h := hg n x y
  have h₁ := h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hd hB.le) hP (by positivity) (by positivity))
  have he : B*(ρ*(n:ℝ)^(1/(2:ℝ)))*(n:ℝ)^(-D/4-1/2)=√a*(n:ℝ)^(-D/4) := by
    dsimp only [ρ]
    rw [← mul_assoc, mul_comm B (√a/B),div_mul_cancel₀ _ hB.ne',mul_assoc,← Real.rpow_add hn']
    congr 2
    ring
  rw [he] at h₁
  have hsq := pow_le_pow_left₀ (l2Norm_nonneg _) h₁ 2
  rw [l2Norm_sq,mul_pow,Real.sq_sqrt ha.le,← Real.rpow_two,← Real.rpow_mul hn'.le,
    show (-D/4)*2=-(D/2) by ring,row_sqNorm_diff_identity S hS1 hSs hne] at hsq
  rw [heat_eq_transN S hS1 hSs hne,show -D/2=-(D/2) by ring]
  exact (by linarith only [hsq,hl n hn x] :
    a/2*(n:ℝ)^(-(D/2))≤kernelRow S hS1 hSs (n+n) x y)

include hne in
theorem subGaussian (hconn : (graph S hS1 hSs).Connected) {D : ℝ} (hD : 0<D)
    (hV : (graph S hS1 hSs).VolGrowth D) : (graph S hS1 hSs).SubGaussian D 2 := by
  let G := graph S hS1 hSs
  obtain ⟨C,hC,hU⟩ := gaussian_upper S hS1 hSs hne hconn hD hV
  obtain ⟨c,ρ,hc,hρ,hL⟩ := gaussian_near_diagonal S hS1 hSs hne hconn hD hV
  exact G.subGaussian_of_upper_and_nearDiagonal hconn (WeightedGraph.cayley_DiagLB S hS1 hSs hne)
    (graph_edgeLB S hS1 hSs hne) hD le_rfl hV hC (by norm_num : 0<(1/4608:ℝ))
    (by simpa only [show (2:ℝ)/(2-1)=2 by norm_num] using hU) hc hρ hL

end WeakMono.Cayley
