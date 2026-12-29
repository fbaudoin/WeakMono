import WeakMono.CayleyGradient

/-! Gaussian upper estimates for the Cayley heat kernel and its generator gradients. -/

open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace WeakMono

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
theorem absPairing_le_l2 {F : Finset V} {f g : V → ℝ} (hf : SupportedOn f F) (hg : SupportedOn g F) :
    (∑ z ∈ F,|f z*g z|)≤l2Norm f*l2Norm g := by
  apply le_of_sq_le_sq _ (mul_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _))
  rw [mul_pow,l2Norm_sq,l2Norm_sq,sqNorm_eq_sum hf,sqNorm_eq_sum hg]
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F (fun _ _ => by positivity)
    (fun _ _ => by positivity) (fun z _ => by rw [sq_abs,mul_pow])

namespace WeightedGraph

variable (G : WeightedGraph V)

omit [DecidableEq V] in
/-- In an inner product of two localized functions, each term comes from
the tail of one of the functions once the centers are separated. -/
theorem sumPairing_le_tails (hconn : G.Connected) {F : Finset V} {f g : V → ℝ}
    (hf : SupportedOn f F) (hg : SupportedOn g F) (x y : V) (hne : x≠y) :
    |∑ z ∈ F,f z*g z| ≤
      l2Norm (outside (fun z => (G.dist x z:ℝ)) ((G.dist x y:ℝ)/3) f)*l2Norm g +
      l2Norm f*l2Norm (outside (fun z => (G.dist y z:ℝ)) ((G.dist x y:ℝ)/3) g) := by
  let r := (G.dist x y:ℝ)/3
  let f' := outside (fun z => (G.dist x z:ℝ)) r f
  let g' := outside (fun z => (G.dist y z:ℝ)) r g
  have hd : 0 < (G.dist x y:ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (fun hz => hne (hconn.dist_eq_zero_iff.mp hz)) : 0<G.dist x y)
  have he (z : V) : |f z*g z|≤|f' z*g z|+|f z*g' z| := by
    by_cases h : r<(G.dist x z:ℝ)
    · rw [show f' z=f z from ite_eq_left h]
      exact le_add_of_nonneg_right (abs_nonneg _)
    · have h' : r<(G.dist y z:ℝ) := by
        have h₁ : (G.dist x y:ℝ)≤(G.dist x z:ℝ)+(G.dist y z:ℝ) := by
          have H := G.dist_triangle hconn x z y
          rw [G.dist_comm' z y] at H
          exact_mod_cast H
        dsimp only [r] at h ⊢
        by_contra hn
        linarith
      rw [show g' z=g z from ite_eq_left h']
      exact le_add_of_nonneg_left (abs_nonneg _)
  have hf' : SupportedOn f' F := hf.outside _ _
  have hg' : SupportedOn g' F := hg.outside _ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun z _ => he z).trans ?_)
  rw [Finset.sum_add_distrib]
  exact add_le_add (absPairing_le_l2 hf' hg) (absPairing_le_l2 hf hg')

private theorem pairGaussian (hconn : G.Connected) {F : Finset V} {f g : V → ℝ}
    (hf : SupportedOn f F) (hg : SupportedOn g F) (x y : V) {A B N : ℝ} (hN : 0<N)
    (hA : 0≤A) (hB : 0≤B)
    (h₁ : l2Norm f≤A) (h₂ : l2Norm g≤B)
    (ht₁ : l2Norm (outside (fun z => (G.dist x z:ℝ)) ((G.dist x y:ℝ)/3) f)≤
      A*Real.exp (-((G.dist x y:ℝ)^2)/(2304*N)))
    (ht₂ : l2Norm (outside (fun z => (G.dist y z:ℝ)) ((G.dist x y:ℝ)/3) g)≤
      B*Real.exp (-((G.dist x y:ℝ)^2)/(2304*N))) :
    |∑ z ∈ F,f z*g z|≤2*A*B*Real.exp (-((G.dist x y:ℝ)^2)/(2304*N)) := by
  by_cases h : x=y
  · subst y
    simp only [G.dist_self',Nat.cast_zero,zero_pow (by decide : (2:ℕ)≠0),neg_zero,zero_div,Real.exp_zero,mul_one]
    have h := (Finset.abs_sum_le_sum_abs _ _).trans ((absPairing_le_l2 hf hg).trans
      (mul_le_mul h₁ h₂ (l2Norm_nonneg _) hA))
    exact h.trans (by nlinarith only [mul_nonneg hA hB])
  · refine (G.sumPairing_le_tails hconn hf hg x y h).trans ?_
    have h₃ := mul_le_mul ht₁ h₂ (l2Norm_nonneg _) (show 0≤A*Real.exp _ by positivity)
    have h₄ := mul_le_mul h₁ ht₂ (l2Norm_nonneg _) hA
    linarith only [h₃,h₄,show
      (A*Real.exp (-((G.dist x y:ℝ)^2)/(2304*N)))*B+A*(B*Real.exp (-((G.dist x y:ℝ)^2)/(2304*N)))=
      2*A*B*Real.exp (-((G.dist x y:ℝ)^2)/(2304*N)) by ring]

end WeightedGraph

namespace Cayley

variable {Γ : Type} [Group Γ] [DecidableEq Γ]
variable (S : Finset Γ) (hS1 : (1 : Γ)∉S) (hSs : ∀ a∈S, a⁻¹∈S)
variable (hne : S.Nonempty)

include hne in
theorem rowPairing_eq (n k : ℕ) (x y : Γ) (F : Finset Γ)
    (hF : (graph S hS1 hSs).reach n x ⊆ F) :
    ∑ z ∈ F,kernelRow S hS1 hSs n x z*kernelRow S hS1 hSs k y z=kernelRow S hS1 hSs (n+k) x y := by
  let G := graph S hS1 hSs
  have h : (∑ z ∈ G.reach n x,kernelRow S hS1 hSs n x z*kernelRow S hS1 hSs k y z)=
      ∑ z ∈ F,kernelRow S hS1 hSs n x z*kernelRow S hS1 hSs k y z :=
    Finset.sum_subset hF (fun z _ hz => by rw [(row_supported S hS1 hSs n x).zero_of_not_mem hz,zero_mul])
  rw [← h]
  change (∑ z ∈ G.reach n x,(G.transN n x z:ℝ)*(G.transN k y z:ℝ))=(G.transN (n+k) x y:ℝ)
  have hsym (z : Γ) : G.transN k y z=G.transN k z y := transN_symm S hS1 hSs hne k y z
  simp_rw [hsym]
  exact_mod_cast (G.transN_add_sum n k x y).symm

private theorem half_scale {a : ℝ} (ha : 0≤a) {n k : ℕ}
    (hk : n+1≤2*(k+1)) :
    ((k+1:ℕ):ℝ)^(-a)≤(2:ℝ)^a*((n+1:ℕ):ℝ)^(-a) := by
  have h : ((n+1:ℕ):ℝ)/2≤((k+1:ℕ):ℝ) :=
    (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by exact_mod_cast (by omega : n+1≤(k+1)*2))
  have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0<((n+1:ℕ):ℝ)/2) h (neg_nonpos.mpr ha)
  rw [Real.div_rpow (by positivity) (by norm_num : (0:ℝ)≤2),Real.rpow_neg (by norm_num : (0:ℝ)≤2),
    div_inv_eq_mul,mul_comm] at h1
  exact h1

private theorem half_tail_exp {r : ℝ} {n k : ℕ} (hk : k≤n) :
    Real.exp (-((r/3)^2/((k+1:ℕ):ℝ))/256)≤Real.exp (-(r^2)/(2304*((n+1:ℕ):ℝ))) := by
  apply Real.exp_le_exp.mpr
  have h : ((k+1:ℕ):ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ hk
  have hh := div_le_div_of_nonneg_left (sq_nonneg (r/3)) (by positivity : 0<((k+1:ℕ):ℝ)) h
  have he : -((r/3)^2/((n+1:ℕ):ℝ))/256= -(r^2)/(2304*((n+1:ℕ):ℝ)) := by ring
  rw [← he]
  linarith

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency true in
include hne in
/-- Upper Gaussian heat kernel profile at all positive times. -/
theorem gaussian_upper (hconn : (graph S hS1 hSs).Connected) {D : ℝ} (hD : 0<D)
    (hV : (graph S hS1 hSs).VolGrowth D) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 1≤n → ∀ x y,
      ((graph S hS1 hSs).heatKernel n x y:ℝ)≤C*(n:ℝ)^(-(D/2))*
        Real.exp (-(1/4608)*(((graph S hS1 hSs).dist x y:ℝ)/(n:ℝ)^(1/(2:ℝ)))^(2:ℝ)) := by
  let G := graph S hS1 hSs
  obtain ⟨A,hA,hS⟩ := row_l2_smoothing S hS1 hSs hne hconn hD hV
  obtain ⟨B,hB,hT⟩ := row_gaussian_tail S hS1 hSs hne hconn hD hV
  let α := D/4
  have hα : 0≤α := by dsimp [α]; positivity
  let C := (max A B)*2^α
  have hC : 0<C := mul_pos (hA.trans_le (le_max_left _ _)) (by positivity)
  refine ⟨2*C*C,by positivity,?_⟩
  intro n hn x y
  let m := n/2
  let k := n-m
  let N := ((n+1:ℕ):ℝ)
  let d := (G.dist x y:ℝ)
  have hd : 0≤d := by dsimp [d]; positivity
  have hN : 0<N := by dsimp [N]; positivity
  have hm : m≤n := Nat.div_le_self _ _
  have hk : k≤n := Nat.sub_le _ _
  have hmk : m+k=n := by dsimp [k]; omega
  have hm2 : n+1≤2*(m+1) := by dsimp [m]; omega
  have hk2 : n+1≤2*(k+1) := by dsimp [k,m]; omega
  let F := G.reach m x ∪ G.reach k y
  let f := kernelRow S hS1 hSs m x
  let g := kernelRow S hS1 hSs k y
  have hf : SupportedOn f F := (row_supported S hS1 hSs m x).mono Finset.subset_union_left
  have hg : SupportedOn g F := (row_supported S hS1 hSs k y).mono Finset.subset_union_right
  have hMax : 0≤max A B := hA.le.trans (le_max_left _ _)
  have hScale (M : ℝ) (hM : M≤max A B) (j : ℕ) (hj : n+1≤2*(j+1)) :
      M*((j+1:ℕ):ℝ)^(-α) ≤ C*N^(-α) := by
    calc
      _ ≤ (max A B)*((j+1:ℕ):ℝ)^(-α) := mul_le_mul_of_nonneg_right hM (by positivity)
      _ ≤ (max A B)*(2^α*N^(-α)) := mul_le_mul_of_nonneg_left (half_scale hα hj) hMax
      _ = _ := by dsimp only [C]; rw [mul_assoc]
  have hNorm (j : ℕ) (hj : n+1≤2*(j+1)) (z : Γ) : l2Norm (kernelRow S hS1 hSs j z)≤C*N^(-α) := by
    exact (hS j z).trans (by simpa only [α, neg_div] using hScale A (le_max_left _ _) j hj)
  have hTail (j : ℕ) (hj : n+1≤2*(j+1)) (hj' : j≤n) (z : Γ) :
      l2Norm (outside (fun w => (G.dist z w:ℝ)) (d/3) (kernelRow S hS1 hSs j z))≤
        (C*N^(-α))*Real.exp (-(d^2)/(2304*N)) := by
    refine (hT j z (d/3) (by positivity)).trans ?_
    exact mul_le_mul (by simpa only [α, neg_div] using hScale B (le_max_right _ _) j hj) (half_tail_exp hj')
      (Real.exp_pos _).le (by positivity)
  have h := G.pairGaussian hconn hf hg x y hN (by positivity) (by positivity)
    (hNorm m hm2 x) (hNorm k hk2 y) (hTail m hm2 hm x) (hTail k hk2 hk y)
  have hfg := rowPairing_eq S hS1 hSs hne m k x y F Finset.subset_union_left
  change (∑ z ∈ F,f z*g z)=kernelRow S hS1 hSs (m+k) x y at hfg
  rw [hfg,hmk,abs_of_nonneg (row_nonneg S hS1 hSs n x y)] at h
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hNn : (n:ℝ)≤N := by dsimp [N]; push_cast; linarith
  have hnN : N≤2*(n:ℝ) := by
    dsimp [N]
    have h : (1:ℝ)≤n := by exact_mod_cast hn
    push_cast
    linarith
  have hp := Real.rpow_le_rpow_of_nonpos hn' hNn (by linarith : -(D/2)≤0)
  have he : N^(-α)*N^(-α)=N^(-(D/2)) := by
    rw [← Real.rpow_add hN]
    congr 1
    dsimp [α]
    ring
  rw [heat_eq_transN S hS1 hSs hne]
  refine h.trans ?_
  calc
    _ = (2*C*C)*N^(-(D/2))*Real.exp (-(d^2)/(2304*N)) := by
      rw [← he]; ring
    _ ≤ (2*C*C)*(n:ℝ)^(-(D/2))*Real.exp (-(d^2)/(4608*(n:ℝ))) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) _ (by positivity) (by positivity)
      apply Real.exp_le_exp.mpr
      have hh := div_le_div_of_nonneg_left (sq_nonneg d) (by positivity : 0<2304*N)
        (show 2304*N≤4608*(n:ℝ) by linarith)
      simpa only [neg_div,neg_le_neg_iff] using hh
    _ = _ := by
      rw [Real.rpow_two,div_pow,← Real.rpow_two ((n:ℝ)^(1/(2:ℝ))),← Real.rpow_mul hn'.le,
        show (1:ℝ)/2*2=1 by norm_num,Real.rpow_one]
      congr 2
      ring

set_option maxHeartbeats 800000 in
include hne in
/-- Pointwise Gaussian gradient estimate across each generator edge. -/
theorem gaussian_gradient (hconn : (graph S hS1 hSs).Connected) {D : ℝ} (hD : 0<D)
    (hV : (graph S hS1 hSs).VolGrowth D) :
    ∃ C : ℝ, 0<C ∧ ∀ (n : ℕ), 1≤n → ∀ x y z,
      (graph S hS1 hSs).toSimpleGraph.Adj x y →
      |((graph S hS1 hSs).heatKernel n x z:ℝ)-(graph S hS1 hSs).heatKernel n y z|≤
        C*(n:ℝ)^(-(D+1)/2)*Real.exp (-((graph S hS1 hSs).dist x z:ℝ)^2/(4608*(n:ℝ))) := by
  let G := graph S hS1 hSs
  obtain ⟨A,hA,hS⟩ := row_l2_smoothing S hS1 hSs hne hconn hD hV
  obtain ⟨B,hB,hT⟩ := row_gaussian_tail S hS1 hSs hne hconn hD hV
  obtain ⟨C,hC,hL⟩ := gradient_l2_smoothing S hS1 hSs hne hconn hD hV
  obtain ⟨E,hE,hQ⟩ := gradient_gaussian_tail S hS1 hSs hne hconn hD hV
  let α := D/4
  let β := D/4+1/2
  have hα : 0≤α := by dsimp [α]; positivity
  have hβ : 0≤β := by dsimp [β]; positivity
  let U := (max C E)*2^β
  let T := (max A B)*2^α
  have hU : 0<U := mul_pos (hC.trans_le (le_max_left _ _)) (by positivity)
  have hT' : 0<T := mul_pos (hA.trans_le (le_max_left _ _)) (by positivity)
  refine ⟨2*U*T,by positivity,?_⟩
  intro n hn x y z hxy
  let m := n/2
  let k := n-m
  let N := ((n+1:ℕ):ℝ)
  let d := (G.dist x z:ℝ)
  have hd : 0≤d := by dsimp [d]; positivity
  have hN : 0<N := by dsimp [N]; positivity
  have hm : m≤n := Nat.div_le_self _ _
  have hk : k≤n := Nat.sub_le _ _
  have hmk : m+k=n := by dsimp [k]; omega
  have hm2 : n+1≤2*(m+1) := by dsimp [m]; omega
  have hk2 : n+1≤2*(k+1) := by dsimp [k,m]; omega
  have hScale {P M a : ℝ} (hP : P≤M) (hM : 0≤M) (ha : 0≤a) {j : ℕ} (hj : n+1≤2*(j+1)) :
      P*((j+1:ℕ):ℝ)^(-a)≤(M*2^a)*N^(-a) := by
    refine (mul_le_mul_of_nonneg_right hP (by positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (half_scale ha hj) hM
  have hdxy : G.dist x y=1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
  let F := G.couplingSet m x y ∪ G.reach k z
  let f := kernelDiff S hS1 hSs m x y
  let g := kernelRow S hS1 hSs k z
  have hf : SupportedOn f F := (diff_supported S hS1 hSs m x y).mono Finset.subset_union_left
  have hg : SupportedOn g F := (row_supported S hS1 hSs k z).mono Finset.subset_union_right
  have hfn : l2Norm f≤U*N^(-β) := by
    have H := hL m x y
    change l2Norm f≤C*(G.dist x y:ℝ)*((m+1:ℕ):ℝ)^(-D/4-1/2) at H
    rw [hdxy,Nat.cast_one,mul_one,show -D/4-1/2= -β by dsimp [β]; ring] at H
    exact H.trans (hScale (le_max_left C E) (hC.le.trans (le_max_left _ _)) hβ hm2)
  have hgn : l2Norm g≤T*N^(-α) := by
    refine (hS k z).trans ?_
    have H := hScale (le_max_left A B) (hA.le.trans (le_max_left _ _)) hα hk2
    simpa only [α,neg_div] using H
  have hft : l2Norm (outside (fun v => (G.dist x v:ℝ)) (d/3) f)≤U*N^(-β)*Real.exp (-(d^2)/(2304*N)) := by
    have H := hQ m x y hxy (d/3) (by positivity)
    change _≤E*((m+1:ℕ):ℝ)^(-D/4-1/2)*Real.exp (-((d/3)^2/((m+1:ℕ):ℝ))/256) at H
    rw [show -D/4-1/2= -β by dsimp [β]; ring] at H
    exact H.trans (mul_le_mul (hScale (le_max_right C E) (hC.le.trans (le_max_left _ _)) hβ hm2)
      (half_tail_exp hm) (by positivity) (by positivity))
  have hgt : l2Norm (outside (fun v => (G.dist z v:ℝ)) (d/3) g)≤T*N^(-α)*Real.exp (-(d^2)/(2304*N)) := by
    refine (hT k z (d/3) (by positivity)).trans (mul_le_mul ?_ (half_tail_exp hk) (by positivity) (by positivity))
    simpa only [α,neg_div] using hScale (le_max_right A B) (hA.le.trans (le_max_left _ _)) hα hk2
  have h := G.pairGaussian hconn hf hg x z hN (by positivity) (by positivity) hfn hgn hft hgt
  have hF (v : Γ) (hv : v=x ∨ v=y) : G.reach m v⊆F := by
    rcases hv with rfl|rfl
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · exact Finset.subset_union_right.trans Finset.subset_union_left
  have he : ∑ v ∈ F,f v*g v=kernelRow S hS1 hSs n x z-kernelRow S hS1 hSs n y z := by
    simp only [f,g,kernelDiff,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,
      rowPairing_eq S hS1 hSs hne m k x z F (hF x (Or.inl rfl)),
      rowPairing_eq S hS1 hSs hne m k y z F (hF y (Or.inr rfl)),hmk]
  rw [he] at h
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hNn : (n:ℝ)≤N := by dsimp [N]; push_cast; linarith
  have hnN : N≤2*(n:ℝ) := by
    dsimp [N]
    have h : (1:ℝ)≤n := by exact_mod_cast hn
    push_cast
    linarith
  have hp := Real.rpow_le_rpow_of_nonpos hn' hNn (by linarith : -(D+1)/2≤0)
  have he' : N^(-β)*N^(-α)=N^(-(D+1)/2) := by
    rw [← Real.rpow_add hN]
    congr 1
    dsimp [α,β]
    ring
  simp only [heat_eq_transN S hS1 hSs hne]
  refine h.trans ?_
  calc
    _ = (2*U*T)*N^(-(D+1)/2)*Real.exp (-(d^2)/(2304*N)) := by rw [← he']; ring
    _ ≤ _ := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) _ (by positivity) (by positivity)
      apply Real.exp_le_exp.mpr
      have hh := div_le_div_of_nonneg_left (sq_nonneg d) (by positivity : 0<2304*N)
        (show 2304*N≤4608*(n:ℝ) by linarith)
      simpa only [neg_div,neg_le_neg_iff] using hh

end Cayley

end WeakMono
