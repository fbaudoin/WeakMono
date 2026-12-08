import WeakMono.CayleyLower
import WeakMono.ReversibleMoment
import WeakMono.Interpolation

/-! The L¹ gradient bound and critical exponents on polynomial-growth Cayley graphs. -/

open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace WeakMono

variable {V : Type} [DecidableEq V]

private theorem sum_abs_le_card_l2 {F U : Finset V} (hU : U⊆F) {f : V → ℝ}
    (hf : SupportedOn f F) : ∑ z ∈ U,|f z|≤√(U.card:ℝ)*l2Norm f := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg _))
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),l2Norm_sq,sqNorm_eq_sum hf]
  have h := WeightedGraph.cs_aux U (fun x => |f x|) (fun _ => 1) (fun x => (f x)^2)
    (fun _ => by norm_num) (fun _ => by positivity) (fun _ => by simp)
  have he : (∑ z ∈ U,|f z|)^2≤(U.card:ℝ)*(∑ z ∈ U,f z^2) := by simpa [nsmul_eq_mul] using h
  exact he.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hU
    (fun x _ _ => sq_nonneg _)) (Nat.cast_nonneg _))

namespace WeightedGraph

variable (G : WeightedGraph V)

/-- Polynomial volume converts an L² Gaussian tail estimate into an L¹ estimate. -/
theorem sum_abs_from_l2_tails (hconn : G.Connected) {D CV : ℝ} (hD : 0≤D) (hCV : 0<CV)
    (hvol : ∀ (x : V) (r : ℝ), 1≤r → ((G.ballF ⌊r⌋₊ x).card:ℝ)≤CV*r^D) :
    ∃ B : ℝ, 0<B ∧ ∀ (x : V) (R A : ℝ), 1≤R → 0≤A → ∀ {F : Finset V} {f : V → ℝ},
      SupportedOn f F → l2Norm f≤A →
      (∀ r : ℝ, 0≤r → l2Norm (outside (fun z => (G.dist x z:ℝ)) r f) ≤
        A*Real.exp (-(r/R)^2/256)) → (∑ z ∈ F,|f z|)≤B*R^(D/2)*A := by
  obtain ⟨M,hM,hGeo⟩ := exp_two_pow_bound (c := 1/256) (θ := 2) (e := D/2)
    (by norm_num) (by norm_num) (by positivity)
  let B := √CV*(1+M)
  have hB : 0<B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro x R A hR hA F f hf hL2 ht
  have hR' : 0<R := by linarith
  let scale (j : ℕ) := (2:ℝ)^j*R
  let U (j : ℕ) := F.filter fun z => G.jIdx R x z=j
  have hCard (j : ℕ) : √((U j).card:ℝ)≤√CV*((2:ℝ)^j)^(D/2)*R^(D/2) := by
    have H : U j⊆G.ballF ⌊scale j⌋₊ x := by
      intro z hz
      have hz' := (Finset.mem_filter.mp hz).2
      have hd := G.dist_le_jIdx hR' x z
      rw [hz'] at hd
      exact (G.mem_ballF hconn).mpr (Nat.le_floor hd)
    have hscale : 1≤scale j := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hR
    have hcard : ((U j).card:ℝ)≤((G.ballF ⌊scale j⌋₊ x).card:ℝ) := by
      exact_mod_cast Finset.card_le_card H
    have hC : ((U j).card:ℝ)≤CV*(scale j)^D := hcard.trans (hvol x (scale j) hscale)
    have h := Real.sqrt_le_sqrt hC
    rw [Real.sqrt_mul hCV.le,Real.sqrt_eq_rpow ((scale j)^D),← Real.rpow_mul (by positivity),
      show D*(1/2)=D/2 by ring,Real.mul_rpow (by positivity) hR'.le,← mul_assoc] at h
    exact h
  let K := √CV*R^(D/2)*A
  have hK : 0≤K := by dsimp [K]; positivity
  have h0 : ∑ z ∈ U 0,|f z|≤K := by
    have h := hCard 0
    simp only [pow_zero,Real.one_rpow,mul_one] at h
    exact (sum_abs_le_card_l2 (Finset.filter_subset _ _) hf).trans
      (mul_le_mul h hL2 (l2Norm_nonneg _) (by positivity))
  have hj (j : ℕ) : ∑ z ∈ U (j+1),|f z|≤K*M*(1/2)^(j+1) := by
    let s := scale j
    let f' := outside (fun z => (G.dist x z:ℝ)) s f
    have hF : SupportedOn f' F := hf.outside _ _
    have hI : ∑ z ∈ U (j+1),|f z|=∑ z ∈ U (j+1),|f' z| := by
      refine Finset.sum_congr rfl fun z hz => ?_
      have hj' := (Finset.mem_filter.mp hz).2
      have hd := G.lt_dist_of_jIdx hR' x z (by omega : 1≤G.jIdx R x z)
      rw [hj',show j+1-1=j by omega] at hd
      simp only [f',outside,ite_eq_left (show s<(G.dist x z:ℝ) from hd)]
    have hh := ht s (by dsimp [s,scale]; positivity)
    have hs : s/R=(2:ℝ)^j := by dsimp only [s,scale]; rw [mul_div_cancel_right₀ _ hR'.ne']
    rw [hs] at hh
    calc
      _ = ∑ z ∈ U (j+1),|f' z| := hI
      _ ≤ √((U (j+1)).card:ℝ)*l2Norm f' := sum_abs_le_card_l2 (Finset.filter_subset _ _) hF
      _ ≤ (√CV*((2:ℝ)^(j+1))^(D/2)*R^(D/2))*(A*Real.exp (-((2:ℝ)^j)^2/256)) :=
        mul_le_mul (hCard (j+1)) hh (l2Norm_nonneg _) (by positivity)
      _ = K*(Real.exp (-(1/256)*((2:ℝ)^j)^(2:ℝ))*((2:ℝ)^(j+1))^(D/2)) := by
        dsimp only [K]
        rw [Real.rpow_two,show -(1/256:ℝ)*((2:ℝ)^j)^2=-((2:ℝ)^j)^2/256 by ring]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hGeo j) hK).trans_eq (by ring)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  have he : ENNReal.ofReal (∑ z ∈ F,|f z|)=∑' j : ℕ,ENNReal.ofReal (∑ z ∈ U j,|f z|) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    let J (j : ℕ) (z : V) := if G.jIdx R x z=j then ENNReal.ofReal |f z| else 0
    have hJ (j : ℕ) : ENNReal.ofReal (∑ z ∈ U j,|f z|)=∑ z ∈ F,J j z := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
      exact Finset.sum_filter (fun z => G.jIdx R x z=j) (fun z => ENNReal.ofReal |f z|)
    simp_rw [hJ]
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine Finset.sum_congr rfl fun z _ => ?_
    simpa only [J,eq_comm] using (tsum_ite_eq (G.jIdx R x z) (fun _ => ENNReal.ofReal |f z|)).symm
  rw [he,tsum_eq_zero_add' CompleteLattice.summable]
  have hgeom (j : ℕ) : ENNReal.ofReal (K*M*(1/2)^(j+1))=ENNReal.ofReal (K*M)*2⁻¹^(j+1) := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),one_div,
      ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat]
  have hbound := add_le_add (ENNReal.ofReal_le_ofReal h0)
    (tsum_le_tsum fun j => (ENNReal.ofReal_le_ofReal (hj j)).trans_eq (hgeom j))
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_add_one,ENNReal.one_sub_inv_two,inv_inv,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num),mul_one,
    ← ENNReal.ofReal_add hK (mul_nonneg hK hM)] at hbound
  exact hbound.trans_eq (by congr 1; dsimp only [B,K]; ring)

end WeightedGraph

namespace Cayley

variable {Γ : Type} [Group Γ] [DecidableEq Γ]
variable (S : Finset Γ) (hS1 : (1 : Γ)∉S) (hSs : ∀ a∈S, a⁻¹∈S)
variable (hne : S.Nonempty)

include hne in
/-- The transition laws from neighboring vertices differ by O(n^(-1/2))
in total variation. -/
theorem gradient_l1 (hconn : (graph S hS1 hSs).Connected) {D : ℝ} (hD : 0<D)
    (hV : (graph S hS1 hSs).VolGrowth D) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, ∀ x y, (graph S hS1 hSs).toSimpleGraph.Adj x y →
      ∑ z ∈ (graph S hS1 hSs).couplingSet n x y,|kernelDiff S hS1 hSs n x y z| ≤
        C*((n+1:ℕ):ℝ)^(-(1/2:ℝ)) := by
  let G := graph S hS1 hSs
  obtain ⟨_,CV,_,hCV,hvol⟩ := G.VB_growth_real hconn hV
  have hCard (x : Γ) (r : ℝ) (hr : 1≤r) : ((G.ballF ⌊r⌋₊ x).card:ℝ)≤CV*r^D := by
    simpa [WeightedGraph.VB,G,WeightedGraph.cayley_m S hS1 hSs hne] using (hvol x r hr).2
  obtain ⟨B,hB,hAbs⟩ := G.sum_abs_from_l2_tails hconn hD.le hCV hCard
  obtain ⟨A,hA,hL⟩ := gradient_l2_smoothing S hS1 hSs hne hconn hD hV
  obtain ⟨T,hT,hTail⟩ := gradient_gaussian_tail S hS1 hSs hne hconn hD hV
  let C := max A T
  have hC : 0<C := hA.trans_le (le_max_left _ _)
  let α := D/4+1/2
  refine ⟨B*C,by positivity,?_⟩
  intro n x y hxy
  let N := ((n+1:ℕ):ℝ)
  let R := N^(1/(2:ℝ))
  have hN : 0<N := by dsimp [N]; positivity
  have hR : 1≤R := Real.one_le_rpow (by dsimp [N]; exact_mod_cast Nat.succ_pos n) (by norm_num)
  let a := C*N^(-α)
  have ha : 0≤a := by dsimp [a]; positivity
  have hd : G.dist x y=1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
  have hL2 : l2Norm (kernelDiff S hS1 hSs n x y)≤a := by
    have h := hL n x y
    change l2Norm _≤A*(G.dist x y:ℝ)*N^(-D/4-1/2) at h
    rw [hd,Nat.cast_one,mul_one,show -D/4-1/2= -α by dsimp only [α]; ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hTail' (r : ℝ) (hr : 0≤r) :
      l2Norm (outside (fun z => (G.dist x z:ℝ)) r (kernelDiff S hS1 hSs n x y))≤
        a*Real.exp (-(r/R)^2/256) := by
    have h := hTail n x y hxy r hr
    change _≤T*N^(-D/4-1/2)*Real.exp (-(r^2/N)/256) at h
    rw [show -D/4-1/2= -α by dsimp only [α]; ring] at h
    refine h.trans ?_
    rw [div_pow,show R^2=N by
      dsimp only [R]
      rw [← Real.rpow_two,← Real.rpow_mul hN.le,show (1:ℝ)/2*2=1 by norm_num,Real.rpow_one]]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      (Real.exp_nonneg _)
  have h := hAbs x R a hR ha (diff_supported S hS1 hSs n x y) hL2 hTail'
  refine h.trans_eq ?_
  dsimp only [a,R]
  rw [← Real.rpow_mul hN.le,show (1:ℝ)/2*(D/2)=D/4 by ring,
    show B*N^(D/4)*(C*N^(-α))=B*C*(N^(D/4)*N^(-α)) by ring,← Real.rpow_add hN]
  congr 2
  dsimp [α]
  ring

include hne in
theorem weakBE_one (hconn : (graph S hS1 hSs).Connected) {D : ℝ} (hD : 0<D)
    (hV : (graph S hS1 hSs).VolGrowth D) : (graph S hS1 hSs).WeakBE 2 1 := by
  let G := graph S hS1 hSs
  obtain ⟨C,hC,hgrad⟩ := gradient_l1 S hS1 hSs hne hconn hD hV
  refine ⟨max 2 C,?_⟩
  intro f M hf n hn x y
  have hM : 0≤M := (abs_nonneg (f x)).trans (hf x)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hEdge (a b : Γ) (hab : G.toSimpleGraph.Adj a b) :
      |G.Pn n f a-G.Pn n f b|≤C*(n:ℝ)^(-(1/2:ℝ))*M := by
    let F := G.couplingSet n a b
    have hsum (x : Γ) (hx : G.reach n x⊆F) :
        G.Pn n f x=∑ z ∈ F, kernelRow S hS1 hSs n x z*f z := by
      rw [G.Pn_eq_sum]
      exact Finset.sum_subset hx
        (fun z _ hz => by rw [G.transN_eq_zero_of_not_mem_reach n x z hz,NNReal.coe_zero,zero_mul])
    rw [hsum a Finset.subset_union_left,hsum b Finset.subset_union_right,← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul]
    calc
      _ ≤ ∑ z ∈ F,|kernelDiff S hS1 hSs n a b z| * M :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hf z) (abs_nonneg _)
      _ = (∑ z ∈ F,|kernelDiff S hS1 hSs n a b z|)*M := by rw [Finset.sum_mul]
      _ ≤ _ := by
        have h := (hgrad n a b hab).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hn' (by push_cast; linarith) (by norm_num)) hC.le)
        exact mul_le_mul_of_nonneg_right h hM
  have hW {a b : Γ} (w : G.toSimpleGraph.Walk a b) :
      |G.Pn n f a-G.Pn n f b|≤(w.length:ℝ)*(C*(n:ℝ)^(-(1/2:ℝ))*M) := by
    induction w with
    | nil => simp
    | @cons a b c hab w ih =>
      have h := (abs_sub_le (G.Pn n f a) (G.Pn n f b) (G.Pn n f c)).trans
        (add_le_add (hEdge a b hab) ih)
      exact h.trans_eq (by rw [SimpleGraph.Walk.length_cons,Nat.cast_succ]; ring)
  obtain ⟨w,hw⟩ := hconn.exists_walk_length_eq_dist x y
  have h := hW w
  have hdist : w.length=G.dist x y := hw
  rw [hdist,Real.rpow_neg hn'.le] at h
  have ht : 0 ≤ (G.dist x y:ℝ)/(n:ℝ)^(1/(2:ℝ)) := by positivity
  simp only [Real.rpow_one]
  by_cases hh : (G.dist x y:ℝ)/(n:ℝ)^(1/(2:ℝ))≤1
  · rw [min_eq_right hh]
    have he : (G.dist x y:ℝ)*(C*((n:ℝ)^(1/(2:ℝ)))⁻¹*M)=C*((G.dist x y:ℝ)/(n:ℝ)^(1/(2:ℝ)))*M := by
      rw [div_eq_mul_inv]
      ring
    exact (h.trans_eq he).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) ht) hM)
  · rw [min_eq_left (le_of_not_ge hh),mul_one]
    have H := (abs_sub _ _).trans (add_le_add (G.abs_Pn_le n f M hf x) (G.abs_Pn_le n f M hf y))
    exact H.trans ((by ring : M+M=2*M).le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hM))

include hne in
/-- Theorem 8.1 on a lazy Cayley graph with polynomial volume growth. -/
theorem weakMonotone (hconn : (graph S hS1 hSs).Connected) {D : ℝ} (hD : 1≤D)
    (hV : (graph S hS1 hSs).VolGrowth D) {p : ℝ} (hp : 1≤p) :
    let G := graph S hS1 hSs
    WeakMonotone G.m G.heatK p (1/2) ∧ G.critH p=1/2 ∧ G.BallAdmissible p 1 ∧ G.critB p=1 ∧
      ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ f : Γ → ℝ, MemEllp G.m p f → ∀ r s : ℝ, 1≤s → s≤r →
        ENNReal.ofReal s*G.Bfun p r f ≤ C*ENNReal.ofReal r*G.Bfun p s f := by
  have hD' : 0<D := by linarith
  have hSG := subGaussian S hS1 hSs hne hconn hD' hV
  have hBE := weakBE_one S hS1 hSs hne hconn hD' hV
  have hRT : 1<p → p≤2 → WeightedGraph.RieszThorinHyp := fun _ _ => WeightedGraph.rieszThorin_finite
  have hNP : 2<p → WeightedGraph.NPSSBound p := fun h => WeightedGraph.npssBound_real h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := WeightedGraph.cayley_WM S hS1 hSs hne hconn hSG hBE hp hRT hNP
  exact ⟨h₁,h₂,h₃,h₄,WeightedGraph.cayley_ball_twoScale S hS1 hSs hne hconn hSG hBE hp hRT hNP⟩

end Cayley

end WeakMono
