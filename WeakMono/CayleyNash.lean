import WeakMono.FiniteL2
import WeakMono.Cayley
import WeakMono.NashDecay

/-! Quadratic smoothing on Cayley graphs with polynomial volume growth. -/

open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace WeakMono.Cayley

variable {Γ : Type} [Group Γ] [DecidableEq Γ]
variable (S : Finset Γ) (hS1 : (1 : Γ)∉S) (hSs : ∀ a∈S, a⁻¹∈S)
variable (hne : S.Nonempty)

abbrev kernelRow (n : ℕ) (x y : Γ) : ℝ := ((graph S hS1 hSs).transN n x y:ℝ)

theorem row_supported (n : ℕ) (x : Γ) :
    SupportedOn (kernelRow S hS1 hSs n x) ((graph S hS1 hSs).reach n x) := by
  intro y hy
  apply (graph S hS1 hSs).transN_ne_zero_mem
  intro h
  exact hy (by simp [kernelRow,h])

theorem row_nonneg (n : ℕ) (x y : Γ) : 0≤kernelRow S hS1 hSs n x y := by positivity

theorem row_rowSum (n : ℕ) (x : Γ) :
    ∑ y ∈ (graph S hS1 hSs).reach n x,kernelRow S hS1 hSs n x y=1 :=
  (graph S hS1 hSs).sum_reach_transN n x

include hne in
theorem Pn_row (k n : ℕ) (x : Γ) :
    (graph S hS1 hSs).Pn k (kernelRow S hS1 hSs n x)=kernelRow S hS1 hSs (k+n) x := by
  let G := graph S hS1 hSs
  funext y
  rw [G.Pn_eq_sum]
  change (∑ z ∈ G.reach k y,(G.transN k y z:ℝ)*(G.transN n x z:ℝ))=(G.transN (k+n) x y:ℝ)
  have h (z : Γ) : G.transN n x z=G.transN n z x := transN_symm S hS1 hSs hne n x z
  simp_rw [h]
  rw [← G.transN_add_sum k n y x]
  exact congrArg (fun t : ℝ≥0 => (t:ℝ)) (transN_symm S hS1 hSs hne (k+n) y x)

theorem row_sqNorm_pos (n : ℕ) (x : Γ) : 0<sqNorm (kernelRow S hS1 hSs n x) := by
  let F := (graph S hS1 hSs).reach n x
  let f := kernelRow S hS1 hSs n x
  rw [sqNorm_eq_sum (row_supported S hS1 hSs n x)]
  have he : (∑ y ∈ F,f y)≠0 := by rw [row_rowSum S hS1 hSs]; norm_num
  obtain ⟨y,hy,hy'⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  exact (sq_pos_of_ne_zero hy').trans_le (Finset.single_le_sum (fun z _ => sq_nonneg (f z)) hy)

theorem row_sqNorm_le_one (n : ℕ) (x : Γ) : sqNorm (kernelRow S hS1 hSs n x)≤1 := by
  let G := graph S hS1 hSs
  rw [sqNorm_eq_sum (row_supported S hS1 hSs n x),← row_rowSum S hS1 hSs n x]
  refine Finset.sum_le_sum fun y _ => ?_
  have h₀ : 0≤kernelRow S hS1 hSs n x y := row_nonneg S hS1 hSs _ _ _
  have h₁ : kernelRow S hS1 hSs n x y≤1 := by
    have H := le_tsum (fun z => (G.transN n x z:ℝ≥0∞)) y
    rw [G.tsum_transN] at H
    exact_mod_cast H
  nlinarith only [mul_le_mul_of_nonneg_right h₁ h₀]

private theorem overlap_sum_le_one {F B : Finset Γ} {f : Γ → ℝ} (hf : SupportedOn f F)
    (h₀ : ∀ x, 0≤f x) (hF : ∑ x ∈ F,f x=1) :
    ∑ g ∈ B,∑ x ∈ F,f x*f (x*g)≤1 := by
  rw [Finset.sum_comm]
  have h (x : Γ) : ∑ g ∈ B,f (x*g)≤1 := by
    let T := B.image (x*·)
    have hT : ∑ g ∈ B,f (x*g)=∑ z ∈ T,f z := (Finset.sum_image (fun _ _ _ _ h => mul_left_cancel h)).symm
    rw [hT,← hF]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left : T⊆T∪F)
      (fun z _ _ => h₀ z)).trans_eq (Finset.sum_subset Finset.subset_union_right
        (fun z _ hz => hf.zero_of_not_mem hz)).symm
  calc
    _ = ∑ x ∈ F,f x*(∑ g ∈ B,f (x*g)) := by simp only [Finset.mul_sum]
    _ ≤ ∑ x ∈ F,f x*1 := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (h₀ x)
    _ = 1 := by simpa only [mul_one] using hF

private theorem translate_sqNorm_identity {F : Finset Γ} {f : Γ → ℝ} (hf : SupportedOn f F)
    (g : Γ) :
    sqNorm (fun x => f x-f (x*g))=2*sqNorm f-2*(∑ x ∈ F,f x*f (x*g)) := by
  let T := F ∪ F.image (·*g⁻¹)
  have hF : SupportedOn f T := hf.mono Finset.subset_union_left
  have hR : SupportedOn (fun x => f (x*g)) T := fun x hx =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x*g,hf _ hx,by group⟩)
  have hD : SupportedOn (fun x => f x-f (x*g)) T := by
    intro x hx
    by_contra hn
    apply hx
    change f x-f (x*g)=0
    have he : f (x*g)=0 := hR.zero_of_not_mem hn
    rw [hF.zero_of_not_mem hn,he,sub_self]
  have hrw : (∑ x ∈ T,f (x*g)^2)=sqNorm f :=
    (sqNorm_eq_sum hR).symm.trans (sqNorm_comp_equiv f (Equiv.mulRight g))
  have hC : ∑ x ∈ T,f x*f (x*g)=∑ x ∈ F,f x*f (x*g) :=
    (Finset.sum_subset Finset.subset_union_left (fun x _ hx => by rw [hf.zero_of_not_mem hx,zero_mul])).symm
  rw [sqNorm_eq_sum hD]
  simp only [sub_sq,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,mul_assoc]
  rw [hrw,← sqNorm_eq_sum hF,hC]
  ring

include hne in
private theorem row_averaged_nash (hconn : (graph S hS1 hSs).Connected)
    (n : ℕ) (x : Γ) (R : ℝ) (hR : 0≤R) :
    let G := graph S hS1 hSs
    let B := G.ballF ⌊R⌋₊ 1
    let u := sqNorm (kernelRow S hS1 hSs n x)
    let v := sqNorm (kernelRow S hS1 hSs (n+1) x)
    (B.card:ℝ)*u≤1+(B.card:ℝ)*(4*(S.card:ℝ)*R^2*(u-v)) := by
  dsimp only
  let G := graph S hS1 hSs
  let B := G.ballF ⌊R⌋₊ 1
  let u := sqNorm (kernelRow S hS1 hSs n x)
  let v := sqNorm (kernelRow S hS1 hSs (n+1) x)
  let f := kernelRow S hS1 hSs n x
  let F := G.reach n x
  have hf : SupportedOn f F := row_supported S hS1 hSs n x
  have hm := WeightedGraph.cayley_m S hS1 hSs hne
  have hLB := WeightedGraph.cayley_DiagLB S hS1 hSs hne
  have hPn : G.Pn 1 f=kernelRow S hS1 hSs (n+1) x := by
    rw [show G.Pn 1 f=kernelRow S hS1 hSs (1+n) x from Pn_row S hS1 hSs hne 1 n x,add_comm]
  have hE := G.energy_dissipation_counting hm hLB hf
  rw [hPn] at hE
  have huv : v≤u := by
    have h := G.sqNorm_Pn_le hm hf 1
    rwa [hPn] at h
  have hstep (g : Γ) (hg : g∈B) : u≤(∑ y ∈ F,f y*f (y*g)) + 4*(S.card:ℝ)*R^2*(u-v) := by
    have hdist : (G.dist 1 g:ℝ)≤R :=
      (by exact_mod_cast (G.mem_ballF hconn).mp hg : (G.dist 1 g:ℝ)≤⌊R⌋₊).trans (Nat.floor_le hR)
    have hD : SupportedOn (fun y => f y-f (y*g)) (F∪F.image (·*g⁻¹)) := by
      intro y hy
      by_contra hn
      have hy₀ : f y=0 := hf.zero_of_not_mem fun h => hn (Finset.mem_union_left _ h)
      have hy₁ : f (y*g)=0 := by
        by_contra h
        exact hn (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y*g,hf _ h,by group⟩))
      apply hy
      change f y-f (y*g)=0
      rw [hy₀,hy₁,sub_self]
    have h := sqSum_translate_le S hS1 hSs hconn g f
    rw [← ofReal_sqNorm hD] at h
    have h' := h.trans (mul_le_mul_right hE _)
    rw [← ENNReal.ofReal_mul (by positivity)] at h'
    have h'' := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤2*(S.card:ℝ)*(G.dist 1 g:ℝ)^2*(2*(u-v)))).mp h'
    rw [translate_sqNorm_identity hf g] at h''
    have hp : (G.dist 1 g:ℝ)^2 ≤ R^2 := pow_le_pow_left₀ (by positivity) hdist 2
    have hpos : 0≤4*(S.card:ℝ)*(u-v) := by positivity
    change 2*u-2*(∑ y ∈ F,f y*f (y*g)) ≤ _ at h''
    nlinarith only [h'',mul_le_mul_of_nonneg_right hp hpos,
      show 0≤4*(S.card:ℝ)*R^2*(u-v) by positivity]
  change (B.card:ℝ)*u≤_
  have H (g : Γ) : (4*(S.card:ℝ)*R^2*(u-v))=4*(S.card:ℝ)*R^2*(u-v) := rfl
  calc
    _ = ∑ _g ∈ B,u := by simp
    _ ≤ ∑ g ∈ B,((∑ y ∈ F,f y*f (y*g)) + 4*(S.card:ℝ)*R^2*(u-v)) := Finset.sum_le_sum hstep
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      exact add_le_add_left (overlap_sum_le_one hf (row_nonneg S hS1 hSs n x)
        (row_rowSum S hS1 hSs n x)) _

include hne in
theorem row_l2_smoothing (hconn : (graph S hS1 hSs).Connected) {D : ℝ} (hD : 0<D)
    (hV : (graph S hS1 hSs).VolGrowth D) :
    ∃ C : ℝ, 0<C ∧ ∀ (n : ℕ) (x : Γ), l2Norm (kernelRow S hS1 hSs n x)≤C*(n+1:ℕ)^(-D/4:ℝ) := by
  let G := graph S hS1 hSs
  obtain ⟨c₀,_,hc₀,_,hVG⟩ := G.VB_growth_real hconn hV
  let c := min c₀ 1
  have hc : 0<c := lt_min hc₀ (by norm_num)
  have hc₁ : c≤1 := min_le_right _ _
  let θ := 2/D
  have hθ : 0<θ := by dsimp [θ]; positivity
  let A := 4*(S.card:ℝ)*(2/c)^θ
  have hS : 0<(S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hA : 0<A := by dsimp [A]; positivity
  let b := (2*A)⁻¹
  have hb : 0<b := by dsimp [b]; positivity
  have hRad (R : ℝ) (hR : 1≤R) : c*R^D ≤ ((G.ballF ⌊R⌋₊ (1:Γ)).card:ℝ) := by
    have h := mul_le_mul_of_nonneg_right (min_le_left c₀ (1:ℝ)) (by positivity : 0≤R^D)
    refine h.trans ((hVG 1 R hR).1.trans_eq ?_)
    simp [WeightedGraph.VB,G,WeightedGraph.cayley_m S hS1 hSs hne]
  have hNash (x : Γ) (n : ℕ) :
      b*(sqNorm (kernelRow S hS1 hSs n x))^(1+θ) ≤
        sqNorm (kernelRow S hS1 hSs n x)-sqNorm (kernelRow S hS1 hSs (n+1) x) := by
    let u := sqNorm (kernelRow S hS1 hSs n x)
    let v := sqNorm (kernelRow S hS1 hSs (n+1) x)
    have hu : 0<u := row_sqNorm_pos S hS1 hSs n x
    have hu' : u≤1 := row_sqNorm_le_one S hS1 hSs n x
    let R := (2/(c*u))^(1/D)
    have hcu : 0<c*u := mul_pos hc hu
    have hR : 1≤R := Real.one_le_rpow ((le_div_iff₀ hcu).mpr (by
      nlinarith only [mul_le_mul hc₁ hu' hu.le (by norm_num)])) (by positivity)
    have hpow : R^D=2/(c*u) := by
      dsimp only [R]
      rw [← Real.rpow_mul (by positivity),one_div_mul_cancel hD.ne',Real.rpow_one]
    have hpow' : R^2=(2/c)^θ*u^(-θ) := by
      dsimp only [R,θ]
      rw [← Real.rpow_two,← Real.rpow_mul (by positivity),show 1/D*2=2/D by ring,
        ← div_div,Real.div_rpow (by positivity) hu.le,Real.rpow_neg hu.le,div_eq_mul_inv]
    let B := G.ballF ⌊R⌋₊ 1
    let B' := (B.card:ℝ)
    have hcB := hRad R hR
    have hB : 0<B' := (by positivity : 0<c*R^D).trans_le hcB
    have hB2 : 2/u≤B' := by
      rw [hpow] at hcB
      have hc' : c*(2/(c*u))=2/u := by field_simp
      rwa [hc'] at hcB
    have hInv : 1/B'≤u/2 := by
      rw [div_le_div_iff₀ hB (by norm_num),one_mul]
      have h := (div_le_iff₀ hu).mp hB2
      linarith
    have H := row_averaged_nash S hS1 hSs hne hconn n x R (by linarith)
    change B'*u≤1+B'*(4*(S.card:ℝ)*R^2*(u-v)) at H
    have H' : u≤1/B'+A*u^(-θ)*(u-v) := by
      have h' : u*B'≤1+B'*(4*(S.card:ℝ)*R^2*(u-v)) := (mul_comm u B').le.trans H
      have h := (le_div_iff₀ hB).mpr h'
      rw [add_div,(mul_div_cancel_left₀ _ hB.ne'),hpow'] at h
      simpa only [A,mul_assoc] using h
    have he : u/2≤A*u^(-θ)*(u-v) := by linarith
    have h := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hu.le θ)
    have hcancel : u^(-θ)*u^θ=1 := by rw [← Real.rpow_add hu,neg_add_cancel,Real.rpow_zero]
    have hl : (u/2)*u^θ=u^(1+θ)/2 := by rw [Real.rpow_add hu,Real.rpow_one]; ring
    have hr : A*u^(-θ)*(u-v)*u^θ=A*(u-v) := by
      calc
        _ = A*(u-v)*(u^(-θ)*u^θ) := by ring
        _ = _ := by rw [hcancel,mul_one]
    rw [hl,hr] at h
    change (2*A)⁻¹*u^(1+θ)≤u-v
    rw [mul_comm ((2*A)⁻¹),← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    nlinarith only [h]
  let M := (b*θ)^(-1/θ)
  have hM : 0<M := by dsimp [M]; positivity
  let C := max 1 (√M*(2:ℝ)^(D/4))
  refine ⟨C,(by norm_num : (0:ℝ)<1).trans_le (le_max_left _ _),fun n x => ?_⟩
  by_cases hn : n=0
  · subst n
    norm_num only [zero_add,Nat.cast_one,Real.one_rpow,mul_one]
    exact (Real.sqrt_le_sqrt (row_sqNorm_le_one S hS1 hSs 0 x)).trans (Real.sqrt_one.le.trans (show 1≤C from le_max_left _ _))
  · have hn' : 0<n := Nat.pos_of_ne_zero hn
    have hn0 : 0<(n:ℝ) := by exact_mod_cast hn'
    have H := nash_sequence_decay (fun k => sqNorm (kernelRow S hS1 hSs k x)) hb hθ
      (fun k => row_sqNorm_pos S hS1 hSs k x) (hNash x) n hn'
    have h := Real.sqrt_le_sqrt H
    have he : √(M*(n:ℝ)^(-1/θ))=√M*(n:ℝ)^(-D/4) := by
      rw [Real.sqrt_mul hM.le,Real.sqrt_eq_rpow ((n:ℝ)^(-1/θ)),← Real.rpow_mul hn0.le]
      have he : (-1/θ)*(1/2)=-D/4 := by dsimp only [θ]; field_simp; ring
      rw [he]
    change l2Norm (kernelRow S hS1 hSs n x)≤√(M*(n:ℝ)^(-1/θ)) at h
    rw [he] at h
    refine h.trans ?_
    have hle : ((n+1:ℕ):ℝ)/2≤n := by
      have h : (1:ℝ)≤n := by exact_mod_cast (show 1≤n from hn')
      push_cast
      linarith
    have hp := Real.rpow_le_rpow_of_nonpos (by positivity : 0<((n+1:ℕ):ℝ)/2) hle (by linarith : -D/4≤0)
    rw [Real.div_rpow (by positivity) (by norm_num : (0:ℝ)≤2),
      show (2:ℝ)^(-D/4)=((2:ℝ)^(D/4))⁻¹ by simpa only [neg_div] using
        (Real.rpow_neg (by norm_num : (0:ℝ)≤2) (D/4))] at hp
    rw [div_inv_eq_mul,mul_comm _ ((2:ℝ)^(D/4))] at hp
    refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end WeakMono.Cayley
