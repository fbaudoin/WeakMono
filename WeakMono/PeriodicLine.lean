import WeakMono.CayleyLower

/-! The integer line with and without holding, as used in Remark 5.2. -/

open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace WeakMono.PeriodicLine

/-- The non-lazy simple random walk on the integers. -/
def graph : WeightedGraph ℤ where
  c x y := if y=x+1 ∨ y=x-1 then 1/2 else 0
  symm x y := by
    have h : (y=x+1 ∨ y=x-1) ↔ (x=y+1 ∨ x=y-1) := by omega
    simp [h]
  nbr x := {x+1,x-1}
  c_eq_zero x y hy := by
    simpa using hy
  mass_pos x := by
    have h : x+1∉({x-1}:Finset ℤ) := by simp; omega
    rw [Finset.sum_insert h,Finset.sum_singleton]
    norm_num

theorem mass_one (x : ℤ) : graph.m x=1 := by
  change (∑ y ∈ ({x+1,x-1}:Finset ℤ), if y=x+1 ∨ y=x-1 then (1:ℝ≥0)/2 else 0)=1
  rw [Finset.sum_insert (by simp; omega),Finset.sum_singleton]
  norm_num

theorem graph_adj {x y : ℤ} : graph.toSimpleGraph.Adj x y ↔ y=x+1 ∨ y=x-1 := by
  change x≠y ∧ (if y=x+1 ∨ y=x-1 then (1:ℝ≥0)/2 else 0)≠0 ↔ _
  split_ifs with h
  · have hn : x≠y := by omega
    exact ⟨fun _ => h,fun _ => ⟨hn,by norm_num⟩⟩
  · exact ⟨fun z => (z.2 rfl).elim,fun z => (h z).elim⟩

theorem trans_eq (x y : ℤ) :
    graph.trans x y = if y=x+1 ∨ y=x-1 then 1/2 else 0 := by
  rw [WeightedGraph.trans,mass_one,div_one]
  rfl

theorem heat_eq_transN (n : ℕ) (x y : ℤ) : graph.heatKernel n x y=graph.transN n x y := by
  simp [WeightedGraph.heatKernel,mass_one]

private def rightWalk (x : ℤ) : (n : ℕ) → graph.toSimpleGraph.Walk x (x+n)
  | 0 => (SimpleGraph.Walk.nil : graph.toSimpleGraph.Walk x x).copy rfl (by simp)
  | n+1 =>
    (SimpleGraph.Walk.cons (graph_adj.mpr (Or.inl rfl)) (rightWalk (x+1) n)).copy rfl
      (by push_cast; ring)

private theorem rightWalk_length (x : ℤ) (n : ℕ) : (rightWalk x n).length=n := by
  induction n generalizing x with
  | zero => simp [rightWalk,SimpleGraph.Walk.length_copy]
  | succ n ih => simp [rightWalk,SimpleGraph.Walk.length_copy,ih]

theorem graph_connected : graph.Connected := by
  constructor
  intro x y
  rcases le_total x y with h | h
  · have he : x+((y-x).toNat:ℤ)=y := by
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    exact he ▸ (rightWalk x (y-x).toNat).reachable
  · have he : y+((x-y).toNat:ℤ)=x := by
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    exact (he ▸ (rightWalk y (x-y).toNat).reachable : graph.toSimpleGraph.Reachable y x).symm

theorem dist_eq_natAbs (x y : ℤ) : graph.dist x y=(y-x).natAbs := by
  have H {u v : ℤ} (w : graph.toSimpleGraph.Walk u v) : (v-u).natAbs≤w.length := by
    induction w with
    | nil => simp
    | @cons u z v h w ih =>
      have he : (v-u).natAbs≤(v-z).natAbs+(z-u).natAbs := by
        simpa [sub_add_sub_cancel] using Int.natAbs_add_le (v-z) (z-u)
      have hd : (z-u).natAbs=1 := by
        rcases graph_adj.mp h with h | h <;> rw [h] <;> norm_num
      rw [SimpleGraph.Walk.length_cons]
      omega
  obtain ⟨w,hw⟩ := graph_connected.exists_walk_length_eq_dist x y
  have hL := (H w).trans_eq hw
  refine le_antisymm ?_ hL
  have hUp (u v : ℤ) (h : u≤v) : graph.dist u v≤(v-u).natAbs := by
    have he : u+((v-u).natAbs:ℤ)=v := by
      rw [Int.natAbs_of_nonneg (by omega)]
      omega
    have hh := SimpleGraph.dist_le (rightWalk u (v-u).natAbs)
    rw [rightWalk_length] at hh
    rw [he] at hh
    exact hh
  rcases le_total x y with h | h
  · exact hUp x y h
  · rw [graph.dist_comm' x y,← Int.natAbs_neg,neg_sub]
    exact hUp y x h

private abbrev Γ := Multiplicative ℤ
private def gens : Finset Γ :=
  {Multiplicative.ofAdd 1,Multiplicative.ofAdd (-1)}

private theorem gens_one : (1:Γ)∉gens := by decide
private theorem gens_nonempty : gens.Nonempty := ⟨Multiplicative.ofAdd 1,by simp [gens]⟩
private theorem gens_symmetric : ∀ a∈gens, a⁻¹∈gens := by
  intro a ha
  have h : a=Multiplicative.ofAdd 1 ∨ a=Multiplicative.ofAdd (-1) := by simpa [gens] using ha
  rcases h with rfl|rfl <;> decide

/-- The lazy Cayley walk with generators (+1) and (-1). -/
abbrev lazy : WeightedGraph Γ := Cayley.graph gens gens_one gens_symmetric

theorem lazy_mass_one (x : Γ) : lazy.m x=1 :=
  WeightedGraph.cayley_m gens gens_one gens_symmetric gens_nonempty x

private def lazyIso : lazy.toSimpleGraph ≃g graph.toSimpleGraph where
  toEquiv := Multiplicative.toAdd
  map_rel_iff' := by
    intro x y
    change graph.toSimpleGraph.Adj x.toAdd y.toAdd ↔ lazy.toSimpleGraph.Adj x y
    rw [Cayley.adj_iff gens gens_one gens_symmetric gens_nonempty,graph_adj]
    have he : x⁻¹*y=Multiplicative.ofAdd (y.toAdd-x.toAdd) := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul,toAdd_inv,toAdd_ofAdd]
      ring
    rw [he]
    simp only [gens,Finset.mem_insert,Finset.mem_singleton,Equiv.apply_eq_iff_eq]
    omega

theorem lazy_dist_eq (x y : Γ) : lazy.dist x y=(y.toAdd-x.toAdd).natAbs :=
  (lazyIso.dist_eq x y).symm.trans (dist_eq_natAbs x.toAdd y.toAdd)

theorem lazy_connected : lazy.Connected :=
  graph_connected.map lazyIso.symm.toHom lazyIso.symm.surjective

theorem lazy_volGrowth : lazy.VolGrowth 1 := by
  refine ⟨1,3,by norm_num,?_⟩
  intro (x : Γ) r hr
  let k := ⌊r⌋₊
  let F : Finset ℤ := Finset.Icc (x.toAdd-k) (x.toAdd+k)
  have he (y : ℤ) : (lazy.dist x (Multiplicative.ofAdd y):ℝ)≤r ↔ y∈F := by
    rw [lazy_dist_eq,Finset.mem_Icc]
    constructor
    · intro h
      have hh : (y-x.toAdd).natAbs≤k := Nat.le_floor h
      omega
    · intro h
      have hh : (y-x.toAdd).natAbs≤k := by omega
      exact (by exact_mod_cast hh : ((y-x.toAdd).natAbs:ℝ)≤k).trans (Nat.floor_le (by linarith))
  have hcard : F.card=2*k+1 := by
    rw [Int.card_Icc]
    omega
  have hV : lazy.Vol x r = ((2*k+1:ℕ):ℝ≥0∞) := by
    rw [lazy.Vol_eq_tsum]
    let a (y : Γ) : ℝ≥0∞ := if (lazy.dist x y:ℝ)≤r then lazy.m y else 0
    change (∑' y,a y)=_
    rw [← Multiplicative.ofAdd.tsum_eq a,tsum_eq_sum (s := F)]
    change (∑ y ∈ F, if (lazy.dist x (Multiplicative.ofAdd y):ℝ)≤r then
      (lazy.m (Multiplicative.ofAdd y):ℝ≥0∞) else 0)=_
    · simp [he,lazy_mass_one,hcard]
    · intro y hy
      simp [a,he,hy]
  have hk : (k:ℝ)≤r := Nat.floor_le (by linarith)
  have hk' : r<k+1 := Nat.lt_floor_add_one _
  have hlow : r≤((2*k+1:ℕ):ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hupp : ((2*k+1:ℕ):ℝ)≤3*r := by push_cast; linarith
  rw [hV,Real.rpow_one,ENNReal.coe_one,one_mul,← ENNReal.ofReal_natCast]
  refine ⟨ENNReal.ofReal_le_ofReal hlow,(ENNReal.ofReal_le_ofReal hupp).trans_eq ?_⟩
  rw [ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem lazy_subGaussian : lazy.SubGaussian 1 2 :=
  Cayley.subGaussian gens gens_one gens_symmetric gens_nonempty lazy_connected (by norm_num) lazy_volGrowth

private theorem line_succ (n : ℕ) (x y : ℤ) :
    graph.transN (n+1) x y =
      (1/2:ℝ≥0)*(graph.transN n (x+1) y+graph.transN n (x-1) y) := by
  change (∑ z ∈ ({x+1,x-1}:Finset ℤ), graph.trans x z*graph.transN n z y)=_
  rw [Finset.sum_insert (by simp; omega),Finset.sum_singleton,trans_eq,trans_eq]
  simp only [true_or,or_true,ite_true]
  ring

private theorem line_two (n : ℕ) (x y : ℤ) :
    graph.transN (n+2) x y=(1/2:ℝ≥0)*graph.transN n x y+
      (1/4:ℝ≥0)*(graph.transN n (x+2) y+graph.transN n (x-2) y) := by
  rw [line_succ, line_succ n (x+1),line_succ n (x-1),
    show x+1-1=x by omega,show x-1+1=x by omega,show x+1+1=x+2 by omega,show x-1-1=x-2 by omega]
  ring

private def L (n : ℕ) (x y : ℤ) : ℝ≥0 :=
  lazy.transN n (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)

private theorem lazy_neighbors (x : ℤ) :
    lazy.nbr (Multiplicative.ofAdd x) =
      {Multiplicative.ofAdd x,Multiplicative.ofAdd (x+1),Multiplicative.ofAdd (x-1)} := by
  change insert (Multiplicative.ofAdd x) (gens.image (Multiplicative.ofAdd x * ·))=_
  simp only [gens,Finset.image_insert,Finset.image_singleton,← ofAdd_add,sub_eq_add_neg]

private theorem lazy_trans_eq (x y : ℤ) :
    lazy.trans (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) =
      if y=x then 1/2 else if y=x+1 ∨ y=x-1 then 1/4 else 0 := by
  rw [WeightedGraph.trans,lazy_mass_one,div_one]
  change (if Multiplicative.ofAdd x=Multiplicative.ofAdd y then 1/2
    else if (Multiplicative.ofAdd x)⁻¹*Multiplicative.ofAdd y∈gens then 1/(2*(gens.card:ℝ≥0))
    else 0)=_
  have hcard : gens.card=2 := by decide
  have he : (Multiplicative.ofAdd x)⁻¹*Multiplicative.ofAdd y=Multiplicative.ofAdd (y-x) := by
    apply Multiplicative.toAdd.injective
    simp [toAdd_mul,toAdd_inv,sub_eq_add_neg,add_comm]
  rw [he,hcard]
  simp only [gens,Finset.mem_insert,Finset.mem_singleton,Equiv.apply_eq_iff_eq, Nat.cast_ofNat]
  have h : y-x=1 ∨ y-x=-1 ↔ y=x+1 ∨ y=x-1 := by omega
  have heq : x=y ↔ y=x := eq_comm
  have hfour : (2:ℝ≥0)⁻¹*2⁻¹=4⁻¹ := by rw [← mul_inv_rev]; norm_num
  simp [h,heq,hfour]

private theorem lazy_succ (n : ℕ) (x y : ℤ) :
    L (n+1) x y = (1/2:ℝ≥0)*L n x y+(1/4:ℝ≥0)*(L n (x+1) y+L n (x-1) y) := by
  change (∑ z ∈ lazy.nbr (Multiplicative.ofAdd x),lazy.trans (Multiplicative.ofAdd x) z*
    lazy.transN n z (Multiplicative.ofAdd y))=_
  have h₁ : Multiplicative.ofAdd x∉
      ({Multiplicative.ofAdd (x+1),Multiplicative.ofAdd (x-1)}:Finset Γ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,Equiv.apply_eq_iff_eq]
    omega
  have h₂ : Multiplicative.ofAdd (x+1)∉({Multiplicative.ofAdd (x-1)}:Finset Γ) := by
    simp only [Finset.mem_singleton,Equiv.apply_eq_iff_eq]
    omega
  rw [lazy_neighbors,Finset.sum_insert h₁,Finset.sum_insert h₂,Finset.sum_singleton]
  rw [lazy_trans_eq,lazy_trans_eq,lazy_trans_eq]
  simp [L,show x+1≠x by omega,show x-1≠x by omega]
  ring

/-- Two steps of the non-lazy walk, on either parity class, give the lazy walk. -/
theorem line_even_kernel (n : ℕ) (x y a : ℤ) :
    graph.transN (n+n) (2*x+a) (2*y+a)=L n x y := by
  induction n generalizing x with
  | zero =>
    have he : (2*x+a=2*y+a) ↔ x=y := by omega
    simp [L,WeightedGraph.transN,he]
  | succ n ih =>
    rw [show (n+1)+(n+1)=n+n+2 by omega,line_two,lazy_succ,
      show 2*x+a+2=2*(x+1)+a by ring,show 2*x+a-2=2*(x-1)+a by ring,ih,ih,ih]

theorem line_even_kernel_zero (n : ℕ) {x y : ℤ} (h : x%2≠y%2) :
    graph.transN (n+n) x y=0 := by
  induction n generalizing x with
  | zero =>
    have hx : x≠y := by intro e; exact h (e ▸ rfl)
    simp [WeightedGraph.transN,hx]
  | succ n ih =>
    rw [show (n+1)+(n+1)=n+n+2 by omega,line_two,ih h,ih (x := x+2) (by omega),ih (x := x-2) (by omega)]
    simp

private def paritySign (x : ℤ) : ℝ := if x%2=0 then 1 else -1

private theorem paritySign_shift (x : ℤ) :
    paritySign (x+1)= -paritySign x ∧ paritySign (x-1)= -paritySign x := by
  by_cases hx : x%2=0
  · have h₁ : (x+1)%2≠0 := by omega
    have h₂ : (x-1)%2≠0 := by omega
    simp [paritySign,hx,h₁,h₂]
  · have h₁ : (x+1)%2=0 := by omega
    have h₂ : (x-1)%2=0 := by omega
    simp [paritySign,hx,h₁,h₂]

private theorem Pn_paritySign (n : ℕ) (x : ℤ) :
    graph.Pn n paritySign x=(-1:ℝ)^n*paritySign x := by
  induction n generalizing x with
  | zero => simp [WeightedGraph.Pn]
  | succ n ih =>
    change (∑ z ∈ ({x+1,x-1}:Finset ℤ),(graph.trans x z:ℝ)*graph.Pn n paritySign z)=_
    rw [Finset.sum_insert (by simp; omega),Finset.sum_singleton,ih,ih,
      (paritySign_shift x).1,(paritySign_shift x).2,trans_eq,trans_eq,pow_succ]
    simp only [true_or,or_true,ite_true]
    push_cast
    ring

/-- The non-lazy line admits no positive weak Bakry–Émery exponent. -/
theorem not_weakBE {κ : ℝ} (hκ : 0<κ) : ¬graph.WeakBE 2 κ := by
  rintro ⟨C,H⟩
  have hb (x : ℤ) : |paritySign x|≤1 := by unfold paritySign; split_ifs <;> norm_num
  have hC : 0<C := by
    have H' := H paritySign 1 hb 1 le_rfl 0 1
    rw [Pn_paritySign,Pn_paritySign,dist_eq_natAbs] at H'
    norm_num [paritySign] at H'
    linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((C+1)^(2/κ))
  have hn' : 0<(n:ℝ) := (Real.rpow_pos_of_pos (by linarith) _).trans hn
  have hn₁ : 1≤n := by exact_mod_cast hn'
  have hnP : C+1<(n:ℝ)^(κ/2) := by
    have h := Real.rpow_lt_rpow (by positivity) hn (by positivity : 0<κ/2)
    rwa [← Real.rpow_mul (by positivity),show 2/κ*(κ/2)=1 by field_simp,Real.rpow_one] at h
  have h := H paritySign 1 hb n hn₁ 0 1
  have he : graph.dist 0 1=1 := by rw [dist_eq_natAbs]; decide
  rw [Pn_paritySign,Pn_paritySign,he] at h
  have he' : |(-1:ℝ)^n*paritySign 0-(-1:ℝ)^n*paritySign 1|=2 := by
    have h₀ : paritySign 0=1 := by norm_num [paritySign]
    have h₁ : paritySign 1= -1 := by norm_num [paritySign]
    rw [h₀,h₁,show (-1:ℝ)^n*1-(-1:ℝ)^n*(-1)=(-1:ℝ)^n*2 by ring,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    norm_num
  rw [he',Nat.cast_one,mul_one,one_div,← Real.rpow_neg (by positivity),← Real.rpow_mul hn'.le,
    show -(1/(2:ℝ))*κ= -(κ/2) by ring] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
  rw [Real.rpow_neg hn'.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)] at h'
  linarith

private def heat (n : ℕ) (x y : ℤ) : ℝ := graph.transN n x y

private theorem heat_nonneg (n : ℕ) (x y : ℤ) : 0≤heat n x y := by unfold heat; positivity

private theorem heat_odd (m : ℕ) (x y : ℤ) :
    heat (m+m+1) x y=(heat (m+m) (x+1) y+heat (m+m) (x-1) y)/2 := by
  unfold heat
  rw [line_succ]
  push_cast
  ring

private theorem dist_double (x y a : ℤ) :
    graph.dist (2*x+a) (2*y+a)=2*lazy.dist (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) := by
  rw [dist_eq_natAbs,lazy_dist_eq,toAdd_ofAdd,toAdd_ofAdd,
    show 2*y+a-(2*x+a)=2*(y-x) by ring,Int.natAbs_mul]
  rfl

private theorem gaussian_ratio_sq {d t : ℝ} (hd : 0≤d) (ht : 0<t) :
    (d/t^(1/(2:ℝ)))^(2:ℝ)=d^2/t := by
  rw [Real.rpow_two,div_pow,← Real.rpow_two (t^(1/(2:ℝ))),← Real.rpow_mul ht.le,
    show (1:ℝ)/2*2=1 by norm_num,Real.rpow_one]

private theorem even_upper : ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ m : ℕ, 1≤m → ∀ x y,
    heat (m+m) x y≤C*(m:ℝ)^(-(1/2:ℝ))*Real.exp (-c*(graph.dist x y:ℝ)^2/m) := by
  obtain ⟨C,hC,H⟩ := Cayley.gaussian_upper gens gens_one gens_symmetric gens_nonempty
    lazy_connected (by norm_num : (0:ℝ)<1) lazy_volGrowth
  refine ⟨C,(1/4608:ℝ)/4,hC,by norm_num,fun m hm x y => ?_⟩
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  by_cases h : x%2=y%2
  · have hx : x=2*(x/2)+x%2 := by omega
    have hy : y=2*(y/2)+x%2 := by omega
    have he := line_even_kernel m (x/2) (y/2) (x%2)
    rw [← hx,← hy] at he
    have hd := dist_double (x/2) (y/2) (x%2)
    rw [← hx,← hy] at hd
    have H' := H m hm (Multiplicative.ofAdd (x/2)) (Multiplicative.ofAdd (y/2))
    rw [Cayley.heat_eq_transN gens gens_one gens_symmetric gens_nonempty,
      gaussian_ratio_sq (by positivity) hm'] at H'
    change (L m (x/2) (y/2):ℝ)≤_ at H'
    rw [← he] at H'
    refine H'.trans_eq ?_
    have hd' : (graph.dist x y:ℝ)=2*(lazy.dist (Multiplicative.ofAdd (x/2))
      (Multiplicative.ofAdd (y/2)):ℝ) := by exact_mod_cast hd
    rw [hd']
    congr 2
    ring
  · rw [heat,line_even_kernel_zero m h]
    push_cast
    positivity

private theorem even_lower : ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ m : ℕ, 2≤m → ∀ x y,
    x%2=y%2 → graph.dist x y≤2*(m-1) →
    c*(m:ℝ)^(-(1/2:ℝ))*Real.exp (-C*(graph.dist x y:ℝ)^2/m)≤heat (m+m) x y := by
  obtain ⟨c,C,hc,hC,H⟩ := lazy.heatKernel_exact_lower
    (WeightedGraph.cayley_DiagLB gens gens_one gens_symmetric gens_nonempty) lazy_subGaussian
  refine ⟨C/4,c,by positivity,hc,fun m hm x y hxy hdist => ?_⟩
  have hm' : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hx : x=2*(x/2)+x%2 := by omega
  have hy : y=2*(y/2)+x%2 := by omega
  have he := line_even_kernel m (x/2) (y/2) (x%2)
  rw [← hx,← hy] at he
  have hd := dist_double (x/2) (y/2) (x%2)
  rw [← hx,← hy] at hd
  have hD : lazy.dist (Multiplicative.ofAdd (x/2)) (Multiplicative.ofAdd (y/2))≤m-1 := by omega
  have H' := H m hm _ _ hD
  rw [Cayley.heat_eq_transN gens gens_one gens_symmetric gens_nonempty,
    show (2:ℝ)/(2-1)=2 by norm_num,gaussian_ratio_sq (by positivity) hm'] at H'
  change _≤(L m (x/2) (y/2):ℝ) at H'
  rw [← he] at H'
  refine (le_of_eq ?_).trans H'
  have hd' : (graph.dist x y:ℝ)=2*(lazy.dist (Multiplicative.ofAdd (x/2))
      (Multiplicative.ofAdd (y/2)):ℝ) := by exact_mod_cast hd
  rw [hd']
  congr 2
  ring

private theorem dist_shift_right (x y : ℤ) :
    graph.dist (x+1) y≤graph.dist x y+1 ∧ graph.dist x y≤graph.dist (x+1) y+1 := by
  have h : graph.dist x (x+1)=1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (graph_adj.mpr (Or.inl rfl))
  have h₁ := graph.dist_triangle graph_connected (x+1) x y
  have h₂ := graph.dist_triangle graph_connected x (x+1) y
  rw [graph.dist_comm' (x+1) x,h] at h₁
  rw [h] at h₂
  omega

private theorem dist_shift_left (x y : ℤ) :
    graph.dist (x-1) y≤graph.dist x y+1 ∧ graph.dist x y≤graph.dist (x-1) y+1 := by
  have H := dist_shift_right (x-1) y
  rw [show x-1+1=x by omega] at H
  exact H.symm

private theorem gaussian_upper_line : ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ n : ℕ, 1≤n → ∀ x y,
    heat n x y≤C*(n:ℝ)^(-(1/2:ℝ))*Real.exp (-c*(graph.dist x y:ℝ)^2/n) := by
  obtain ⟨C,c,hC,hc,H⟩ := even_upper
  let B := max (2*C*Real.exp c) (Real.exp (c/2))
  refine ⟨B,c/2,(Real.exp_pos _).trans_le (le_max_right _ _),by positivity,?_⟩
  intro n hn x y
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  by_cases h₁ : n=1
  · subst n
    by_cases hd : graph.dist x y≤1
    · have h : heat 1 x y≤1 := by
        unfold heat
        rw [WeightedGraph.transN_one]
        exact_mod_cast graph.trans_le_one x y
      have hd' : (graph.dist x y:ℝ)≤1 := by exact_mod_cast hd
      have he : Real.exp (-(c/2))≤Real.exp (-(c/2)*(graph.dist x y:ℝ)^2) := by
        apply Real.exp_le_exp.mpr
        have hsq : (graph.dist x y:ℝ)^2≤1 := by
          exact (pow_le_pow_left₀ (by positivity) hd' 2).trans_eq (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_left hsq (show 0≤c/2 by positivity)]
      simp only [Nat.cast_one,Real.one_rpow,mul_one,div_one]
      calc
        _ ≤ 1 := h
        _ = Real.exp (c/2)*Real.exp (-(c/2)) := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
        _ ≤ _ := mul_le_mul (le_max_right _ _) he (Real.exp_nonneg _) ((Real.exp_nonneg _).trans (le_max_right _ _))
    · have h : graph.transN 1 x y=0 := by
        by_contra hn
        exact hd (graph.dist_le_of_transN_ne_zero graph_connected 1 x y hn)
      rw [heat,h,NNReal.coe_zero]
      positivity
  let m := n/2
  have hm : 1≤m := by dsimp [m]; omega
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have hmn : (m:ℝ)≤n := by exact_mod_cast Nat.div_le_self n 2
  have hnm : (n:ℝ)≤3*m := by exact_mod_cast (show n≤3*m by dsimp [m]; omega)
  have hPow : (m:ℝ)^(-(1/2:ℝ))≤2*(n:ℝ)^(-(1/2:ℝ)) := by
    have h := Real.rpow_le_rpow_of_nonpos (by positivity : 0<(n:ℝ)/3)
      ((div_le_iff₀ (by norm_num : (0:ℝ)<3)).mpr (show (n:ℝ)≤(m:ℝ)*3 by linarith)) (by norm_num : -(1/2:ℝ)≤0)
    rw [Real.div_rpow hn'.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ)≤3),div_inv_eq_mul] at h
    refine h.trans ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt (by norm_num : (3:ℝ)≤4)).trans_eq (by
      rw [← show (2:ℝ)^2=4 by norm_num,Real.sqrt_sq (by norm_num)])
  let d := (graph.dist x y:ℝ)
  let T := B*(n:ℝ)^(-(1/2:ℝ))*Real.exp (-(c/2)*d^2/n)
  have hStep (z : ℤ) (hz : graph.dist x y≤graph.dist z y+1) :
      heat (m+m) z y≤T := by
    let d' := (graph.dist z y:ℝ)
    have hdd : d≤d'+1 := by dsimp [d,d']; exact_mod_cast hz
    have hd0 : 0≤d := by dsimp [d]; positivity
    have hd'0 : 0≤d' := by dsimp [d']; positivity
    have hsq : d^2≤2*d'^2+2 := by nlinarith [sq_nonneg (d'-1),pow_le_pow_left₀ hd0 hdd 2]
    have h_exp : Real.exp (-c*d'^2/m)≤Real.exp c*Real.exp (-(c/2)*d^2/n) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have H' := div_le_div_of_nonneg_left (mul_nonneg hc.le (sq_nonneg d')) hm' hmn
      have hmain : (c/2)*d^2/n≤c*d'^2/n+c/n := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hn'.le
        nlinarith [mul_le_mul_of_nonneg_left hsq hc.le]
      have hconst : c/n≤c := div_le_self hc.le (by exact_mod_cast hn : 1≤(n:ℝ))
      simp only [neg_mul,neg_div]
      linarith
    have hB : 2*C*Real.exp c≤B := le_max_left _ _
    calc
      _ ≤ C*(m:ℝ)^(-(1/2:ℝ))*Real.exp (-c*d'^2/m) := H m hm z y
      _ ≤ C*(2*(n:ℝ)^(-(1/2:ℝ)))*(Real.exp c*Real.exp (-(c/2)*d^2/n)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hPow hC.le) h_exp (by positivity) (by positivity)
      _ = (2*C*Real.exp c)*(n:ℝ)^(-(1/2:ℝ))*Real.exp (-(c/2)*d^2/n) := by ring
      _ ≤ T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by positivity)) (by positivity)
  have hpar : n=m+m ∨ n=m+m+1 := by dsimp [m]; omega
  change heat n x y≤T
  rcases hpar with he | ho
  · exact he.symm ▸ hStep x (Nat.le_succ _)
  · rw [ho,heat_odd]
    have hPlus := hStep (x+1) (dist_shift_right x y).2
    have hMinus := hStep (x-1) (dist_shift_left x y).2
    linarith

private theorem heat_walk_lower {x y : ℤ} (w : graph.toSimpleGraph.Walk x y) :
    (1/2:ℝ)^w.length≤heat w.length x y := by
  induction w with
  | nil => simp [heat,WeightedGraph.transN]
  | @cons u v z hv w ih =>
    have hv' := graph_adj.mp hv
    have hm : v∈graph.nbr u := by change v∈({u+1,u-1}:Finset ℤ); simpa using hv'
    have htrans : graph.trans u v=1/2 := by rw [trans_eq,ite_eq_left hv']
    have H := Finset.single_le_sum (s := graph.nbr u)
      (f := fun a => graph.trans u a*graph.transN w.length a z) (fun _ _ => zero_le) hm
    have H' : (graph.trans u v:ℝ)*heat w.length v z≤heat (w.length+1) u z := by
      exact_mod_cast H
    rw [SimpleGraph.Walk.length_cons,pow_succ,mul_comm]
    have h : (1/2:ℝ)*(1/2:ℝ)^w.length≤(1/2:ℝ)*heat w.length v z :=
      mul_le_mul_of_nonneg_left ih (by norm_num)
    exact h.trans (by simpa [htrans] using H')

private theorem heat_lower_close_to_distance (n : ℕ) {x y : ℤ}
    (h₁ : graph.dist x y≤n) (h₂ : n<graph.dist x y+3) :
    (1/2:ℝ)^(n+1)≤heat n x y+heat (n+1) x y := by
  let d := graph.dist x y
  let j := if (n-d)%2=0 then n else n+1
  have hj : j=d ∨ j=d+2 := by dsimp [j,d] at *; split_ifs <;> omega
  obtain ⟨w,hw⟩ := graph_connected.exists_walk_length_eq_dist x y
  change w.length=d at hw
  have H (k : ℕ) (hk : k=d ∨ k=d+2) : (1/2:ℝ)^k≤heat k x y := by
    rcases hk with rfl|rfl
    · simpa only [← hw] using heat_walk_lower w
    · let q : graph.toSimpleGraph.Walk y y :=
        .cons (graph_adj.mpr (Or.inl rfl)) (.cons (graph_adj.mpr (Or.inr (by omega))) .nil)
      have hl : (w.append q).length=d+2 := by simp [q,hw]
      simpa only [hl] using heat_walk_lower (w.append q)
  have he : j=n ∨ j=n+1 := by dsimp [j]; split_ifs <;> simp
  have hj' : j≤n+1 := by omega
  refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num) hj').trans
    ((H j hj).trans ?_)
  rcases he with h|h
  · rw [h]; exact le_add_of_nonneg_right (heat_nonneg _ _ _)
  · rw [h]; exact le_add_of_nonneg_left (heat_nonneg _ _ _)

private theorem gaussian_lower_line : ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ n : ℕ, 1≤n → ∀ x y,
    graph.dist x y≤n →
      c*(n:ℝ)^(-(1/2:ℝ))*Real.exp (-C*(graph.dist x y:ℝ)^2/n)≤
        heat n x y+heat (n+1) x y := by
  obtain ⟨C,c,hC,hc,H⟩ := even_lower
  let A := max (6*C) (4*Real.log 2)
  let a := min ((c/2)*Real.exp (-6*C)) (1/16)
  have ha : 0<a := lt_min (by positivity) (by norm_num)
  have hA : 0<A := (by positivity : 0<6*C).trans_le (le_max_left _ _)
  refine ⟨A,a,hA,ha,fun n hn x y hxy => ?_⟩
  let d := graph.dist x y
  let D := (d:ℝ)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hn₁ : 1≤(n:ℝ) := by exact_mod_cast hn
  have hN : (n:ℝ)^(-(1/2:ℝ))≤1 := by
    rw [← Real.rpow_zero (n:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  have hExp : Real.exp (-A*D^2/n)≤1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA.le) (sq_nonneg _)) hn'.le)
  change a*(n:ℝ)^(-(1/2:ℝ))*Real.exp (-A*D^2/n)≤_
  by_cases hnear : d+3≤n
  · let T := a*(n:ℝ)^(-(1/2:ℝ))*Real.exp (-A*D^2/n)
    have hScale (m : ℕ) (z : ℤ) (hm : 2≤m) (hmn : m≤n) (hnm : n≤3*m)
        (hp : z%2=y%2) (hd : graph.dist z y≤2*(m-1)) (hD : graph.dist z y≤d+1) :
        2*T≤heat (m+m) z y := by
      let D' := (graph.dist z y:ℝ)
      have hm' : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
      have hm₁ : (m:ℝ)≤n := by exact_mod_cast hmn
      have hm₂ : (n:ℝ)≤3*m := by exact_mod_cast hnm
      have hD' : D'≤D+1 := by dsimp [D',D]; exact_mod_cast hD
      have hD0 : 0≤D := by dsimp [D]; positivity
      have hD'0 : 0≤D' := by dsimp [D']; positivity
      have hs : D'^2≤2*D^2+2 := by nlinarith [sq_nonneg (D-1),pow_le_pow_left₀ hD'0 hD' 2]
      have hprof : C*D'^2/m≤6*C*D^2/n+6*C := by
        have hprod : C*D'^2*n≤(6*C*(D^2+1))*m := by
          calc
            _ ≤ C*D'^2*(3*m) := mul_le_mul_of_nonneg_left hm₂ (by positivity)
            _ ≤ _ := by
              have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC.le)
                (show 0≤3*(m:ℝ) by positivity)
              nlinarith only [hh]
        have h' : (C*D'^2/m)*n≤6*C*(D^2+1) := by
          rw [div_mul_eq_mul_div,div_le_iff₀ hm']
          exact hprod
        rw [← le_div_iff₀ hn'] at h'
        refine h'.trans ?_
        apply (div_le_iff₀ hn').mpr
        have hcn := mul_le_mul_of_nonneg_left hn₁ (show 0≤6*C by positivity)
        field_simp
        linarith
      have hP : (n:ℝ)^(-(1/2:ℝ))≤(m:ℝ)^(-(1/2:ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hm' hm₁ (by norm_num)
      have hE : Real.exp (-6*C)*Real.exp (-A*D^2/n)≤Real.exp (-C*D'^2/m) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left (6*C) (4*Real.log 2)) (sq_nonneg D)) hn'.le
        simp only [neg_mul,neg_div]
        change 6*C*D^2/n≤A*D^2/n at h
        linarith
      have ha' : 2*a≤c*Real.exp (-6*C) := by
        have h := le_max_left (c/2*Real.exp (-6*C)) (1/16)
        nlinarith [min_le_left (c/2*Real.exp (-6*C)) (1/16)]
      calc
        _ = (2*a)*(n:ℝ)^(-(1/2:ℝ))*Real.exp (-A*D^2/n) := by dsimp [T]; ring
        _ ≤ (c*Real.exp (-6*C))*(n:ℝ)^(-(1/2:ℝ))*Real.exp (-A*D^2/n) := by
          gcongr
        _ = c*((n:ℝ)^(-(1/2:ℝ)))*(Real.exp (-6*C)*Real.exp (-A*D^2/n)) := by ring
        _ ≤ c*(m:ℝ)^(-(1/2:ℝ))*Real.exp (-C*D'^2/m) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP hc.le) hE (by positivity) (by positivity)
        _ ≤ _ := H m hm z y hp hd
    change T≤_
    by_cases hp : x%2=y%2
    · let m := (n+1)/2
      have hd : graph.dist x y≤2*(m-1) := by dsimp [m,d] at *; omega
      have H' := hScale m x (by dsimp [m]; omega) (by dsimp [m]; omega) (by dsimp [m]; omega)
        hp hd (Nat.le_succ _)
      have hT : T≤2*T := (one_mul T).symm.le.trans (mul_le_mul_of_nonneg_right (by norm_num)
        (by dsimp [T]; positivity))
      have ht : m+m=n ∨ m+m=n+1 := by dsimp [m]; omega
      rcases ht with e|e
      · rw [e] at H'
        exact hT.trans (H'.trans (le_add_of_nonneg_right (heat_nonneg _ _ _)))
      · rw [e] at H'
        exact hT.trans (H'.trans (le_add_of_nonneg_left (heat_nonneg _ _ _)))
    · let m := n/2
      have hd1 := (dist_shift_right x y).1
      have hd0 : d≠0 := by
        intro hz
        have e := graph_connected.dist_eq_zero_iff.mp hz
        exact hp (e ▸ rfl)
      have hm : 2≤m := by dsimp [m]; omega
      have hdp : graph.dist (x+1) y≤2*(m-1) := by
        have hpar : (x+1)%2=y%2 := by omega
        have he : graph.dist (x+1) y % 2=0 := by
          rw [dist_eq_natAbs]
          omega
        dsimp [m,d] at *
        omega
      have H' := hScale m (x+1) hm (by dsimp [m]; omega) (by dsimp [m]; omega)
        (by omega) hdp hd1
      have hOdd : T≤heat (m+m+1) x y := by
        rw [heat_odd,le_div_iff₀ (by norm_num)]
        linarith [heat_nonneg (m+m) (x-1) y]
      have ht : m+m+1=n ∨ m+m+1=n+1 := by dsimp [m]; omega
      rcases ht with e|e
      · rw [e] at hOdd
        exact hOdd.trans (le_add_of_nonneg_right (heat_nonneg _ _ _))
      · rw [e] at hOdd
        exact hOdd.trans (le_add_of_nonneg_left (heat_nonneg _ _ _))
  · have hh := heat_lower_close_to_distance n hxy (by omega)
    refine le_trans ?_ hh
    by_cases hn₄ : 4≤n
    · have hD : (n:ℝ)/2≤D := by
        have ht : n≤2*d := by omega
        have H' : (n:ℝ)≤2*(d:ℝ) := by exact_mod_cast ht
        exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by change (n:ℝ)≤(d:ℝ)*2; linarith)
      have hd₀ : 0≤D := by dsimp [D]; positivity
      have hsq : (n:ℝ)^2≤4*D^2 := by
        nlinarith [pow_le_pow_left₀ (by positivity : (0:ℝ)≤(n:ℝ)/2) hD 2]
      have hlog : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
      have hx : Real.log 2*n≤A*D^2/n := by
        apply (le_div_iff₀ hn').mpr
        have h := mul_le_mul_of_nonneg_left hsq hlog
        have h' := mul_le_mul_of_nonneg_right (le_max_right (6*C) (4*Real.log 2)) (sq_nonneg D)
        nlinarith only [h,h']
      have hZ : Real.exp (-A*D^2/n)≤(1/2:ℝ)^n := by
        rw [show (1/2:ℝ)=(2:ℝ)⁻¹ by norm_num,← Real.exp_log (by norm_num : (0:ℝ)<2),
          ← Real.exp_neg,← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        simp only [neg_mul,neg_div]
        linarith
      rw [pow_succ (1/2:ℝ) n,mul_comm ((1/2:ℝ)^n)]
      apply mul_le_mul _ hZ (by positivity) (by norm_num)
      exact (mul_le_of_le_one_right ha.le hN).trans ((min_le_right _ _).trans (by norm_num))
    · have H' := mul_le_mul (mul_le_mul (min_le_right ((c/2)*Real.exp (-6*C)) (1/16)) hN
         (by positivity) (by norm_num)) hExp (by positivity) (by positivity : (0:ℝ)≤1/16*1)
      calc
        _ ≤ 1/16 := by simpa only [mul_one] using H'
        _ = (1/2:ℝ)^4 := by norm_num
        _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-- The parity-sensitive two-sided Gaussian profile of the non-lazy line. -/
theorem graph_subGaussian : graph.SubGaussian 1 2 := by
  obtain ⟨C,c,hC,hc,H⟩ := gaussian_upper_line
  obtain ⟨B,b,hB,hb,J⟩ := gaussian_lower_line
  refine ⟨by norm_num,le_rfl,C,c,b,B,hC,hc,hb,hB,?_,?_⟩
  · intro n hn x y
    have hn' : 0<(n:ℝ) := by exact_mod_cast hn
    rw [heat_eq_transN,show (2:ℝ)/(2-1)=2 by norm_num,gaussian_ratio_sq (by positivity) hn',
      ← mul_div_assoc]
    exact H n hn x y
  · intro n hn x y hxy
    have hn' : 0<(n:ℝ) := by exact_mod_cast hn
    rw [heat_eq_transN,heat_eq_transN,show (2:ℝ)/(2-1)=2 by norm_num,
      gaussian_ratio_sq (by positivity) hn',← mul_div_assoc]
    exact J n hn x y hxy

end WeakMono.PeriodicLine
