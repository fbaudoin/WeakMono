import WeakMono.ExitBarrier
import WeakMono.ResistanceKernel

/-!
# Heat-kernel estimates from resistance geometry

Confinement from the exit barrier yields a diagonal lower bound. Combining
it with point resistance and the energy estimate gives a near-diagonal
lower bound.
-/

open scoped BigOperators NNReal ENNReal

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

private theorem heatKernel_mass_ball_add_tail (hconn : G.Connected) (n L : ℕ) (o : V) :
    1 ≤ G.Pn n (fun z => if L < G.dist o z then 1 else 0) o +
      ∑ y ∈ G.ballF L o, (G.heatKernel n o y : ℝ)*(G.m y : ℝ) := by
  let S := (G.reach n o).filter (fun z => G.dist o z ≤ L)
  have he (z : V) : (G.heatKernel n o z : ℝ)*(G.m z : ℝ) = G.transN n o z := by
    exact_mod_cast G.heatKernel_mul_m n o z
  have hsum : ∑ y ∈ S, (G.transN n o y : ℝ) ≤ ∑ y ∈ G.ballF L o, (G.heatKernel n o y : ℝ)*(G.m y : ℝ) := by
    simp only [he]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun z hz => (G.mem_ballF hconn).mpr (Finset.mem_filter.mp hz).2) (by intros; positivity)
  have ht : 1 = G.Pn n (fun z => if L < G.dist o z then 1 else 0) o + ∑ y ∈ S, (G.transN n o y : ℝ) := by
    rw [G.Pn_eq_sum]
    dsimp only [S]
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    calc
      _ = ∑ z ∈ G.reach n o, (G.transN n o z : ℝ) := (G.sum_reach_transN n o).symm
      _ = _ := Finset.sum_congr rfl fun z _ => by
        by_cases hz : G.dist o z ≤ L
        · simp [hz,not_lt_of_ge hz]
        · simp [hz,lt_of_not_ge hz]
  exact ht.le.trans (add_le_add_right hsum _)

/-- Confinement and volume growth give a lower bound at every even time. -/
theorem diagonal_even_lower_of_resistance (hconn : G.Connected) {df κ : ℝ}
    (hdf : 0 < df) (hκ : 0 < κ) (hVol : G.VolGrowth df)
    (hmass : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x, m₀ ≤ (G.m x : ℝ))
    (hPoint : G.PointVoltageBound κ) (hCut : G.BallCutoffBound κ) (hw : 2 ≤ df+κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 1 ≤ n → ∀ o,
      c*(n : ℝ)^(-df/(df+κ)) ≤ (G.heatKernel (n+n) o o : ℝ) := by
  obtain ⟨C,c,hC,hc,htail⟩ := G.ball_exit_tail_of_resistance hconn hdf hκ hVol hmass hPoint hCut hw
  obtain ⟨_,CV,_,hCV,hvol⟩ := G.VB_growth_real hconn hVol
  let β := df+κ
  have hβ : 0 < β := add_pos hdf hκ
  have hp : 1 ≤ β/(β-1) := (le_div_iff₀ (by dsimp [β]; linarith)).mpr (by linarith)
  let A := max 1 (2*C/c)
  have hA₁ : 1 ≤ A := le_max_left _ _
  have hA : 0 < A := zero_lt_one.trans_le hA₁
  have hAc : 2*C ≤ c*A := by
    have h := (div_le_iff₀ hc).mp (le_max_right (1 : ℝ) (2*C/c))
    linarith
  refine ⟨1/(4*CV*(2*A)^df),by positivity,fun n hn o => ?_⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let R := (n : ℝ)^(1/β)
  have hR : 1 ≤ R := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have hR' : 0 < R := zero_lt_one.trans_le hR
  let L := ⌈A*R⌉₊
  have hL : A*R ≤ (L : ℝ) := Nat.le_ceil _
  have hL₁ : 1 ≤ (L : ℝ) := (one_le_mul_of_one_le_of_one_le hA₁ hR).trans hL
  have hL₂ : (L : ℝ) ≤ 2*A*R := by
    have h := Nat.ceil_lt_add_one (mul_pos hA hR').le
    change (L : ℝ) < A*R+1 at h
    linarith [one_le_mul_of_one_le_of_one_le hA₁ hR]
  have htail' : G.Pn n (fun z => if L < G.dist o z then 1 else 0) o ≤ 1/2 := by
    have h := htail n L hn o
    have hA' : A ≤ (L : ℝ)/R := (le_div_iff₀ hR').mpr hL
    have hr : A ≤ ((L : ℝ)/R)^(β/(β-1)) := by
      refine (show A ≤ A^(β/(β-1)) from ?_).trans (Real.rpow_le_rpow hA.le hA' (by linarith))
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hA₁ hp
    have hca : 2*C ≤ c*(((L : ℝ)/R)^(β/(β-1))) := hAc.trans (mul_le_mul_of_nonneg_left hr hc.le)
    let t := c*(((L : ℝ)/R)^(β/(β-1)))
    have he : C * Real.exp (-t) ≤ 1/2 := by
      rw [Real.exp_neg,← div_eq_mul_inv]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      linarith [Real.add_one_le_exp t]
    exact h.trans (by simpa only [t,R,β,neg_mul] using he)
  let S := G.ballF L o
  let a := (G.heatKernel (n+n) o o : ℝ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hMass := G.heatKernel_mass_ball_add_tail hconn n L o
  have hMass' : (1/2 : ℝ) ≤ ∑ z ∈ S, (G.heatKernel n o z : ℝ)*G.m z := by
    change 1 ≤ _ + ∑ z ∈ S, (G.heatKernel n o z : ℝ)*G.m z at hMass
    linarith
  have hSq : (1/2 : ℝ)^2 ≤ G.VB L o * a := by
    have hs := cs_aux S (fun z => (G.heatKernel n o z : ℝ)*G.m z) (fun z => (G.m z : ℝ))
      (fun z => (G.heatKernel n o z : ℝ)^2*G.m z) (fun _ => by positivity) (fun _ => by positivity)
      (fun _ => by ring_nf; rfl)
    exact (pow_le_pow_left₀ (by norm_num) hMass' 2).trans
      (hs.trans (mul_le_mul_of_nonneg_left (G.heatKernel_row_sq_le n o S) (by positivity)))
  have hVB : G.VB L o ≤ CV*(2*A)^df*R^df := by
    have h := (hvol o (L : ℝ) hL₁).2
    rw [Nat.floor_natCast] at h
    have hp := Real.rpow_le_rpow (by positivity : 0 ≤ (L : ℝ)) hL₂ hdf.le
    rw [Real.mul_rpow (by positivity) hR'.le] at hp
    have hh := h.trans (mul_le_mul_of_nonneg_left hp hCV.le)
    simpa only [mul_assoc] using hh
  have h := hSq.trans (mul_le_mul_of_nonneg_right hVB ha)
  have h' : (1/(4*CV*(2*A)^df))*R^(-df) ≤ a := by
    rw [Real.rpow_neg hR'.le, ← div_eq_mul_inv,div_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  dsimp only [R] at h'
  rw [← Real.rpow_mul hn'.le,show 1/β*(-df) = -df/β by ring] at h'
  exact h'

/-- Lower bound at even times for all pairs at a small multiple of the
diffusive distance. -/
theorem near_diagonal_even_lower_of_resistance (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df κ : ℝ} (hdf : 0 < df) (hκ : 0 < κ) (hVol : G.VolGrowth df)
    (hmass : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x, m₀ ≤ (G.m x : ℝ))
    (hPoint : G.PointVoltageBound κ) (hCut : G.BallCutoffBound κ) (hw : 2 ≤ df+κ) :
    ∃ c a : ℝ, 0 < c ∧ 0 < a ∧ ∀ (n : ℕ), 1 ≤ n → ∀ x y,
      (G.dist x y : ℝ) ≤ a*(n : ℝ)^(1/(df+κ)) →
        c*(n : ℝ)^(-df/(df+κ)) ≤ (G.heatKernel (n+n) x y : ℝ) := by
  obtain ⟨c,hc,hdiag⟩ := G.diagonal_even_lower_of_resistance hconn hdf hκ hVol hmass hPoint hCut hw
  obtain ⟨A,hA,hvolt⟩ := hPoint
  have hε : 0 < (ε : ℝ) := by exact_mod_cast hLB.1
  let β := df+κ
  have hβ : 0 < β := add_pos hdf hκ
  let a := ((ε : ℝ)*c/(4*A))^(κ⁻¹)
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨c/2,a,by positivity,ha,fun n hn x y hxy => ?_⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let u := fun z => (G.heatKernel (n+n) x z : ℝ)
  let R := (n : ℝ)^(1/β)
  have hR : 0 < R := Real.rpow_pos_of_pos hn' _
  have hRn : R^β = n := by dsimp only [R]; rw [one_div,Real.rpow_inv_rpow hn'.le hβ.ne']
  have hpow : R^κ/(n : ℝ) = (n : ℝ)^(-df/β) := by
    calc
      _ = R^κ/R^β := by rw [hRn]
      _ = _ := by
        rw [← Real.rpow_sub hR]
        dsimp only [R]
        rw [← Real.rpow_mul hn'.le,show 1/β*(κ-β)=-df/β by dsimp [β]; ring]
  have hd : (G.dist x y : ℝ)^κ ≤ ((ε : ℝ)*c/(4*A))*R^κ := by
    have h := Real.rpow_le_rpow (Nat.cast_nonneg _) hxy hκ.le
    rw [Real.mul_rpow ha.le hR.le] at h
    dsimp only [a] at h
    rwa [Real.rpow_inv_rpow (by positivity) hκ.ne'] at h
  have hE := G.heatKernel_Pn_energy hLB x n (by omega)
  have he : (u x-u y)^2 ≤ (u x/2)^2 := by
    have h := G.voltage_bound_real hA hvolt u x y (by positivity) hE
    change (u x-u y)^2 ≤ A*(G.dist x y : ℝ)^κ*(u x/((ε : ℝ)*n)) at h
    refine h.trans ?_
    calc
      _ ≤ A*(((ε : ℝ)*c/(4*A))*R^κ)*(u x/((ε : ℝ)*n)) := by gcongr
      _ = c*(n : ℝ)^(-df/β)*(u x/4) := by
        rw [← hpow]
        field_simp
      _ ≤ _ := by
        have hu : 0 ≤ u x := by dsimp [u]; positivity
        nlinarith [mul_le_mul_of_nonneg_right (hdiag n hn x) (show 0 ≤ u x/4 by positivity)]
  have hu : 0 ≤ u x := by dsimp [u]; positivity
  have hs : u x/2 ≤ u y := by nlinarith
  exact (by have h := hdiag n hn x; change c*(n : ℝ)^(-df/β) ≤ u x at h; linarith)

end WeakMono.WeightedGraph

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- The sub-Gaussian upper bound from the resistance, volume, and cutoff
estimates. -/
theorem subGaussian_upper_of_resistance (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df κ : ℝ} (hdf : 0 < df) (hκ : 0 < κ) (hVol : G.VolGrowth df)
    (hmass : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x, m₀ ≤ (G.m x : ℝ))
    (hPoint : G.PointVoltageBound κ) (hCut : G.BallCutoffBound κ) (hw : 2 ≤ df+κ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n : ℕ), 1 ≤ n → ∀ x y,
      (G.heatKernel n x y : ℝ) ≤ C*(n : ℝ)^(-(df/(df+κ)))*
        Real.exp (-c*((G.dist x y : ℝ)/(n : ℝ)^(1/(df+κ)))^((df+κ)/(df+κ-1))) := by
  obtain ⟨C,c,hC,hc,htail⟩ := G.ball_exit_tail_of_resistance hconn hdf hκ hVol hmass hPoint hCut hw
  obtain ⟨K,hK,hker⟩ := G.heatKernel_uniform_upper_of_resistance hconn hLB hdf hκ hVol hPoint
  let β := df+κ
  have hβ : 0 < β := add_pos hdf hκ
  have hβ' : 0 < β-1 := by dsimp [β]; linarith
  let a := df/β
  let p := β/(β-1)
  have ha : 0 < a := div_pos hdf hβ
  have hp : 0 < p := div_pos hβ hβ'
  let b := c/(4 : ℝ)^p
  have hb : 0 < b := by dsimp [b]; positivity
  let K' := max (2*K*(3 : ℝ)^a*C) (K*Real.exp (b*2^p))
  have hK' : 0 < K' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨K',b,hK',hb,fun n hn x y => ?_⟩
  let d := G.dist x y
  let R := (n : ℝ)^(1/β)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hR : 1 ≤ R := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hprof : K ≤ K' * Real.exp (-b*((d : ℝ)/R)^p) →
      (G.heatKernel n x y : ℝ) ≤ K'*(n : ℝ)^(-a)*Real.exp (-b*((d : ℝ)/R)^p) := by
    intro h
    rw [mul_right_comm]
    have hh : (G.heatKernel n x y : ℝ) ≤ K*(n : ℝ)^(-a) := by simpa only [neg_div] using hker n hn x y
    exact hh.trans (mul_le_mul_of_nonneg_right h (by positivity))
  by_cases hd : d ≤ 2
  · apply hprof
    have hd' : (d : ℝ)/R ≤ 2 := by
      apply (div_le_iff₀ hR').mpr
      have h : (d : ℝ) ≤ 2 := by exact_mod_cast hd
      linarith
    have hp' := Real.rpow_le_rpow (by positivity) hd' hp.le
    have he : Real.exp (-(b*2^p)) ≤ Real.exp (-b*((d : ℝ)/R)^p) := Real.exp_le_exp.mpr
      (by have h := mul_le_mul_of_nonneg_left hp' hb.le; linarith)
    calc
      _ = (K*Real.exp (b*2^p))*Real.exp (-(b*2^p)) := by
        rw [mul_assoc, ← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
      _ ≤ _ := mul_le_mul (le_max_right _ _) he (Real.exp_pos _).le hK'.le
  by_cases hdn : d ≤ n
  · have hn₂ : 2 ≤ n := by omega
    let s := n/2
    let t := n-s
    let L := (d-1)/2
    have hs : 1 ≤ s := by dsimp [s]; omega
    have ht : 1 ≤ t := by dsimp [t,s]; omega
    have hst : s+t=n := by dsimp [t,s]; omega
    have hL : 2*L<d := by dsimp [L]; omega
    have hdL : d ≤ 4*L := by dsimp [L]; omega
    let B := K*3^a*(n : ℝ)^(-a)
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hB' (k : ℕ) (hk : 1 ≤ k) (hkn : n ≤ 3*k) (u v : V) : (G.heatKernel k u v : ℝ) ≤ B := by
      have hk' : (n : ℝ)/3 ≤ (k : ℝ) := by
        have h : (n : ℝ) ≤ 3*(k : ℝ) := by exact_mod_cast hkn
        linarith
      have h := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (n : ℝ)/3) hk' (neg_nonpos.mpr ha.le)
      rw [Real.div_rpow hn'.le (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
        div_inv_eq_mul,mul_comm] at h
      dsimp only [B]
      have hh : (G.heatKernel k u v : ℝ) ≤ K*(k : ℝ)^(-a) := by simpa only [neg_div] using hker k hk u v
      exact hh.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h hK.le)
    have hTail' (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (u : V) :
        G.Pn k (fun z => if L < G.dist u z then 1 else 0) u ≤ C*Real.exp (-b*((d : ℝ)/R)^p) := by
      have hkR : 0 < (k : ℝ)^(1/β) := by positivity
      have hkn' : (k : ℝ)^(1/β) ≤ R := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hkn) (by positivity)
      have hp₁ : (d : ℝ)/R ≤ 4*((L : ℝ)/(k : ℝ)^(1/β)) := by
        have h : (d : ℝ) ≤ 4*(L : ℝ) := by exact_mod_cast hdL
        refine (div_le_div_of_nonneg_right h hR'.le).trans ?_
        exact (div_le_div_of_nonneg_left (by positivity : 0 ≤ (4 : ℝ)*(L : ℝ)) hkR hkn').trans_eq
          (mul_div_assoc _ _ _)
      have hp₂ := Real.rpow_le_rpow (by positivity) hp₁ hp.le
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity)] at hp₂
      refine (htail k L hk u).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
      have hh := mul_le_mul_of_nonneg_left hp₂ hb.le
      have he : b*4^p=c := by dsimp [b]; exact div_mul_cancel₀ _ (by positivity)
      rw [← mul_assoc,he] at hh
      linarith
    let S := G.reach s x ∪ G.reach t y
    let F (k : ℕ) (u z : V) := if L < G.dist u z then (G.transN k u z : ℝ) else 0
    have hf (k : ℕ) (u : V) (hu : G.reach k u ⊆ S) :
        (∑ z ∈ S, F k u z) = G.Pn k (fun z => if L < G.dist u z then 1 else 0) u := by
      rw [G.Pn_eq_sum]
      symm
      apply (Finset.sum_congr rfl fun z _ => ?_).trans
      · exact Finset.sum_subset hu (fun z _ hz => by simp [F,G.transN_eq_zero_of_not_mem_reach k u z hz])
      · dsimp only [F]
        split_ifs <;> simp
    have hterm (z : V) : (G.heatKernel s x z : ℝ)*(G.heatKernel t y z : ℝ)*G.m z ≤
        B*(F s x z+F t y z) := by
      have hmult (k : ℕ) (u : V) : (G.heatKernel k u z : ℝ)*G.m z = G.transN k u z := by
        exact_mod_cast G.heatKernel_mul_m k u z
      have hn₁ : n ≤ 3*s := by dsimp [s]; omega
      have hn₂ : n ≤ 3*t := by dsimp [t,s]; omega
      by_cases hx : L < G.dist x z
      · have he : (G.heatKernel s x z : ℝ)*(G.heatKernel t y z : ℝ)*G.m z =
          (G.heatKernel t y z : ℝ)*(G.transN s x z : ℝ) := by rw [← hmult s x]; ring
        rw [he]
        exact (mul_le_mul_of_nonneg_right (hB' t ht hn₂ y z) (by positivity)).trans (by
          apply mul_le_mul_of_nonneg_left _ hB
          simp only [F,hx,ite_true]
          exact le_add_of_nonneg_right (by split_ifs <;> positivity))
      · have htri := G.dist_triangle hconn x z y
        rw [G.dist_comm' z y] at htri
        have hy : L < G.dist y z := by omega
        rw [mul_assoc, hmult t y]
        exact (mul_le_mul_of_nonneg_right (hB' s hs hn₁ x z) (by positivity)).trans (by
          simp [F,hx,hy])
    rw [← hst, G.heatKernel_add_of_superset s t x y S Finset.subset_union_left]
    rw [hst]
    calc
      _ ≤ ∑ z ∈ S,B*(F s x z+F t y z) := Finset.sum_le_sum fun z _ => hterm z
      _ = B*(G.Pn s (fun z => if L < G.dist x z then 1 else 0) x+
          G.Pn t (fun z => if L < G.dist y z then 1 else 0) y) := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib,hf s x Finset.subset_union_left,hf t y Finset.subset_union_right]
      _ ≤ B*(C*Real.exp (-b*((d : ℝ)/R)^p)+C*Real.exp (-b*((d : ℝ)/R)^p)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hTail' s hs (by omega) x) (hTail' t ht (by omega) y)) hB
      _ = (2*K*(3 : ℝ)^a*C)*(n : ℝ)^(-a)*Real.exp (-b*((d : ℝ)/R)^p) := by dsimp [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (Real.exp_pos _).le
  · have ht : G.transN n x y = 0 := by
      by_contra ht
      exact hdn (G.dist_le_of_transN_ne_zero hconn n x y ht)
    simp [heatKernel,ht]
    positivity

end WeakMono.WeightedGraph
