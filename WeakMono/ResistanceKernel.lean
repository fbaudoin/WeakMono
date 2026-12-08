import WeakMono.ResistanceExit

/-!
# Diagonal kernel bounds from resistance

At diffusive scale, the weighted average of a heat kernel is bounded by the
inverse ball mass. Point resistance and energy decay control its difference
from this average.
-/

open scoped BigOperators NNReal ENNReal

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- The kernel column evolves by the semigroup. -/
theorem Pn_heatKernel (m n : ℕ) (o x : V) :
    G.Pn m (fun z => (G.heatKernel n o z : ℝ)) x = (G.heatKernel (m+n) o x : ℝ) := by
  rw [G.Pn_eq_sum]
  simp_rw [G.heatKernel_symm _ o _]
  simp only [heatKernel,NNReal.coe_div,← mul_div_assoc,← Finset.sum_div,G.transN_add_sum]

private theorem heatKernel_mass_sum_le (n : ℕ) (o : V) (S : Finset V) :
    ∑ y ∈ S, (G.heatKernel n o y : ℝ)*(G.m y : ℝ) ≤ 1 := by
  have h (y : V) : (G.heatKernel n o y : ℝ)*(G.m y : ℝ) = G.transN n o y := by
    exact_mod_cast G.heatKernel_mul_m n o y
  simp only [h]
  exact G.sum_transN_le_one n o S

theorem heatKernel_Pn_energy {ε : ℝ≥0} (hLB : G.DiagLB ε) (o : V) (n : ℕ) (hn : 0 < n) :
    G.NH 2 1 (fun z => (G.heatKernel (n+n) o z : ℝ)) ^ (2 : ℝ) ≤
      ENNReal.ofReal ((G.heatKernel (n+n) o o : ℝ) / ((ε : ℝ)*n)) := by
  let f := fun z => (G.heatKernel n o z : ℝ)
  have hs (z : V) (hz : f z ≠ 0) : z ∈ G.reach n o := by
    apply G.transN_ne_zero_mem
    intro h
    exact hz (by simp [f,heatKernel,h])
  have h := G.energy_decay hLB f (G.reach n o) hs n
  have hf : ∑ z ∈ G.reach n o, f z^2*(G.m z : ℝ) = G.heatKernel (n+n) o o := by
    rw [← G.Pn_heatKernel n n o o,G.Pn_eq_sum]
    apply Finset.sum_congr rfl
    intro y _
    have he : (f y : ℝ)*(G.m y : ℝ) = G.transN n o y := by
      dsimp only [f]
      exact_mod_cast G.heatKernel_mul_m n o y
    rw [← he]
    ring
  have hPn : G.Pn n f = fun z => (G.heatKernel (n+n) o z : ℝ) := funext (G.Pn_heatKernel n n o)
  rw [hf,hPn, ← G.NH_one (by norm_num)] at h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hε : 0 < (ε : ℝ) := by exact_mod_cast hLB.1
  have hn₀ : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  refine (ENNReal.mul_le_mul_iff_right hn₀ (ENNReal.natCast_ne_top n)).mp (h.trans_eq ?_)
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hn'.le]
  congr 1
  field_simp

/-- At every even time, the diagonal kernel is of order at most
`n^(-d_f/(d_f+κ))`. -/
theorem diagonal_even_of_resistance (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df κ : ℝ} (hdf : 0 < df) (hκ : 0 < κ) (hV : G.VolGrowth df) (hpoint : G.PointVoltageBound κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ o,
      (G.heatKernel (n+n) o o : ℝ) ≤ C*(n : ℝ)^(-df/(df+κ)) := by
  obtain ⟨A,hA,hvolt⟩ := hpoint
  obtain ⟨c,_,hc,_,hvol⟩ := G.VB_growth_real hconn hV
  have hε : 0 < (ε : ℝ) := by exact_mod_cast hLB.1
  have hw : 0 < df+κ := add_pos hdf hκ
  refine ⟨2/c+A/ε,by positivity,fun n hn o => ?_⟩
  let R := (n : ℝ)^(1/(df+κ))
  let u := fun z => (G.heatKernel (n+n) o z : ℝ)
  let a := u o
  let B := (A/(ε : ℝ))*R^(-df)
  have ha : 0 ≤ a := by dsimp [a,u]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hR : 1 ≤ R := Real.one_le_rpow (by exact_mod_cast Nat.one_le_of_lt hn) (by positivity)
  have hR' : 0 < R := by linarith
  have hRn : R^(df+κ) = n := by
    dsimp only [R]
    rw [← Real.rpow_mul hn'.le,one_div_mul_cancel hw.ne',Real.rpow_one]
  have hen := G.heatKernel_Pn_energy hLB o n hn
  have hnear (z : V) (hz : z ∈ G.ballF ⌊R⌋₊ o) : a ≤ 2*u z+B := by
    have hdist : (G.dist o z : ℝ) ≤ R := by
      have h : (G.dist o z : ℝ) ≤ (⌊R⌋₊ : ℝ) := by exact_mod_cast (G.mem_ballF hconn).mp hz
      exact h.trans (Nat.floor_le hR'.le)
    have h := G.voltage_bound_real hA hvolt u o z (by positivity) hen
    change (a-u z)^2 ≤ _ at h
    have haux : A*R^κ*(a/((ε : ℝ)*n)) = a*B := by
      dsimp only [B]
      rw [← hRn,Real.rpow_add hR',Real.rpow_neg hR'.le]
      simp only [div_eq_mul_inv,mul_inv_rev]
      have hk : R^κ * (R^κ)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      calc
        _ = (R^κ*(R^κ)⁻¹) * (a*(A*(ε : ℝ)⁻¹*(R^df)⁻¹)) := by ring
        _ = _ := by rw [hk,one_mul]
    have hsq : (a-u z)^2 ≤ a*B := by
      refine h.trans ?_
      rw [← haux]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hdist hκ.le) hA.le) (by positivity)
    by_contra! hcontra
    have h₁ : (a+B)/2 < a-u z := by linarith
    have h₂ : 0 ≤ (a+B)/2 := by positivity
    have h₃ := mul_pos (sub_pos.mpr h₁) (by linarith : 0 < a-u z+(a+B)/2)
    nlinarith [sq_nonneg (a-B)]
  let S := G.ballF ⌊R⌋₊ o
  have hS : 0 < G.VB ⌊R⌋₊ o := G.VB_pos hconn ⌊R⌋₊ o
  have hmass := (hvol o R hR).1
  have hsum : (a-B)*G.VB ⌊R⌋₊ o ≤ 2 := by
    calc
      _ = ∑ z ∈ S, (a-B)*(G.m z : ℝ) := by rw [VB,Finset.mul_sum]
      _ ≤ ∑ z ∈ S, 2*(u z*(G.m z : ℝ)) := Finset.sum_le_sum fun z hz => by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith [hnear z hz]) (by positivity)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (G.heatKernel_mass_sum_le (n+n) o S) (by norm_num)).trans_eq (mul_one _)
  have ha' : a ≤ (2/c+A/ε)*R^(-df) := by
    have hbound : a-B ≤ 2/(c*R^df) := ((le_div_iff₀ hS).2 hsum).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hmass)
    have he : 2/(c*R^df) = 2/c*R^(-df) := by rw [Real.rpow_neg hR'.le]; ring
    rw [he] at hbound
    dsimp only [B] at hbound
    nlinarith
  dsimp only [R] at ha'
  rw [← Real.rpow_mul hn'.le,show 1/(df+κ)*(-df) = -df/(df+κ) by ring] at ha'
  exact ha'

end WeakMono.WeightedGraph

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- The kernel semigroup written over a finite set containing the first row's
support. -/
theorem heatKernel_add_of_superset (s t : ℕ) (x y : V) (S : Finset V) (hS : G.reach s x ⊆ S) :
    (G.heatKernel (s+t) x y : ℝ) =
      ∑ z ∈ S, (G.heatKernel s x z : ℝ)*(G.heatKernel t y z : ℝ)*(G.m z : ℝ) := by
  rw [G.heatKernel_symm _ x y, ← G.Pn_heatKernel s t y x, G.Pn_eq_sum]
  have he (z : V) : (G.transN s x z : ℝ)*(G.heatKernel t y z : ℝ) =
      (G.heatKernel s x z : ℝ)*(G.heatKernel t y z : ℝ)*(G.m z : ℝ) := by
    have h : (G.heatKernel s x z : ℝ)*(G.m z : ℝ) = G.transN s x z := by
      exact_mod_cast G.heatKernel_mul_m s x z
    rw [← h]
    ring
  rw [← Finset.sum_congr rfl fun z _ => he z]
  exact Finset.sum_subset hS (fun z _ hz => by simp [G.transN_eq_zero_of_not_mem_reach s x z hz])

theorem heatKernel_row_sq_le (n : ℕ) (x : V) (S : Finset V) :
    ∑ z ∈ S, (G.heatKernel n x z : ℝ)^2*(G.m z : ℝ) ≤ G.heatKernel (n+n) x x := by
  rw [G.heatKernel_add_of_superset n n x x (G.reach n x ∪ S) Finset.subset_union_left]
  simp only [pow_two]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (by intros; positivity)

/-- Cauchy's inequality for two kernel rows. -/
theorem heatKernel_add_sq_le (s t : ℕ) (x y : V) :
    (G.heatKernel (s+t) x y : ℝ)^2 ≤ (G.heatKernel (s+s) x x : ℝ)*G.heatKernel (t+t) y y := by
  let S := G.reach s x ∪ G.reach t y
  let f := fun z => (G.heatKernel s x z : ℝ)
  let g := fun z => (G.heatKernel t y z : ℝ)
  have h := cs_aux S (fun z => f z*g z*(G.m z : ℝ)) (fun z => f z^2*(G.m z : ℝ))
    (fun z => g z^2*(G.m z : ℝ)) (fun _ => by positivity) (fun _ => by positivity) (fun _ => by ring_nf; rfl)
  rw [G.heatKernel_add_of_superset s t x y S Finset.subset_union_left]
  exact h.trans (mul_le_mul (G.heatKernel_row_sq_le s x S) (G.heatKernel_row_sq_le t y S)
    (by positivity) (by positivity))

set_option maxHeartbeats 600000 in
/-- The resistance and volume bounds give the uniform on-diagonal scale as
an upper bound at every pair of vertices. -/
theorem heatKernel_uniform_upper_of_resistance (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df κ : ℝ} (hdf : 0 < df) (hκ : 0 < κ) (hV : G.VolGrowth df) (hP : G.PointVoltageBound κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ x y,
      (G.heatKernel n x y : ℝ) ≤ C*(n : ℝ)^(-df/(df+κ)) := by
  obtain ⟨C,hC,hdiag⟩ := G.diagonal_even_of_resistance hconn hLB hdf hκ hV hP
  let a := df/(df+κ)
  have ha : 0 < a := div_pos hdf (add_pos hdf hκ)
  have hε : 0 < (ε : ℝ) := by exact_mod_cast hLB.1
  refine ⟨max (C*3^a) (C/ε),lt_of_lt_of_le (by positivity) (le_max_left _ _),fun n hn x y => ?_⟩
  by_cases hn₁ : n = 1
  · subst n
    have h := G.heatKernel_succ_ge hLB 1 x y
    have h' : (ε : ℝ)*G.heatKernel 1 x y ≤ G.heatKernel 2 x y := by exact_mod_cast h
    have hd : (G.heatKernel 2 x y : ℝ) ≤ C := by
      have hs := G.heatKernel_add_sq_le 1 1 x y
      have h₁ := hdiag 1 (by omega) x
      have h₂ := hdiag 1 (by omega) y
      simp only [Nat.cast_one,Real.one_rpow,mul_one] at h₁ h₂
      have hh := hs.trans (mul_le_mul h₁ h₂ (by positivity) hC.le)
      nlinarith [show 0 ≤ (G.heatKernel 2 x y : ℝ) by positivity]
    have hb : (G.heatKernel 1 x y : ℝ) ≤ C/(ε : ℝ) := (le_div_iff₀ hε).2 (by linarith)
    simpa only [Nat.cast_one,Real.one_rpow,mul_one] using hb.trans (le_max_right (C*3^a) (C/ε))
  · let s := n/2
    let t := n-s
    have hs : 0 < s := by dsimp [s]; omega
    have ht : 0 < t := by dsimp [t,s]; omega
    have hst : s+t=n := by dsimp [t,s]; omega
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hf (k : ℕ) (hk : n ≤ 3*k) : (k : ℝ)^(-df/(df+κ)) ≤ 3^a*(n : ℝ)^(-df/(df+κ)) := by
      have hbase : (n : ℝ)/3 ≤ (k : ℝ) := by
        have h : (n : ℝ) ≤ 3*(k : ℝ) := by exact_mod_cast hk
        linarith
      simp only [neg_div]
      change (k : ℝ)^(-a) ≤ 3^a*(n : ℝ)^(-a)
      have h := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (n : ℝ)/3) hbase (neg_nonpos.mpr ha.le)
      rwa [Real.div_rpow hn'.le (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
        div_inv_eq_mul,mul_comm] at h
    let B := C*3^a*(n : ℝ)^(-df/(df+κ))
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hsdiag := (hdiag s hs x).trans (mul_le_mul_of_nonneg_left (hf s (by dsimp [s]; omega)) hC.le)
    have htdiag := (hdiag t ht y).trans (mul_le_mul_of_nonneg_left (hf t (by dsimp [t,s]; omega)) hC.le)
    have hsB : (G.heatKernel (s+s) x x : ℝ) ≤ B := by dsimp only [B]; simpa only [mul_assoc] using hsdiag
    have htB : (G.heatKernel (t+t) y y : ℝ) ≤ B := by dsimp only [B]; simpa only [mul_assoc] using htdiag
    have h := G.heatKernel_add_sq_le s t x y
    rw [hst] at h
    have hB' : (G.heatKernel n x y : ℝ) ≤ B := by
      have hh := h.trans (mul_le_mul hsB htB (by positivity) hB)
      nlinarith [show (0 : ℝ) ≤ G.heatKernel n x y by positivity]
    exact hB'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end WeakMono.WeightedGraph
