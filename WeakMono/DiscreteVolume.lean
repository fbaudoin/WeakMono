import WeakMono.Basic

/-!
# Uniform volume growth from cell counts

Bounds at consecutive powers of the cell scale imply bounds at every
radius. Uniform positive atom masses transfer the counting estimates to
the weighted graph.
-/

open scoped BigOperators NNReal ENNReal

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- The finite-ball mass is the graph volume at every real radius. -/
theorem Vol_eq_VB_floor (hconn : G.Connected) (x : V) {r : ℝ} (hr : 0 ≤ r) :
    G.Vol x r = ENNReal.ofReal (G.VB ⌊r⌋₊ x) := by
  rw [← G.Vol_eq_ofReal_VB hconn,G.Vol_eq_tsum,G.Vol_eq_tsum]
  refine tsum_congr fun y => ?_
  by_cases hy : (G.dist x y : ℝ) ≤ r
  · rw [ite_eq_left hy,ite_eq_left (show (G.dist x y : ℝ) ≤ (⌊r⌋₊ : ℝ) from by
      exact_mod_cast Nat.le_floor hy)]
  · rw [ite_eq_right hy,ite_eq_right (fun h => hy (h.trans (Nat.floor_le hr)))]

private theorem exists_scale_gt {b : ℕ} (hb : 2 ≤ b) (r : ℝ) : ∃ k : ℕ, r < (b : ℝ)^k := by
  have h (k : ℕ) : (k : ℝ) ≤ (b : ℝ)^k := by
    have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      push_cast
      have h₁ : 1 ≤ (b : ℝ)^k := one_le_pow₀ (by linarith)
      nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hb')]
  obtain ⟨k,hk⟩ := exists_nat_gt r
  exact ⟨k,hk.trans_le (h k)⟩

set_option maxHeartbeats 500000 in
/-- Cell-count bounds with scale `b` and volume factor `q` imply uniform
volume growth of exponent `df`, when `b^df=q`. -/
theorem volGrowth_of_cell_counts (hconn : G.Connected) {b q D A : ℕ} (hb : 2 ≤ b)
    (hD : 1 ≤ D) (hA : 1 ≤ A) {df : ℝ} (hdf : 0 < df) (hpow : (b : ℝ)^df = q)
    {m₀ M : ℝ} (hm₀ : 0 < m₀) (hM : 0 < M) (hm : ∀ x, m₀ ≤ (G.m x : ℝ) ∧ (G.m x : ℝ) ≤ M)
    (hlo : ∀ (x : V) (l k : ℕ), D*b^k ≤ l → q^k ≤ (G.ballF l x).card)
    (hhi : ∀ (x : V) (l k : ℕ), l ≤ b^k → (G.ballF l x).card ≤ A*q^k) : G.VolGrowth df := by
  let E := (D : ℝ)*(b : ℝ)
  have hE : 1 ≤ E := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hD) (by exact_mod_cast (show 1 ≤ b by omega))
  let c := m₀/E^df
  let C := M*A*(b : ℝ)^df
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hvol (x : V) (l : ℕ) : m₀*((G.ballF l x).card : ℝ) ≤ G.VB l x ∧
      G.VB l x ≤ M*((G.ballF l x).card : ℝ) := by
    constructor
    · calc
        _ = ∑ _ ∈ G.ballF l x, m₀ := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun y _ => (hm y).1
    · calc
        _ ≤ ∑ _ ∈ G.ballF l x, M := Finset.sum_le_sum fun y _ => (hm y).2
        _ = _ := by simp [mul_comm]
  have hP (k : ℕ) : ((b : ℝ)^k)^df = (q : ℝ)^k := by
    rw [← Real.rpow_natCast_mul (by positivity),mul_comm,Real.rpow_mul_natCast (by positivity),hpow]
  refine ⟨c.toNNReal,C.toNNReal,by simpa using hc,?_⟩
  intro x r hr
  have hr' : 0 < r := by linarith
  rw [G.Vol_eq_VB_floor hconn x hr'.le, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ hc.le,Real.coe_toNNReal _ hC.le,← ENNReal.ofReal_mul hc.le,← ENNReal.ofReal_mul hC.le]
  have hv := hvol x ⌊r⌋₊
  constructor <;> apply ENNReal.ofReal_le_ofReal
  · have hex : ∃ k : ℕ, r < E*(b : ℝ)^k := by
      obtain ⟨k,hk⟩ := exists_scale_gt hb r
      exact ⟨k,hk.trans_le (le_mul_of_one_le_left (by positivity) hE)⟩
    let k := Nat.find hex
    have hk : r < E*(b : ℝ)^k := Nat.find_spec hex
    have hf : r^df ≤ E^df*(q : ℝ)^k := by
      have h := Real.rpow_le_rpow hr'.le hk.le hdf.le
      rwa [Real.mul_rpow (by positivity) (by positivity),hP] at h
    have hcard : q^k ≤ (G.ballF ⌊r⌋₊ x).card := by
      rcases Nat.eq_zero_or_pos k with hr₀ | hr₁
      · have hx : x ∈ G.ballF ⌊r⌋₊ x := (G.mem_ballF hconn).mpr (by simp [G.dist_self'])
        simpa [hr₀] using Finset.card_pos.mpr ⟨x,hx⟩
      · have hnot := Nat.find_min hex (show k-1 < k by omega)
        have hle : (D : ℝ)*(b : ℝ)^k ≤ r := by
          have he : (b : ℝ)^k = (b : ℝ)^(k-1)*b := by
            conv_lhs => rw [show k=k-1+1 by omega,pow_succ]
          rw [he]
          dsimp only [E] at hnot
          nlinarith [le_of_not_gt hnot]
        exact hlo x _ k (Nat.le_floor (by exact_mod_cast hle))
    calc
      _ ≤ c*(E^df*(q : ℝ)^k) := mul_le_mul_of_nonneg_left hf hc.le
      _ = m₀*(q : ℝ)^k := by dsimp only [c]; rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hm₀.le).trans hv.1
  · have hex : ∃ k : ℕ, r ≤ (b : ℝ)^k := by
      obtain ⟨k,hk⟩ := exists_scale_gt hb r
      exact ⟨k,hk.le⟩
    let k := Nat.find hex
    have hk : r ≤ (b : ℝ)^k := Nat.find_spec hex
    have hkr : (b : ℝ)^k ≤ b*r := by
      rcases Nat.eq_zero_or_pos k with hz | hp
      · rw [hz,pow_zero]
        exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ b by omega)) hr
      · have hnot := Nat.find_min hex (show k-1 < k by omega)
        rw [show (b : ℝ)^k=(b : ℝ)^(k-1)*b by
          conv_lhs => rw [show k=k-1+1 by omega,pow_succ]]
        nlinarith [lt_of_not_ge hnot,show (0 : ℝ) ≤ b by positivity]
    have hl : ⌊r⌋₊ ≤ b^k := by exact_mod_cast ((Nat.floor_le hr'.le).trans hk)
    have hcard := hhi x ⌊r⌋₊ k hl
    have hq : (q : ℝ)^k ≤ (b : ℝ)^df*r^df := by
      have h := Real.rpow_le_rpow (show 0 ≤ (b : ℝ)^k by positivity) hkr hdf.le
      rwa [hP,Real.mul_rpow (by positivity) hr'.le] at h
    calc
      _ ≤ M*((G.ballF ⌊r⌋₊ x).card : ℝ) := hv.2
      _ ≤ M*(A*(q : ℝ)^k) := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hM.le
      _ ≤ _ := by dsimp only [C]; rw [mul_assoc, mul_assoc]; gcongr

end WeakMono.WeightedGraph
