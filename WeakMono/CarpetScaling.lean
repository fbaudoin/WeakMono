import WeakMono.CarpetInterpolation
import WeakMono.CarpetRouting
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Exponential scaling of carpet crossing resistance

The finite blocks give elementary bounds on the growth rate. Combining
these bounds with the two crossing inequalities identifies a single
exponential scale, uniformly up to multiplicative constants.
-/

open scoped BigOperators
open Filter Topology

namespace WeakMono.Carpet

private abbrev Cell := ℕ × ℕ
private abbrev Edge := Cell × Cell

private def splitSquares (n m : ℕ) : ↥(squares (n + m)) ≃ ↥(squares n) × ↥(squares m) where
  toFun v :=
    have hv := (occupied_iff_block_offset n m v.val).mp (mem_squares.mp v.property)
    (⟨block m v.val, mem_squares.mpr hv.1⟩, ⟨offset m v.val, mem_squares.mpr hv.2⟩)
  invFun v :=
    ⟨join m v.1.val v.2.val, mem_squares.mpr
      (occupied_join (mem_squares.mp v.1.property) (mem_squares.mp v.2.property))⟩
  left_inv v := Subtype.ext (join_block_offset m v.val)
  right_inv v := by
    have hu := mem_squares.mp v.2.property
    exact Prod.ext (Subtype.ext (block_join _ _ hu.1 hu.2.1))
      (Subtype.ext (offset_join _ _ hu.1 hu.2.1))

theorem squares_card_mul (n m : ℕ) : (squares (n + m)).card = (squares n).card * (squares m).card := by
  simpa using Fintype.card_congr (splitSquares n m)

private theorem squares_zero : squares 0 = {(0, 0)} := by
  ext u
  simp only [mem_squares, Occupied, pow_zero, Nat.lt_one_iff, not_lt_zero, IsEmpty.forall_iff,
    implies_true, and_true, Finset.mem_singleton]
  exact ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

private theorem squares_one :
    squares 1 = ((Finset.range 3) ×ˢ (Finset.range 3)).erase (1, 1) := by
  ext u
  simp only [mem_squares, Occupied, pow_one, Finset.mem_erase, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨hx, hy, hd⟩
    refine ⟨?_, hx, hy⟩
    have h := hd 0 (by decide)
    rintro rfl
    simp at h
  · rintro ⟨hne, hx, hy⟩
    refine ⟨hx, hy, fun k hk => ?_⟩
    have hk₀ : k = 0 := by omega
    subst k
    simp only [pow_zero, Nat.div_one, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
    by_cases h : u.1 = 1
    · exact Or.inr fun h' => hne (Prod.ext h h')
    · exact Or.inl h

/-- The level-`n` graph has exactly `8^n` occupied squares. -/
theorem squares_card (n : ℕ) : (squares n).card = 8 ^ n := by
  induction n with
  | zero => simp [squares_zero]
  | succ n ih =>
    rw [squares_card_mul n 1, ih, pow_succ, squares_one]
    rw [show (((Finset.range 3) ×ˢ (Finset.range 3)).erase (1, 1)).card = 8 by decide]

private noncomputable def horizontalEdges (n : ℕ) : Finset Edge :=
  (edges n).filter fun e => e.2 = east e.1

theorem horizontalEdges_card_le (n : ℕ) : (horizontalEdges n).card ≤ 8 ^ n := by
  rw [← squares_card n]
  let f (e : ↥(horizontalEdges n)) : ↥(squares n) :=
    ⟨e.val.1, mem_squares.mpr (mem_edges.mp (Finset.mem_filter.mp e.property).1).1⟩
  have hf : Function.Injective f := by
    intro e e' h
    have h₁ : e.val.1 = e'.val.1 := congrArg Subtype.val h
    have he := (Finset.mem_filter.mp e.property).2
    have he' := (Finset.mem_filter.mp e'.property).2
    exact Subtype.ext (Prod.ext h₁ (he.trans ((congrArg east h₁).trans he'.symm)))
  simpa using Fintype.card_le_of_injective f hf

private theorem width_gt_one {n : ℕ} (hn : 0 < n) : 1 < (3 : ℕ) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hk : 0 < (3 : ℕ) ^ k := by positivity
  rw [pow_succ]
  omega

/-- The linear voltage gives the finite-block lower bound for crossing resistance. -/
theorem crossingResistance_ge_linear {n : ℕ} (hn : 0 < n) :
    (((3 : ℝ) ^ n - 1) ^ 2) / 8 ^ n ≤ crossingResistance n := by
  let L : ℝ := 3 ^ n - 1
  have hL : 0 < L := by
    have hc : (1 : ℝ) < 3 ^ n := by exact_mod_cast width_gt_one hn
    dsimp [L]
    linarith
  let f : Cell → ℝ := fun v => 1 - (v.1 : ℝ) / L
  have hf : IsCrossingPotential (leftFace n) (rightFace n) f := by
    constructor
    · intro v hv
      simp [f, hv.2]
    · intro v hv
      have hv' : (v.1 : ℝ) = L := by
        rw [hv.2]
        simp [L, Nat.cast_sub (Nat.one_le_of_lt (width_gt_one hn))]
      simp [f, hv', hL.ne']
  have henergy : energy (edges n) f = ((horizontalEdges n).card : ℝ) * (L⁻¹) ^ 2 := by
    unfold energy
    rw [← Finset.sum_filter_add_sum_filter_not (edges n) (fun e => e.2 = east e.1)]
    change (∑ e ∈ horizontalEdges n, drop f e ^ 2) +
      (∑ e ∈ (edges n).filter (fun e => ¬e.2 = east e.1), drop f e ^ 2) = _
    have hz : (∑ e ∈ (edges n).filter (fun e => ¬e.2 = east e.1), drop f e ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      rintro ⟨u,v⟩ he
      obtain ⟨he, hn₁⟩ := Finset.mem_filter.mp he
      rcases (mem_edges.mp he).2.2 with hv | rfl
      · exact (hn₁ hv).elim
      · simp [drop, f, north]
    rw [hz, add_zero]
    calc
      _ = ∑ _e ∈ horizontalEdges n, (L⁻¹) ^ 2 := by
        apply Finset.sum_congr rfl
        rintro ⟨u,v⟩ he
        have hv : v = east u := (Finset.mem_filter.mp he).2
        subst v
        dsimp [drop, f, east]
        rw [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, div_eq_mul_inv]
        ring
      _ = _ := by simp
  have hcap : capacity (edges n) (leftFace n) (rightFace n) ≤ 8 ^ n * (L⁻¹) ^ 2 := by
    apply (capacity_le_energy hf).trans
    rw [henergy]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast horizontalEdges_card_le n) (sq_nonneg _)
  have hi := inv_anti₀ (crossingCapacity_pos hn) hcap
  change _ ≤ crossingResistance n at hi
  simp only [mul_inv, ← inv_pow, inv_inv] at hi
  simpa [L, div_eq_mul_inv, mul_comm] using hi

private def rowDigit (d : ℕ) : ℕ ↪ ℕ :=
  ⟨fun y => 3 * y + d, by
    intro a b h
    change 3 * a + d = 3 * b + d at h
    omega⟩

/-- Rows with ternary digits restricted to zero and two run through the whole block. -/
def fullRows : ℕ → Finset ℕ
  | 0 => {0}
  | n + 1 => (fullRows n).map (rowDigit 0) ∪ (fullRows n).map (rowDigit 2)

theorem fullRows_card (n : ℕ) : (fullRows n).card = 2 ^ n := by
  induction n with
  | zero => simp [fullRows]
  | succ n ih =>
    have hd : Disjoint ((fullRows n).map (rowDigit 0)) ((fullRows n).map (rowDigit 2)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hx
      obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hy
      change 3 * a + 0 = x at ha
      change 3 * b + 2 = x at hb
      omega
    rw [fullRows, Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map, ih, pow_succ]
    ring

private theorem mem_fullRows_split {n y : ℕ} (hy : y ∈ fullRows (n + 1)) :
    y / 3 ∈ fullRows n ∧ (y % 3 = 0 ∨ y % 3 = 2) := by
  rcases Finset.mem_union.mp hy with h | h
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp h
    change (3 * b + 0) / 3 ∈ fullRows n ∧ ((3 * b + 0) % 3 = 0 ∨ (3 * b + 0) % 3 = 2)
    simpa [Nat.mul_add_div (by decide : 0 < 3), Nat.mul_add_mod] using hb
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp h
    change (3 * b + 2) / 3 ∈ fullRows n ∧ ((3 * b + 2) % 3 = 0 ∨ (3 * b + 2) % 3 = 2)
    simpa [Nat.mul_add_div (by decide : 0 < 3), Nat.mul_add_mod] using hb

theorem occupied_fullRow {n x y : ℕ} (hy : y ∈ fullRows n) (hx : x < 3 ^ n) :
    Occupied n (x,y) := by
  induction n generalizing x y with
  | zero =>
    have hy' : y = 0 := Finset.mem_singleton.mp hy
    exact ⟨hx, by simp [hy'], by simp⟩
  | succ n ih =>
    have hxp : x / 3 < 3 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 3)]
      simpa only [pow_succ] using hx
    obtain ⟨hyb, hyd⟩ := mem_fullRows_split hy
    apply (occupied_iff_block_offset n 1 (x,y)).2
    refine ⟨ih hyb hxp, ?_⟩
    refine ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), fun k hk => ?_⟩
    have h₀ : k = 0 := by omega
    subst k
    right
    change ((y % 3) / 1) % 3 ≠ 1
    rcases hyd with h | h <;> simp [h]

private def fullRowLink : Cell ↪ Edge :=
  ⟨fun v => (v, east v), fun _ _ h => congrArg Prod.fst h⟩

private def fullRowEdges (n : ℕ) : Finset Edge :=
  ((Finset.range (3 ^ n - 1)) ×ˢ fullRows n).map fullRowLink

private theorem fullRowEdges_subset (n : ℕ) : fullRowEdges n ⊆ edges n := by
  intro e he
  obtain ⟨⟨x,y⟩, hxy, rfl⟩ := Finset.mem_map.mp he
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
  have hlt : x < 3 ^ n - 1 := Finset.mem_range.mp hx
  exact mem_edges.mpr ⟨occupied_fullRow hy (by omega), occupied_fullRow hy (by omega), Or.inl rfl⟩

private noncomputable def fullRowCurrent (n : ℕ) (e : Edge) : ℝ :=
  if e ∈ fullRowEdges n then ((fullRows n).card : ℝ)⁻¹ else 0

private theorem isCrossingCurrent_fullRows (n : ℕ) :
    IsCrossingCurrent (edges n) (leftFace n) (rightFace n) (fullRowCurrent n) := by
  intro f hf
  let c : ℝ := ((fullRows n).card : ℝ)⁻¹
  have hp : (0 : ℕ) < 3 ^ n := by positivity
  have hc : (0 : ℝ) < (fullRows n).card := by rw [fullRows_card]; positivity
  rw [← Finset.sum_subset (fullRowEdges_subset n) (fun e _ he => by simp [fullRowCurrent, he])]
  calc
    _ = ∑ e ∈ fullRowEdges n, c * drop f e :=
      Finset.sum_congr rfl fun e he => by simp [fullRowCurrent, he, c]
    _ = _ := by
      rw [fullRowEdges, Finset.sum_map, Finset.sum_product, Finset.sum_comm]
      have hrow (y) (hy : y ∈ fullRows n) :
          (∑ x ∈ Finset.range (3 ^ n - 1), c * drop f (fullRowLink (x,y))) = c := by
        have hleft := hf.1 (0,y) ⟨occupied_fullRow hy hp, rfl⟩
        have hright := hf.2 (3 ^ n - 1,y) ⟨occupied_fullRow hy (by omega), rfl⟩
        rw [← Finset.mul_sum]
        have htel := Finset.sum_range_sub (fun x => f (x,y)) (3 ^ n - 1)
        have htel' : (∑ x ∈ Finset.range (3 ^ n - 1), drop f (fullRowLink (x,y))) =
            f (0,y) - f (3 ^ n - 1,y) := by
          calc
            _ = -(∑ x ∈ Finset.range (3 ^ n - 1), (f (x + 1,y) - f (x,y))) := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun x _ => by
                change f (x,y) - f (x + 1,y) = -(f (x + 1,y) - f (x,y))
                ring
            _ = _ := by rw [htel, neg_sub]
        rw [htel', hleft, hright, sub_zero, mul_one]
      calc
        _ = ∑ _y ∈ fullRows n, c := Finset.sum_congr rfl hrow
        _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_inv_cancel₀ hc.ne'

/-- The parallel full rows give the finite-block upper bound for crossing resistance. -/
theorem crossingResistance_le_fullRows {n : ℕ} (hn : 0 < n) :
    crossingResistance n ≤ ((3 : ℝ) ^ n - 1) / 2 ^ n := by
  have hh := resistance_le_currentEnergy (isCrossingCurrent_fullRows n)
    (isCrossingPotential_leftIndicator hn)
  change crossingResistance n ≤ _ at hh
  refine hh.trans_eq ?_
  unfold currentEnergy
  rw [← Finset.sum_subset (fullRowEdges_subset n) (fun e _ he => by simp [fullRowCurrent, he])]
  calc
    _ = ∑ _e ∈ fullRowEdges n, (((fullRows n).card : ℝ)⁻¹) ^ 2 :=
      Finset.sum_congr rfl fun e he => by simp [fullRowCurrent, he]
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, fullRowEdges, Finset.card_map,
        Finset.card_product, Finset.card_range, fullRows_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [Nat.cast_sub (Nat.one_le_of_lt (width_gt_one hn)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      field_simp


private theorem geometric_le_four_mul_crossing {n : ℕ} (hn : 0 < n) :
    (9 / 8 : ℝ) ^ n ≤ 4 * crossingResistance n := by
  have hw : (2 : ℝ) ≤ 3 ^ n := by
    exact_mod_cast (show 2 ≤ (3 : ℕ) ^ n from width_gt_one hn)
  have hs : ((3 : ℝ) ^ n) ^ 2 ≤ (2 * (3 ^ n - 1)) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  calc
    _ = ((3 : ℝ) ^ n) ^ 2 / 8 ^ n := by
      rw [div_pow, pow_two, ← mul_pow]
      norm_num
    _ ≤ (2 * ((3 : ℝ) ^ n - 1)) ^ 2 / 8 ^ n :=
      div_le_div_of_nonneg_right hs (by positivity)
    _ = 4 * ((((3 : ℝ) ^ n - 1) ^ 2) / 8 ^ n) := by
      rw [mul_pow]
      norm_num [mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (crossingResistance_ge_linear hn) (by norm_num)

private theorem crossing_le_geometric {n : ℕ} (hn : 0 < n) :
    crossingResistance n ≤ (3 / 2 : ℝ) ^ n := by
  refine (crossingResistance_le_fullRows hn).trans ?_
  rw [div_pow]
  exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)

private noncomputable def upperSequence (n : ℕ) : ℝ :=
  if n = 0 then 1 else 19 * crossingResistance n

private noncomputable def inverseSequence (n : ℕ) : ℝ :=
  if n = 0 then 1 else 129600 / crossingResistance n

private theorem upperSequence_pos (n : ℕ) : 0 < upperSequence n := by
  by_cases hn : n = 0
  · simp [upperSequence, hn]
  · simp only [upperSequence, hn, ite_false]
    exact mul_pos (by norm_num) (crossingResistance_pos (Nat.pos_of_ne_zero hn))

private theorem inverseSequence_pos (n : ℕ) : 0 < inverseSequence n := by
  by_cases hn : n = 0
  · simp [inverseSequence, hn]
  · simp only [inverseSequence, hn, ite_false]
    exact div_pos (by norm_num) (crossingResistance_pos (Nat.pos_of_ne_zero hn))

private theorem upperSequence_submultiplicative : Submultiplicative upperSequence := by
  intro n m
  by_cases hn : n = 0
  · simp [hn, upperSequence]
  by_cases hm : m = 0
  · simp [hm, upperSequence]
  have hnm : n + m ≠ 0 := by omega
  simp only [upperSequence, hn, hm, hnm, ite_false]
  calc
    _ ≤ 19 * (19 * crossingResistance n * crossingResistance m) :=
      mul_le_mul_of_nonneg_left (crossingResistance_le_mul (Nat.pos_of_ne_zero hn)
        (Nat.pos_of_ne_zero hm)) (by norm_num)
    _ = _ := by ring

private theorem inverseSequence_submultiplicative : Submultiplicative inverseSequence := by
  intro n m
  by_cases hn : n = 0
  · simp [hn, inverseSequence]
  by_cases hm : m = 0
  · simp [hm, inverseSequence]
  have hn' := Nat.pos_of_ne_zero hn
  have hm' := Nat.pos_of_ne_zero hm
  have hnm : n + m ≠ 0 := by omega
  have hpos : 0 < crossingResistance n * crossingResistance m / (129600 : ℝ) :=
    div_pos (mul_pos (crossingResistance_pos hn') (crossingResistance_pos hm')) (by norm_num)
  simp only [inverseSequence, hn, hm, hnm, ite_false]
  calc
    _ ≤ 129600 / (crossingResistance n * crossingResistance m / 129600) :=
      div_le_div_of_nonneg_left (by norm_num) hpos (crossingResistance_mul_div_le hn' hm')
    _ = _ := by
      field_simp [ne_of_gt (crossingResistance_pos hn'), ne_of_gt (crossingResistance_pos hm')]

/-- The exponential growth factor of the crossing resistances. -/
noncomputable def crossingScale : ℝ := upperSequence_submultiplicative.lim

private noncomputable def inverseScale : ℝ := inverseSequence_submultiplicative.lim

private theorem tendsto_upperSequence_root :
    Tendsto (fun n : ℕ => upperSequence n ^ (n : ℝ)⁻¹) atTop (𝓝 crossingScale) :=
  upperSequence_submultiplicative.tendsto_lim fun n => (upperSequence_pos n).le

private theorem tendsto_inverseSequence_root :
    Tendsto (fun n : ℕ => inverseSequence n ^ (n : ℝ)⁻¹) atTop (𝓝 inverseScale) :=
  inverseSequence_submultiplicative.tendsto_lim fun n => (inverseSequence_pos n).le

private theorem tendsto_const_root_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => c ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
  have h := (Real.continuous_const_rpow hc.ne').continuousAt (x := (0 : ℝ))
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  change Tendsto ((fun x : ℝ => c ^ x) ∘ fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 1)
  rw [← Real.rpow_zero c]
  exact h.tendsto.comp hi

private theorem root_pow {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) :
    (x ^ n) ^ (n : ℝ)⁻¹ = x := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [← Real.rpow_natCast x n, ← Real.rpow_mul hx, mul_inv_cancel₀ hn', Real.rpow_one]

private theorem pow_root {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) :
    (x ^ (n : ℝ)⁻¹) ^ n = x := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, inv_mul_cancel₀ hn', Real.rpow_one]

/-- The elementary lower bound on the growth factor. -/
theorem nine_eighths_le_crossingScale : 9 / 8 ≤ crossingScale := by
  apply ge_of_tendsto tendsto_upperSequence_root
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  have hn' := Nat.pos_of_ne_zero hn
  have hc : (9 / 8 : ℝ) ^ n ≤ upperSequence n := by
    rw [upperSequence, ite_eq_right hn]
    exact (geometric_le_four_mul_crossing hn').trans
      (mul_le_mul_of_nonneg_right (by norm_num) (crossingResistance_pos hn').le)
  rw [← root_pow (by norm_num : (0 : ℝ) ≤ 9 / 8) hn]
  exact Real.rpow_le_rpow (by positivity) hc (by positivity)

theorem crossingScale_pos : 0 < crossingScale :=
  (by norm_num : (0 : ℝ) < 9 / 8).trans_le nine_eighths_le_crossingScale

/-- The parallel rows bound the growth factor by three halves. -/
theorem crossingScale_le_three_halves : crossingScale ≤ 3 / 2 := by
  have hconst := (tendsto_const_root_one (c := 19) (by norm_num)).mul_const (3 / 2 : ℝ)
  simp only [one_mul] at hconst
  apply le_of_tendsto_of_tendsto tendsto_upperSequence_root hconst
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  have hc : upperSequence n ≤ 19 * (3 / 2 : ℝ) ^ n := by
    rw [upperSequence, ite_eq_right hn]
    exact mul_le_mul_of_nonneg_left (crossing_le_geometric (Nat.pos_of_ne_zero hn)) (by norm_num)
  calc
    _ ≤ (19 * (3 / 2 : ℝ) ^ n) ^ (n : ℝ)⁻¹ :=
      Real.rpow_le_rpow (upperSequence_pos n).le hc (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 19) (by positivity),
        root_pow (by norm_num : (0 : ℝ) ≤ 3 / 2) hn]

private theorem scales_mul_eq_one : crossingScale * inverseScale = 1 := by
  have h := tendsto_upperSequence_root.mul tendsto_inverseSequence_root
  refine tendsto_nhds_unique h ((tendsto_const_root_one (c := 19 * 129600) (by norm_num)).congr' ?_)
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  rw [← Real.mul_rpow (upperSequence_pos n).le (inverseSequence_pos n).le,
    upperSequence, inverseSequence, ite_eq_right hn, ite_eq_right hn]
  congr 1
  field_simp [ne_of_gt (crossingResistance_pos (Nat.pos_of_ne_zero hn))]

/-- Uniform two-sided comparison between crossing resistance and its exponential scale. -/
theorem crossingResistance_scale_bounds {n : ℕ} (hn : 0 < n) :
    crossingScale ^ n / 19 ≤ crossingResistance n ∧
      crossingResistance n ≤ 129600 * crossingScale ^ n := by
  have hu := upperSequence_submultiplicative.lim_le_rpow (fun n => (upperSequence_pos n).le) hn.ne'
  have hv := inverseSequence_submultiplicative.lim_le_rpow (fun n => (inverseSequence_pos n).le) hn.ne'
  have hu' := pow_le_pow_left₀ crossingScale_pos.le hu n
  have hvi : inverseScale = crossingScale⁻¹ := by
    rw [← one_div, eq_div_iff crossingScale_pos.ne', mul_comm, scales_mul_eq_one]
  change inverseScale ≤ inverseSequence n ^ (n : ℝ)⁻¹ at hv
  rw [pow_root (upperSequence_pos n).le hn.ne', upperSequence, ite_eq_right hn.ne'] at hu'
  rw [hvi] at hv
  have hv' := pow_le_pow_left₀ (inv_nonneg.mpr crossingScale_pos.le) hv n
  rw [pow_root (inverseSequence_pos n).le hn.ne', inverseSequence, ite_eq_right hn.ne', inv_pow] at hv'
  constructor
  · exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 19)).2 (by rwa [mul_comm])
  · have h := (le_div_iff₀ (crossingResistance_pos hn)).1 hv'
    have h' := mul_le_mul_of_nonneg_left h (pow_nonneg crossingScale_pos.le n)
    rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ crossingScale_pos.ne'), one_mul, mul_comm] at h'

/-- The actual nth roots of the crossing resistances converge to the growth factor. -/
theorem tendsto_crossingResistance_root :
    Tendsto (fun n : ℕ => crossingResistance n ^ (n : ℝ)⁻¹) atTop (𝓝 crossingScale) := by
  have h := tendsto_upperSequence_root.div (tendsto_const_root_one (c := 19) (by norm_num)) one_ne_zero
  simp only [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  change upperSequence n ^ (n : ℝ)⁻¹ / (19 : ℝ) ^ (n : ℝ)⁻¹ =
    crossingResistance n ^ (n : ℝ)⁻¹
  rw [upperSequence, ite_eq_right hn, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 19)
    (crossingResistance_pos (Nat.pos_of_ne_zero hn)).le]
  exact mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 19) _).ne'

/-- The power of block side length corresponding to the crossing scale. -/
noncomputable def crossingExponent : ℝ := Real.logb 3 crossingScale

theorem crossingExponent_pos_lt_one : 0 < crossingExponent ∧ crossingExponent < 1 := by
  have hb : (1 : ℝ) < 3 := by norm_num
  have hlo : 1 < crossingScale := (by norm_num : (1 : ℝ) < 9 / 8).trans_le nine_eighths_le_crossingScale
  have hhi : crossingScale < 3 := crossingScale_le_three_halves.trans_lt (by norm_num)
  refine ⟨Real.logb_pos hb hlo, ?_⟩
  have h := Real.logb_lt_logb hb crossingScale_pos hhi
  rwa [Real.logb_self_eq_one hb] at h

theorem crossingScale_pow_eq_sideLength_rpow (n : ℕ) :
    crossingScale ^ n = ((3 : ℝ) ^ n) ^ crossingExponent := by
  have h : (3 : ℝ) ^ crossingExponent = crossingScale :=
    Real.rpow_logb (by norm_num) (by norm_num) crossingScale_pos
  calc
    _ = ((3 : ℝ) ^ crossingExponent) ^ n := by rw [h]
    _ = (3 : ℝ) ^ (crossingExponent * (n : ℝ)) := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast]
    _ = _ := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast]

/-- Crossing resistance is comparable to side length raised to the crossing exponent. -/
theorem crossingResistance_sideLength_bounds {n : ℕ} (hn : 0 < n) :
    ((3 : ℝ) ^ n) ^ crossingExponent / 19 ≤ crossingResistance n ∧
      crossingResistance n ≤ 129600 * ((3 : ℝ) ^ n) ^ crossingExponent := by
  simpa only [crossingScale_pow_eq_sideLength_rpow] using crossingResistance_scale_bounds hn

end WeakMono.Carpet
