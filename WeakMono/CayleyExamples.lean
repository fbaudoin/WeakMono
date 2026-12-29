import WeakMono.CayleyInequalities
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval

/-!
# The groups `ℤ^d` and `H₃(ℤ)`

The volume growth hypothesis of Theorem 8.1 is verified for `ℤ^d` with the standard generators,
with exponent `D = d`, and for the discrete Heisenberg group with its two standard generators,
with exponent `D = 4`. The bounds are elementary and use neither Gromov's theorem nor the
Bass–Guivarc'h formula.
-/

open scoped BigOperators NNReal ENNReal

noncomputable section

namespace WeakMono.Cayley

section Words

variable {Γ : Type} [Group Γ]

/-- `g` is a product of at most `n` elements of `S`. -/
def WordLE (S : Finset Γ) (n : ℕ) (g : Γ) : Prop :=
  ∃ l : List Γ, l.length ≤ n ∧ (∀ a ∈ l, a ∈ S) ∧ l.prod = g

theorem WordLE.one (S : Finset Γ) (n : ℕ) : WordLE S n 1 := ⟨[], by simp, by simp, by simp⟩

theorem WordLE.of_mem {S : Finset Γ} {a : Γ} (h : a ∈ S) : WordLE S 1 a :=
  ⟨[a], by simp, by simpa using h, by simp⟩

theorem WordLE.mono {S : Finset Γ} {n k : ℕ} {g : Γ} (h : WordLE S n g) (hnk : n ≤ k) :
    WordLE S k g := by
  obtain ⟨l, hl, hS, hp⟩ := h
  exact ⟨l, hl.trans hnk, hS, hp⟩

theorem WordLE.of_eq {S : Finset Γ} {n : ℕ} {g h : Γ} (hg : WordLE S n g) (e : g = h) :
    WordLE S n h := e ▸ hg

theorem WordLE.mul {S : Finset Γ} {n k : ℕ} {g h : Γ} (hg : WordLE S n g) (hh : WordLE S k h) :
    WordLE S (n + k) (g * h) := by
  obtain ⟨l, hl, hS, rfl⟩ := hg
  obtain ⟨l', hl', hS', rfl⟩ := hh
  refine ⟨l ++ l', by simp; omega, fun a ha => ?_, by simp⟩
  rcases List.mem_append.mp ha with h | h
  · exact hS a h
  · exact hS' a h

theorem WordLE.pow {S : Finset Γ} {a : Γ} (h : a ∈ S) (n : ℕ) : WordLE S n (a ^ n) := by
  induction n with
  | zero => simpa using WordLE.one S 0
  | succ n ih => simpa [pow_succ] using ih.mul (WordLE.of_mem h)

variable [DecidableEq Γ] (S : Finset Γ) (hS1 : (1 : Γ) ∉ S) (hSs : ∀ a ∈ S, a⁻¹ ∈ S)
  (hne : S.Nonempty)

include hne

theorem exists_walk_of_word (l : List Γ) (hl : ∀ a ∈ l, a ∈ S) (x : Γ) :
    ∃ w : (graph S hS1 hSs).toSimpleGraph.Walk x (x * l.prod), w.length = l.length := by
  induction l generalizing x with
  | nil => exact ⟨(SimpleGraph.Walk.nil : (graph S hS1 hSs).toSimpleGraph.Walk x x).copy rfl
      (by simp), by rw [SimpleGraph.Walk.length_copy]; rfl⟩
  | cons a l ih =>
    obtain ⟨w, hw⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem a hb)) (x * a)
    have h : (graph S hS1 hSs).toSimpleGraph.Adj x (x * a) :=
      (adj_iff S hS1 hSs hne).mpr (by simpa using hl a List.mem_cons_self)
    exact ⟨(SimpleGraph.Walk.cons h w).copy rfl (by simp [mul_assoc]), by simp [hw]⟩

theorem dist_le_of_word {n : ℕ} {g : Γ} (h : WordLE S n g) :
    (graph S hS1 hSs).dist 1 g ≤ n := by
  obtain ⟨l, hl, hS, rfl⟩ := h
  obtain ⟨w, hw⟩ := exists_walk_of_word S hS1 hSs hne l hS 1
  have h := SimpleGraph.dist_le (w.copy rfl (one_mul _))
  rw [SimpleGraph.Walk.length_copy, hw] at h
  exact h.trans hl

theorem connected_of_word (h : ∀ g : Γ, ∃ n, WordLE S n g) : (graph S hS1 hSs).Connected := by
  have : Nonempty Γ := ⟨1⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨n, l, -, hS, hl⟩ := h (x⁻¹ * y)
  obtain ⟨w, -⟩ := exists_walk_of_word S hS1 hSs hne l hS x
  rw [hl, mul_inv_cancel_left] at w
  exact ⟨w⟩

theorem word_of_dist (hconn : (graph S hS1 hSs).Connected) (g : Γ) :
    WordLE S ((graph S hS1 hSs).dist 1 g) g := by
  have key : ∀ x y : Γ, ∀ w : (graph S hS1 hSs).toSimpleGraph.Walk x y,
      WordLE S w.length (x⁻¹ * y) := by
    intro x y w
    induction w with
    | nil => simpa using WordLE.one S 0
    | @cons x z y hxz w ih =>
      have h1 := WordLE.of_mem ((adj_iff S hS1 hSs hne).mp hxz)
      have h := h1.mul ih
      rw [show x⁻¹ * z * (z⁻¹ * y) = x⁻¹ * y by group] at h
      exact h.mono (by simp [SimpleGraph.Walk.length_cons]; omega)
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist 1 g
  have h := key 1 g w
  rw [hw, inv_one, one_mul] at h
  exact h

/-- Volume growth from finite sets that approximate the word balls. -/
theorem volGrowth_of_boxes (hconn : (graph S hS1 hSs).Connected) {D c C : ℝ} (hD : 0 ≤ D)
    (hc : 0 < c) (hC : 0 ≤ C)
    (hlow : ∀ n : ℕ, 1 ≤ n → ∃ T : Finset Γ, (∀ g ∈ T, WordLE S n g) ∧
      c * (n : ℝ) ^ D ≤ T.card)
    (hup : ∀ n : ℕ, 1 ≤ n → ∃ T : Finset Γ, (∀ g, WordLE S n g → g ∈ T) ∧
      (T.card : ℝ) ≤ C * (n : ℝ) ^ D) :
    (graph S hS1 hSs).VolGrowth D := by
  have hVol (x : Γ) (r : ℝ) : (graph S hS1 hSs).Vol x r =
      ∑' g, if ((graph S hS1 hSs).dist 1 g : ℝ) ≤ r then (1 : ℝ≥0∞) else 0 := by
    rw [(graph S hS1 hSs).Vol_eq_tsum, ← (Equiv.mulLeft x).tsum_eq]
    refine tsum_congr fun g => ?_
    have hd : (graph S hS1 hSs).dist x (x * g) = (graph S hS1 hSs).dist 1 g := by
      simpa using dist_left S hS1 hSs hne x 1 g
    simp [hd, WeightedGraph.cayley_m S hS1 hSs hne]
  refine ⟨(c / 2 ^ D).toNNReal, C.toNNReal, by simpa using by positivity, fun x r hr => ?_⟩
  have hr0 : 0 ≤ r := by linarith
  have hn : 1 ≤ ⌊r⌋₊ := Nat.le_floor (by simpa using hr)
  have hfl : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le hr0
  have hfl' : r / 2 ≤ ⌊r⌋₊ := by
    have h1 := Nat.lt_floor_add_one r
    have h2 : (1 : ℝ) ≤ ⌊r⌋₊ := by exact_mod_cast hn
    linarith
  rw [hVol]
  constructor
  · obtain ⟨T, hT, hcard⟩ := hlow _ hn
    calc ((c / 2 ^ D).toNNReal : ℝ≥0∞) * ENNReal.ofReal (r ^ D)
        = ENNReal.ofReal (c / 2 ^ D * r ^ D) := by
          rw [ENNReal.ofReal_mul (by positivity)]; rfl
      _ ≤ ENNReal.ofReal (T.card : ℝ) := by
          apply ENNReal.ofReal_le_ofReal
          refine le_trans ?_ hcard
          calc c / 2 ^ D * r ^ D = c * (r / 2) ^ D := by
                rw [Real.div_rpow hr0 (by norm_num)]; ring
            _ ≤ c * (⌊r⌋₊ : ℝ) ^ D := by gcongr
      _ = ∑ g ∈ T, (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ g ∈ T, (if ((graph S hS1 hSs).dist 1 g : ℝ) ≤ r then (1 : ℝ≥0∞) else 0) := by
          refine Finset.sum_le_sum fun g hg => ?_
          have h := dist_le_of_word S hS1 hSs hne (hT g hg)
          rw [ite_eq_left ((by exact_mod_cast h : ((graph S hS1 hSs).dist 1 g : ℝ) ≤ ⌊r⌋₊).trans hfl)]
      _ ≤ _ := sum_le_tsum T
  · obtain ⟨T, hT, hcard⟩ := hup _ hn
    calc (∑' g, if ((graph S hS1 hSs).dist 1 g : ℝ) ≤ r then (1 : ℝ≥0∞) else 0)
        ≤ ∑' g, (if g ∈ T then (1 : ℝ≥0∞) else 0) := by
          refine tsum_le_tsum fun g => ?_
          by_cases hg : ((graph S hS1 hSs).dist 1 g : ℝ) ≤ r
          · have hd : (graph S hS1 hSs).dist 1 g ≤ ⌊r⌋₊ := Nat.le_floor hg
            rw [ite_eq_left hg, ite_eq_left (hT g ((word_of_dist S hS1 hSs hne hconn g).mono hd))]
          · rw [ite_eq_right hg]
            exact zero_le
      _ = (T.card : ℝ≥0∞) := by
          rw [tsum_eq_sum (s := T) (fun g hg => ite_eq_right hg)]
          simp
      _ = ENNReal.ofReal (T.card : ℝ) := by simp
      _ ≤ ENNReal.ofReal (C * r ^ D) := by
          apply ENNReal.ofReal_le_ofReal
          exact hcard.trans (by gcongr)
      _ = (C.toNNReal : ℝ≥0∞) * ENNReal.ofReal (r ^ D) := by
          rw [ENNReal.ofReal_mul hC]; rfl

end Words

/-! ### The lattice `ℤ^d` -/

namespace Lattice

variable (d : ℕ)

/-- `ℤ^d`, written multiplicatively. -/
abbrev Zd := Multiplicative (Fin d → ℤ)

/-- The generators `±e_i`. -/
def generators : Finset (Zd d) :=
  (Finset.univ : Finset (Fin d × Bool)).image
    fun p => Multiplicative.ofAdd (Pi.single p.1 (if p.2 then 1 else -1))

variable {d}

theorem mem_generators {g : Zd d} : g ∈ generators d ↔
    ∃ i : Fin d, g = Multiplicative.ofAdd (Pi.single i 1) ∨
      g = Multiplicative.ofAdd (Pi.single i (-1)) := by
  simp only [generators, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨i, b, rfl⟩
    cases b
    · exact ⟨i, Or.inr (by simp)⟩
    · exact ⟨i, Or.inl (by simp)⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨i, true, by simp⟩
    · exact ⟨i, false, by simp⟩

theorem one_notMem_generators : (1 : Zd d) ∉ generators d := by
  rw [mem_generators]
  rintro ⟨i, h | h⟩
  · have := congrFun (congrArg Multiplicative.toAdd h) i
    simp at this
  · have := congrFun (congrArg Multiplicative.toAdd h) i
    simp at this

theorem inv_mem_generators : ∀ a ∈ generators d, a⁻¹ ∈ generators d := by
  intro a ha
  rw [mem_generators] at ha ⊢
  obtain ⟨i, rfl | rfl⟩ := ha
  · exact ⟨i, Or.inr (by rw [← ofAdd_neg, Pi.single_neg])⟩
  · exact ⟨i, Or.inl (by rw [← ofAdd_neg, ← Pi.single_neg, neg_neg])⟩

theorem generators_nonempty [NeZero d] : (generators d).Nonempty :=
  ⟨_, mem_generators.mpr ⟨0, Or.inl rfl⟩⟩

/-- A coordinate multiple `m e_i` is a word of length `|m|`. -/
theorem word_single (i : Fin d) (m : ℤ) :
    WordLE (generators d) m.natAbs (Multiplicative.ofAdd (Pi.single i m)) := by
  rcases le_total 0 m with h | h
  · have hw := WordLE.pow (mem_generators.mpr ⟨i, Or.inl rfl⟩) m.natAbs
    rw [← ofAdd_nsmul, ← Pi.single_smul] at hw
    convert hw using 3
    simp [abs_of_nonneg h]
  · have hw := WordLE.pow (mem_generators.mpr ⟨i, Or.inr rfl⟩) m.natAbs
    rw [← ofAdd_nsmul, ← Pi.single_smul] at hw
    convert hw using 3
    simp [abs_of_nonpos h]

theorem word_of_l1 (v : Fin d → ℤ) :
    WordLE (generators d) (∑ i, (v i).natAbs) (Multiplicative.ofAdd v) := by
  have key (s : Finset (Fin d)) : WordLE (generators d) (∑ i ∈ s, (v i).natAbs)
      (Multiplicative.ofAdd (∑ i ∈ s, Pi.single i (v i))) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using WordLE.one (generators d) 0
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ofAdd_add]
      exact (word_single i (v i)).mul ih
  have h := key Finset.univ
  rwa [Finset.univ_sum_single] at h

theorem abs_coord_le_of_word {n : ℕ} {g : Zd d} (h : WordLE (generators d) n g) (i : Fin d) :
    |Multiplicative.toAdd g i| ≤ n := by
  obtain ⟨l, hl, hS, rfl⟩ := h
  have key : ∀ l : List (Zd d), (∀ a ∈ l, a ∈ generators d) →
      |Multiplicative.toAdd l.prod i| ≤ l.length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hS
      have h1 := ih fun b hb => hS b (List.mem_cons_of_mem a hb)
      have h2 : |Multiplicative.toAdd a i| ≤ 1 := by
        obtain ⟨j, rfl | rfl⟩ := mem_generators.mp (hS a List.mem_cons_self)
        · by_cases hj : i = j
          · subst hj; simp
          · simp [hj]
        · by_cases hj : i = j
          · subst hj; simp
          · simp [hj]
      rw [List.prod_cons, toAdd_mul, Pi.add_apply, List.length_cons]
      push_cast
      linarith [abs_add_le (Multiplicative.toAdd a i) (Multiplicative.toAdd l.prod i)]
  exact (key l hS).trans (by exact_mod_cast hl)

variable [NeZero d]

theorem connected : (graph (generators d) one_notMem_generators inv_mem_generators).Connected :=
  connected_of_word _ _ _ generators_nonempty fun g => ⟨_, word_of_l1 (Multiplicative.toAdd g)⟩

/-- `ℤ^d` with its standard generators satisfies `(V_d)`. -/
theorem volGrowth :
    (graph (generators d) one_notMem_generators inv_mem_generators).VolGrowth (d : ℝ) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine volGrowth_of_boxes _ _ _ generators_nonempty connected (c := (1 / (d : ℝ)) ^ (d : ℝ))
    (C := 3 ^ (d : ℝ)) (by positivity) (by positivity) (by positivity) (fun n hn => ?_)
    (fun n hn => ?_)
  · refine ⟨(Finset.Icc (0 : Fin d → ℤ) (fun _ => ((n / d : ℕ) : ℤ))).map
      Multiplicative.ofAdd.toEmbedding, fun g hg => ?_, ?_⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hg
      rw [Finset.mem_Icc] at hv
      refine (word_of_l1 v).mono ?_
      calc ∑ i, (v i).natAbs ≤ ∑ _i : Fin d, n / d := Finset.sum_le_sum fun i _ => by
            have h1 : 0 ≤ v i := hv.1 i
            have h2 : v i ≤ ((n / d : ℕ) : ℤ) := hv.2 i
            exact Int.ofNat_le.mp (by rw [Int.natCast_natAbs, abs_of_nonneg h1]; exact h2)
        _ = d * (n / d) := by simp
        _ ≤ n := Nat.mul_div_le n d
    · rw [Finset.card_map, Pi.card_Icc]
      simp only [Int.card_Icc, Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      have h : (((n / d : ℕ) : ℤ) + 1).toNat = n / d + 1 := by
        generalize n / d = q
        omega
      rw [h, ← Real.mul_rpow (by positivity) (by positivity), Real.rpow_natCast]
      push_cast
      gcongr
      have h1 : n < d * (n / d + 1) := by
        have := Nat.div_add_mod n d
        have := Nat.mod_lt n hd
        nlinarith
      have h2 : (n : ℝ) ≤ d * (((n / d : ℕ) : ℝ) + 1) := by exact_mod_cast h1.le
      rw [one_div, inv_mul_le_iff₀ hd']
      exact h2
  · refine ⟨(Finset.Icc (fun _ => -(n : ℤ)) (fun _ => (n : ℤ)) : Finset (Fin d → ℤ)).map
      Multiplicative.ofAdd.toEmbedding, fun g hg => ?_, ?_⟩
    · refine Finset.mem_map.mpr ⟨Multiplicative.toAdd g, Finset.mem_Icc.mpr ⟨fun i => ?_,
        fun i => ?_⟩, by simp⟩
      · exact (abs_le.mp (abs_coord_le_of_word hg i)).1
      · exact (abs_le.mp (abs_coord_le_of_word hg i)).2
    · rw [Finset.card_map, Pi.card_Icc]
      simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
      rw [h, ← Real.mul_rpow (by positivity) (by positivity), Real.rpow_natCast]
      push_cast
      gcongr
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith

end Lattice

/-! ### The discrete Heisenberg group -/

/-- The discrete Heisenberg group `H₃(ℤ)`: triples of integers with the product
`(x, y, z)(x', y', z') = (x + x', y + y', z + z' + x y')`. -/
@[ext] structure Heisenberg where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

namespace Heisenberg

instance : Mul Heisenberg := ⟨fun g h => ⟨g.x + h.x, g.y + h.y, g.z + h.z + g.x * h.y⟩⟩
instance : One Heisenberg := ⟨⟨0, 0, 0⟩⟩
instance : Inv Heisenberg := ⟨fun g => ⟨-g.x, -g.y, -g.z + g.x * g.y⟩⟩

@[simp] theorem mul_x (g h : Heisenberg) : (g * h).x = g.x + h.x := rfl
@[simp] theorem mul_y (g h : Heisenberg) : (g * h).y = g.y + h.y := rfl
@[simp] theorem mul_z (g h : Heisenberg) : (g * h).z = g.z + h.z + g.x * h.y := rfl
@[simp] theorem one_x : (1 : Heisenberg).x = 0 := rfl
@[simp] theorem one_y : (1 : Heisenberg).y = 0 := rfl
@[simp] theorem one_z : (1 : Heisenberg).z = 0 := rfl
@[simp] theorem inv_x (g : Heisenberg) : g⁻¹.x = -g.x := rfl
@[simp] theorem inv_y (g : Heisenberg) : g⁻¹.y = -g.y := rfl
@[simp] theorem inv_z (g : Heisenberg) : g⁻¹.z = -g.z + g.x * g.y := rfl

instance : Group Heisenberg where
  mul_assoc a b c := by
    ext
    · simp [add_assoc]
    · simp [add_assoc]
    · simp only [mul_x, mul_y, mul_z]
      ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by ext <;> simp

/-- The generators `a = (1,0,0)` and `b = (0,1,0)` with their inverses. -/
def generators : Finset Heisenberg := {⟨1, 0, 0⟩, ⟨-1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, -1, 0⟩}

theorem one_notMem_generators : (1 : Heisenberg) ∉ generators := by decide

theorem inv_mem_generators : ∀ a ∈ generators, a⁻¹ ∈ generators := by decide

theorem generators_nonempty : generators.Nonempty := ⟨⟨1, 0, 0⟩, by decide⟩

theorem a_pow (n : ℕ) : (⟨1, 0, 0⟩ : Heisenberg) ^ n = ⟨n, 0, 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih => rw [pow_succ, ih]; ext <;> simp

theorem a_inv_pow (n : ℕ) : (⟨-1, 0, 0⟩ : Heisenberg) ^ n = ⟨-n, 0, 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih => rw [pow_succ, ih]; ext <;> simp; ring

theorem b_pow (n : ℕ) : (⟨0, 1, 0⟩ : Heisenberg) ^ n = ⟨0, n, 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih => rw [pow_succ, ih]; ext <;> simp

theorem b_inv_pow (n : ℕ) : (⟨0, -1, 0⟩ : Heisenberg) ^ n = ⟨0, -n, 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih => rw [pow_succ, ih]; ext <;> simp; ring

theorem word_x (n : ℤ) : WordLE generators n.natAbs ⟨n, 0, 0⟩ := by
  rcases le_total 0 n with h | h
  · have hw := WordLE.pow (S := generators) (a := ⟨1, 0, 0⟩) (by decide) n.natAbs
    rwa [a_pow, Int.natCast_natAbs, abs_of_nonneg h] at hw
  · have hw := WordLE.pow (S := generators) (a := ⟨-1, 0, 0⟩) (by decide) n.natAbs
    rwa [a_inv_pow, Int.natCast_natAbs, abs_of_nonpos h, neg_neg] at hw

theorem word_y (n : ℤ) : WordLE generators n.natAbs ⟨0, n, 0⟩ := by
  rcases le_total 0 n with h | h
  · have hw := WordLE.pow (S := generators) (a := ⟨0, 1, 0⟩) (by decide) n.natAbs
    rwa [b_pow, Int.natCast_natAbs, abs_of_nonneg h] at hw
  · have hw := WordLE.pow (S := generators) (a := ⟨0, -1, 0⟩) (by decide) n.natAbs
    rwa [b_inv_pow, Int.natCast_natAbs, abs_of_nonpos h, neg_neg] at hw

/-- The commutator `[a^p, b^q]` is the central element `(0, 0, pq)`. -/
theorem word_commutator (p q : ℤ) :
    WordLE generators (2 * p.natAbs + 2 * q.natAbs) ⟨0, 0, p * q⟩ := by
  have h := (((word_x p).mul (word_y q)).mul (word_x (-p))).mul (word_y (-q))
  exact (h.mono (by simp only [Int.natAbs_neg]; omega)).of_eq (by ext <;> simp)

/-- Central elements `(0, 0, t)` with `0 ≤ t ≤ m²` are words of length at most `6m`. -/
theorem word_central {m t : ℕ} (ht : t ≤ m ^ 2) : WordLE generators (6 * m) ⟨0, 0, t⟩ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : t = 0 := by simpa using ht
    subst this
    exact (WordLE.one generators _).of_eq (by ext <;> simp)
  have hq : t / m ≤ m := Nat.div_le_of_le_mul (by rw [← sq]; exact ht)
  have hs := Nat.mod_lt t hm
  have h := (word_commutator m (t / m : ℕ)).mul (word_commutator (t % m : ℕ) 1)
  refine (h.mono (by simp only [Int.natAbs_natCast, Int.natAbs_one]; omega)).of_eq ?_
  ext
  · simp
  · simp
  · simp only [mul_z, mul_one, zero_mul, add_zero]
    exact_mod_cast Nat.div_add_mod t m

/-- The elements `(0, 0, t) a^x b^y`. -/
def box (m : ℕ) : Finset Heisenberg :=
  ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)) ×ˢ Finset.range (m ^ 2 + 1)).map
    ⟨fun p => ⟨p.1.1, p.1.2, p.2 + p.1.1 * p.1.2⟩, by
      rintro ⟨⟨x, y⟩, t⟩ ⟨⟨x', y'⟩, t'⟩ h
      simp only [Heisenberg.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      have e1 : x = x' := by exact_mod_cast h1
      have e2 : y = y' := by exact_mod_cast h2
      subst e1 e2
      have e3 : t = t' := by exact_mod_cast add_right_cancel h3
      simp [e3]⟩

theorem word_of_mem_box {m : ℕ} {g : Heisenberg} (hg : g ∈ box m) :
    WordLE generators (8 * m) g := by
  obtain ⟨⟨⟨x, y⟩, t⟩, hp, rfl⟩ := Finset.mem_map.mp hg
  simp only [Finset.mem_product, Finset.mem_range] at hp
  change WordLE generators (8 * m) ⟨x, y, t + x * y⟩
  have h := ((word_central (m := m) (t := t) (by omega)).mul (word_x x)).mul (word_y y)
  exact (h.mono (by simp only [Int.natAbs_natCast]; omega)).of_eq (by ext <;> simp)

theorem coord_le_of_word {n : ℕ} {g : Heisenberg} (h : WordLE generators n g) :
    |g.x| ≤ n ∧ |g.y| ≤ n ∧ |g.z| ≤ (n : ℤ) ^ 2 := by
  obtain ⟨l, hl, hS, rfl⟩ := h
  have key : ∀ l : List Heisenberg, (∀ a ∈ l, a ∈ generators) →
      |l.prod.x| ≤ l.length ∧ |l.prod.y| ≤ l.length ∧ |l.prod.z| ≤ (l.length : ℤ) ^ 2 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hS
      obtain ⟨h1, h2, h3⟩ := ih fun b hb => hS b (List.mem_cons_of_mem a hb)
      have ha := hS a List.mem_cons_self
      rw [List.prod_cons, List.length_cons]
      rw [abs_le] at h1 h2 h3
      have hl : (0 : ℤ) ≤ l.length := by positivity
      simp only [generators, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;>
        simp only [mul_x, mul_y, mul_z] <;> push_cast <;> refine ⟨?_, ?_, ?_⟩ <;>
        rw [abs_le] <;> constructor <;> nlinarith
  obtain ⟨h1, h2, h3⟩ := key l hS
  have hl' : (l.length : ℤ) ≤ n := by exact_mod_cast hl
  exact ⟨h1.trans hl', h2.trans hl', h3.trans (by gcongr)⟩

theorem connected : (graph generators one_notMem_generators inv_mem_generators).Connected := by
  refine connected_of_word _ _ _ generators_nonempty fun g => ?_
  have h := ((word_x g.x).mul (word_y g.y)).mul (word_commutator (g.z - g.x * g.y) 1)
  exact ⟨_, h.of_eq (by ext <;> simp)⟩

/-- The discrete Heisenberg group satisfies `(V_4)`. -/
theorem volGrowth :
    (graph generators one_notMem_generators inv_mem_generators).VolGrowth 4 := by
  refine volGrowth_of_boxes _ _ _ generators_nonempty connected (c := 1 / 8192) (C := 27)
    (by norm_num) (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_)
  · refine ⟨box (n / 8), fun g hg => (word_of_mem_box hg).mono (Nat.mul_div_le n 8), ?_⟩
    have hcard : (box (n / 8)).card = (n / 8 + 1) * (n / 8 + 1) * ((n / 8) ^ 2 + 1) := by
      simp [box]
    rw [hcard, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h1 : n < 8 * (n / 8 + 1) := by omega
    have h2 : (n : ℝ) ≤ 8 * (((n / 8 : ℕ) : ℝ) + 1) := by exact_mod_cast h1.le
    push_cast
    set m : ℝ := ((n / 8 : ℕ) : ℝ) with hm
    have hm0 : 0 ≤ m := by positivity
    have h3 : (n : ℝ) ^ 4 ≤ (8 * (m + 1)) ^ 4 := by gcongr
    have h4 : (m + 1) ^ 2 ≤ 2 * (m ^ 2 + 1) := by nlinarith [sq_nonneg (m - 1)]
    calc 1 / 8192 * (n : ℝ) ^ 4 ≤ 1 / 8192 * (8 * (m + 1)) ^ 4 := by gcongr
      _ = (m + 1) * (m + 1) * ((m + 1) ^ 2 / 2) := by ring
      _ ≤ (m + 1) * (m + 1) * (m ^ 2 + 1) := by gcongr; linarith
  · refine ⟨((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n) ×ˢ
      Finset.Icc (-(n : ℤ) ^ 2) ((n : ℤ) ^ 2)).map
        ⟨fun p => ⟨p.1.1, p.1.2, p.2⟩, by
          rintro ⟨⟨x, y⟩, t⟩ ⟨⟨x', y'⟩, t'⟩ h
          simpa [and_assoc] using h⟩, fun g hg => ?_, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := coord_le_of_word hg
      refine Finset.mem_map.mpr ⟨((g.x, g.y), g.z), ?_, rfl⟩
      simp only [Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨abs_le.mp h1, abs_le.mp h2⟩, abs_le.mp h3⟩
    · rw [Finset.card_map, Finset.card_product, Finset.card_product, Int.card_Icc, Int.card_Icc]
      have e1 : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
      have e2 : ((n : ℤ) ^ 2 + 1 - -(n : ℤ) ^ 2).toNat = 2 * n ^ 2 + 1 := by
        have : ((n : ℤ) ^ 2 + 1 - -(n : ℤ) ^ 2) = ((2 * n ^ 2 + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.toNat_natCast]
      rw [e1, e2, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      push_cast
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have a1 : 2 * (n : ℝ) + 1 ≤ 3 * n := by linarith
      have a2 : 2 * (n : ℝ) ^ 2 + 1 ≤ 3 * n ^ 2 := by nlinarith
      calc (2 * (n : ℝ) + 1) * (2 * n + 1) * (2 * n ^ 2 + 1)
          ≤ (3 * n) * (3 * n) * (3 * n ^ 2) := by gcongr
        _ = 27 * (n : ℝ) ^ 4 := by ring

end Heisenberg

/-! ### Theorem 8.1 on the two examples -/

/-- Theorem 8.1 on `ℤ^d`, `d ≥ 1`: `α_p^H = 1/2` and `α_p^B = 1` for every `1 ≤ p < ∞`, both
attained, with critical weak monotonicity. -/
theorem lattice_weakMonotone (d : ℕ) [NeZero d] {p : ℝ} (hp : 1 ≤ p) :
    let G := graph (Lattice.generators d) Lattice.one_notMem_generators Lattice.inv_mem_generators
    WeakMonotone G.m G.heatK p (1 / 2) ∧ G.critH p = 1 / 2 ∧ G.BallAdmissible p 1 ∧
      G.critB p = 1 := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  obtain ⟨h1, h2, h3, h4, -⟩ := weakMonotone _ _ _ Lattice.generators_nonempty Lattice.connected hd
    (Lattice.volGrowth (d := d)) hp
  exact ⟨h1, h2, h3, h4⟩

/-- Theorem 8.1 on the discrete Heisenberg group. -/
theorem heisenberg_weakMonotone {p : ℝ} (hp : 1 ≤ p) :
    let G := graph Heisenberg.generators Heisenberg.one_notMem_generators
      Heisenberg.inv_mem_generators
    WeakMonotone G.m G.heatK p (1 / 2) ∧ G.critH p = 1 / 2 ∧ G.BallAdmissible p 1 ∧
      G.critB p = 1 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := weakMonotone _ _ _ Heisenberg.generators_nonempty
    Heisenberg.connected (by norm_num) Heisenberg.volGrowth hp
  exact ⟨h1, h2, h3, h4⟩

/-- The isoperimetric inequality on `ℤ^d`: `|A|^{(d-1)/d} ≤ C Per(A)`. -/
theorem lattice_isoperimetric (d : ℕ) [NeZero d] :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ A : Finset (Lattice.Zd d), A.Nonempty →
      ENNReal.ofReal ((A.card : ℝ) ^ (((d : ℝ) - 1) / d)) ≤
        C * (graph (Lattice.generators d) Lattice.one_notMem_generators
          Lattice.inv_mem_generators).Per (A : Set (Lattice.Zd d)) :=
  isoperimetric _ _ _ Lattice.generators_nonempty Lattice.connected
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)) Lattice.volGrowth

/-- The isoperimetric inequality on the discrete Heisenberg group: `|A|^{3/4} ≤ C Per(A)`. -/
theorem heisenberg_isoperimetric :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ A : Finset Heisenberg, A.Nonempty →
      ENNReal.ofReal ((A.card : ℝ) ^ ((3 : ℝ) / 4)) ≤
        C * (graph Heisenberg.generators Heisenberg.one_notMem_generators
          Heisenberg.inv_mem_generators).Per (A : Set Heisenberg) := by
  have h := isoperimetric _ _ _ Heisenberg.generators_nonempty Heisenberg.connected (by norm_num)
    Heisenberg.volGrowth
  rwa [show ((4 : ℝ) - 1) / 4 = 3 / 4 by norm_num] at h

end WeakMono.Cayley
