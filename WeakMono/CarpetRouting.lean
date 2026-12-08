import WeakMono.CarpetLocal

/-!
# Local current routing on a carpet block

A straight equilibrium current determines a common face profile. Folding
across a diagonal gives the same profile on a pair of adjacent faces.
-/

open scoped BigOperators

namespace WeakMono.Carpet

private abbrev Cell := ℕ × ℕ
private abbrev Edge := Cell × Cell

/-- Pair a current with the edge differences of a potential. -/
def work {V : Type*} (s : Finset (V × V)) (j : V × V → ℝ) (f : V → ℝ) : ℝ :=
  ∑ e ∈ s, j e * drop f e

private theorem work_add {V : Type*} (s : Finset (V × V)) (j : V × V → ℝ) (f g : V → ℝ) :
    work s j (f + g) = work s j f + work s j g := by
  unfold work
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by simp only [drop, Pi.add_apply]; ring

private theorem work_sub {V : Type*} (s : Finset (V × V)) (j : V × V → ℝ) (f g : V → ℝ) :
    work s j (f - g) = work s j f - work s j g := by
  unfold work
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ => by simp only [drop, Pi.sub_apply]; ring

theorem work_zero_of_zero_faces {V : Type*} {s : Finset (V × V)} {L R : Set V}
    {j : V × V → ℝ} (hj : IsCrossingCurrent s L R j)
    {f₀ : V → ℝ} (h₀ : IsCrossingPotential L R f₀)
    {g : V → ℝ} (hg : ∀ u ∈ L ∪ R, g u = 0) : work s j g = 0 := by
  have hadd : IsCrossingPotential L R (f₀ + g) := by
    constructor
    · intro u hu
      simp [Pi.add_apply, h₀.1 u hu, hg u (Or.inl hu)]
    · intro u hu
      simp [Pi.add_apply, h₀.2 u hu, hg u (Or.inr hu)]
  have he : work s j (f₀ + g) = 1 := hj _ hadd
  have he₀ : work s j f₀ = 1 := hj _ h₀
  rw [work_add, he₀] at he
  linarith

/-- The equilibrium voltage drops, normalized to unit total current. -/
noncomputable def straightCurrent (n : ℕ) (q : Cell → ℝ) (e : Edge) : ℝ :=
  crossingResistance n * drop q e

theorem straightCurrent_optimal {n : ℕ} (hn : 0 < n) {q : Cell → ℝ}
    (hq : IsCrossingPotential (leftFace n) (rightFace n) q)
    (he : energy (edges n) q = capacity (edges n) (leftFace n) (rightFace n)) :
    IsCrossingCurrent (edges n) (leftFace n) (rightFace n) (straightCurrent n q) ∧
      currentEnergy (edges n) (straightCurrent n q) = crossingResistance n := by
  let C := capacity (edges n) (leftFace n) (rightFace n)
  let R := crossingResistance n
  let j := straightCurrent n q
  obtain ⟨_, j₀, _, hj₀, _, hE₀⟩ :=
    exists_optimal_crossing (isCrossingPotential_leftIndicator hn) (crossingCapacity_pos hn)
  have hRC : R * C = 1 := inv_mul_cancel₀ (ne_of_gt (crossingCapacity_pos hn))
  have hE : currentEnergy (edges n) j = R := by
    calc
      _ = R ^ 2 * energy (edges n) q := by
        simp only [currentEnergy, energy, j, straightCurrent, mul_pow, Finset.mul_sum, R]
      _ = R := by
        rw [he]
        change R ^ 2 * C = R
        rw [pow_two, mul_assoc, hRC, mul_one]
  have hwork : (∑ e ∈ edges n, j₀ e * j e) = R := by
    change (∑ e ∈ edges n, j₀ e * (R * drop q e)) = R
    calc
      _ = R * ∑ e ∈ edges n, j₀ e * drop q e := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by ring
      _ = _ := by rw [hj₀ q hq, mul_one]
  have hzero : (∑ e ∈ edges n, (j₀ e - j e) ^ 2) = 0 := by
    calc
      _ = currentEnergy (edges n) j₀ + currentEnergy (edges n) j -
          2 * (∑ e ∈ edges n, j₀ e * j e) := by
        rw [currentEnergy, currentEnergy, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun e _ => by ring
      _ = 0 := by rw [hE₀, hE, hwork]; change R + R - 2 * R = 0; ring
  refine ⟨?_, hE⟩
  intro f hf
  have heq (e) (he₁ : e ∈ edges n) : j₀ e = j e := by
    have hh := Finset.single_le_sum (f := fun a => (j₀ a - j a) ^ 2)
      (fun a _ => sq_nonneg _) he₁
    rw [hzero] at hh
    nlinarith
  change (∑ e ∈ edges n, j e * drop f e) = 1
  rw [← hj₀ f hf]
  exact Finset.sum_congr rfl fun e h => by rw [heq e h]

private noncomputable def leftPart (f : Cell → ℝ) (v : Cell) : ℝ :=
  if v.1 = 0 then f v else 0

private theorem work_leftPart {n : ℕ} {q : Cell → ℝ}
    (hq : IsCrossingPotential (leftFace n) (rightFace n) q) (f : Cell → ℝ) :
    work (edges n) (straightCurrent n q) (leftPart f) =
      ∑ t ∈ Finset.range (3 ^ n), leftProfile n (straightCurrent n q) t * f (0,t) := by
  let j := straightCurrent n q
  calc
    _ = ∑ e ∈ edges n, if e ∈ leftLinks n then j e * f e.1 else 0 := by
      unfold work
      apply Finset.sum_congr rfl
      rintro ⟨u,v⟩ he
      obtain ⟨hu, hv, hstep⟩ := mem_edges.mp he
      by_cases hh : (u,v) ∈ leftLinks n
      · obtain ⟨t, _, heq⟩ := Finset.mem_map.mp hh
        rw [ite_eq_left hh, ← heq]
        change j (leftLink t) * (leftPart f (0,t) - leftPart f (1,t)) =
          j (leftLink t) * f (0,t)
        simp [leftPart]
      · rw [ite_eq_right hh]
        rcases hstep with rfl | rfl
        · have hu₀ : u.1 ≠ 0 := by
            intro hz
            exact hh (Finset.mem_map.mpr ⟨u.2, Finset.mem_range.mpr hu.2.1, by
              change ((0,u.2),(1,u.2)) = (u,east u)
              exact Prod.ext (Prod.ext hz.symm rfl) (Prod.ext (by simp [east, hz]) rfl)⟩)
          change j (u,east u) * (leftPart f u - leftPart f (east u)) = 0
          simp [leftPart, hu₀, east]
        · by_cases hu₀ : u.1 = 0
          · have hv₀ : (north u).1 = 0 := hu₀
            simp [straightCurrent, drop, hq.1 u ⟨hu, hu₀⟩, hq.1 _ ⟨hv, hv₀⟩]
          · change j (u,north u) * (leftPart f u - leftPart f (north u)) = 0
            simp [leftPart, hu₀, north]
    _ = ∑ e ∈ leftLinks n, if e ∈ edges n then j e * f e.1 else 0 := by
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      congr 1
      ext e
      simp only [Finset.mem_filter, and_comm]
    _ = _ := by
      rw [leftLinks, Finset.sum_map]
      apply Finset.sum_congr rfl
      intro t _
      change (if leftLink t ∈ edges n then j (leftLink t) * f (0,t) else 0) =
        leftProfile n j t * f (0,t)
      by_cases hh : leftLink t ∈ edges n <;> simp [leftProfile, hh]

private theorem work_straight_reflectX {n : ℕ} {q : Cell → ℝ}
    (hx : ∀ u, Occupied n u → q (reflectX n u) = 1 - q u) (f : Cell → ℝ) :
    work (edges n) (straightCurrent n q) (f ∘ reflectX n) =
      -work (edges n) (straightCurrent n q) f := by
  unfold work
  rw [← Finset.sum_neg_distrib, ← sum_reflectXEdge n (fun e => -(straightCurrent n q e * drop f e))]
  apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ he
  obtain ⟨hu, hv, _⟩ := mem_edges.mp he
  by_cases hh : u.1 = v.1
  · rw [reflectXEdge, ite_eq_left hh]
    simp only [straightCurrent, drop, Function.comp_apply, hx u hu, hx v hv]
    ring
  · rw [reflectXEdge, ite_eq_right hh]
    simp only [straightCurrent, drop, Function.comp_apply, hx u hu, hx v hv]
    ring

/-- The two wired faces carry the same tangential profile. -/
theorem straightCurrent_work {n : ℕ} (hn : 0 < n) {q : Cell → ℝ}
    (hq : IsCrossingPotential (leftFace n) (rightFace n) q)
    (he : energy (edges n) q = capacity (edges n) (leftFace n) (rightFace n))
    (hx : ∀ u, Occupied n u → q (reflectX n u) = 1 - q u) (f : Cell → ℝ) :
    work (edges n) (straightCurrent n q) f =
      ∑ t ∈ Finset.range (3 ^ n),
        leftProfile n (straightCurrent n q) t * (f (0,t) - f (3 ^ n - 1,t)) := by
  let j := straightCurrent n q
  let L := leftPart f
  let R := (leftPart (f ∘ reflectX n)) ∘ reflectX n
  have hn' : 3 ^ n - 1 ≠ (0 : ℕ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have hk : 0 < (3 : ℕ) ^ k := by positivity
    rw [pow_succ]
    omega
  have hz : ∀ u ∈ leftFace n ∪ rightFace n, (f - (L + R)) u = 0 := by
    rintro u (hu | hu)
    · simp [Pi.sub_apply, Pi.add_apply, L, R, leftPart, hu.2, reflectX, hn']
    · have hleft : u.1 ≠ 0 := hu.2 ▸ hn'
      have hret := reflectX_reflectX hu.1.1
      have hzero : (reflectX n u).1 = 0 := by simp [reflectX, hu.2]
      simp [Pi.sub_apply, Pi.add_apply, L, R, leftPart, hleft, hzero, hret]
  have hW := work_zero_of_zero_faces (straightCurrent_optimal hn hq he).1
    (isCrossingPotential_leftIndicator hn) hz
  rw [work_sub, work_add, sub_eq_zero] at hW
  change work (edges n) j f = _
  rw [hW]
  dsimp only [L, R, j]
  rw [work_straight_reflectX hx, work_leftPart hq, work_leftPart hq,
    ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => by
    simp only [Function.comp_apply, reflectX, Nat.sub_zero]
    ring


/-- The diagonal reflection keeps both positive edge orientations. -/
def swapEdge (e : Edge) : Edge := (e.1.swap, e.2.swap)

private theorem sum_swapEdge {A : Type*} [AddCommMonoid A] (n : ℕ) (f : Edge → A) :
    (∑ e ∈ edges n, f (swapEdge e)) = ∑ e ∈ edges n, f e :=
  sum_swapEdges n f

private def triangleEdge (e : Edge) : Prop := e.1.1 ≤ e.1.2 ∧ e.2.1 ≤ e.2.2

private instance (e : Edge) : Decidable (triangleEdge e) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem triangleEdge_swap {n : ℕ} {e : Edge} (he : e ∈ edges n) :
    triangleEdge (swapEdge e) ↔ ¬ triangleEdge e := by
  rcases e with ⟨u,v⟩
  rcases (mem_edges.mp he).2.2 with rfl | rfl
  · simp only [triangleEdge, swapEdge, Prod.swap, east]
    omega
  · simp only [triangleEdge, swapEdge, Prod.swap, north]
    omega

/-- Keep the straight current above the diagonal and reverse its reflection
below the diagonal. -/
def turnCurrent (j : Edge → ℝ) (e : Edge) : ℝ :=
  if triangleEdge e then j e else -j (swapEdge e)

private def foldTest (f : Cell → ℝ) (u : Cell) : ℝ :=
  if u.1 ≤ u.2 then f u - f u.swap else 0

private theorem foldTest_zero {f : Cell → ℝ} {u : Cell} (h : u.2 ≤ u.1) :
    foldTest f u = 0 := by
  by_cases h' : u.1 ≤ u.2
  · have heq : u.swap = u := Prod.ext (le_antisymm h h') (le_antisymm h' h)
    simp [foldTest, h', heq]
  · simp [foldTest, h']

theorem work_turn (n : ℕ) (j : Edge → ℝ) (f : Cell → ℝ) :
    work (edges n) (turnCurrent j) f = work (edges n) j (foldTest f) := by
  have hreindex :
      (∑ e ∈ edges n, if triangleEdge e then 0 else j (swapEdge e) * drop f e) =
        ∑ e ∈ edges n, if triangleEdge e then j e * drop (f ∘ Prod.swap) e else 0 := by
    rw [← sum_swapEdge n (fun e => if triangleEdge e then 0 else j (swapEdge e) * drop f e)]
    apply Finset.sum_congr rfl
    intro e he
    by_cases h : triangleEdge e
    · have hnot : ¬ triangleEdge (swapEdge e) := fun hs => (triangleEdge_swap he).1 hs h
      rw [ite_eq_right hnot, ite_eq_left h]
      rfl
    · rw [ite_eq_left ((triangleEdge_swap he).2 h), ite_eq_right h]
  calc
    _ = (∑ e ∈ edges n, if triangleEdge e then j e * drop f e else 0) -
        ∑ e ∈ edges n, if triangleEdge e then 0 else j (swapEdge e) * drop f e := by
      unfold work
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by by_cases h : triangleEdge e <;>
        simp [turnCurrent, h]
    _ = _ := by
      rw [hreindex, ← Finset.sum_sub_distrib, work]
      apply Finset.sum_congr rfl
      intro e he
      by_cases h : triangleEdge e
      · simp only [h, ite_true, drop, Function.comp_apply]
        rw [show foldTest f e.1 = f e.1 - f e.1.swap from ite_eq_left h.1,
          show foldTest f e.2 = f e.2 - f e.2.swap from ite_eq_left h.2]
        ring
      · have ho := (triangleEdge_swap he).2 h
        simp only [h, ite_false, drop]
        rw [foldTest_zero ho.1, foldTest_zero ho.2]
        ring

theorem turnCurrent_energy_le (n : ℕ) (j : Edge → ℝ) :
    currentEnergy (edges n) (turnCurrent j) ≤ 2 * currentEnergy (edges n) j := by
  unfold currentEnergy
  calc
    _ ≤ ∑ e ∈ edges n, (j e ^ 2 + j (swapEdge e) ^ 2) := by
      apply Finset.sum_le_sum
      intro e _
      by_cases h : triangleEdge e <;> simp [turnCurrent, h, sq_nonneg]
    _ = _ := by rw [Finset.sum_add_distrib, sum_swapEdge n (fun e => j e ^ 2), two_mul]

/-- At the two faces of the turn, work uses exactly the straight profile. -/
theorem turnCurrent_work {n : ℕ} (hn : 0 < n) {q : Cell → ℝ}
    (hq : IsCrossingPotential (leftFace n) (rightFace n) q)
    (he : energy (edges n) q = capacity (edges n) (leftFace n) (rightFace n))
    (hx : ∀ u, Occupied n u → q (reflectX n u) = 1 - q u) (f : Cell → ℝ) :
    work (edges n) (turnCurrent (straightCurrent n q)) f =
      ∑ t ∈ Finset.range (3 ^ n),
        leftProfile n (straightCurrent n q) t * (f (0,t) - f (t,0)) := by
  rw [work_turn, straightCurrent_work hn hq he hx]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' := Finset.mem_range.mp ht
  rw [show foldTest f (0,t) = f (0,t) - f (t,0) from ite_eq_left (Nat.zero_le _),
    foldTest_zero (u := (3 ^ n - 1,t)) (by omega : t ≤ 3 ^ n - 1), sub_zero]


private theorem leftLink_reflectY_mem {n t : ℕ} (ht : t < 3 ^ n) :
    leftLink (3 ^ n - 1 - t) ∈ edges n ↔ leftLink t ∈ edges n := by
  let a := 3 ^ n - 1
  have hre : a - (a - t) = t := by dsimp [a]; omega
  constructor
  · intro hm
    obtain ⟨hu, hv, _⟩ := mem_edges.mp hm
    have hu' := occupied_reflectY hu
    have hv' := occupied_reflectY hv
    change Occupied n (0, a - (a - t)) at hu'
    change Occupied n (1, a - (a - t)) at hv'
    rw [hre] at hu' hv'
    exact mem_edges.mpr ⟨hu', hv', Or.inl rfl⟩
  · intro hm
    obtain ⟨hu, hv, _⟩ := mem_edges.mp hm
    exact mem_edges.mpr ⟨occupied_reflectY hu, occupied_reflectY hv, Or.inl rfl⟩

theorem straightProfile_reflect {n : ℕ} {q : Cell → ℝ}
    (hy : ∀ u, Occupied n u → q (reflectY n u) = q u) {t : ℕ} (ht : t < 3 ^ n) :
    leftProfile n (straightCurrent n q) (3 ^ n - 1 - t) =
      leftProfile n (straightCurrent n q) t := by
  have hmem := leftLink_reflectY_mem ht
  by_cases hm : leftLink t ∈ edges n
  · rw [leftProfile, ite_eq_left (hmem.2 hm), leftProfile, ite_eq_left hm]
    obtain ⟨hu, hv, _⟩ := mem_edges.mp hm
    change crossingResistance n * (q (reflectY n (0,t)) - q (reflectY n (1,t))) =
      crossingResistance n * (q (0,t) - q (1,t))
    rw [hy _ hu, hy _ hv]
  · simp [leftProfile, hm, hmem]

/-- The electrode faces of a finite carpet square. -/
inductive Face where
  | west | east | south | north
  deriving DecidableEq

instance : Fintype Face :=
  ⟨{.west, .east, .south, .north}, by intro s; cases s <;> simp⟩

@[simp] theorem card_face : Fintype.card Face = 4 := by decide

/-- The local vertex at tangential offset `t` along the given face. -/
def facePoint (n : ℕ) (s : Face) (t : ℕ) : Cell :=
  match s with
  | .west => (0,t)
  | .east => (3 ^ n - 1,t)
  | .south => (t,0)
  | .north => (t,3 ^ n - 1)

/-- The weighted potential trace seen by a face current. -/
def faceAverage (n : ℕ) (p : ℕ → ℝ) (s : Face) (f : Cell → ℝ) : ℝ :=
  ∑ t ∈ Finset.range (3 ^ n), p t * f (facePoint n s t)

private def swapFace : Face → Face
  | .west => .south
  | .east => .north
  | .south => .west
  | .north => .east

private def reflectFaceX : Face → Face
  | .west => .east
  | .east => .west
  | .south => .south
  | .north => .north

private theorem average_swap (n : ℕ) (p : ℕ → ℝ) (s : Face) (f : Cell → ℝ) :
    faceAverage n p s (f ∘ Prod.swap) = faceAverage n p (swapFace s) f := by
  cases s <;> rfl

private theorem sum_reflectedRange {A : Type*} [AddCommMonoid A] (w : ℕ) (F : ℕ → A) :
    (∑ t ∈ Finset.range w, F (w - 1 - t)) = ∑ t ∈ Finset.range w, F t := by
  refine Finset.sum_bij (fun t _ => w - 1 - t) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    have := Finset.mem_range.mp ht
    exact Finset.mem_range.mpr (by omega)
  · intro t ht u hu h
    have := Finset.mem_range.mp ht
    have := Finset.mem_range.mp hu
    omega
  · intro t ht
    have := Finset.mem_range.mp ht
    exact ⟨w - 1 - t, Finset.mem_range.mpr (by omega), by omega⟩

private theorem average_reflectX (n : ℕ) {p : ℕ → ℝ}
    (hp : ∀ t < 3 ^ n, p (3 ^ n - 1 - t) = p t) (s : Face) (f : Cell → ℝ) :
    faceAverage n p s (f ∘ reflectX n) = faceAverage n p (reflectFaceX s) f := by
  cases s with
  | west => simp only [faceAverage, Function.comp_apply, facePoint, reflectFaceX, reflectX, Nat.sub_zero]
  | east =>
    simp only [faceAverage, Function.comp_apply, facePoint, reflectFaceX, reflectX, Nat.sub_self]
  | south =>
    simp only [faceAverage, Function.comp_apply, facePoint, reflectFaceX, reflectX]
    rw [← sum_reflectedRange (3 ^ n) (fun t => p t * f (t,0))]
    exact Finset.sum_congr rfl fun t ht => by rw [hp t (Finset.mem_range.mp ht)]
  | north =>
    simp only [faceAverage, Function.comp_apply, facePoint, reflectFaceX, reflectX]
    rw [← sum_reflectedRange (3 ^ n) (fun t => p t * f (t, 3 ^ n - 1))]
    exact Finset.sum_congr rfl fun t ht => by rw [hp t (Finset.mem_range.mp ht)]

private def reflectCurrentX (n : ℕ) (j : Edge → ℝ) (e : Edge) : ℝ :=
  if e.1.1 = e.2.1 then j (reflectXEdge n e) else -j (reflectXEdge n e)

private theorem reflectCurrentX_work (n : ℕ) (j : Edge → ℝ) (f : Cell → ℝ) :
    work (edges n) (reflectCurrentX n j) f = work (edges n) j (f ∘ reflectX n) := by
  unfold work
  rw [← sum_reflectXEdge n (fun e => j e * drop (f ∘ reflectX n) e)]
  apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ he
  obtain ⟨hu, hv, _⟩ := mem_edges.mp he
  by_cases hh : u.1 = v.1
  · simp only [reflectCurrentX, reflectXEdge, hh, ite_true, drop, Function.comp_apply,
      reflectX_reflectX hu.1, reflectX_reflectX hv.1]
  · simp only [reflectCurrentX, reflectXEdge, hh, ite_false, drop, Function.comp_apply,
      reflectX_reflectX hu.1, reflectX_reflectX hv.1]
    ring

private theorem reflectCurrentX_energy (n : ℕ) (j : Edge → ℝ) :
    currentEnergy (edges n) (reflectCurrentX n j) = currentEnergy (edges n) j := by
  unfold currentEnergy
  rw [← sum_reflectXEdge n (fun e => j e ^ 2)]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : e.1.1 = e.2.1 <;> simp [reflectCurrentX, h]

private theorem swapCurrent_work (n : ℕ) (j : Edge → ℝ) (f : Cell → ℝ) :
    work (edges n) (j ∘ swapEdge) f = work (edges n) j (f ∘ Prod.swap) := by
  unfold work
  rw [← sum_swapEdge n (fun e => j e * drop (f ∘ Prod.swap) e)]
  rfl

private theorem swapCurrent_energy (n : ℕ) (j : Edge → ℝ) :
    currentEnergy (edges n) (j ∘ swapEdge) = currentEnergy (edges n) j :=
  sum_swapEdge n (fun e => j e ^ 2)

private theorem negCurrent_work (n : ℕ) (j : Edge → ℝ) (f : Cell → ℝ) :
    work (edges n) (fun e => -j e) f = -work (edges n) j f := by
  simp [work, Finset.sum_neg_distrib]

/-- A unit routing current for a pair of faces has the prescribed weighted
source and sink and energy at most twice the straight crossing resistance. -/
def IsFaceRoute (n : ℕ) (p : ℕ → ℝ) (s t : Face) (j : Edge → ℝ) : Prop :=
  (∀ f, work (edges n) j f = faceAverage n p s f - faceAverage n p t f) ∧
  currentEnergy (edges n) j ≤ 2 * crossingResistance n

private theorem faceRoute_swap {n : ℕ} {p : ℕ → ℝ} {s t : Face} {j : Edge → ℝ}
    (h : IsFaceRoute n p s t j) : IsFaceRoute n p (swapFace s) (swapFace t) (j ∘ swapEdge) := by
  refine ⟨fun f => ?_, (swapCurrent_energy n j).le.trans h.2⟩
  rw [swapCurrent_work, h.1, average_swap, average_swap]

private theorem faceRoute_reflectX {n : ℕ} {p : ℕ → ℝ} {s t : Face} {j : Edge → ℝ}
    (hp : ∀ t < 3 ^ n, p (3 ^ n - 1 - t) = p t) (h : IsFaceRoute n p s t j) :
    IsFaceRoute n p (reflectFaceX s) (reflectFaceX t) (reflectCurrentX n j) := by
  refine ⟨fun f => ?_, (reflectCurrentX_energy n j).le.trans h.2⟩
  rw [reflectCurrentX_work, h.1, average_reflectX n hp, average_reflectX n hp]

private theorem faceRoute_reverse {n : ℕ} {p : ℕ → ℝ} {s t : Face} {j : Edge → ℝ}
    (h : IsFaceRoute n p s t j) : IsFaceRoute n p t s (fun e => -j e) := by
  refine ⟨fun f => ?_, by simpa only [currentEnergy, neg_sq] using h.2⟩
  rw [negCurrent_work, h.1, neg_sub]

/-- A single normalized profile can be used to route between any two faces. -/
theorem exists_nonnegative_face_routes {n : ℕ} (hn : 0 < n) :
    ∃ (p : ℕ → ℝ) (route : Face → Face → Edge → ℝ),
      (∀ t, 0 ≤ p t) ∧
      (∑ t ∈ Finset.range (3 ^ n), p t) = 1 ∧
      (∑ t ∈ Finset.range (3 ^ n), p t ^ 2) ≤ crossingResistance n ∧
      ∀ a b, IsFaceRoute n p a b (route a b) := by
  obtain ⟨q, hq, hqrange, hy, hx, he⟩ := exists_symmetric_cutoff hn
  let j := straightCurrent n q
  let p := leftProfile n j
  have hj := straightCurrent_optimal hn hq he
  have hjE : currentEnergy (edges n) j = crossingResistance n := hj.2
  have hp (t) (ht : t < 3 ^ n) : p (3 ^ n - 1 - t) = p t := straightProfile_reflect hy ht
  have diff (f : Cell → ℝ) (s t : Face) :
      (∑ k ∈ Finset.range (3 ^ n), p k * (f (facePoint n s k) - f (facePoint n t k))) =
        faceAverage n p s f - faceAverage n p t f := by
    simp only [mul_sub, Finset.sum_sub_distrib, faceAverage]
  have we : IsFaceRoute n p .west .east j := by
    refine ⟨fun f => (straightCurrent_work hn hq he hx f).trans (diff f .west .east), ?_⟩
    rw [hj.2]
    linarith [crossingResistance_pos hn]
  have ws : IsFaceRoute n p .west .south (turnCurrent j) := by
    refine ⟨fun f => (turnCurrent_work hn hq he hx f).trans (diff f .west .south), ?_⟩
    simpa only [hjE] using turnCurrent_energy_le n j
  have wn := faceRoute_swap (faceRoute_reflectX hp (faceRoute_swap ws))
  have es := faceRoute_reflectX hp ws
  have en := faceRoute_reflectX hp wn
  have sn := faceRoute_swap we
  have ident (s) : IsFaceRoute n p s s (fun _ => 0) := by
    refine ⟨fun f => by simp [work], ?_⟩
    simp [currentEnergy, (crossingResistance_pos hn).le]
  have all (s t : Face) : ∃ J, IsFaceRoute n p s t J := by
    cases s <;> cases t
    · exact ⟨_, ident _⟩
    · exact ⟨_, we⟩
    · exact ⟨_, ws⟩
    · exact ⟨_, wn⟩
    · exact ⟨_, faceRoute_reverse we⟩
    · exact ⟨_, ident _⟩
    · exact ⟨_, es⟩
    · exact ⟨_, en⟩
    · exact ⟨_, faceRoute_reverse ws⟩
    · exact ⟨_, faceRoute_reverse es⟩
    · exact ⟨_, ident _⟩
    · exact ⟨_, sn⟩
    · exact ⟨_, faceRoute_reverse wn⟩
    · exact ⟨_, faceRoute_reverse en⟩
    · exact ⟨_, faceRoute_reverse sn⟩
    · exact ⟨_, ident _⟩
  have hnonneg (t : ℕ) : 0 ≤ p t := by
    change 0 ≤ leftProfile n j t
    by_cases ht : leftLink t ∈ edges n
    · rw [leftProfile, ite_eq_left ht]
      have hocc : Occupied n (0,t) := (mem_edges.mp ht).1
      change 0 ≤ crossingResistance n * (q (0,t) - q (1,t))
      rw [hq.1 (0,t) ⟨hocc,rfl⟩]
      exact mul_nonneg (crossingResistance_pos hn).le (sub_nonneg.mpr (hqrange _).2)
    · simp [leftProfile, ht]
  exact ⟨p, fun s t => (all s t).choose, hnonneg, leftProfile_sum hn hj.1,
    (leftProfile_energy_le j).trans_eq hj.2, fun s t => (all s t).choose_spec⟩


/-- A single normalized profile can be used to route between any two faces. -/
theorem exists_face_routes {n : ℕ} (hn : 0 < n) :
    ∃ (p : ℕ → ℝ) (route : Face → Face → Edge → ℝ),
      (∑ t ∈ Finset.range (3 ^ n), p t) = 1 ∧
      (∑ t ∈ Finset.range (3 ^ n), p t ^ 2) ≤ crossingResistance n ∧
      ∀ a b, IsFaceRoute n p a b (route a b) := by
  obtain ⟨p, route, _, hsum, henergy, hr⟩ := exists_nonnegative_face_routes hn
  exact ⟨p, route, hsum, henergy, hr⟩

private def outgoingFace (e : Edge) : Face :=
  if e.2 = east e.1 then .east else .north

private def incomingFace (e : Edge) : Face :=
  if e.2 = east e.1 then .west else .south

private def incidentFace (b : Cell) (e : Edge) : Face :=
  if e.1 = b then outgoingFace e else incomingFace e

private def incidentFlux (j : Edge → ℝ) (b : Cell) (e : Edge) : ℝ :=
  if e.1 = b then j e else -j e

noncomputable def incident (n : ℕ) (b : Cell) : Finset Edge :=
  (edges n).filter fun e => e.1 = b ∨ e.2 = b

private def portEdge (b : Cell) : Face → Edge
  | .west => ((b.1 - 1,b.2), b)
  | .east => (b, east b)
  | .south => ((b.1,b.2 - 1), b)
  | .north => (b, north b)

private theorem east_ne_north (b : Cell) : east b ≠ north b := by
  intro h
  have hh := congrArg Prod.fst h
  simp [east, north] at hh

private theorem portEdge_incidentFace {n : ℕ} {b : Cell} {a : Edge} (ha : a ∈ incident n b) :
    portEdge b (incidentFace b a) = a := by
  rcases a with ⟨u,v⟩
  obtain ⟨he, hu | hv⟩ := Finset.mem_filter.mp ha
  · change u = b at hu
    subst b
    rcases (mem_edges.mp he).2.2 with rfl | rfl
    · simp [incidentFace, outgoingFace, portEdge]
    · simp [incidentFace, outgoingFace, portEdge, (east_ne_north u).symm]
  · change v = b at hv
    subst b
    have hn := edge_endpoints_ne he
    rcases (mem_edges.mp he).2.2 with rfl | rfl
    · rw [incidentFace, ite_eq_right hn]
      simp [incomingFace, portEdge, east]
    · rw [incidentFace, ite_eq_right hn]
      change (portEdge (north u) (if north u = east u then .west else .south)) = _
      rw [ite_eq_right (east_ne_north u).symm]
      simp [portEdge, north]

theorem incident_card_le (n : ℕ) (b : Cell) : (incident n b).card ≤ 4 := by
  let f : ↥(incident n b) → Face := fun a => incidentFace b a.val
  have h : Function.Injective f := by
    intro x y heq
    have hxy := congrArg (portEdge b) heq
    exact Subtype.ext ((portEdge_incidentFace x.property).symm.trans
      (hxy.trans (portEdge_incidentFace y.property)))
  simpa using Fintype.card_le_of_injective f h

private theorem sum_incident_split {A : Type*} [AddCommMonoid A] (n : ℕ) (b : Cell) (F : Edge → A) :
    (∑ a ∈ incident n b, F a) =
      (∑ a ∈ edges n with a.1 = b, F a) + ∑ a ∈ edges n with a.2 = b, F a := by
  simp only [incident, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hx : e.1 = b
  · have hy : e.2 ≠ b := fun h => edge_endpoints_ne he (hx.trans h.symm)
    simp [hx, hy]
  · by_cases hy : e.2 = b <;> simp [hx, hy]

private def referenceFace (n : ℕ) (b : Cell) : Face :=
  if b.1 = 0 then .west
  else if b.1 = 3 ^ n - 1 then .east
  else .west

private noncomputable def localRouting (n : ℕ) (j : Edge → ℝ)
    (route : Face → Face → Edge → ℝ) (b : Cell) (e : Edge) : ℝ :=
  ∑ a ∈ incident n b, incidentFlux j b a * route (referenceFace n b) (incidentFace b a) e

private theorem localRouting_energy (n : ℕ) {m : ℕ} (hm : 0 < m) {p : ℕ → ℝ}
    (j : Edge → ℝ) {route : Face → Face → Edge → ℝ}
    (hr : ∀ s t, IsFaceRoute m p s t (route s t)) (b : Cell) :
    currentEnergy (edges m) (localRouting n j route b) ≤
      (9 * crossingResistance m) *
        ((∑ a ∈ edges n with a.1 = b, j a ^ 2) + ∑ a ∈ edges n with a.2 = b, j a ^ 2) := by
  have hcard : ((incident n b).card : ℝ) ≤ 4 := by exact_mod_cast incident_card_le n b
  have hp := crossingResistance_pos hm
  have he (a) : (incidentFlux j b a) ^ 2 = j a ^ 2 := by
    by_cases h : a.1 = b <;> simp [incidentFlux, h]
  calc
    _ ≤ ((incident n b).card : ℝ) * ∑ a ∈ incident n b, incidentFlux j b a ^ 2 *
        currentEnergy (edges m) (route (referenceFace n b) (incidentFace b a)) :=
      currentEnergy_superposition (edges m) (incident n b) (incidentFlux j b) _
    _ ≤ ((incident n b).card : ℝ) * ∑ a ∈ incident n b, j a ^ 2 * (2 * crossingResistance m) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun a _ => by
        rw [he]
        exact mul_le_mul_of_nonneg_left (hr _ _).2 (sq_nonneg _)
    _ ≤ 4 * ∑ a ∈ incident n b, j a ^ 2 * (2 * crossingResistance m) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ _ := by
      rw [← sum_incident_split]
      have hsum : 0 ≤ ∑ a ∈ incident n b, j a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [← Finset.sum_mul]
      nlinarith [mul_nonneg hp.le hsum]

private theorem localRouting_work (n m : ℕ) {p : ℕ → ℝ} (j : Edge → ℝ)
    {route : Face → Face → Edge → ℝ}
    (hr : ∀ s t, IsFaceRoute m p s t (route s t)) (b : Cell) (f : Cell → ℝ) :
    work (edges m) (localRouting n j route b) f =
      (∑ a ∈ edges n with a.1 = b, j a *
        (faceAverage m p (referenceFace n b) f - faceAverage m p (outgoingFace a) f)) +
      ∑ a ∈ edges n with a.2 = b, j a *
        (faceAverage m p (incomingFace a) f - faceAverage m p (referenceFace n b) f) := by
  unfold work localRouting
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [sum_incident_split]
  congr 1
  · apply Finset.sum_congr rfl
    intro a ha
    have hh := (Finset.mem_filter.mp ha).2
    have hroute := (hr (referenceFace n b) (outgoingFace a)).1 f
    unfold work at hroute
    simp [incidentFlux, incidentFace, hh, hroute]
  · apply Finset.sum_congr rfl
    intro a ha
    obtain ⟨he, hh⟩ := Finset.mem_filter.mp ha
    have hn : a.1 ≠ b := fun h => edge_endpoints_ne he (h.trans hh.symm)
    have hroute := (hr (referenceFace n b) (incomingFace a)).1 f
    unfold work at hroute
    simp only [incidentFlux, incidentFace, hn, ite_false, hroute]
    ring

private noncomputable def liftedCurrent (n m : ℕ) (j : Edge → ℝ) (p : ℕ → ℝ)
    (route : Face → Face → Edge → ℝ) : Edge → ℝ :=
  glueCurrent m (localRouting n j route) (fun a t => j a * p t)

private theorem referenceFace_potential {n m : ℕ} (hn : 0 < n) {p : ℕ → ℝ}
    (hp : (∑ t ∈ Finset.range (3 ^ m), p t) = 1) {f : Cell → ℝ}
    (hf : IsCrossingPotential (leftFace (n + m)) (rightFace (n + m)) f) :
    IsCrossingPotential (leftFace n) (rightFace n)
      (fun b => faceAverage m p (referenceFace n b) (f ∘ join m b)) := by
  constructor
  · intro b hb
    have href : referenceFace n b = .west := by simp [referenceFace, hb.2]
    simp only [href, faceAverage, Function.comp_apply, facePoint]
    rw [← hp]
    exact Finset.sum_congr rfl fun t ht => by
      have hocc := occupied_join hb.1 (occupied_left (Finset.mem_range.mp ht))
      have hzero : (join m b (0,t)).1 = 0 := by simp [join, hb.2]
      rw [hf.1 _ ⟨hocc, hzero⟩, mul_one]
  · intro b hb
    have hb₀ : b.1 ≠ 0 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      have hk : 0 < (3 : ℕ) ^ k := by positivity
      have hh := hb.2
      rw [pow_succ] at hh
      omega
    have href : referenceFace n b = .east := by
      rw [referenceFace, ite_eq_right hb₀, ite_eq_left hb.2]
    simp only [href, faceAverage, Function.comp_apply, facePoint]
    apply Finset.sum_eq_zero
    intro t ht
    have hocc := occupied_join hb.1 (occupied_right (Finset.mem_range.mp ht))
    have hright : (join m b (3 ^ m - 1,t)).1 = 3 ^ (n + m) - 1 := by
      simpa only [join, hb.2] using join_right_coordinate n m
    rw [hf.2 _ ⟨hocc, hright⟩, mul_zero]

private theorem traceWork_on_seam {n m : ℕ} (j : Edge → ℝ) (p : ℕ → ℝ)
    (route : Face → Face → Edge → ℝ) (f : Cell → ℝ)
    {a : Edge} (ha : a ∈ edges n) :
    (∑ e ∈ seamEdges n m a, liftedCurrent n m j p route e * drop f e) =
      j a * (faceAverage m p (outgoingFace a) (f ∘ join m a.1) -
        faceAverage m p (incomingFace a) (f ∘ join m a.2)) := by
  rcases a with ⟨b,c⟩
  rcases (mem_edges.mp ha).2.2 with rfl | rfl
  · rw [liftedCurrent, sum_east_glueCurrent ha _ _ (fun e x => x * drop f e)]
    simp only [outgoingFace, incomingFace, ite_true, faceAverage, facePoint, Function.comp_apply,
      drop, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [liftedCurrent, sum_north_glueCurrent ha _ _ (fun e x => x * drop f e)]
    simp only [outgoingFace, incomingFace, (east_ne_north b).symm, ite_false, faceAverage, facePoint,
      Function.comp_apply, drop, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- The upper crossing-resistance bound at two positive scales. -/
theorem crossingResistance_le_mul {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    crossingResistance (n + m) ≤ 19 * crossingResistance n * crossingResistance m := by
  obtain ⟨_, j, _, hj, _, hjE⟩ :=
    exists_optimal_crossing (isCrossingPotential_leftIndicator hn) (crossingCapacity_pos hn)
  obtain ⟨p, route, hp, hpE, hr⟩ := exists_face_routes hm
  let J := liftedCurrent n m j p route
  have hJ : IsCrossingCurrent (edges (n + m)) (leftFace (n + m)) (rightFace (n + m)) J := by
    apply isCrossingCurrent_of_gluing n m hj
    intro f hf
    refine ⟨fun b => faceAverage m p (referenceFace n b) (f ∘ join m b),
      fun a => faceAverage m p (outgoingFace a) (f ∘ join m a.1),
      fun a => faceAverage m p (incomingFace a) (f ∘ join m a.2),
      referenceFace_potential hn hp hf, ?_, ?_⟩
    · intro b hb
      change (∑ e ∈ interiorEdges n m b, liftedCurrent n m j p route e * drop f e) = _
      rw [liftedCurrent, sum_interior_glueCurrent (mem_squares.mp hb) _ _ (fun e x => x * drop f e)]
      rw [show (∑ e ∈ edges m, localRouting n j route b e *
        drop f (join m b e.1, join m b e.2)) =
          work (edges m) (localRouting n j route b) (f ∘ join m b) from rfl,
        localRouting_work n m j hr]
      congr 1
      · exact Finset.sum_congr rfl fun a ha => by dsimp only; rw [(Finset.mem_filter.mp ha).2]
      · exact Finset.sum_congr rfl fun a ha => by dsimp only; rw [(Finset.mem_filter.mp ha).2]
    · exact fun a ha => traceWork_on_seam j p route f ha
  apply crossingResistance_le_of_current_gluing (by omega) hjE hJ
  · intro b hb
    change (∑ e ∈ interiorEdges n m b, (liftedCurrent n m j p route e) ^ 2) ≤ _
    rw [liftedCurrent, sum_interior_glueCurrent (mem_squares.mp hb) _ _ (fun _ x => x ^ 2)]
    exact localRouting_energy n hm j hr b
  · intro a ha
    change currentEnergy (seamEdges n m a)
      (glueCurrent m (localRouting n j route) (fun e t => j e * p t)) ≤ _
    rw [currentEnergy_seam_glue ha]
    rw [mul_comm (crossingResistance m)]
    exact mul_le_mul_of_nonneg_left hpE (sq_nonneg _)

end WeakMono.Carpet
