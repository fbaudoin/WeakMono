import WeakMono.CarpetScaling
import WeakMono.CarpetExhaustion
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Oscillation estimates for the carpet

Coarse potentials are averages against the normalized face profile.
The face routes and the seam edges control the energy of these coarse
potentials. Taking sufficiently many coarse levels at once lets the
growth of the crossing resistance absorb the within-block error.
-/

open Filter Topology
open scoped BigOperators

namespace WeakMono.Carpet

private abbrev Cell := ℕ × ℕ
private abbrev Edge := Cell × Cell

/-- An energy bound on the squared voltage difference of any two occupied vertices. -/
def BoundsOscillation (n : ℕ) (C : ℝ) : Prop :=
  ∀ (f : Cell → ℝ) {x y : Cell}, Occupied n x → Occupied n y →
    (f x - f y) ^ 2 ≤ C * energy (edges n) f

theorem point_difference_sq_le {n : ℕ} {x y : Cell}
    (hx : Occupied n x) (hy : Occupied n y) (hxy : x ≠ y) (f : Cell → ℝ) :
    (f x - f y) ^ 2 ≤ resistance (edges n) {x} {y} * energy (edges n) f := by
  let d := f x - f y
  have hp := pointCapacity_pos hx hy hxy
  by_cases hd : d = 0
  · change d ^ 2 ≤ _
    rw [hd, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (inv_nonneg.mpr hp.le) (energy_nonneg _ _)
  let g : Cell → ℝ := fun z => (f z - f y) / d
  have hg : IsCrossingPotential ({x} : Set Cell) {y} g := by
    constructor
    · intro z hz
      have hz' : z = x := hz
      rw [hz']
      exact div_self hd
    · intro z hz
      have hz' : z = y := hz
      rw [hz']
      simp [g]
  have hE : energy (edges n) g = energy (edges n) f / d ^ 2 := by
    unfold energy
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e _
    dsimp [drop, g]
    rw [← sub_div, div_pow]
    ring_nf
  have h := capacity_le_energy (edges := edges n) hg
  rw [hE, le_div_iff₀ (sq_pos_of_ne_zero hd)] at h
  change d ^ 2 ≤ (capacity (edges n) {x} {y})⁻¹ * energy (edges n) f
  rwa [← div_eq_inv_mul, le_div_iff₀ hp, mul_comm]

private noncomputable def pairBound (n : ℕ) (x y : Cell) : ℝ :=
  if x = y then 0 else resistance (edges n) {x} {y}

private noncomputable def finiteOscillationBound (n : ℕ) : ℝ :=
  ∑ x ∈ squares n, ∑ y ∈ squares n, pairBound n x y

private theorem pairBound_nonneg {n : ℕ} {x y : Cell} (hx : x ∈ squares n)
    (hy : y ∈ squares n) : 0 ≤ pairBound n x y := by
  by_cases h : x = y
  · simp [pairBound, h]
  · simp only [pairBound, h, ite_false, resistance]
    exact inv_nonneg.mpr (pointCapacity_pos (mem_squares.mp hx) (mem_squares.mp hy) h).le

private theorem finiteOscillationBound_nonneg (n : ℕ) : 0 ≤ finiteOscillationBound n :=
  Finset.sum_nonneg fun _ hx => Finset.sum_nonneg fun _ hy => pairBound_nonneg hx hy

private theorem boundsOscillation_finite (n : ℕ) : BoundsOscillation n (finiteOscillationBound n) := by
  intro f x y hx hy
  by_cases hxy : x = y
  · subst y
    simpa using mul_nonneg (finiteOscillationBound_nonneg n) (energy_nonneg (edges n) f)
  have hxyE := point_difference_sq_le hx hy hxy f
  have hpair : pairBound n x y ≤ finiteOscillationBound n :=
    (Finset.single_le_sum (f := fun z => pairBound n x z)
      (fun z hz => pairBound_nonneg (mem_squares.mpr hx) hz) (mem_squares.mpr hy)).trans
      (Finset.single_le_sum (f := fun u => ∑ z ∈ squares n, pairBound n u z)
        (fun u hu => Finset.sum_nonneg fun z hz => pairBound_nonneg hu hz) (mem_squares.mpr hx))
  rw [pairBound, ite_eq_right hxy] at hpair
  exact hxyE.trans (mul_le_mul_of_nonneg_right hpair (energy_nonneg _ _))

private theorem energy_restrict_block {n m : ℕ} {b : Cell} (hb : Occupied n b) (f : Cell → ℝ) :
    energy (edges m) (f ∘ join m b) = energy (interiorEdges n m b) f := by
  rw [energy, interiorEdges_eq_map hb, energy, Finset.sum_map]
  rfl

private theorem energy_restrict_block_le {n m : ℕ} {b : Cell} (hb : Occupied n b) (f : Cell → ℝ) :
    energy (edges m) (f ∘ join m b) ≤ energy (edges (n + m)) f := by
  rw [energy_restrict_block hb]
  exact energy_mono_edges (Finset.filter_subset _ _) f

private theorem facePoint_occupied {n t : ℕ} (ht : t < 3 ^ n) (s : Face) :
    Occupied n (facePoint n s t) := by
  cases s
  · exact occupied_left ht
  · exact occupied_right ht
  · exact occupied_bottom ht
  · exact occupied_swap.mpr (occupied_right ht)

private theorem jensen_face {n : ℕ} {p : ℕ → ℝ} (hp : ∀ t, 0 ≤ p t)
    (hp₁ : (∑ t ∈ Finset.range (3 ^ n), p t) = 1) {C : ℝ}
    (hC : BoundsOscillation n C) (f : Cell → ℝ) {x : Cell} (hx : Occupied n x) (s : Face) :
    (f x - faceAverage n p s f) ^ 2 ≤ C * energy (edges n) f := by
  let d t := f x - f (facePoint n s t)
  have hsum : (∑ t ∈ Finset.range (3 ^ n), p t * d t) = f x - faceAverage n p s f := by
    simp only [d, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp₁, one_mul, faceAverage]
  have hj := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range (3 ^ n))
    (r := fun t => p t * d t) (f := p) (g := fun t => p t * d t ^ 2)
    (fun t _ => hp t) (fun t _ => mul_nonneg (hp t) (sq_nonneg _))
    (fun t _ => by ring_nf; rfl)
  rw [hsum, hp₁, one_mul] at hj
  refine hj.trans ?_
  calc
    _ ≤ ∑ t ∈ Finset.range (3 ^ n), p t * (C * energy (edges n) f) := by
      exact Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
        (hC f hx (facePoint_occupied (Finset.mem_range.mp ht) s)) (hp t)
    _ = _ := by rw [← Finset.sum_mul, hp₁, one_mul]

private theorem face_difference_sq_le {n : ℕ} {p : ℕ → ℝ}
    {s t : Face} {j : Edge → ℝ} (hj : IsFaceRoute n p s t j) (f : Cell → ℝ) :
    (faceAverage n p s f - faceAverage n p t f) ^ 2 ≤
      (2 * crossingResistance n) * energy (edges n) f := by
  rw [← hj.1 f]
  exact (Finset.sum_mul_sq_le_sq_mul_sq (edges n) j (drop f)).trans
    (mul_le_mul_of_nonneg_right hj.2 (energy_nonneg _ _))

private def seamPoint (m : ℕ) (a : Edge) (t : ℕ) : Edge :=
  if a.2 = east a.1 then (join m a.1 (facePoint m .east t), join m a.2 (facePoint m .west t))
  else (join m a.1 (facePoint m .north t), join m a.2 (facePoint m .south t))

private theorem sum_seamPoint {A : Type*} [AddCommMonoid A] {n m : ℕ} {a : Edge}
    (ha : a ∈ edges n) (F : Edge → A) :
    (∑ e ∈ seamEdges n m a, F e) = ∑ t ∈ Finset.range (3 ^ m), F (seamPoint m a t) := by
  rcases a with ⟨b,c⟩
  rcases (mem_edges.mp ha).2.2 with rfl | rfl
  · simpa only [seamPoint, ite_true, facePoint] using sum_east_seam (m := m) ha F
  · have hne : north b ≠ east b := by
      intro h
      have h' := congrArg Prod.fst h
      simp [east,north] at h'
    simpa only [seamPoint, hne, ite_false, facePoint] using sum_north_seam (m := m) ha F

private def outFace (a : Edge) : Face := if a.2 = east a.1 then .east else .north
private def inFace (a : Edge) : Face := if a.2 = east a.1 then .west else .south

private theorem seam_trace_difference {m : ℕ} (p : ℕ → ℝ) (a : Edge) (f : Cell → ℝ) :
    faceAverage m p (outFace a) (f ∘ join m a.1) - faceAverage m p (inFace a) (f ∘ join m a.2) =
      ∑ t ∈ Finset.range (3 ^ m), p t * drop f (seamPoint m a t) := by
  simp only [faceAverage, ← Finset.sum_sub_distrib, ← mul_sub]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : a.2 = east a.1 <;> simp [seamPoint, outFace, inFace, h, drop]

private def blockAverage (m : ℕ) (p : ℕ → ℝ) (f : Cell → ℝ) (b : Cell) : ℝ :=
  faceAverage m p .west (f ∘ join m b)

private theorem three_sq_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private theorem blockAverage_edge_sq_le (n : ℕ) {m : ℕ} (hm : 0 < m) {p : ℕ → ℝ}
    (hp : (∑ t ∈ Finset.range (3 ^ m), p t ^ 2) ≤ crossingResistance m)
    {route : Face → Face → Edge → ℝ} (hr : ∀ s t, IsFaceRoute m p s t (route s t))
    (f : Cell → ℝ) {a : Edge} (ha : a ∈ edges n) :
    drop (blockAverage m p f) a ^ 2 ≤ 15 * crossingResistance m * energy (edges (n + m)) f := by
  let u := faceAverage m p (outFace a) (f ∘ join m a.1)
  let v := faceAverage m p (inFace a) (f ∘ join m a.2)
  let g := blockAverage m p f
  let E := energy (edges (n + m)) f
  let R := crossingResistance m
  have hR : 0 ≤ R := (crossingResistance_pos hm).le
  have hE : 0 ≤ E := energy_nonneg _ _
  have hx : (g a.1 - u)^2 ≤ (2 * R) * E :=
    (face_difference_sq_le (hr _ _) _).trans (mul_le_mul_of_nonneg_left
      (energy_restrict_block_le (mem_edges.mp ha).1 f) (by positivity))
  have hy : (v - g a.2)^2 ≤ (2 * R) * E :=
    (face_difference_sq_le (hr _ _) _).trans (mul_le_mul_of_nonneg_left
      (energy_restrict_block_le (mem_edges.mp ha).2.1 f) (by positivity))
  have hseam : energy (seamEdges n m a) f ≤ E :=
    energy_mono_edges (Finset.filter_subset _ _) f
  have hz : (u - v)^2 ≤ R * E := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (3 ^ m)) p
      (fun t => drop f (seamPoint m a t))
    rw [← seam_trace_difference, ← sum_seamPoint ha (fun e => drop f e ^ 2)] at hc
    exact hc.trans (mul_le_mul hp hseam (energy_nonneg _ _) hR)
  change (g a.1 - g a.2)^2 ≤ 15 * R * E
  have hh := three_sq_le (g a.1 - u) (u - v) (v - g a.2)
  have hsum : (g a.1 - u) + (u - v) + (v - g a.2) = g a.1 - g a.2 := by ring
  rw [hsum] at hh
  linarith

private theorem energy_blockAverage_le (n : ℕ) {m : ℕ} (hm : 0 < m) {p : ℕ → ℝ}
    (hp : (∑ t ∈ Finset.range (3 ^ m), p t ^ 2) ≤ crossingResistance m)
    {route : Face → Face → Edge → ℝ} (hr : ∀ s t, IsFaceRoute m p s t (route s t))
    (f : Cell → ℝ) :
    energy (edges n) (blockAverage m p f) ≤
      (edges n).card * (15 * crossingResistance m * energy (edges (n + m)) f) := by
  change (∑ e ∈ edges n, drop (blockAverage m p f) e ^ 2) ≤ _
  calc
    _ ≤ ∑ _e ∈ edges n, 15 * crossingResistance m * energy (edges (n+m)) f :=
      Finset.sum_le_sum fun a ha => blockAverage_edge_sq_le n hm hp hr f ha
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private theorem blockAverage_error {n m : ℕ} {p : ℕ → ℝ} (hp : ∀ t, 0 ≤ p t)
    (hp₁ : (∑ t ∈ Finset.range (3 ^ m), p t) = 1) {C : ℝ}
    (hC₀ : 0 ≤ C) (hC : BoundsOscillation m C) (f : Cell → ℝ) {x : Cell} (hx : Occupied (n+m) x) :
    (f x - blockAverage m p f (block m x)) ^ 2 ≤ C * energy (edges (n + m)) f := by
  obtain ⟨hb,hu⟩ := (occupied_iff_block_offset n m x).mp hx
  have hj := jensen_face hp hp₁ hC (f ∘ join m (block m x)) hu .west
  have hf : (f ∘ join m (block m x)) (offset m x) = f x := by simp [join_block_offset]
  rw [hf] at hj
  exact hj.trans (mul_le_mul_of_nonneg_left (energy_restrict_block_le hb f) hC₀)

private theorem boundsOscillation_split (n : ℕ) {m : ℕ} (hm : 0 < m)
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : BoundsOscillation m C) :
    BoundsOscillation (n + m)
      (6 * C + 45 * finiteOscillationBound n * (edges n).card * crossingResistance m) := by
  obtain ⟨p,route,hp₀,hp₁,hp,hr⟩ := exists_nonnegative_face_routes hm
  intro f x y hx hy
  let g := blockAverage m p f
  have h₁ := blockAverage_error hp₀ hp₁ hC₀ hC f hx
  have h₂ := blockAverage_error hp₀ hp₁ hC₀ hC f hy
  have hmid := boundsOscillation_finite n g ((occupied_iff_block_offset n m x).mp hx).1
    ((occupied_iff_block_offset n m y).mp hy).1
  have hmid' := hmid.trans (mul_le_mul_of_nonneg_left (energy_blockAverage_le n hm hp hr f)
    (finiteOscillationBound_nonneg n))
  have h := three_sq_le (f x - g (block m x)) (g (block m x) - g (block m y)) (g (block m y) - f y)
  have hsum : (f x - g (block m x)) + (g (block m x) - g (block m y)) +
      (g (block m y) - f y) = f x - f y := by ring
  have hlast : (g (block m y) - f y)^2 ≤ C * energy (edges (n+m)) f := by
    have heq : (g (block m y) - f y)^2 = (f y - g (block m y))^2 := by ring
    rwa [heq]
  change (f x - g (block m x))^2 ≤ _ at h₁
  rw [hsum] at h
  linarith

set_option maxHeartbeats 1200000 in
/-- Uniform oscillation at the exponential crossing-resistance scale. -/
theorem exists_boundsOscillation_scale :
    ∃ A : ℝ, 0 < A ∧ ∀ n, BoundsOscillation n (A * crossingScale ^ n) := by
  have hρ : 1 < crossingScale := (by norm_num : (1 : ℝ) < 9 / 8).trans_le nine_eighths_le_crossingScale
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (12 : ℝ) hρ
  let B := 45 * finiteOscillationBound k * (edges k).card
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (mul_nonneg (by norm_num) (finiteOscillationBound_nonneg _)) (by positivity)
  let A := 1 + (∑ j ∈ Finset.range (k + 1), finiteOscillationBound j) + B * 129600
  have hA : 0 < A := by
    have hsum : 0 ≤ ∑ j ∈ Finset.range (k + 1), finiteOscillationBound j :=
      Finset.sum_nonneg fun j _ => finiteOscillationBound_nonneg j
    dsimp [A]
    linarith
  refine ⟨A,hA,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ k
    · intro f x y hx hy
      have hAn : finiteOscillationBound n ≤ A := by
        have hle := Finset.single_le_sum (f := finiteOscillationBound)
          (fun j _ => finiteOscillationBound_nonneg j) (Finset.mem_range.mpr (show n < k+1 by omega))
        dsimp [A]
        linarith
      have hpow : 1 ≤ crossingScale ^ n := one_le_pow₀ hρ.le
      exact (boundsOscillation_finite n f hx hy).trans (mul_le_mul_of_nonneg_right
        (hAn.trans (by nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hpow)])) (energy_nonneg _ _))
    · have hk₀ : 0 < k := by
        by_contra! hle
        have heq : k = 0 := by omega
        simp [heq] at hk
      let m := n - k
      have hm : 0 < m := by dsimp [m]; omega
      have hmn : m < n := by dsimp [m]; omega
      have hsum : k + m = n := by dsimp [m]; omega
      rw [← hsum]
      intro f x y hx hy
      have hcoeff : 6 * (A * crossingScale ^ m) + B * crossingResistance m ≤
          A * crossingScale ^ (k + m) := by
        calc
          _ ≤ 6 * (A * crossingScale ^ m) + B * (129600 * crossingScale ^ m) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (crossingResistance_scale_bounds hm).2 hB)
          _ = (6*A + B * 129600) * crossingScale ^ m := by ring
          _ ≤ (A * crossingScale ^ k) * crossingScale ^ m := by
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg crossingScale_pos.le _)
            have h₃ : B * 129600 ≤ A := by
              have hsum' := Finset.sum_nonneg (s := Finset.range (k+1))
                (f := finiteOscillationBound) (fun j _ => finiteOscillationBound_nonneg j)
              dsimp [A]
              linarith
            nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hk.le)]
          _ = _ := by rw [pow_add]; ring
      exact (boundsOscillation_split k hm (mul_nonneg hA.le (pow_nonneg crossingScale_pos.le _))
        (ih m hmn) f hx hy).trans (mul_le_mul_of_nonneg_right hcoeff (energy_nonneg _ _))


theorem walk_in_finite_graph {x y : Cell} (w : infiniteGraph.Walk x y) :
    ∃ (n : ℕ) (v : (finiteGraph n).Walk x y), v.length = w.length := by
  induction w with
  | nil => exact ⟨0, .nil, rfl⟩
  | @cons a b c hab w ih =>
    obtain ⟨n,v,he⟩ := ih
    obtain ⟨m,hm⟩ := hab
    refine ⟨max n m, .cons (finiteGraph_mono (le_max_right n m) hm)
      (v.mapLe (finiteGraph_mono (le_max_left n m))), ?_⟩
    change (v.mapLe (finiteGraph_mono (le_max_left n m))).length + 1 = w.length + 1
    rw [SimpleGraph.Walk.length_mapLe, he]

private theorem coordinate_step {n : ℕ} {u v : Cell} (h : (finiteGraph n).Adj u v)
    (axis : Cell → ℕ) (haxis : axis = Prod.fst ∨ axis = Prod.snd) :
    axis u ≤ axis v + 1 ∧ axis v ≤ axis u + 1 := by
  change (u,v) ∈ edges n ∨ (v,u) ∈ edges n at h
  have oriented {a b : Cell} (he : (a,b) ∈ edges n) :
      axis a ≤ axis b + 1 ∧ axis b ≤ axis a + 1 := by
    rcases (mem_edges.mp he).2.2 with rfl | rfl <;>
      rcases haxis with rfl | rfl <;> simp [east,north] <;> omega
  exact h.elim oriented (fun he => (oriented he).symm)

theorem walk_support_coordinate {n : ℕ} {x y : Cell} (w : (finiteGraph n).Walk x y)
    (axis : Cell → ℕ) (haxis : axis = Prod.fst ∨ axis = Prod.snd) :
    ∀ z ∈ w.support, axis z ≤ axis x + w.length ∧ axis x ≤ axis z + w.length := by
  induction w with
  | nil =>
    intro z hz
    obtain rfl := SimpleGraph.Walk.mem_support_nil_iff.mp hz
    simp
  | @cons a b c hab w ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · simp
    · obtain ⟨hz₁,hz₂⟩ := ih z hz
      obtain ⟨hab₁,hab₂⟩ := coordinate_step hab axis haxis
      simp only [SimpleGraph.Walk.length_cons]
      omega

theorem coarse_coord_bounds {x z W : ℕ} (hW : 0 < W)
    (h₁ : z ≤ x + W) (h₂ : x ≤ z + W) :
    x / W - 1 ≤ z / W ∧ z / W ≤ x / W + 1 := by
  have hz : z / W ≤ (x + W) / W := Nat.div_le_div_right h₁
  have hx : x / W ≤ (z + W) / W := Nat.div_le_div_right h₂
  rw [Nat.add_div_right _ hW] at hz hx
  exact ⟨Nat.sub_le_iff_le_add.mpr hx,hz⟩

private theorem block_mem_window_of_mem_walk {n m : ℕ} {x y : Cell}
    (w : (finiteGraph (n+m)).Walk x y) (hw : w.length ≤ 3 ^ m)
    {z : Cell} (hz : z ∈ w.support) :
    block m z ∈ blockWindow (block m x) := by
  have hW : 0 < (3 : ℕ) ^ m := by positivity
  obtain ⟨h₁,h₂⟩ := walk_support_coordinate w Prod.fst (Or.inl rfl) z hz
  obtain ⟨h₃,h₄⟩ := walk_support_coordinate w Prod.snd (Or.inr rfl) z hz
  unfold blockWindow
  apply Finset.mem_product.mpr
  rw [Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨coarse_coord_bounds hW (by omega : z.1 ≤ x.1 + 3 ^ m) (by omega : x.1 ≤ z.1 + 3 ^ m),
    coarse_coord_bounds hW (by omega : z.2 ≤ x.2 + 3 ^ m) (by omega : x.2 ≤ z.2 + 3 ^ m)⟩

private def windowGraph (n : ℕ) (s : Finset Cell) : SimpleGraph ↥s :=
  (finiteGraph n).induce (↑s : Set Cell)

private theorem coarse_step {n m : ℕ} {u v : Cell} (he : (finiteGraph (n+m)).Adj u v) :
    block m u = block m v ∨ (finiteGraph n).Adj (block m u) (block m v) := by
  have hstep {a b : Cell} (he : (a,b) ∈ edges (n+m)) :
      block m a = block m b ∨ (block m a, block m b) ∈ edges n := by
    rcases (edge_block_cases (n := n) (m := m) he) with h | h | h
    · exact Or.inl h.1
    · exact Or.inr h.2.1
    · exact Or.inr h.2.1
  rcases he with he | he
  · exact (hstep he).imp id Or.inl
  · exact (hstep he).imp Eq.symm Or.inr

private theorem coarse_reachable_in {n m : ℕ} {s : Finset Cell} {x y : Cell}
    (w : (finiteGraph (n+m)).Walk x y)
    (hw : ∀ z ∈ w.support, block m z ∈ s) :
    (windowGraph n s).Reachable
      ⟨block m x, hw x w.start_mem_support⟩ ⟨block m y, hw y w.end_mem_support⟩ := by
  induction w with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons a b c hab w ih =>
    have htail (z : Cell) (hz : z ∈ w.support) : block m z ∈ s :=
      hw z (List.mem_cons_of_mem _ hz)
    have h₁ : (windowGraph n s).Reachable
        ⟨block m a, hw a (SimpleGraph.Walk.cons hab w).start_mem_support⟩
        ⟨block m b, htail b w.start_mem_support⟩ := by
      rcases coarse_step (n := n) (m := m) hab with he | he
      · have he' : (⟨block m a, hw a (SimpleGraph.Walk.cons hab w).start_mem_support⟩ : ↥s) =
            ⟨block m b, htail b w.start_mem_support⟩ := Subtype.ext he
        rw [he']
      · exact SimpleGraph.Adj.reachable (show (windowGraph n s).Adj _ _ from he)
    exact h₁.trans (ih htail)

private theorem walk_difference_abs_le {V : Type*} {G : SimpleGraph V} (f : V → ℝ)
    {D : ℝ} (hf : ∀ {u v}, G.Adj u v → |f u - f v| ≤ D)
    {u v : V} (w : G.Walk u v) :
    |f u - f v| ≤ (w.length : ℝ) * D := by
  induction w with
  | nil => simp
  | @cons a b c hab w ih =>
    calc
      _ = |(f a - f b) + (f b - f c)| := by ring_nf
      _ ≤ |f a - f b| + |f b - f c| := abs_add_le _ _
      _ ≤ _ := by
        rw [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        linarith [hf hab]

set_option maxHeartbeats 800000 in
private theorem blockAverage_walk_sq_le {n m : ℕ} (hm : 0 < m) {p : ℕ → ℝ}
    (hp : (∑ t ∈ Finset.range (3 ^ m), p t ^ 2) ≤ crossingResistance m)
    {route : Face → Face → Edge → ℝ} (hr : ∀ s t, IsFaceRoute m p s t (route s t))
    (f : Cell → ℝ) {x y : Cell} (w : (finiteGraph (n+m)).Walk x y) (hw : w.length ≤ 3 ^ m) :
    (blockAverage m p f (block m x) - blockAverage m p f (block m y)) ^ 2 ≤
      960 * crossingResistance m * energy (edges (n+m)) f := by
  let s := blockWindow (block m x)
  let g := blockAverage m p f
  let D := 15 * crossingResistance m * energy (edges (n+m)) f
  have hrch := coarse_reachable_in (s := s) w (fun z hz => block_mem_window_of_mem_walk w hw hz)
  obtain ⟨v,hv⟩ := hrch.exists_isPath
  have hv₉ := hv.length_lt.trans_le (by simpa [s] using blockWindow_card (block m x))
  have hv₈ : (v.length : ℝ) ≤ 8 := by exact_mod_cast (show v.length ≤ 8 by omega)
  have hD : 0 ≤ D :=
    mul_nonneg (mul_nonneg (by norm_num) (crossingResistance_pos hm).le) (energy_nonneg _ _)
  have hadj {a b : ↥s} (ha : (windowGraph n s).Adj a b) :
      (g a.val - g b.val)^2 ≤ D := by
    change (a.val,b.val) ∈ edges n ∨ (b.val,a.val) ∈ edges n at ha
    rcases ha with ha | ha
    ·
      have hh := blockAverage_edge_sq_le n hm hp hr f (a := (a.val,b.val)) ha
      exact hh
    · have hrev : (g a.val - g b.val)^2 = (g b.val - g a.val)^2 := by ring
      rw [hrev]
      have hh := blockAverage_edge_sq_le n hm hp hr f (a := (b.val,a.val)) ha
      exact hh
  have h : |g (block m x) - g (block m y)| ≤ (v.length : ℝ) * Real.sqrt D := walk_difference_abs_le (fun z : ↥s => g z.val)
    (fun {_ _} he => by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (hadj he)) v
  have hb : |g (block m x) - g (block m y)| ≤ 8 * Real.sqrt D :=
    h.trans (mul_le_mul_of_nonneg_right hv₈ (Real.sqrt_nonneg _))
  have hc : (g (block m x) - g (block m y)) ^ 2 ≤ (8 * Real.sqrt D) ^ 2 :=
    sq_le_sq.mpr (by simpa only [abs_of_nonneg (by positivity : 0 ≤ 8 * Real.sqrt D)] using hb)
  rw [mul_pow, Real.sq_sqrt hD] at hc
  change _ ≤ 960 * crossingResistance m * energy (edges (n+m)) f
  convert hc using 1
  dsimp [D]
  ring


private theorem shortWalk_difference_sq_le {n m : ℕ} (hm : 0 < m) {A : ℝ} (hA : 0 ≤ A)
    (hosc : BoundsOscillation m (A * crossingScale ^ m)) (f : Cell → ℝ)
    {x y : Cell} (hx : Occupied (n+m) x) (hy : Occupied (n+m) y)
    (w : (finiteGraph (n+m)).Walk x y) (hw : w.length ≤ 3 ^ m) :
    (f x - f y)^2 ≤ (6 * A + 2880 * 129600) * crossingScale ^ m * energy (edges (n+m)) f := by
  obtain ⟨p,route,hp₀,hp₁,hp,hr⟩ := exists_nonnegative_face_routes hm
  let g := blockAverage m p f
  let E := energy (edges (n+m)) f
  have hE : 0 ≤ E := energy_nonneg _ _
  have hcoeff : 0 ≤ A * crossingScale ^ m := mul_nonneg hA (pow_nonneg crossingScale_pos.le _)
  have hleft : (f x - g (block m x))^2 ≤ A * crossingScale ^ m * E :=
    blockAverage_error hp₀ hp₁ hcoeff hosc f hx
  have hright : (g (block m y) - f y)^2 ≤ A * crossingScale ^ m * E := by
    have heq : (g (block m y) - f y)^2 = (f y - g (block m y))^2 := by ring
    rw [heq]
    exact blockAverage_error hp₀ hp₁ hcoeff hosc f hy
  have hmiddle := blockAverage_walk_sq_le hm hp hr f w hw
  change (g (block m x) - g (block m y))^2 ≤ 960 * crossingResistance m * E at hmiddle
  have hmiddle' := hmiddle.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (crossingResistance_scale_bounds hm).2 (by norm_num : (0 : ℝ) ≤ 960)) hE)
  have h := three_sq_le (f x - g (block m x)) (g (block m x) - g (block m y)) (g (block m y) - f y)
  have heq : (f x - g (block m x)) + (g (block m x) - g (block m y)) + (g (block m y) - f y)
      = f x - f y := by ring
  rw [heq] at h
  change _ ≤ (6 * A + 2880 * 129600) * crossingScale ^ m * E
  linarith

private theorem finiteResistance_le_of_difference_bound {n : ℕ} {x y : Cell} {C : ℝ}
    (hx : Occupied n x) (hy : Occupied n y) (hxy : x ≠ y)
    (h : ∀ f : Cell → ℝ, (f x - f y)^2 ≤ C * energy (edges n) f) :
    resistance (edges n) {x} {y} ≤ C := by
  obtain ⟨f,hf,_,he⟩ := exists_capacity_minimizer (s := edges n) (pointVoltage_admissible hxy)
  have h' := h f
  rw [hf.1 x rfl,hf.2 y rfl,sub_zero,one_pow,he] at h'
  simpa only [resistance, one_div] using (div_le_iff₀ (pointCapacity_pos hx hy hxy)).2 h'

private theorem freeResistance_le_finite {n : ℕ} {x y : Cell}
    (hx : Occupied n x) (hy : Occupied n y) (hxy : x ≠ y) :
    freePointResistance x y ≤ resistance (edges n) {x} {y} := by
  apply le_of_tendsto (tendsto_freePointResistance hx hy hxy)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact pointResistance_antitone hm hx hy hxy

private theorem exists_covering_level {d : ℕ} (hd : 0 < d) :
    ∃ m : ℕ, 0 < m ∧ d ≤ 3 ^ m ∧ 3 ^ m ≤ 3*d := by
  by_cases hd₁ : d = 1
  · subst d
    exact ⟨1,by decide,by decide,by decide⟩
  let m := Nat.clog 3 d
  have hd' : 1 < d := by omega
  have hm : 0 < m := Nat.clog_pos (by decide : 1 < 3) hd'
  have hcover : d ≤ (3 : ℕ) ^ m := Nat.le_pow_clog (by decide : 1 < 3) d
  have hsmall : (3 : ℕ) ^ (m - 1) < d :=
    Nat.pow_pred_clog_lt_self (by decide : 1 < 3) hd'
  refine ⟨m,hm,hcover,?_⟩
  have hsplit : m = m - 1 + 1 := by omega
  calc
    _ = 3 ^ (m - 1) * 3 := by rw [← pow_succ, ← hsplit]
    _ ≤ _ := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right 3 hsmall.le

/-- The distance-dependent voltage bound holds on every sufficiently large
finite exhaustion block, with a threshold independent of the potential. -/
theorem exists_point_difference_sq_le_dist :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {x y : Cell}, Occupied N x → Occupied N y → x ≠ y →
      ∃ M : ℕ, N ≤ M ∧ ∀ {K : ℕ}, M ≤ K → ∀ f : Cell → ℝ,
        (f x - f y)^2 ≤ C * (infiniteGraph.dist x y : ℝ) ^ crossingExponent * energy (edges K) f := by
  obtain ⟨A,hA,hosc⟩ := exists_boundsOscillation_scale
  let B := 6 * A + 2880 * 129600
  have hB : 0 < B := by dsimp [B]; linarith
  refine ⟨B * crossingScale, mul_pos hB crossingScale_pos, ?_⟩
  intro N x y hx hy hxy
  have hrch : infiniteGraph.Reachable x y :=
    (reachable_finite hx hy).mono (finiteGraph_le_infinite N)
  let d := infiniteGraph.dist x y
  have hd : 0 < d :=
    Nat.pos_of_ne_zero (SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr ⟨hxy,hrch⟩)
  obtain ⟨m, hm, hdm, hmd⟩ := exists_covering_level hd
  obtain ⟨p,hp⟩ := hrch.exists_walk_length_eq_dist
  obtain ⟨k,q,hqp⟩ := walk_in_finite_graph p
  let n := max N k
  have hN : N ≤ n + m := (le_max_left N k).trans (Nat.le_add_right n m)
  have hk : k ≤ n + m := (le_max_right N k).trans (Nat.le_add_right n m)
  let w := q.mapLe (finiteGraph_mono hk)
  have hw : w.length ≤ 3 ^ m := by simpa [w,hqp,hp,d] using hdm
  have hx' := occupied_mono hN hx
  have hy' := occupied_mono hN hy
  have hwidth : crossingScale ^ m ≤ crossingScale * (d : ℝ) ^ crossingExponent := by
    have hreal : (3 : ℝ) ^ m ≤ 3 * (d : ℝ) := by exact_mod_cast hmd
    calc
      crossingScale ^ m = ((3 : ℝ) ^ m) ^ crossingExponent := crossingScale_pow_eq_sideLength_rpow m
      _ ≤ (3 * (d : ℝ)) ^ crossingExponent :=
        Real.rpow_le_rpow (by positivity) hreal crossingExponent_pos_lt_one.1.le
      _ = crossingScale * (d : ℝ) ^ crossingExponent := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity)]
        change (3 : ℝ) ^ Real.logb 3 crossingScale * _ = _
        rw [Real.rpow_logb (by norm_num) (by norm_num) crossingScale_pos]
  have hcoeff : B * crossingScale ^ m ≤ B * crossingScale * (d : ℝ) ^ crossingExponent := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hwidth hB.le
  refine ⟨n+m,hN,fun hK f => ?_⟩
  have E₀ : 0 ≤ energy (edges (n+m)) f := energy_nonneg _ _
  have Emono := energy_mono_edges (edges_monotone hK) f
  have hnonneg : 0 ≤ B * crossingScale * (d : ℝ) ^ crossingExponent :=
    mul_nonneg (mul_pos hB crossingScale_pos).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact (shortWalk_difference_sq_le hm hA.le (hosc m) f hx' hy' w hw).trans
    ((mul_le_mul_of_nonneg_right hcoeff E₀).trans (mul_le_mul_of_nonneg_left Emono hnonneg))

/-- Pointwise upper bound for free resistance in the graph distance of the infinite carpet. -/
theorem exists_freePointResistance_le_dist :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {x y : Cell}, Occupied N x → Occupied N y → x ≠ y →
      freePointResistance x y ≤ C * (infiniteGraph.dist x y : ℝ) ^ crossingExponent := by
  obtain ⟨C,hC,h⟩ := exists_point_difference_sq_le_dist
  refine ⟨C,hC,?_⟩
  intro N x y hx hy hxy
  obtain ⟨M,hM,hbound⟩ := h hx hy hxy
  have hx' := occupied_mono hM hx
  have hy' := occupied_mono hM hy
  exact (freeResistance_le_finite hx' hy' hxy).trans
    (finiteResistance_le_of_difference_bound hx' hy' hxy (hbound le_rfl))

end WeakMono.Carpet
