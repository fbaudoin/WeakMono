import WeakMono.CarpetLocal
import WeakMono.CarpetExhaustion
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Max

/-!
# Interpolation across coarse carpet corners

Each corner value is chosen within the connected component of occupied
squares incident to that corner. This gives the same value on both sides
of every seam, including seams next to holes.
-/

open scoped BigOperators

namespace WeakMono.Carpet

private abbrev Cell := ℕ × ℕ
private abbrev CornerIndex := Fin 2 × Fin 2

private def corner (b : Cell) (i : CornerIndex) : Cell :=
  (b.1 + i.1.val, b.2 + i.2.val)

private noncomputable def star (n : ℕ) (c : Cell) : Finset Cell := by
  classical
  exact (squares n).filter fun b => ∃ i, corner b i = c

private theorem mem_star {n : ℕ} {b c : Cell} :
    b ∈ star n c ↔ Occupied n b ∧ ∃ i, corner b i = c := by
  classical
  simp [star]

private theorem corner_star {n : ℕ} {b : Cell} (hb : Occupied n b) (i : CornerIndex) :
    b ∈ star n (corner b i) :=
  mem_star.mpr ⟨hb, i, rfl⟩

private noncomputable def cornerOfStar {n : ℕ} {c : Cell} (b : ↥(star n c)) : CornerIndex :=
  ((mem_star.mp b.property).2).choose

private theorem cornerOfStar_spec {n : ℕ} {c : Cell} (b : ↥(star n c)) :
    corner b.val (cornerOfStar b) = c :=
  ((mem_star.mp b.property).2).choose_spec

private theorem corner_left_injective (i : CornerIndex) :
    Function.Injective (fun b => corner b i) := by
  intro b c h
  exact Prod.ext (Nat.add_right_cancel (congrArg Prod.fst h))
    (Nat.add_right_cancel (congrArg Prod.snd h))

private theorem star_card (n : ℕ) (c : Cell) : Fintype.card ↥(star n c) ≤ 4 := by
  have h : Function.Injective (cornerOfStar (n := n) (c := c)) := by
    intro b b' hi
    apply Subtype.ext
    apply corner_left_injective (cornerOfStar b')
    change corner b.val (cornerOfStar b') = corner b'.val (cornerOfStar b')
    calc
      _ = corner b.val (cornerOfStar b) := congrArg (corner b.val) hi.symm
      _ = c := cornerOfStar_spec b
      _ = _ := (cornerOfStar_spec b').symm
  simpa using Fintype.card_le_of_injective _ h

private noncomputable def starEdges (n : ℕ) (c : Cell) : Finset (Cell × Cell) :=
  (edges n).filter fun e => e.1 ∈ star n c ∧ e.2 ∈ star n c

private def starGraph (n : ℕ) (c : Cell) : SimpleGraph ↥(star n c) where
  Adj u v := (u.val, v.val) ∈ edges n ∨ (v.val, u.val) ∈ edges n
  symm := ⟨by intro a b h; exact Or.symm h⟩
  loopless := ⟨by
    intro u h
    have hu := (mem_edges.mp (h.elim id id)).2.2
    rcases hu with hu | hu
    · have hcoord := congrArg Prod.fst hu
      simp [east] at hcoord
    · have hcoord := congrArg Prod.snd hu
      simp [north] at hcoord⟩

private theorem starGraph_adj_sq_le {n : ℕ} {c : Cell} {u v : ↥(star n c)}
    (h : (starGraph n c).Adj u v) (f : Cell → ℝ) :
    (f u.val - f v.val) ^ 2 ≤ energy (starEdges n c) f := by
  change (u.val, v.val) ∈ edges n ∨ (v.val, u.val) ∈ edges n at h
  have hsum (e : Cell × Cell) (he : e ∈ starEdges n c) :
      drop f e ^ 2 ≤ energy (starEdges n c) f :=
    Finset.single_le_sum (f := fun a => drop f a ^ 2) (fun a _ => sq_nonneg _) he
  rcases h with huv | hvu
  · exact hsum (u.val, v.val) (Finset.mem_filter.mpr ⟨huv, u.property, v.property⟩)
  · have hh := hsum (v.val,u.val) (Finset.mem_filter.mpr ⟨hvu, v.property, u.property⟩)
    have hrev : (f u.val - f v.val) ^ 2 = drop f (v.val,u.val) ^ 2 := by unfold drop; ring
    rwa [hrev]

private theorem starWalk_abs_le (n : ℕ) (c : Cell) (f : Cell → ℝ)
    {u v : ↥(star n c)} (p : (starGraph n c).Walk u v) :
    |f u.val - f v.val| ≤ p.length * Real.sqrt (energy (starEdges n c) f) := by
  induction p with
  | nil => simp
  | @cons a b d hab p ih =>
    have he := Real.sqrt_le_sqrt (starGraph_adj_sq_le hab f)
    rw [Real.sqrt_sq_eq_abs] at he
    calc
      _ = |(f a.val - f b.val) + (f b.val - f d.val)| := by ring_nf
      _ ≤ |f a.val - f b.val| + |f b.val - f d.val| := abs_add_le _ _
      _ ≤ _ := by
        rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith

private theorem starReachable_sq_le {n : ℕ} {c : Cell} {u v : ↥(star n c)}
    (hr : (starGraph n c).Reachable u v) (f : Cell → ℝ) :
    (f u.val - f v.val) ^ 2 ≤ 9 * energy (starEdges n c) f := by
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have hp₄ := hp.length_lt.trans_le (star_card n c)
  have hp₃ : (p.length : ℝ) ≤ 3 := by exact_mod_cast (show p.length ≤ 3 by omega)
  have hE := energy_nonneg (starEdges n c) f
  have habs : |f u.val - f v.val| ≤ 3 * Real.sqrt (energy (starEdges n c) f) :=
    (starWalk_abs_le n c f p).trans (mul_le_mul_of_nonneg_right hp₃ (Real.sqrt_nonneg _))
  have hs : (f u.val - f v.val) ^ 2 ≤ (3 * Real.sqrt (energy (starEdges n c) f)) ^ 2 :=
    sq_le_sq.mpr (by
      have hpos : 0 ≤ (3 : ℝ) * Real.sqrt (energy (starEdges n c) f) := by positivity
      simpa only [abs_of_nonneg hpos] using habs)
  rwa [mul_pow, Real.sq_sqrt hE, show (3 : ℝ) ^ 2 = 9 by norm_num] at hs

private noncomputable def componentValues {n : ℕ} {c : Cell} (f : Cell → ℝ) (b : ↥(star n c)) :
    Finset ℝ := by
  classical
  exact (Finset.univ.filter ((starGraph n c).Reachable b)).image (fun u => f u.val)

private theorem componentValues_nonempty {n : ℕ} {c : Cell} (f : Cell → ℝ) (b : ↥(star n c)) :
    (componentValues f b).Nonempty := by
  classical
  exact ⟨f b.val, Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, SimpleGraph.Reachable.rfl⟩, rfl⟩⟩

private noncomputable def cornerValue {n : ℕ} {c : Cell} (f : Cell → ℝ) (b : ↥(star n c)) : ℝ :=
  (componentValues f b).min' (componentValues_nonempty f b)

private theorem cornerValue_witness {n : ℕ} {c : Cell} (f : Cell → ℝ) (b : ↥(star n c)) :
    ∃ b', (starGraph n c).Reachable b b' ∧ cornerValue f b = f b'.val := by
  classical
  obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (componentValues_nonempty f b))
  exact ⟨v, (Finset.mem_filter.mp hv).2, heq.symm⟩

private theorem cornerValue_eq_of_adj {n : ℕ} {c : Cell} (f : Cell → ℝ) {b b' : ↥(star n c)}
    (h : (starGraph n c).Adj b b') : cornerValue f b = cornerValue f b' := by
  classical
  have hset : componentValues f b = componentValues f b' := by
    unfold componentValues
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h₁ => h.symm.reachable.trans h₁, fun h₁ => h.reachable.trans h₁⟩
  unfold cornerValue
  congr

private noncomputable def cornerData (n : ℕ) (f : Cell → ℝ) (b : Cell) (i : CornerIndex) : ℝ := by
  classical
  exact if hb : Occupied n b then cornerValue f (⟨b, corner_star hb i⟩ : ↥(star n (corner b i))) else f b

private theorem cornerValue_congr {n : ℕ} {c d b : Cell} (h : c = d)
    (hc : b ∈ star n c) (hd : b ∈ star n d) (f : Cell → ℝ) :
    cornerValue f (⟨b, hc⟩ : ↥(star n c)) = cornerValue f (⟨b, hd⟩ : ↥(star n d)) := by
  subst d
  rfl

private theorem cornerData_eq {n : ℕ} {b b' : Cell} {i i' : CornerIndex}
    (hc : corner b i = corner b' i') (he : (b,b') ∈ edges n) (f : Cell → ℝ) :
    cornerData n f b i = cornerData n f b' i' := by
  obtain ⟨hb, hb', _⟩ := mem_edges.mp he
  have hsrc : b' ∈ star n (corner b i) := hc.symm ▸ corner_star hb' i'
  rw [cornerData, dite_eq_left hb, cornerData, dite_eq_left hb']
  have heq : cornerValue f (⟨b, corner_star hb i⟩ : ↥(star n (corner b i))) =
      cornerValue f (⟨b', hsrc⟩ : ↥(star n (corner b i))) :=
    cornerValue_eq_of_adj f (Or.inl he)
  rw [heq]
  exact cornerValue_congr hc hsrc (corner_star hb' i') f

private theorem cornerData_sq_le {n : ℕ} {b : Cell} (hb : Occupied n b)
    (f : Cell → ℝ) (i : CornerIndex) :
    (cornerData n f b i - f b) ^ 2 ≤ 9 * energy (starEdges n (corner b i)) f := by
  rw [cornerData, dite_eq_left hb]
  obtain ⟨v, hv, hval⟩ := cornerValue_witness f (⟨b, corner_star hb i⟩ : ↥(star n (corner b i)))
  rw [hval]
  exact starReachable_sq_le hv.symm f


private noncomputable def chargedCorners (n : ℕ) (e : Cell × Cell) : Finset (Cell × CornerIndex) :=
  ((squares n) ×ˢ Finset.univ).filter fun bi => e ∈ starEdges n (corner bi.1 bi.2)

private theorem chargedCorners_card (n : ℕ) (e : Cell × Cell) :
    (chargedCorners n e).card ≤ 16 := by
  have ha (x : ↥(chargedCorners n e)) : e.1 ∈ star n (corner x.val.1 x.val.2) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp x.property).2).2.1
  let code (x : ↥(chargedCorners n e)) : CornerIndex × CornerIndex :=
    (cornerOfStar ⟨e.1, ha x⟩, x.val.2)
  have hc (x : ↥(chargedCorners n e)) : corner e.1 (code x).1 = corner x.val.1 x.val.2 :=
    cornerOfStar_spec ⟨e.1, ha x⟩
  have hi : Function.Injective code := by
    intro x y heq
    have hex : x.val.2 = y.val.2 := congrArg (Prod.snd : CornerIndex × CornerIndex → CornerIndex) heq
    have hcorner : corner x.val.1 x.val.2 = corner y.val.1 y.val.2 := by
      rw [← hc x, heq, hc y]
    have hb : x.val.1 = y.val.1 := by
      apply corner_left_injective y.val.2
      change corner x.val.1 y.val.2 = corner y.val.1 y.val.2
      exact (congrArg (corner x.val.1) hex.symm).trans hcorner
    exact Subtype.ext (Prod.ext hb hex)
  simpa [CornerIndex] using Fintype.card_le_of_injective code hi

private noncomputable def starWeight (n : ℕ) (b : Cell) (e : Cell × Cell) : ℝ :=
  ∑ i : CornerIndex, if e ∈ starEdges n (corner b i) then 1 else 0

private theorem sum_starWeight_le (n : ℕ) (e : Cell × Cell) :
    ∑ b ∈ squares n, starWeight n b e ≤ 16 := by
  have h : (∑ b ∈ squares n, starWeight n b e) = ((chargedCorners n e).card : ℝ) := by
    unfold starWeight chargedCorners
    rw [← Finset.sum_product', ← Finset.sum_filter]
    simp
  rw [h]
  exact_mod_cast chargedCorners_card n e

private theorem sum_starEnergy (n : ℕ) (b : Cell) (f : Cell → ℝ) :
    (∑ i : CornerIndex, energy (starEdges n (corner b i)) f) =
      ∑ e ∈ edges n, starWeight n b e * drop f e ^ 2 := by
  unfold energy starWeight starEdges
  simp only [Finset.sum_filter, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Finset.mem_filter, he, true_and]

private theorem cornerData_left {n : ℕ} {f : Cell → ℝ}
    (hf : IsCrossingPotential (leftFace n) (rightFace n) f)
    {b : Cell} (hb : b ∈ leftFace n) {i : CornerIndex} (hi : i.1 = 0) :
    cornerData n f b i = 1 := by
  rw [cornerData, dite_eq_left hb.1]
  obtain ⟨v, _, hval⟩ := cornerValue_witness f (⟨b, corner_star hb.1 i⟩ : ↥(star n (corner b i)))
  rw [hval]
  obtain ⟨hv, j, hj⟩ := mem_star.mp v.property
  have hx := congrArg Prod.fst hj
  change v.val.1 + j.1.val = b.1 + i.1.val at hx
  rw [hb.2, hi] at hx
  exact hf.1 _ ⟨hv, by simp only [Fin.val_zero, zero_add] at hx; omega⟩

private theorem cornerData_right {n : ℕ} {f : Cell → ℝ}
    (hf : IsCrossingPotential (leftFace n) (rightFace n) f)
    {b : Cell} (hb : b ∈ rightFace n) {i : CornerIndex} (hi : i.1 = 1) :
    cornerData n f b i = 0 := by
  rw [cornerData, dite_eq_left hb.1]
  obtain ⟨v, _, hval⟩ := cornerValue_witness f (⟨b, corner_star hb.1 i⟩ : ↥(star n (corner b i)))
  rw [hval]
  obtain ⟨hv, j, hj⟩ := mem_star.mp v.property
  have hx := congrArg Prod.fst hj
  change v.val.1 + j.1.val = b.1 + i.1.val at hx
  rw [hb.2, hi] at hx
  have hj' := j.1.isLt
  have hv' := hv.1
  have hp : 0 < (3 : ℕ) ^ n := by positivity
  have hi' : (1 : Fin 2).val = 1 := rfl
  rw [hi'] at hx
  exact hf.2 _ ⟨hv, by omega⟩

private theorem last_coordinate_split (n m : ℕ) :
    (3 ^ (n + m) - 1) / 3 ^ m = 3 ^ n - 1 ∧
    (3 ^ (n + m) - 1) % 3 ^ m = 3 ^ m - 1 := by
  have hb : 0 < (3 : ℕ) ^ m := by positivity
  have heq := (join_right_coordinate n m).symm
  have hr : (3 : ℕ) ^ m - 1 < 3 ^ m := by omega
  rw [heq]
  constructor
  · rw [Nat.mul_comm (3 ^ n - 1), Nat.mul_add_div hb, Nat.div_eq_of_lt hr, Nat.add_zero]
  · exact Nat.mul_add_mod_of_lt hr

private theorem glueInterpolation_potential {n m : ℕ} {f q : Cell → ℝ}
    (hf : IsCrossingPotential (leftFace n) (rightFace n) f)
    (hq : IsCrossingPotential (leftFace m) (rightFace m) q)
    (hy : ∀ u, Occupied m u → q (reflectY m u) = q u) :
    IsCrossingPotential (leftFace (n + m)) (rightFace (n + m))
      (gluePotential m (fun b => cornerInterpolate q (cornerData n f b))) := by
  constructor
  · intro v hv
    obtain ⟨hb, hu⟩ := (occupied_iff_block_offset n m v).mp hv.1
    have hb₀ : (block m v).1 = 0 := by simp [block, hv.2]
    have hu₀ : (offset m v).1 = 0 := by simp [offset, hv.2]
    have hleft := (cornerInterpolate_faces hq hy (cornerData n f (block m v)) hu.2.1).1
    change cornerInterpolate q (cornerData n f (block m v)) (offset m v) = 1
    rw [show offset m v = (0, (offset m v).2) from Prod.ext hu₀ rfl, hleft,
      cornerData_left hf ⟨hb, hb₀⟩ (i := (0, 0)) rfl,
      cornerData_left hf ⟨hb, hb₀⟩ (i := (0, 1)) rfl]
    ring
  · intro v hv
    obtain ⟨hb, hu⟩ := (occupied_iff_block_offset n m v).mp hv.1
    have hb₁ : (block m v).1 = 3 ^ n - 1 := by
      simpa only [block, hv.2] using (last_coordinate_split n m).1
    have hu₁ : (offset m v).1 = 3 ^ m - 1 := by
      simpa only [offset, hv.2] using (last_coordinate_split n m).2
    have hright := (cornerInterpolate_faces hq hy (cornerData n f (block m v)) hu.2.1).2.1
    change cornerInterpolate q (cornerData n f (block m v)) (offset m v) = 0
    rw [show offset m v = (3 ^ m - 1, (offset m v).2) from Prod.ext hu₁ rfl, hright,
      cornerData_right hf ⟨hb, hb₁⟩ (i := (1, 0)) rfl,
      cornerData_right hf ⟨hb, hb₁⟩ (i := (1, 1)) rfl]
    ring

private theorem glueInterpolation_drop {n m : ℕ} {q : Cell → ℝ}
    (hq : IsCrossingPotential (leftFace m) (rightFace m) q)
    (hy : ∀ u, Occupied m u → q (reflectY m u) = q u) (f : Cell → ℝ)
    {a : Cell × Cell} (ha : a ∈ edges n) {e : Cell × Cell} (he : e ∈ seamEdges n m a) :
    drop (gluePotential m (fun b => cornerInterpolate q (cornerData n f b))) e = 0 := by
  rcases a with ⟨b, c⟩
  rcases (mem_edges.mp ha).2.2 with rfl | rfl
  · apply drop_east_seam_glue ha he
    intro t ht
    rw [(cornerInterpolate_faces hq hy (cornerData n f b) ht).2.1,
      (cornerInterpolate_faces hq hy (cornerData n f (east b)) ht).1]
    rw [cornerData_eq (b := b) (i := (1, 0)) (i' := (0, 0)) (by simp [corner, east]) ha f,
      cornerData_eq (b := b) (i := (1, 1)) (i' := (0, 1)) (by simp [corner, east]) ha f]
  · apply drop_north_seam_glue ha he
    intro t ht
    rw [(cornerInterpolate_faces hq hy (cornerData n f b) ht).2.2.2,
      (cornerInterpolate_faces hq hy (cornerData n f (north b)) ht).2.2.1]
    rw [cornerData_eq (b := b) (i := (0, 1)) (i' := (0, 0)) (by simp [corner, north]) ha f,
      cornerData_eq (b := b) (i := (1, 1)) (i' := (1, 0)) (by simp [corner, north]) ha f]

/-- The lower crossing-resistance bound at two positive scales. -/
theorem crossingResistance_mul_div_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    crossingResistance n * crossingResistance m / 129600 ≤ crossingResistance (n + m) := by
  obtain ⟨f, _, hf, _, hfe, _⟩ :=
    exists_optimal_crossing (isCrossingPotential_leftIndicator hn) (crossingCapacity_pos hn)
  obtain ⟨q, hq, hqrange, hqy, _, hqe⟩ := exists_symmetric_cutoff hm
  let C := capacity (edges m) (leftFace m) (rightFace m)
  have hC : 0 ≤ C := (crossingCapacity_pos hm).le
  let F := gluePotential m (fun b => cornerInterpolate q (cornerData n f b))
  apply crossingResistance_ge_of_potential_gluing hn hm hfe
    (glueInterpolation_potential hf hq hqy) (fun b a => (144 * C) * starWeight n b a)
  · intro b hb
    change energy (interiorEdges n m b) F ≤ _
    dsimp only [F]
    rw [energy_interior_glue (mem_squares.mp hb)]
    calc
      _ ≤ 16 * C * ∑ i, (cornerData n f b i - f b) ^ 2 := by
        simpa only [hqe] using cornerInterpolate_energy_le m hqrange (cornerData n f b) (f b)
      _ ≤ 16 * C * ∑ i : CornerIndex, 9 * energy (starEdges n (corner b i)) f :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          cornerData_sq_le (mem_squares.mp hb) f i) (by positivity)
      _ = _ := by
        rw [← Finset.mul_sum, ← mul_assoc, sum_starEnergy, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
  · intro a ha e he
    exact glueInterpolation_drop hq hqy f ha he
  · intro a _
    rw [← Finset.mul_sum]
    calc
      _ ≤ (144 * C) * 16 :=
        mul_le_mul_of_nonneg_left (sum_starWeight_le n a) (by positivity)
      _ ≤ _ := by
        change 144 * C * 16 ≤ 129600 / C⁻¹
        rw [div_inv_eq_mul]
        nlinarith


private noncomputable def notch (b c : Cell) : ℝ := if c = b then 0 else 1

private theorem notch_range (b c : Cell) : 0 ≤ notch b c ∧ notch b c ≤ 1 := by
  by_cases h : c = b <;> simp [notch,h]

private theorem cornerData_notch_range (n : ℕ) (b c : Cell) (i : CornerIndex) :
    0 ≤ cornerData n (notch b) c i ∧ cornerData n (notch b) c i ≤ 1 := by
  classical
  by_cases hc : Occupied n c
  · rw [cornerData,dite_eq_left hc]
    obtain ⟨v,_,he⟩ := cornerValue_witness (notch b) (⟨c,corner_star hc i⟩ : ↥(star n (corner c i)))
    rw [he]
    exact notch_range _ _
  · unfold cornerData
    rw [dite_eq_right hc]
    exact notch_range _ _

private theorem cornerData_notch_center {n : ℕ} {b : Cell} (hb : Occupied n b) (i : CornerIndex) :
    cornerData n (notch b) b i = 0 := by
  classical
  rw [cornerData,dite_eq_left hb]
  let v : ↥(star n (corner b i)) := ⟨b,corner_star hb i⟩
  have hmem : notch b b ∈ componentValues (notch b) v :=
    Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.rfl⟩, rfl⟩
  have hmin : cornerValue (notch b) v ≤ notch b b := Finset.min'_le _ _ hmem
  have hp := (cornerData_notch_range n b b i).1
  rw [cornerData, dite_eq_left hb] at hp
  exact le_antisymm (by simpa [notch] using hmin) hp

private theorem mem_blockWindow_of_shared_corner {b c a : Cell} {i j : CornerIndex}
    (hb : corner b i = a) (hc : corner c j = a) : c ∈ blockWindow b := by
  have hx : b.1 + i.1.val = c.1 + j.1.val := congrArg Prod.fst (hb.trans hc.symm)
  have hy : b.2 + i.2.val = c.2 + j.2.val := congrArg Prod.snd (hb.trans hc.symm)
  have hi₁ := i.1.isLt
  have hi₂ := i.2.isLt
  have hj₁ := j.1.isLt
  have hj₂ := j.2.isLt
  apply Finset.mem_product.mpr
  rw [Finset.mem_Icc,Finset.mem_Icc]
  omega

private theorem cornerData_notch_support {n : ℕ} {b c : Cell} (hb : Occupied n b)
    {i : CornerIndex} (h : cornerData n (notch b) c i ≠ 1) :
    c ∈ blockWindow b ∧ ∃ w : (finiteGraph n).Walk b c, w.length ≤ 3 := by
  classical
  have hc : Occupied n c := by
    by_contra hneg
    rw [cornerData,dite_eq_right hneg] at h
    have hcne : c ≠ b := fun he => hneg (he.symm ▸ hb)
    simp [notch,hcne] at h
  rw [cornerData,dite_eq_left hc] at h
  let u : ↥(star n (corner c i)) := ⟨c,corner_star hc i⟩
  obtain ⟨v,hr,he⟩ := cornerValue_witness (notch b) u
  change cornerValue (notch b) u ≠ 1 at h
  rw [he] at h
  have hvb : v.val = b := by by_contra hh; simp [notch,hh] at h
  obtain ⟨q,hq⟩ := hr.symm.exists_isPath
  have hlen := hq.length_lt.trans_le (star_card n (corner c i))
  let G : starGraph n (corner c i) →g finiteGraph n :=
    ⟨Subtype.val, fun {_ _} he => he⟩
  have hwin : c ∈ blockWindow b := by
    rw [← hvb]
    exact mem_blockWindow_of_shared_corner (cornerOfStar_spec v) (i := cornerOfStar v)
      (j := i) rfl
  refine ⟨hwin,?_⟩
  let hmap : (finiteGraph n).Walk v.val c := q.map G
  refine ⟨hmap.copy hvb rfl, ?_⟩
  rw [SimpleGraph.Walk.length_copy]
  change (q.map G).length ≤ 3
  rw [SimpleGraph.Walk.length_map]
  omega

/-- A cutoff equal to one throughout a chosen block. Its support is
confined to blocks connected to the chosen block around a shared corner. -/
theorem exists_block_cutoff {n m : ℕ} (hm : 0 < m) {b : Cell} (hb : Occupied n b) :
    ∃ F : Cell → ℝ,
      (∀ u, 0 ≤ F u ∧ F u ≤ 1) ∧
      (∀ u, block m u = b → F u = 1) ∧
      (∀ u, F u ≠ 0 → block m u ∈ blockWindow b ∧
        ∃ w : (finiteGraph n).Walk b (block m u), w.length ≤ 3) ∧
      energy (edges (n+m)) F ≤ 576 / crossingResistance m := by
  obtain ⟨q,hq,hqr,hqy,_,hqe⟩ := exists_symmetric_cutoff hm
  let C := capacity (edges m) (leftFace m) (rightFace m)
  have hC : 0 ≤ C := (crossingCapacity_pos hm).le
  let g := gluePotential m (fun c => cornerInterpolate q (cornerData n (notch b) c))
  let F := fun u => 1 - g u
  have hinactive (c : Cell) (hc : c ∉ blockWindow b) :
      cornerData n (notch b) c = fun _ => 1 := by
    funext i
    by_contra hi
    exact hc (cornerData_notch_support hb hi).1
  have husupport (u : Cell) (hu : F u ≠ 0) :
      ∃ i, cornerData n (notch b) (block m u) i ≠ 1 := by
    by_contra! h
    have heq : cornerData n (notch b) (block m u) = fun _ => 1 := funext h
    apply hu
    change 1 - cornerInterpolate q (cornerData n (notch b) (block m u)) (offset m u) = 0
    rw [heq,cornerInterpolate_const,sub_self]
  refine ⟨F,?_,?_,fun u hu => ?_,?_⟩
  · intro u
    have h := cornerInterpolate_range hqr (cornerData_notch_range n b (block m u)) (offset m u)
    exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
  · intro u hu
    have heq : cornerData n (notch b) b = fun _ => 0 := funext (cornerData_notch_center hb)
    change 1 - cornerInterpolate q (cornerData n (notch b) (block m u)) (offset m u) = 1
    rw [hu,heq,cornerInterpolate_const,sub_zero]
  · obtain ⟨i,hi⟩ := husupport u hu
    exact cornerData_notch_support hb hi
  · change energy (edges (n+m)) (fun u => 1 - g u) ≤ _
    rw [energy_complement]
    have hzero (a : Cell × Cell) (ha : a ∈ edges n) :
        (∑ e ∈ seamEdges n m a, drop g e ^ 2) = 0 :=
      Finset.sum_eq_zero fun e he => by
        rw [glueInterpolation_drop hq hqy (notch b) ha he,zero_pow (by decide : 2 ≠ 0)]
    rw [energy, sum_edges_split n m, Finset.sum_eq_zero hzero, add_zero]
    have hlocal (c : Cell) (hc : c ∈ squares n) :
        energy (interiorEdges n m c) g ≤ if c ∈ blockWindow b then 64 * C else 0 := by
      rw [energy_interior_glue (mem_squares.mp hc)]
      by_cases hw : c ∈ blockWindow b
      · rw [ite_eq_left hw]
        have he := cornerInterpolate_energy_le m hqr (cornerData n (notch b) c) 1
        rw [hqe] at he
        apply he.trans
        have hsum : (∑ i : CornerIndex, (cornerData n (notch b) c i - 1)^2) ≤ 4 := by
          calc
            _ ≤ ∑ _i : CornerIndex, (1 : ℝ) := by
              apply Finset.sum_le_sum
              intro i _
              obtain ⟨hl,hh⟩ := cornerData_notch_range n b c i
              nlinarith [mul_nonneg hl (sub_nonneg.mpr hh)]
            _ = _ := by simp
        have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 16 * C by positivity)
        linarith
      · rw [ite_eq_right hw,hinactive c hw]
        have heq : cornerInterpolate q (fun _ => 1) = fun _ => 1 :=
          funext (cornerInterpolate_const q 1)
        simp [heq,energy,drop]
    calc
      _ ≤ ∑ c ∈ squares n, if c ∈ blockWindow b then 64 * C else 0 := Finset.sum_le_sum hlocal
      _ = ∑ _c ∈ (squares n).filter (· ∈ blockWindow b), 64 * C := by rw [Finset.sum_filter]
      _ ≤ ∑ _c ∈ blockWindow b, 64 * C := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hc => (Finset.mem_filter.mp hc).2)
          (fun _ _ _ => by positivity)
      _ ≤ _ := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        have hcard : ((blockWindow b).card : ℝ) ≤ 9 := by exact_mod_cast blockWindow_card b
        change ((blockWindow b).card : ℝ) * (64 * C) ≤ 576 / C⁻¹
        rw [div_inv_eq_mul]
        nlinarith [mul_nonneg hC (sub_nonneg.mpr hcard)]

end WeakMono.Carpet
