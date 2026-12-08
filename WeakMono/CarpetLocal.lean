import WeakMono.Carpet

/-!
# Local carpet profiles

Symmetries of a finite carpet allow its equilibrium voltage to be used on
parallel seams with the same boundary values.
-/

open scoped BigOperators

namespace WeakMono.Carpet

/-- Reflection in the vertical midline of the level-`n` square. -/
def reflectX (n : ℕ) (v : ℕ × ℕ) : ℕ × ℕ := (3 ^ n - 1 - v.1, v.2)

/-- Reflection in the horizontal midline of the level-`n` square. -/
def reflectY (n : ℕ) (v : ℕ × ℕ) : ℕ × ℕ := (reflectX n v.swap).swap

private theorem reflected_coord {a b k : ℕ} (hk : 0 < k) (ha : a < b * k) :
    b * k - 1 - a = (b - 1 - a / k) * k + (k - 1 - a % k) := by
  have hdiv : a / k < b := (Nat.div_lt_iff_lt_mul hk).2 ha
  have hmod := Nat.mod_lt a hk
  have hsplit := Nat.mod_add_div' a k
  have heq : b - 1 - a / k + a / k + 1 = b := by omega
  have hmul := congrArg (· * k) heq
  simp only [Nat.add_mul, Nat.one_mul] at hmul
  omega

private theorem reflected_digit {a n k : ℕ} (ha : a < 3 ^ n) (hk : k < n) :
    (3 ^ n - 1 - a) / 3 ^ k % 3 = 2 - a / 3 ^ k % 3 := by
  let b := 3 ^ (n - k)
  let d := 3 ^ k
  have hd : 0 < d := by dsimp [d]; positivity
  have hn : n - k + k = n := by omega
  have hp : b * d = 3 ^ n := by dsimp [b, d]; rw [← pow_add, hn]
  have ha' : a < b * d := hp ▸ ha
  change (3 ^ n - 1 - a) / d % 3 = 2 - a / d % 3
  rw [← hp, reflected_coord hd ha']
  rw [Nat.mul_comm (b - 1 - a / d), Nat.mul_add_div hd,
    Nat.div_eq_of_lt (by omega : d - 1 - a % d < d), Nat.add_zero]
  have hdiv : a / d < b := (Nat.div_lt_iff_lt_mul hd).2 ha'
  have hb : b = 3 ^ (n - k - 1) * 3 := by
    have hh : n - k - 1 + 1 = n - k := by omega
    dsimp [b]
    rw [← pow_succ, hh]
  rw [hb] at hdiv ⊢
  rw [reflected_coord (by decide : 0 < 3) hdiv, Nat.mul_add_mod_self_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem occupied_reflectX {n : ℕ} {u : ℕ × ℕ} (hu : Occupied n u) :
    Occupied n (reflectX n u) := by
  refine ⟨?_, hu.2.1, ?_⟩
  · have hp : 0 < (3 : ℕ) ^ n := by positivity
    change 3 ^ n - 1 - u.1 < 3 ^ n
    omega
  · intro k hk
    rcases hu.2.2 k hk with hx | hy
    · left
      change (3 ^ n - 1 - u.1) / 3 ^ k % 3 ≠ 1
      rw [reflected_digit hu.1 hk]
      omega
    · exact Or.inr hy

@[simp] theorem reflectX_reflectX {n : ℕ} {u : ℕ × ℕ} (hu : u.1 < 3 ^ n) :
    reflectX n (reflectX n u) = u := by
  apply Prod.ext
  · change 3 ^ n - 1 - (3 ^ n - 1 - u.1) = u.1
    omega
  · rfl

theorem occupied_reflectY {n : ℕ} {u : ℕ × ℕ} (hu : Occupied n u) :
    Occupied n (reflectY n u) :=
  occupied_swap.mpr (occupied_reflectX (occupied_swap.mpr hu))

private theorem reflectX_north (n : ℕ) (u : ℕ × ℕ) :
    reflectX n (north u) = north (reflectX n u) := rfl

private theorem east_reflectX_east {n : ℕ} {u : ℕ × ℕ} (hu : u.1 + 1 < 3 ^ n) :
    east (reflectX n (east u)) = reflectX n u := by
  apply Prod.ext
  · change 3 ^ n - 1 - (u.1 + 1) + 1 = 3 ^ n - 1 - u.1
    omega
  · rfl

/-- Reflect an oriented edge, reversing horizontal edges to keep the positive orientation. -/
def reflectXEdge (n : ℕ) (e : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  if e.1.1 = e.2.1 then (reflectX n e.1, reflectX n e.2)
  else (reflectX n e.2, reflectX n e.1)

theorem reflectXEdge_mem {n : ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)} (he : e ∈ edges n) :
    reflectXEdge n e ∈ edges n := by
  rcases e with ⟨u, v⟩
  obtain ⟨hu, hv, hstep⟩ := mem_edges.mp he
  rcases hstep with rfl | rfl
  · have hne : u.1 ≠ (east u).1 := by simp [east]
    rw [reflectXEdge, ite_eq_right hne]
    exact mem_edges.mpr ⟨occupied_reflectX hv, occupied_reflectX hu,
      Or.inl (east_reflectX_east hv.1).symm⟩
  · have hsame : u.1 = (north u).1 := rfl
    rw [reflectXEdge, ite_eq_left hsame]
    exact mem_edges.mpr ⟨occupied_reflectX hu, occupied_reflectX hv, Or.inr (reflectX_north n u)⟩

theorem reflectXEdge_involutive {n : ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)} (he : e ∈ edges n) :
    reflectXEdge n (reflectXEdge n e) = e := by
  rcases e with ⟨u, v⟩
  obtain ⟨hu, hv, hstep⟩ := mem_edges.mp he
  rcases hstep with rfl | rfl
  · have hne : u.1 ≠ (east u).1 := by simp [east]
    have hre : reflectXEdge n (u, east u) = (reflectX n (east u), reflectX n u) := by
      exact ite_eq_right hne
    rw [hre]
    have hne' : (reflectX n (east u)).1 ≠ (reflectX n u).1 := by
      have hh := hv.1
      change 3 ^ n - 1 - (u.1 + 1) ≠ 3 ^ n - 1 - u.1
      change u.1 + 1 < 3 ^ n at hh
      omega
    rw [reflectXEdge, ite_eq_right hne', reflectX_reflectX hu.1, reflectX_reflectX hv.1]
  · have hs : u.1 = (north u).1 := rfl
    have hs' : (reflectX n u).1 = (reflectX n (north u)).1 := rfl
    have hre : reflectXEdge n (u, north u) = (reflectX n u, reflectX n (north u)) := by
      exact ite_eq_left hs
    rw [hre, reflectXEdge, ite_eq_left hs',
      reflectX_reflectX hu.1, reflectX_reflectX hv.1]

theorem sum_reflectXEdge {A : Type*} [AddCommMonoid A] (n : ℕ)
    (F : ((ℕ × ℕ) × (ℕ × ℕ)) → A) :
    (∑ e ∈ edges n, F (reflectXEdge n e)) = ∑ e ∈ edges n, F e := by
  refine Finset.sum_bij (fun e _ => reflectXEdge n e) (fun _ he => reflectXEdge_mem he) ?_ ?_ ?_
  · intro a ha b hb h
    simpa only [reflectXEdge_involutive ha, reflectXEdge_involutive hb] using congrArg (reflectXEdge n) h
  · intro a ha
    exact ⟨reflectXEdge n a, reflectXEdge_mem ha, reflectXEdge_involutive ha⟩
  · exact fun _ _ => rfl

theorem energy_reflectX (n : ℕ) (f : (ℕ × ℕ) → ℝ) :
    energy (edges n) (f ∘ reflectX n) = energy (edges n) f := by
  unfold energy
  rw [← sum_reflectXEdge n (fun e => drop f e ^ 2)]
  apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ _
  by_cases h : u.1 = v.1
  · rw [reflectXEdge, ite_eq_left h]
    rfl
  · rw [reflectXEdge, ite_eq_right h]
    simp only [drop, Function.comp_apply]
    ring

theorem sum_swapEdges {A : Type*} [AddCommMonoid A] (n : ℕ)
    (F : ((ℕ × ℕ) × (ℕ × ℕ)) → A) :
    (∑ e ∈ edges n, F (e.1.swap, e.2.swap)) = ∑ e ∈ edges n, F e := by
  refine Finset.sum_bij (fun e _ => (e.1.swap, e.2.swap))
    (fun _ he => mem_edges_swap.mpr he) ?_ ?_ ?_
  · rintro ⟨u,v⟩ _ ⟨u',v'⟩ _ h
    exact Prod.ext (congrArg (fun e => e.1.swap) h) (congrArg (fun e => e.2.swap) h)
  · intro e he
    exact ⟨(e.1.swap, e.2.swap), mem_edges_swap.mpr he, rfl⟩
  · exact fun _ _ => rfl

theorem energy_swap (n : ℕ) (f : (ℕ × ℕ) → ℝ) :
    energy (edges n) (f ∘ Prod.swap) = energy (edges n) f :=
  sum_swapEdges n (fun e => drop f e ^ 2)

theorem energy_reflectY (n : ℕ) (f : (ℕ × ℕ) → ℝ) :
    energy (edges n) (f ∘ reflectY n) = energy (edges n) f := by
  change energy (edges n) (((f ∘ Prod.swap) ∘ reflectX n) ∘ Prod.swap) = _
  rw [energy_swap, energy_reflectX, energy_swap]

@[simp] theorem reflectY_reflectY {n : ℕ} {u : ℕ × ℕ} (hu : u.2 < 3 ^ n) :
    reflectY n (reflectY n u) = u :=
  congrArg Prod.swap (reflectX_reflectX (u := u.swap) hu)

theorem reflectX_reflectY (n : ℕ) (u : ℕ × ℕ) :
    reflectX n (reflectY n u) = reflectY n (reflectX n u) := rfl

section Energy

variable {V : Type*}

theorem energy_complement (s : Finset (V × V)) (f : V → ℝ) :
    energy s (fun v => 1 - f v) = energy s f := by
  unfold energy
  apply Finset.sum_congr rfl
  intro e _
  unfold drop
  ring

theorem energy_average_le (s : Finset (V × V)) (f g : V → ℝ) :
    energy s (fun v => (f v + g v) / 2) ≤ (energy s f + energy s g) / 2 := by
  unfold energy
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_le_sum
  intro e _
  unfold drop
  nlinarith [sq_nonneg ((f e.1 - f e.2) - (g e.1 - g e.2))]

noncomputable def clip01 (x : ℝ) : ℝ := min (max x 0) 1

theorem abs_clip01_sub (x y : ℝ) : |clip01 x - clip01 y| ≤ |x - y| := by
  have h₁ := abs_min_sub_min_le_max (max x 0) 1 (max y 0) 1
  have h₂ := abs_max_sub_max_le_abs x y 0
  simp only [sub_self, abs_zero, max_eq_left (abs_nonneg (max x 0 - max y 0 : ℝ))] at h₁
  exact h₁.trans h₂

theorem energy_clip01_le (s : Finset (V × V)) (f : V → ℝ) :
    energy s (clip01 ∘ f) ≤ energy s f := by
  unfold energy
  apply Finset.sum_le_sum
  intro e _
  exact sq_le_sq.mpr (abs_clip01_sub (f e.1) (f e.2))

end Energy

private theorem reflectX_left {n : ℕ} {u : ℕ × ℕ} (hu : u ∈ leftFace n) :
    reflectX n u ∈ rightFace n := by
  exact ⟨occupied_reflectX hu.1, by simp [reflectX, hu.2]⟩

private theorem reflectX_right {n : ℕ} {u : ℕ × ℕ} (hu : u ∈ rightFace n) :
    reflectX n u ∈ leftFace n := by
  exact ⟨occupied_reflectX hu.1, by simp [reflectX, hu.2]⟩

private theorem reflectY_faces {n : ℕ} {u : ℕ × ℕ} {x : ℕ}
    (hu : Occupied n u ∧ u.1 = x) : Occupied n (reflectY n u) ∧ (reflectY n u).1 = x :=
  ⟨occupied_reflectY hu.1, hu.2⟩

/-- A bounded equilibrium cutoff, invariant under horizontal reflection
and transformed into its complement under vertical reflection. -/
theorem exists_symmetric_cutoff {n : ℕ} (hn : 0 < n) :
    ∃ q : (ℕ × ℕ) → ℝ,
      IsCrossingPotential (leftFace n) (rightFace n) q ∧
      (∀ u, 0 ≤ q u ∧ q u ≤ 1) ∧
      (∀ u, Occupied n u → q (reflectY n u) = q u) ∧
      (∀ u, Occupied n u → q (reflectX n u) = 1 - q u) ∧
      energy (edges n) q = capacity (edges n) (leftFace n) (rightFace n) := by
  obtain ⟨f, _, hf, _, he, _⟩ :=
    exists_optimal_crossing (isCrossingPotential_leftIndicator hn) (crossingCapacity_pos hn)
  let g := clip01 ∘ f
  let h := fun u => (g u + g (reflectY n u)) / 2
  let q := fun u => (h u + (1 - h (reflectX n u))) / 2
  have hg : IsCrossingPotential (leftFace n) (rightFace n) g := by
    constructor
    · intro u hu
      simp [g, clip01, hf.1 u hu]
    · intro u hu
      simp [g, clip01, hf.2 u hu]
  have hh : IsCrossingPotential (leftFace n) (rightFace n) h := by
    constructor
    · intro u hu
      simp [h, hg.1 u hu, hg.1 _ (reflectY_faces hu)]
    · intro u hu
      simp [h, hg.2 u hu, hg.2 _ (reflectY_faces hu)]
  have hq : IsCrossingPotential (leftFace n) (rightFace n) q := by
    constructor
    · intro u hu
      simp [q, hh.1 u hu, hh.2 _ (reflectX_left hu)]
    · intro u hu
      simp [q, hh.2 u hu, hh.1 _ (reflectX_right hu)]
  have hgmem (u) : 0 ≤ g u ∧ g u ≤ 1 := by
    exact ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have hhmem (u) : 0 ≤ h u ∧ h u ≤ 1 := by
    obtain ⟨ha, hb⟩ := hgmem u
    obtain ⟨hc, hd⟩ := hgmem (reflectY n u)
    change 0 ≤ (g u + g (reflectY n u)) / 2 ∧ (g u + g (reflectY n u)) / 2 ≤ 1
    constructor <;> linarith
  have hhy (u) (hu : Occupied n u) : h (reflectY n u) = h u := by
    simp [h, reflectY_reflectY hu.2.1, add_comm]
  have hge : energy (edges n) g ≤ energy (edges n) f := energy_clip01_le _ _
  have hhe : energy (edges n) h ≤ energy (edges n) g := by
    have hh' := energy_average_le (edges n) g (g ∘ reflectY n)
    rw [energy_reflectY] at hh'
    have hhalf : (energy (edges n) g + energy (edges n) g) / 2 = energy (edges n) g := by ring
    rwa [hhalf] at hh'
  have hqe : energy (edges n) q ≤ energy (edges n) h := by
    have hq' := energy_average_le (edges n) h (fun u => 1 - (h ∘ reflectX n) u)
    rw [energy_complement, energy_reflectX] at hq'
    have hhalf : (energy (edges n) h + energy (edges n) h) / 2 = energy (edges n) h := by ring
    rwa [hhalf] at hq'
  refine ⟨q, hq, ?_, ?_, ?_, le_antisymm ?_ (capacity_le_energy hq)⟩
  · intro u
    obtain ⟨ha, hb⟩ := hhmem u
    obtain ⟨hc, hd⟩ := hhmem (reflectX n u)
    change 0 ≤ (h u + (1 - h (reflectX n u))) / 2 ∧
      (h u + (1 - h (reflectX n u))) / 2 ≤ 1
    constructor <;> linarith
  · intro u hu
    simp only [q, hhy u hu, reflectX_reflectY, hhy _ (occupied_reflectX hu)]
  · intro u hu
    simp only [q, reflectX_reflectX hu.1]
    ring
  · exact hqe.trans (hhe.trans (hge.trans_eq he))

/-- An interpolation coordinate and its complementary weight. -/
noncomputable def cornerWeight (q : (ℕ × ℕ) → ℝ) (i : Fin 2) (u : ℕ × ℕ) : ℝ :=
  if i = 0 then q u else 1 - q u

/-- The four corner values interpolated using the two rotated equilibrium cutoffs. -/
noncomputable def cornerInterpolate (q : (ℕ × ℕ) → ℝ) (c : Fin 2 × Fin 2 → ℝ)
    (u : ℕ × ℕ) : ℝ :=
  ∑ i : Fin 2 × Fin 2, c i * (cornerWeight q i.1 u * cornerWeight q i.2 u.swap)

private theorem energy_mul_le {V : Type*} (s : Finset (V × V)) {f g : V → ℝ}
    (hf : ∀ u, 0 ≤ f u ∧ f u ≤ 1) (hg : ∀ u, 0 ≤ g u ∧ g u ≤ 1) :
    energy s (fun u => f u * g u) ≤ 2 * (energy s f + energy s g) := by
  unfold energy
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  let a := f e.1 * (g e.1 - g e.2)
  let b := g e.2 * (f e.1 - f e.2)
  have he : f e.1 * g e.1 - f e.2 * g e.2 = a + b := by dsimp [a, b]; ring
  change (f e.1 * g e.1 - f e.2 * g e.2) ^ 2 ≤
    2 * ((f e.1 - f e.2) ^ 2 + (g e.1 - g e.2) ^ 2)
  rw [he]
  have hfa : f e.1 ^ 2 ≤ 1 := by
    obtain ⟨hl, hh⟩ := hf e.1
    nlinarith [mul_nonneg hl (sub_nonneg.mpr hh)]
  have hgb : g e.2 ^ 2 ≤ 1 := by
    obtain ⟨hl, hh⟩ := hg e.2
    nlinarith [mul_nonneg hl (sub_nonneg.mpr hh)]
  have ha : a ^ 2 ≤ (g e.1 - g e.2) ^ 2 := by
    dsimp [a]
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_right hfa (sq_nonneg (g e.1 - g e.2))
  have hb : b ^ 2 ≤ (f e.1 - f e.2) ^ 2 := by
    dsimp [b]
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_right hgb (sq_nonneg (f e.1 - f e.2))
  nlinarith [sq_nonneg (a - b)]

private theorem cornerWeight_range {q : (ℕ × ℕ) → ℝ}
    (hq : ∀ u, 0 ≤ q u ∧ q u ≤ 1) (i : Fin 2) (u : ℕ × ℕ) :
    0 ≤ cornerWeight q i u ∧ cornerWeight q i u ≤ 1 := by
  by_cases hi : i = 0
  · simpa [cornerWeight, hi] using hq u
  · simpa [cornerWeight, hi, sub_nonneg, sub_le_self_iff] using And.intro (hq u).2 (hq u).1

private theorem energy_cornerWeight (n : ℕ) (q : (ℕ × ℕ) → ℝ) (i : Fin 2) :
    energy (edges n) (cornerWeight q i) = energy (edges n) q := by
  by_cases hi : i = 0
  · have h : cornerWeight q i = q := funext fun u => ite_eq_left hi
    rw [h]
  · have h : cornerWeight q i = (fun u => 1 - q u) := funext fun _ => ite_eq_right hi
    rw [h, energy_complement]

private theorem sum_cornerWeights (q : (ℕ × ℕ) → ℝ) (u : ℕ × ℕ) :
    ∑ i : Fin 2 × Fin 2, cornerWeight q i.1 u * cornerWeight q i.2 u.swap = 1 := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, cornerWeight]
  ring

theorem cornerInterpolate_const (q : (ℕ × ℕ) → ℝ) (c : ℝ) (u : ℕ × ℕ) :
    cornerInterpolate q (fun _ => c) u = c := by
  unfold cornerInterpolate
  rw [← Finset.mul_sum, sum_cornerWeights, mul_one]

theorem cornerInterpolate_range {q : (ℕ × ℕ) → ℝ} (hq : ∀ u, 0 ≤ q u ∧ q u ≤ 1)
    {c : Fin 2 × Fin 2 → ℝ} (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) (u : ℕ × ℕ) :
    0 ≤ cornerInterpolate q c u ∧ cornerInterpolate q c u ≤ 1 := by
  have hw (i : Fin 2 × Fin 2) :
      0 ≤ cornerWeight q i.1 u * cornerWeight q i.2 u.swap :=
    mul_nonneg (cornerWeight_range hq i.1 u).1 (cornerWeight_range hq i.2 u.swap).1
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i).1 (hw i)
  · unfold cornerInterpolate
    rw [← sum_cornerWeights q u]
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (hw i) (hc i).2

/-- A local energy bound for the interpolated coarse corner values, measured
relative to any constant such as the coarse value of the block. -/
theorem cornerInterpolate_energy_le (n : ℕ) {q : (ℕ × ℕ) → ℝ}
    (hq : ∀ u, 0 ≤ q u ∧ q u ≤ 1) (c : Fin 2 × Fin 2 → ℝ) (base : ℝ) :
    energy (edges n) (cornerInterpolate q c) ≤
      16 * energy (edges n) q * ∑ i, (c i - base) ^ 2 := by
  let w := fun (i : Fin 2 × Fin 2) u => cornerWeight q i.1 u * cornerWeight q i.2 u.swap
  have hw (i) : energy (edges n) (w i) ≤ 4 * energy (edges n) q := by
    have h := energy_mul_le (edges n) (cornerWeight_range hq i.1)
      (fun u => cornerWeight_range hq i.2 u.swap)
    change energy (edges n) (w i) ≤ _ at h
    change energy (edges n) (w i) ≤ 2 * (energy (edges n) (cornerWeight q i.1) +
      energy (edges n) (cornerWeight q i.2 ∘ Prod.swap)) at h
    rw [energy_swap, energy_cornerWeight, energy_cornerWeight] at h
    linarith
  have hrepr (u) : cornerInterpolate q c u = (∑ i, (c i - base) * w i u) + base := by
    unfold cornerInterpolate
    simp only [w, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_cornerWeights, mul_one]
    ring
  have hdrop (e : (ℕ × ℕ) × (ℕ × ℕ)) :
      drop (cornerInterpolate q c) e = ∑ i, (c i - base) * drop (w i) e := by
    unfold drop
    rw [hrepr, hrepr]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  calc
    _ = currentEnergy (edges n) (fun e => ∑ i : Fin 2 × Fin 2, (c i - base) * drop (w i) e) := by
      simp only [energy, currentEnergy, hdrop]
    _ ≤ (4 : ℝ) * ∑ i, (c i - base) ^ 2 * energy (edges n) (w i) := by
      simpa [currentEnergy, energy] using
        currentEnergy_superposition (edges n) Finset.univ (fun i => c i - base)
          (fun i e => drop (w i) e)
    _ ≤ 4 * ∑ i, (c i - base) ^ 2 * (4 * energy (edges n) q) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hw i) (sq_nonneg _)) (by norm_num)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- Values of the interpolant at the four faces. The tangential weight is
the same at each pair of opposite faces. -/
theorem cornerInterpolate_faces {n : ℕ} {q : (ℕ × ℕ) → ℝ}
    (hq : IsCrossingPotential (leftFace n) (rightFace n) q)
    (hy : ∀ u, Occupied n u → q (reflectY n u) = q u)
    (c : Fin 2 × Fin 2 → ℝ) {t : ℕ} (ht : t < 3 ^ n) :
    let a := 3 ^ n - 1
    let s := q (t, 0)
    cornerInterpolate q c (0, t) = c (0, 0) * s + c (0, 1) * (1 - s) ∧
    cornerInterpolate q c (a, t) = c (1, 0) * s + c (1, 1) * (1 - s) ∧
    cornerInterpolate q c (t, 0) = c (0, 0) * s + c (1, 0) * (1 - s) ∧
    cornerInterpolate q c (t, a) = c (0, 1) * s + c (1, 1) * (1 - s) := by
  have hleft := hq.1 (0,t) ⟨occupied_left ht, rfl⟩
  have hright := hq.2 (3 ^ n - 1,t) ⟨occupied_right ht, rfl⟩
  have htop : q (t, 3 ^ n - 1) = q (t, 0) := by
    simpa [reflectY, reflectX] using hy (t, 0) (occupied_bottom ht)
  simp [cornerInterpolate, Fintype.sum_prod_type, Fin.sum_univ_two, cornerWeight,
    hleft, hright, htop]

end WeakMono.Carpet
