import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite networks for the square-centre Sierpiński carpet

Edges are oriented once, from left to right or from bottom to top. Energy sums
over this orientation, with unit conductance. Boundary data wire each of the
two vertical faces to a constant potential.
-/

open scoped BigOperators InnerProductSpace

namespace WeakMono.Carpet

section FiniteNetwork

variable {V : Type*}

/-- The oriented potential difference across an edge. -/
def drop (f : V → ℝ) (e : V × V) : ℝ := f e.1 - f e.2

/-- Dirichlet energy of a potential on a finite unit-conductance network. -/
def energy (edges : Finset (V × V)) (f : V → ℝ) : ℝ :=
  ∑ e ∈ edges, drop f e ^ 2

/-- Thomson energy of a current on the same oriented edges. -/
def currentEnergy (edges : Finset (V × V)) (j : V × V → ℝ) : ℝ :=
  ∑ e ∈ edges, j e ^ 2

/-- The electrode potentials are one on the left and zero on the right. -/
def IsCrossingPotential (left right : Set V) (f : V → ℝ) : Prop :=
  (∀ v ∈ left, f v = 1) ∧ ∀ v ∈ right, f v = 0

/-- The current does unit work against every potential with the electrode values. -/
def IsCrossingCurrent (edges : Finset (V × V)) (left right : Set V)
    (j : V × V → ℝ) : Prop :=
  ∀ f, IsCrossingPotential left right f → ∑ e ∈ edges, j e * drop f e = 1

noncomputable def capacity (edges : Finset (V × V)) (left right : Set V) : ℝ :=
  sInf {c | ∃ f, IsCrossingPotential left right f ∧ c = energy edges f}

noncomputable def resistance (edges : Finset (V × V)) (left right : Set V) : ℝ :=
  (capacity edges left right)⁻¹

theorem energy_nonneg (edges : Finset (V × V)) (f : V → ℝ) :
    0 ≤ energy edges f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem currentEnergy_nonneg (edges : Finset (V × V)) (j : V × V → ℝ) :
    0 ≤ currentEnergy edges j :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem capacity_le_energy {edges : Finset (V × V)} {left right : Set V}
    {f : V → ℝ} (hf : IsCrossingPotential left right f) :
    capacity edges left right ≤ energy edges f := by
  unfold capacity
  apply csInf_le
  · exact ⟨0, by rintro c ⟨g, _, rfl⟩; exact energy_nonneg edges g⟩
  · exact ⟨f, hf, rfl⟩

theorem one_le_currentEnergy_mul_energy {edges : Finset (V × V)} {left right : Set V}
    {j : V × V → ℝ} (hj : IsCrossingCurrent edges left right j)
    {f : V → ℝ} (hf : IsCrossingPotential left right f) :
    1 ≤ currentEnergy edges j * energy edges f := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq edges j (drop f)
  rw [hj f hf, one_pow] at h
  exact h

theorem currentEnergy_inv_le_capacity {edges : Finset (V × V)} {left right : Set V}
    {j : V × V → ℝ} (hj : IsCrossingCurrent edges left right j)
    {f : V → ℝ} (hf : IsCrossingPotential left right f) :
    (currentEnergy edges j)⁻¹ ≤ capacity edges left right := by
  have h := one_le_currentEnergy_mul_energy hj hf
  have hjpos : 0 < currentEnergy edges j := by
    by_contra! hle
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hle (energy_nonneg edges f)]
  unfold capacity
  refine le_csInf ?_ ?_
  · exact ⟨energy edges f, f, hf, rfl⟩
  · rintro _ ⟨g, hg, rfl⟩
    rw [← one_div, div_le_iff₀ hjpos, mul_comm]
    exact one_le_currentEnergy_mul_energy hj hg

theorem capacity_pos {edges : Finset (V × V)} {left right : Set V}
    {j : V × V → ℝ} (hj : IsCrossingCurrent edges left right j)
    {f : V → ℝ} (hf : IsCrossingPotential left right f) :
    0 < capacity edges left right := by
  have := one_le_currentEnergy_mul_energy hj hf
  have hjpos : 0 < currentEnergy edges j := by
    by_contra! hle
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hle (energy_nonneg edges f)]
  exact (inv_pos.mpr hjpos).trans_le (currentEnergy_inv_le_capacity hj hf)

theorem resistance_le_currentEnergy {edges : Finset (V × V)} {left right : Set V}
    {j : V × V → ℝ} (hj : IsCrossingCurrent edges left right j)
    {f : V → ℝ} (hf : IsCrossingPotential left right f) :
    resistance edges left right ≤ currentEnergy edges j := by
  have hcap := capacity_pos hj hf
  have hjpos : 0 < currentEnergy edges j := by
    have := one_le_currentEnergy_mul_energy hj hf
    by_contra! hle
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hle (energy_nonneg edges f)]
  simpa [resistance] using
    (inv_anti₀ (inv_pos.mpr hjpos) (currentEnergy_inv_le_capacity hj hf))

theorem inv_energy_le_resistance {edges : Finset (V × V)} {left right : Set V}
    (hcap : 0 < capacity edges left right)
    {f : V → ℝ} (hf : IsCrossingPotential left right f) :
    (energy edges f)⁻¹ ≤ resistance edges left right :=
  inv_anti₀ hcap (capacity_le_energy hf)

/-- Route several face fluxes by superposing their currents. With at most
three branches, each of energy at most twice the crossing resistance, the
right-hand side is at most six times the sum of squared branch fluxes
times the crossing resistance. -/
theorem currentEnergy_superposition {I : Type*} (edges : Finset (V × V))
    (ports : Finset I) (flux : I → ℝ) (route : I → (V × V) → ℝ) :
    currentEnergy edges (fun e => ∑ i ∈ ports, flux i * route i e) ≤
      (ports.card : ℝ) * ∑ i ∈ ports, flux i ^ 2 * currentEnergy edges (route i) := by
  unfold currentEnergy
  calc
    _ ≤ ∑ e ∈ edges, (ports.card : ℝ) * ∑ i ∈ ports, (flux i * route i e) ^ 2 :=
      Finset.sum_le_sum fun e _ => by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq ports (fun _ => (1 : ℝ))
          (fun i => flux i * route i e)
    _ = _ := by
      simp only [← Finset.mul_sum, mul_pow]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

private def zeroOn (s : Set V) : Submodule ℝ (V → ℝ) where
  carrier := {f | ∀ v ∈ s, f v = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro f g hf hg v hv
    change f v + g v = 0
    rw [hf v hv, hg v hv, add_zero]
  smul_mem' := by
    intro c f hf v hv
    change c * f v = 0
    rw [hf v hv, mul_zero]

private noncomputable def edgeDrops (edges : Finset (V × V)) :
    (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (↥edges) where
  toFun f := WithLp.toLp 2 fun e => drop f e
  map_add' f g := by
    ext e
    change (f e.val.1 + g e.val.1) - (f e.val.2 + g e.val.2) = drop f e + drop g e
    unfold drop
    ring
  map_smul' c f := by
    ext e
    change c * f e.val.1 - c * f e.val.2 = c * drop f e
    unfold drop
    ring

private theorem inner_edgeDrops (edges : Finset (V × V)) (f g : V → ℝ) :
    ⟪edgeDrops edges f, edgeDrops edges g⟫_ℝ = ∑ e ∈ edges, drop f e * drop g e := by
  simpa [PiLp.inner_apply, edgeDrops, mul_comm] using
    (Finset.sum_coe_sort edges (fun e => drop f e * drop g e))

/-- Orthogonal projection onto the space of edge drops of zero-boundary
potentials produces a potential satisfying the discrete Dirichlet principle. -/
theorem exists_equilibrium_potential {edges : Finset (V × V)} {left right : Set V}
    {f₀ : V → ℝ} (hf₀ : IsCrossingPotential left right f₀) :
    ∃ u, IsCrossingPotential left right u ∧
      ∀ f, IsCrossingPotential left right f →
        (∑ e ∈ edges, drop u e * drop f e) = energy edges u := by
  let D := edgeDrops edges
  let S := (zeroOn (left ∪ right)).map D
  let p := S.orthogonalProjectionOnto (D f₀)
  obtain ⟨g, hg, hgp⟩ := Submodule.mem_map.mp p.property
  let u := f₀ - g
  have hu : IsCrossingPotential left right u := by
    constructor
    · intro v hv
      change f₀ v - g v = 1
      rw [hf₀.1 v hv, hg v (Or.inl hv), sub_zero]
    · intro v hv
      change f₀ v - g v = 0
      rw [hf₀.2 v hv, hg v (Or.inr hv), sub_zero]
  have hperp : D u ∈ Sᗮ := by
    change D (f₀ - g) ∈ Sᗮ
    rw [map_sub, hgp]
    exact S.sub_starProjection_mem_orthogonal (D f₀)
  refine ⟨u, hu, fun f hf => ?_⟩
  have hz : f - u ∈ zeroOn (left ∪ right) := by
    rintro v (hv | hv)
    · change f v - u v = 0
      rw [hf.1 v hv, hu.1 v hv, sub_self]
    · change f v - u v = 0
      rw [hf.2 v hv, hu.2 v hv, sub_self]
  have hin : D (f - u) ∈ S := Submodule.mem_map.mpr ⟨f - u, hz, rfl⟩
  have hinner := (Submodule.mem_orthogonal' S (D u)).mp hperp _ hin
  change ⟪edgeDrops edges u, edgeDrops edges (f - u)⟫_ℝ = 0 at hinner
  rw [inner_edgeDrops] at hinner
  have hsum : (∑ e ∈ edges, drop u e * drop (f - u) e) =
      (∑ e ∈ edges, drop u e * drop f e) - energy edges u := by
    rw [energy, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    change (u e.1 - u e.2) * ((f e.1 - u e.1) - (f e.2 - u e.2)) = _
    unfold drop
    ring
  rw [hsum] at hinner
  exact sub_eq_zero.mp hinner

/-- Both variational principles attain their extrema. The optimal current
is the equilibrium voltage drop divided by its Dirichlet energy. -/
theorem exists_optimal_crossing {edges : Finset (V × V)} {left right : Set V}
    {f₀ : V → ℝ} (hf₀ : IsCrossingPotential left right f₀)
    (hcap : 0 < capacity edges left right) :
    ∃ f j, IsCrossingPotential left right f ∧ IsCrossingCurrent edges left right j ∧
      energy edges f = capacity edges left right ∧
      currentEnergy edges j = resistance edges left right := by
  obtain ⟨u, hu, heq⟩ := exists_equilibrium_potential (edges := edges) hf₀
  have hp := hcap.trans_le (capacity_le_energy hu : capacity edges left right ≤ energy edges u)
  let c := energy edges u
  let j : V × V → ℝ := fun e => c⁻¹ * drop u e
  have hj : IsCrossingCurrent edges left right j := by
    intro f hf
    calc
      _ = c⁻¹ * ∑ e ∈ edges, drop u e * drop f e := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => mul_assoc _ _ _
      _ = 1 := by rw [heq f hf]; exact inv_mul_cancel₀ (ne_of_gt hp)
  have he : currentEnergy edges j = c⁻¹ := by
    calc
      _ = (c⁻¹) ^ 2 * c := by
        change (∑ e ∈ edges, (c⁻¹ * drop u e) ^ 2) = _
        simp [mul_pow, ← Finset.mul_sum, c, energy]
      _ = c⁻¹ := by
        rw [pow_two, mul_assoc, inv_mul_cancel₀ (ne_of_gt hp), mul_one]
  have hmin : c = capacity edges left right := by
    apply le_antisymm _ (capacity_le_energy hu)
    have h := currentEnergy_inv_le_capacity hj hf₀
    rwa [he, inv_inv] at h
  exact ⟨u, j, hu, hj, hmin, by rw [he, hmin, resistance]⟩

end FiniteNetwork

/-- A square is retained if its coordinates lie in the grid and no pair of
corresponding ternary digits is simultaneously one. -/
def Occupied (n : ℕ) (v : ℕ × ℕ) : Prop :=
  v.1 < 3 ^ n ∧ v.2 < 3 ^ n ∧
    ∀ k < n, v.1 / 3 ^ k % 3 ≠ 1 ∨ v.2 / 3 ^ k % 3 ≠ 1

/-- The coarse square containing a fine square. -/
def block (m : ℕ) (v : ℕ × ℕ) : ℕ × ℕ :=
  (v.1 / 3 ^ m, v.2 / 3 ^ m)

/-- The coordinates of a fine square within its coarse square. -/
def offset (m : ℕ) (v : ℕ × ℕ) : ℕ × ℕ :=
  (v.1 % 3 ^ m, v.2 % 3 ^ m)

/-- Reassemble a square from its block and coordinates within that block. -/
def join (m : ℕ) (b u : ℕ × ℕ) : ℕ × ℕ :=
  (b.1 * 3 ^ m + u.1, b.2 * 3 ^ m + u.2)

/-- Joining the rightmost coarse coordinate and the rightmost local coordinate. -/
theorem join_right_coordinate (n m : ℕ) :
    (3 ^ n - 1) * 3 ^ m + (3 ^ m - 1) = 3 ^ (n + m) - 1 := by
  have ha : 0 < (3 : ℕ) ^ n := by positivity
  have hb : 0 < (3 : ℕ) ^ m := by positivity
  have hmul := congrArg (· * (3 : ℕ) ^ m) (show (3 : ℕ) ^ n - 1 + 1 = 3 ^ n by omega)
  simp only [Nat.add_mul, Nat.one_mul] at hmul
  rw [pow_add]
  omega

theorem join_block_offset (m : ℕ) (v : ℕ × ℕ) :
    join m (block m v) (offset m v) = v := by
  apply Prod.ext
  · simpa [join, block, offset, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div v.1 (3 ^ m)
  · simpa [join, block, offset, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div v.2 (3 ^ m)

private theorem div_pow_add (a m k : ℕ) :
    a / 3 ^ (m + k) = a / 3 ^ m / 3 ^ k := by
  rw [pow_add, Nat.div_div_eq_div_mul]

private theorem mod_pow_digit (a : ℕ) {m k : ℕ} (hk : k < m) :
    (a % 3 ^ m) / 3 ^ k % 3 = a / 3 ^ k % 3 := by
  have hkm : k + 1 ≤ m := hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [pow_add, pow_succ, Nat.mul_assoc, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

/-- The ternary construction has an exact coarse-square/within-square split. -/
theorem occupied_iff_block_offset (n m : ℕ) (v : ℕ × ℕ) :
    Occupied (n + m) v ↔ Occupied n (block m v) ∧ Occupied m (offset m v) := by
  have hp : 0 < (3 : ℕ) ^ m := by positivity
  have bound (a : ℕ) : a / 3 ^ m < 3 ^ n ↔ a < 3 ^ (n + m) := by
    rw [Nat.div_lt_iff_lt_mul hp, pow_add]
  constructor
  · rintro ⟨hx, hy, hd⟩
    refine ⟨⟨(bound _).2 hx, (bound _).2 hy, ?_⟩,
      ⟨Nat.mod_lt _ hp, Nat.mod_lt _ hp, ?_⟩⟩
    · intro k hk
      have h := hd (m + k) (by omega)
      simpa only [block, div_pow_add] using h
    · intro k hk
      have h := hd k (by omega)
      simpa only [offset, mod_pow_digit _ hk] using h
  · rintro ⟨⟨hx, hy, hc⟩, _, _, hf⟩
    refine ⟨(bound _).1 hx, (bound _).1 hy, ?_⟩
    intro k hk
    by_cases hkm : k < m
    · simpa only [offset, mod_pow_digit _ hkm] using hf k hkm
    · have h := hc (k - m) (by omega)
      have heq : m + (k - m) = k := by omega
      simpa only [block, ← div_pow_add, heq] using h

theorem block_join {m : ℕ} (b u : ℕ × ℕ)
    (hx : u.1 < 3 ^ m) (hy : u.2 < 3 ^ m) :
    block m (join m b u) = b := by
  have hp : 0 < (3 : ℕ) ^ m := by positivity
  apply Prod.ext
  · change (b.1 * 3 ^ m + u.1) / 3 ^ m = b.1
    rw [Nat.mul_comm b.1, Nat.mul_add_div hp, Nat.div_eq_of_lt hx, Nat.add_zero]
  · change (b.2 * 3 ^ m + u.2) / 3 ^ m = b.2
    rw [Nat.mul_comm b.2, Nat.mul_add_div hp, Nat.div_eq_of_lt hy, Nat.add_zero]

theorem offset_join {m : ℕ} (b u : ℕ × ℕ)
    (hx : u.1 < 3 ^ m) (hy : u.2 < 3 ^ m) :
    offset m (join m b u) = u := by
  apply Prod.ext
  · simp [offset, join, Nat.mul_add_mod_of_lt hx]
  · simp [offset, join, Nat.mul_add_mod_of_lt hy]

theorem occupied_join {n m : ℕ} {b u : ℕ × ℕ}
    (hb : Occupied n b) (hu : Occupied m u) : Occupied (n + m) (join m b u) := by
  rw [occupied_iff_block_offset, block_join _ _ hu.1 hu.2.1, offset_join _ _ hu.1 hu.2.1]
  exact ⟨hb, hu⟩

/-- All occupied squares at level `n`. -/
noncomputable def squares (n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range (3 ^ n)) ×ˢ (Finset.range (3 ^ n))).filter (Occupied n)

@[simp] theorem mem_squares {n : ℕ} {u : ℕ × ℕ} :
    u ∈ squares n ↔ Occupied n u := by
  classical
  simp only [squares, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨⟨h.1, h.2.1⟩, h⟩⟩

def east (u : ℕ × ℕ) : ℕ × ℕ := (u.1 + 1, u.2)
def north (u : ℕ × ℕ) : ℕ × ℕ := (u.1, u.2 + 1)

/-- The positively oriented side adjacencies of the level-`n` square-centre graph. -/
noncomputable def edges (n : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((squares n).filter (fun u => east u ∈ squares n)).image (fun u => (u, east u)) ∪
  ((squares n).filter (fun u => north u ∈ squares n)).image (fun u => (u, north u))

theorem mem_edges {n : ℕ} {u v : ℕ × ℕ} :
    (u, v) ∈ edges n ↔ Occupied n u ∧ Occupied n v ∧ (v = east u ∨ v = north u) := by
  simp only [edges, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq,
    mem_squares]
  constructor
  · rintro (⟨w, hw, rfl, rfl⟩ | ⟨w, hw, rfl, rfl⟩)
    · exact ⟨hw.1, hw.2, Or.inl rfl⟩
    · exact ⟨hw.1, hw.2, Or.inr rfl⟩
  · rintro ⟨hu, hv, rfl | rfl⟩
    · exact Or.inl ⟨u, ⟨hu, hv⟩, rfl, rfl⟩
    · exact Or.inr ⟨u, ⟨hu, hv⟩, rfl, rfl⟩

private theorem succ_div_mod_cases (x : ℕ) {w : ℕ} (hw : 0 < w) :
    ((x + 1) / w = x / w ∧ (x + 1) % w = x % w + 1) ∨
      ((x + 1) / w = x / w + 1 ∧ x % w = w - 1 ∧ (x + 1) % w = 0) := by
  have hlt := Nat.mod_lt x hw
  by_cases h : x % w + 1 < w
  · have hm : (x + 1) % w = x % w + 1 := by
      rw [← Nat.mod_add_mod x w 1, Nat.mod_eq_of_lt h]
    exact Or.inl ⟨Nat.succ_div_of_mod_ne_zero (hm ▸ by omega), hm⟩
  · have heq : x % w + 1 = w := by omega
    have hm : (x + 1) % w = 0 := by
      rw [← Nat.mod_add_mod x w 1, heq, Nat.mod_self]
    exact Or.inr ⟨Nat.succ_div_of_mod_eq_zero hm, by omega, hm⟩

/-- Each fine edge stays inside one block or crosses a seam. Across a seam
the tangential offset agrees and the normal offsets are the two endpoints. -/
theorem edge_block_cases {n m : ℕ} {u v : ℕ × ℕ} (he : (u, v) ∈ edges (n + m)) :
    (block m u = block m v ∧ (offset m u, offset m v) ∈ edges m) ∨
      (block m v = east (block m u) ∧ (block m u, block m v) ∈ edges n ∧
        (offset m u).1 = 3 ^ m - 1 ∧ (offset m v).1 = 0 ∧
        (offset m u).2 = (offset m v).2) ∨
      (block m v = north (block m u) ∧ (block m u, block m v) ∈ edges n ∧
        (offset m u).2 = 3 ^ m - 1 ∧ (offset m v).2 = 0 ∧
        (offset m u).1 = (offset m v).1) := by
  obtain ⟨hu, hv, hstep⟩ := mem_edges.mp he
  obtain ⟨hbu, hou⟩ := (occupied_iff_block_offset n m u).mp hu
  obtain ⟨hbv, hov⟩ := (occupied_iff_block_offset n m v).mp hv
  have hp : 0 < (3 : ℕ) ^ m := by positivity
  rcases hstep with rfl | rfl
  · rcases succ_div_mod_cases u.1 hp with ⟨hdiv, hmod⟩ | ⟨hdiv, hmod, hzero⟩
    · exact Or.inl ⟨Prod.ext hdiv.symm rfl, mem_edges.mpr
        ⟨hou, hov, Or.inl (Prod.ext hmod rfl)⟩⟩
    · have hstep : block m (east u) = east (block m u) := Prod.ext hdiv rfl
      exact Or.inr (Or.inl ⟨hstep, mem_edges.mpr ⟨hbu, hbv, Or.inl hstep⟩,
        hmod, hzero, rfl⟩)
  · rcases succ_div_mod_cases u.2 hp with ⟨hdiv, hmod⟩ | ⟨hdiv, hmod, hzero⟩
    · exact Or.inl ⟨Prod.ext rfl hdiv.symm, mem_edges.mpr
        ⟨hou, hov, Or.inr (Prod.ext rfl hmod)⟩⟩
    · have hstep : block m (north u) = north (block m u) := Prod.ext rfl hdiv
      exact Or.inr (Or.inr ⟨hstep, mem_edges.mpr ⟨hbu, hbv, Or.inr hstep⟩,
        hmod, hzero, rfl⟩)

/-- Fine edges inside a given coarse square. -/
noncomputable def interiorEdges (n m : ℕ) (b : ℕ × ℕ) :=
  (edges (n + m)).filter fun e => block m e.1 = b ∧ block m e.2 = b

theorem edge_endpoints_ne {n : ℕ} {a : (ℕ × ℕ) × (ℕ × ℕ)} (ha : a ∈ edges n) :
    a.1 ≠ a.2 := by
  rcases a with ⟨u, v⟩
  rcases (mem_edges.mp ha).2.2 with rfl | rfl
  · intro h
    have := congrArg Prod.fst h
    simp [east] at this
  · intro h
    have := congrArg Prod.snd h
    simp [north] at this

/-- Translate a local vertex into its block in the fine carpet. -/
def joinEmbedding (m : ℕ) (b : ℕ × ℕ) : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
  ⟨join m b, fun _ _ h => Prod.ext
    (Nat.add_left_cancel (congrArg Prod.fst h))
    (Nat.add_left_cancel (congrArg Prod.snd h))⟩

private theorem join_east (m : ℕ) (b u : ℕ × ℕ) :
    join m b (east u) = east (join m b u) :=
  Prod.ext (Nat.add_assoc ..).symm rfl

private theorem join_north (m : ℕ) (b u : ℕ × ℕ) :
    join m b (north u) = north (join m b u) :=
  Prod.ext rfl (Nat.add_assoc ..).symm

/-- Each occupied block has exactly the internal edges of the smaller carpet. -/
theorem interiorEdges_eq_map {n m : ℕ} {b : ℕ × ℕ} (hb : Occupied n b) :
    interiorEdges n m b = (edges m).map ((joinEmbedding m b).prodMap (joinEmbedding m b)) := by
  ext e
  rcases e with ⟨u, v⟩
  simp only [interiorEdges, Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨he, hbu, hbv⟩
    refine ⟨(offset m u, offset m v), ?_, ?_⟩
    · rcases edge_block_cases he with h | h | h
      · exact h.2
      · rw [hbu, hbv] at h
        exact (edge_endpoints_ne h.2.1 rfl).elim
      · rw [hbu, hbv] at h
        exact (edge_endpoints_ne h.2.1 rfl).elim
    · change (join m b (offset m u), join m b (offset m v)) = (u, v)
      exact Prod.ext (hbu ▸ join_block_offset m u) (hbv ▸ join_block_offset m v)
  · rintro ⟨⟨a, c⟩, he, h⟩
    change (join m b a, join m b c) = (u, v) at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain ⟨ha, hc, hstep⟩ := mem_edges.mp he
    refine ⟨mem_edges.mpr ⟨occupied_join hb ha, occupied_join hb hc, ?_⟩,
      block_join b a ha.1 ha.2.1, block_join b c hc.1 hc.2.1⟩
    rcases hstep with rfl | rfl
    · exact Or.inl (join_east m b a)
    · exact Or.inr (join_north m b a)

/-- Fine edges crossing a given oriented coarse edge. -/
noncomputable def seamEdges (n m : ℕ) (a : (ℕ × ℕ) × (ℕ × ℕ)) :=
  (edges (n + m)).filter fun e => (block m e.1, block m e.2) = a

private theorem last_digit {m k : ℕ} (hk : k < m) :
    (3 ^ m - 1) / 3 ^ k % 3 = 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk.le
  have hd : 0 < d := by omega
  have hp : 0 < (3 : ℕ) ^ k := by positivity
  have hq : 0 < (3 : ℕ) ^ d := by positivity
  have hmul : (3 : ℕ) ^ k * 3 ^ d = 3 ^ k * (3 ^ d - 1) + 3 ^ k := by
    conv_lhs => rw [← Nat.sub_add_cancel hq]
    rw [Nat.mul_add, Nat.mul_one]
  rw [pow_add]
  have hsub : (3 : ℕ) ^ k * 3 ^ d - 1 = 3 ^ k * (3 ^ d - 1) + (3 ^ k - 1) := by omega
  rw [hsub, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega : (3 : ℕ) ^ k - 1 < 3 ^ k),
    Nat.add_zero]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  have hj : 0 < (3 : ℕ) ^ j := by positivity
  rw [pow_succ]
  have h : (3 : ℕ) ^ j * 3 - 1 = (3 ^ j - 1) * 3 + 2 := by omega
  rw [h, Nat.mul_add_mod_self_right]

theorem occupied_left {m t : ℕ} (ht : t < 3 ^ m) : Occupied m (0, t) :=
  ⟨by positivity, ht, fun _ _ => Or.inl (by simp)⟩

theorem occupied_right {m t : ℕ} (ht : t < 3 ^ m) :
    Occupied m (3 ^ m - 1, t) := by
  have hp : 0 < (3 : ℕ) ^ m := by positivity
  refine ⟨by omega, ht, fun k hk => Or.inl ?_⟩
  rw [show (3 ^ m - 1, t).1 / 3 ^ k % 3 = 2 from last_digit hk]
  decide

/-- An east-facing seam has one edge for each tangential offset. -/
theorem mem_east_seam {n m : ℕ} {b : ℕ × ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)}
    (hb : (b, east b) ∈ edges n) :
    e ∈ seamEdges n m (b, east b) ↔ ∃ t < 3 ^ m,
      e = (join m b (3 ^ m - 1, t), join m (east b) (0, t)) := by
  have hp : 0 < (3 : ℕ) ^ m := by positivity
  constructor
  · rcases e with ⟨u, v⟩
    intro he
    obtain ⟨he, h⟩ := Finset.mem_filter.mp he
    obtain ⟨hbu, hbv⟩ := Prod.mk.inj h
    rcases edge_block_cases he with ⟨heq, _⟩ | heast | hnorth
    · exact (edge_endpoints_ne hb (hbu.symm.trans (heq.trans hbv))).elim
    · obtain ⟨_, _, hleft, hright, hsame⟩ := heast
      have hou : offset m u = (3 ^ m - 1, (offset m u).2) := Prod.ext hleft rfl
      have hov : offset m v = (0, (offset m u).2) := Prod.ext hright hsame.symm
      refine ⟨(offset m u).2, Nat.mod_lt _ hp, Prod.ext ?_ ?_⟩
      · change u = join m b (3 ^ m - 1, (offset m u).2)
        rw [← hbu, ← hou, join_block_offset]
      · change v = join m (east b) (0, (offset m u).2)
        rw [← hbv, ← hov, join_block_offset]
    · exfalso
      have hstep : east b = north b := hbv.symm.trans (hnorth.1.trans (congrArg north hbu))
      have := congrArg Prod.fst hstep
      simp [east, north] at this
  · rintro ⟨t, ht, rfl⟩
    have hu := occupied_right ht
    have hv := occupied_left ht
    obtain ⟨hb₁, hb₂, _⟩ := mem_edges.mp hb
    refine Finset.mem_filter.mpr ⟨mem_edges.mpr
      ⟨occupied_join hb₁ hu, occupied_join hb₂ hv, Or.inl ?_⟩, ?_⟩
    · apply Prod.ext
      · change (b.1 + 1) * 3 ^ m + 0 = b.1 * 3 ^ m + (3 ^ m - 1) + 1
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · rfl
    · exact Prod.ext (block_join b _ hu.1 hu.2.1) (block_join (east b) _ hv.1 hv.2.1)

theorem occupied_swap {n : ℕ} {u : ℕ × ℕ} :
    Occupied n u.swap ↔ Occupied n u := by
  constructor
  · rintro ⟨hx, hy, h⟩
    exact ⟨hy, hx, fun k hk => (h k hk).symm⟩
  · rintro ⟨hx, hy, h⟩
    exact ⟨hy, hx, fun k hk => (h k hk).symm⟩

theorem mem_edges_swap {n : ℕ} {u v : ℕ × ℕ} :
    (u.swap, v.swap) ∈ edges n ↔ (u, v) ∈ edges n := by
  rw [mem_edges, mem_edges, occupied_swap, occupied_swap]
  constructor
  · rintro ⟨hu, hv, h | h⟩
    · exact ⟨hu, hv, Or.inr (congrArg Prod.swap h)⟩
    · exact ⟨hu, hv, Or.inl (congrArg Prod.swap h)⟩
  · rintro ⟨hu, hv, rfl | rfl⟩
    · exact ⟨hu, hv, Or.inr rfl⟩
    · exact ⟨hu, hv, Or.inl rfl⟩

/-- A north-facing seam has one edge for each tangential offset. -/
theorem mem_north_seam {n m : ℕ} {b : ℕ × ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)}
    (hb : (b, north b) ∈ edges n) :
    e ∈ seamEdges n m (b, north b) ↔ ∃ t < 3 ^ m,
      e = (join m b (t, 3 ^ m - 1), join m (north b) (t, 0)) := by
  have hc : (b.swap, east b.swap) ∈ edges n := mem_edges_swap.mpr hb
  have he : (e.1.swap, e.2.swap) ∈ seamEdges n m (b.swap, east b.swap) ↔
      e ∈ seamEdges n m (b, north b) := by
    rw [seamEdges, Finset.mem_filter, seamEdges, Finset.mem_filter, mem_edges_swap]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨h, congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) => (p.1.swap, p.2.swap)) h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨h, congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) => (p.1.swap, p.2.swap)) h'⟩
  rw [← he, mem_east_seam hc]
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) => (p.1.swap, p.2.swap)) h⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) => (p.1.swap, p.2.swap)) h⟩

private theorem sum_eq_sum_range {E A : Type*} [AddCommMonoid A]
    {s : Finset E} {W : ℕ} (p : ℕ ↪ E)
    (h : ∀ e, e ∈ s ↔ ∃ t < W, e = p t) (F : E → A) :
    (∑ e ∈ s, F e) = ∑ t ∈ Finset.range W, F (p t) := by
  have he : s = (Finset.range W).map p := by
    ext e
    simpa [Finset.mem_map, Finset.mem_range, eq_comm] using h e
  rw [he, Finset.sum_map]

/-- Summing a quantity along an east-facing seam. -/
theorem sum_east_seam {A : Type*} [AddCommMonoid A] {n m : ℕ} {b : ℕ × ℕ}
    (hb : (b, east b) ∈ edges n) (F : ((ℕ × ℕ) × (ℕ × ℕ)) → A) :
    (∑ e ∈ seamEdges n m (b, east b), F e) =
      ∑ t ∈ Finset.range (3 ^ m), F (join m b (3 ^ m - 1, t), join m (east b) (0, t)) := by
  let p : ℕ ↪ (ℕ × ℕ) × (ℕ × ℕ) :=
    ⟨fun t => (join m b (3 ^ m - 1, t), join m (east b) (0, t)),
      fun _ _ h => Nat.add_left_cancel (congrArg (fun e => e.1.2) h)⟩
  exact sum_eq_sum_range p (fun _ => mem_east_seam hb) F

/-- Summing a quantity along a north-facing seam. -/
theorem sum_north_seam {A : Type*} [AddCommMonoid A] {n m : ℕ} {b : ℕ × ℕ}
    (hb : (b, north b) ∈ edges n) (F : ((ℕ × ℕ) × (ℕ × ℕ)) → A) :
    (∑ e ∈ seamEdges n m (b, north b), F e) =
      ∑ t ∈ Finset.range (3 ^ m), F (join m b (t, 3 ^ m - 1), join m (north b) (t, 0)) := by
  let p : ℕ ↪ (ℕ × ℕ) × (ℕ × ℕ) :=
    ⟨fun t => (join m b (t, 3 ^ m - 1), join m (north b) (t, 0)),
      fun _ _ h => Nat.add_left_cancel (congrArg (fun e => e.1.1) h)⟩
  exact sum_eq_sum_range p (fun _ => mem_north_seam hb) F

/-- Exact bookkeeping for gluing. The energy or work sum counts each
fine edge once, either in one block or at one seam. -/
theorem sum_edges_split {A : Type*} [AddCommMonoid A] (n m : ℕ)
    (F : ((ℕ × ℕ) × (ℕ × ℕ)) → A) :
    ∑ e ∈ edges (n + m), F e =
      (∑ b ∈ squares n, ∑ e ∈ interiorEdges n m b, F e) +
      (∑ a ∈ edges n, ∑ e ∈ seamEdges n m a, F e) := by
  let interior := (edges (n + m)).filter fun e => block m e.1 = block m e.2
  let seams := (edges (n + m)).filter fun e => block m e.1 ≠ block m e.2
  have bi (e) (he : e ∈ interior) : block m e.1 ∈ squares n := by
    obtain ⟨he, _⟩ := Finset.mem_filter.mp he
    exact mem_squares.mpr ((occupied_iff_block_offset n m e.1).mp
      (mem_edges.mp he).1).1
  have bs (e) (he : e ∈ seams) : (block m e.1, block m e.2) ∈ edges n := by
    obtain ⟨he, hne⟩ := Finset.mem_filter.mp he
    rcases edge_block_cases he with ⟨heq, _⟩ | h | h
    · exact (hne heq).elim
    · exact h.2.1
    · exact h.2.1
  have hi (b : ℕ × ℕ) :
      interior.filter (fun e => block m e.1 = b) = interiorEdges n m b := by
    ext e
    simp only [interior, interiorEdges, Finset.mem_filter]
    constructor
    · rintro ⟨⟨he, hb⟩, h⟩
      exact ⟨he, h, hb.symm.trans h⟩
    · rintro ⟨he, h₁, h₂⟩
      exact ⟨⟨he, h₁.trans h₂.symm⟩, h₁⟩
  have hs (a) (ha : a ∈ edges n) :
      seams.filter (fun e => (block m e.1, block m e.2) = a) = seamEdges n m a := by
    ext e
    simp only [seams, seamEdges, Finset.mem_filter]
    constructor
    · rintro ⟨⟨he, _⟩, h⟩
      exact ⟨he, h⟩
    · rintro ⟨he, h⟩
      refine ⟨⟨he, ?_⟩, h⟩
      intro heq
      exact edge_endpoints_ne ha ((congrArg Prod.fst h).symm.trans (heq.trans (congrArg Prod.snd h)))
  have hiSum : (∑ b ∈ squares n, ∑ e ∈ interiorEdges n m b, F e) =
      ∑ e ∈ interior, F e := by
    rw [← Finset.sum_fiberwise_of_maps_to bi F]
    exact Finset.sum_congr rfl fun b _ => by rw [hi]
  have hsSum : (∑ a ∈ edges n, ∑ e ∈ seamEdges n m a, F e) =
      ∑ e ∈ seams, F e := by
    rw [← Finset.sum_fiberwise_of_maps_to bs F]
    exact Finset.sum_congr rfl fun a ha => by rw [hs a ha]
  rw [hiSum, hsSum]
  exact (Finset.sum_filter_add_sum_filter_not _ (fun e => block m e.1 = block m e.2) F).symm

def leftFace (n : ℕ) : Set (ℕ × ℕ) := {u | Occupied n u ∧ u.1 = 0}
def rightFace (n : ℕ) : Set (ℕ × ℕ) := {u | Occupied n u ∧ u.1 = 3 ^ n - 1}

/-- Resistance between the two wired vertical faces of the finite carpet. -/
noncomputable def crossingResistance (n : ℕ) : ℝ :=
  resistance (edges n) (leftFace n) (rightFace n)

theorem occupied_bottom {n a : ℕ} (h : a < 3 ^ n) : Occupied n (a, 0) := by
  exact ⟨h, by positivity, fun _ _ => Or.inr (by simp)⟩

private def bottomEdge : ℕ ↪ (ℕ × ℕ) × (ℕ × ℕ) :=
  ⟨fun x => ((x, 0), (x + 1, 0)), fun _ _ h => congrArg (fun e => e.1.1) h⟩

private def bottomEdges (n : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (Finset.range (3 ^ n - 1)).map bottomEdge

private theorem bottomEdges_subset_edges (n : ℕ) : bottomEdges n ⊆ edges n := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp he
  have hx' : x < 3 ^ n - 1 := Finset.mem_range.mp hx
  exact mem_edges.mpr
    ⟨occupied_bottom (by omega), occupied_bottom (by omega), Or.inl rfl⟩

/-- A unit current carried by the bottom row, used to certify positive capacity. -/
noncomputable def bottomCurrent (n : ℕ) (e : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  if e ∈ bottomEdges n then 1 else 0

theorem isCrossingCurrent_bottom (n : ℕ) :
    IsCrossingCurrent (edges n) (leftFace n) (rightFace n) (bottomCurrent n) := by
  intro f hf
  have hp : 0 < (3 : ℕ) ^ n := by positivity
  have hleft := hf.1 (0, 0) ⟨occupied_bottom hp, rfl⟩
  have hright := hf.2 (3 ^ n - 1, 0) ⟨occupied_bottom (by omega), rfl⟩
  rw [← Finset.sum_subset (bottomEdges_subset_edges n) (fun e _ he => by
    simp [bottomCurrent, he])]
  calc
    _ = ∑ x ∈ Finset.range (3 ^ n - 1), (f (x, 0) - f (x + 1, 0)) := by
      rw [bottomEdges, Finset.sum_map]
      apply Finset.sum_congr rfl
      intro x hx
      have he : bottomEdge x ∈ bottomEdges n := Finset.mem_map.mpr ⟨x, hx, rfl⟩
      rw [bottomCurrent, ite_eq_left he, one_mul]
      rfl
    _ = f (0, 0) - f (3 ^ n - 1, 0) := by
      induction (3 ^ n - 1) with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; linarith
    _ = 1 := by rw [hleft, hright, sub_zero]

noncomputable def leftIndicator (v : ℕ × ℕ) : ℝ :=
  if v.1 = 0 then 1 else 0

theorem isCrossingPotential_leftIndicator {n : ℕ} (hn : 0 < n) :
    IsCrossingPotential (leftFace n) (rightFace n) leftIndicator := by
  constructor
  · intro v hv
    simp [leftIndicator, hv.2]
  · intro v hv
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have hk : 0 < (3 : ℕ) ^ k := by positivity
    have hne : v.1 ≠ 0 := by
      have hv' := hv.2
      rw [pow_succ] at hv'
      omega
    simp [leftIndicator, hne]

theorem crossingCapacity_pos {n : ℕ} (hn : 0 < n) :
    0 < capacity (edges n) (leftFace n) (rightFace n) :=
  capacity_pos (isCrossingCurrent_bottom n) (isCrossingPotential_leftIndicator hn)

theorem crossingResistance_pos {n : ℕ} (hn : 0 < n) :
    0 < crossingResistance n :=
  inv_pos.mpr (crossingCapacity_pos hn)

/-- The length of the bottom row bounds resistance at each positive level. -/
theorem crossingResistance_le_bottom {n : ℕ} (hn : 0 < n) :
    crossingResistance n ≤ ((3 ^ n - 1 : ℕ) : ℝ) := by
  calc
    _ ≤ currentEnergy (edges n) (bottomCurrent n) :=
      resistance_le_currentEnergy (isCrossingCurrent_bottom n) (isCrossingPotential_leftIndicator hn)
    _ = ((3 ^ n - 1 : ℕ) : ℝ) := by
      unfold currentEnergy
      rw [← Finset.sum_subset (bottomEdges_subset_edges n) (fun e _ he => by
        simp [bottomCurrent, he])]
      calc
        _ = ∑ _e ∈ bottomEdges n, (1 : ℝ) := by
          exact Finset.sum_congr rfl fun e he => by simp [bottomCurrent, he]
        _ = _ := by simp [bottomEdges]

def leftLink : ℕ ↪ (ℕ × ℕ) × (ℕ × ℕ) :=
  ⟨fun t => ((0, t), (1, t)), fun _ _ h => congrArg (fun e => e.1.2) h⟩

def leftLinks (n : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (Finset.range (3 ^ n)).map leftLink

/-- The current profile entering the block from its left electrode.
Offsets whose left vertex has no inward edge carry zero current. -/
noncomputable def leftProfile (n : ℕ) (j : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ) (t : ℕ) : ℝ :=
  if leftLink t ∈ edges n then j (leftLink t) else 0

private theorem sum_leftProfile {A : Type*} [AddCommMonoid A] (n : ℕ)
    (j : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ) (F : ℝ → A) (hF : F 0 = 0) :
    (∑ t ∈ Finset.range (3 ^ n), F (leftProfile n j t)) =
      ∑ e ∈ (edges n).filter (· ∈ leftLinks n), F (j e) := by
  calc
    _ = ∑ e ∈ leftLinks n, if e ∈ edges n then F (j e) else 0 := by
      rw [leftLinks, Finset.sum_map]
      exact Finset.sum_congr rfl fun t _ => by by_cases h : leftLink t ∈ edges n <;>
        simp [leftProfile, h, hF]
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext e
      simp only [Finset.mem_filter, and_comm]

theorem leftProfile_sum {n : ℕ} (hn : 0 < n)
    {j : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ}
    (hj : IsCrossingCurrent (edges n) (leftFace n) (rightFace n) j) :
    ∑ t ∈ Finset.range (3 ^ n), leftProfile n j t = 1 := by
  have hedge (e) (he : e ∈ edges n) :
      drop leftIndicator e = if e ∈ leftLinks n then 1 else 0 := by
    rcases e with ⟨u, v⟩
    obtain ⟨hu, _, hstep⟩ := mem_edges.mp he
    by_cases h : (u, v) ∈ leftLinks n
    · obtain ⟨t, _, heq⟩ := Finset.mem_map.mp h
      rw [ite_eq_left h, ← heq]
      change leftIndicator (0, t) - leftIndicator (1, t) = 1
      norm_num [leftIndicator]
    · rw [ite_eq_right h]
      rcases hstep with rfl | rfl
      · have hu₀ : u.1 ≠ 0 := by
          intro hzero
          exact h (Finset.mem_map.mpr ⟨u.2, Finset.mem_range.mpr hu.2.1, by
            change ((0, u.2), (1, u.2)) = (u, east u)
            exact Prod.ext (Prod.ext hzero.symm rfl) (Prod.ext (by simp [east, hzero]) rfl)⟩)
        simp [drop, leftIndicator, east, hu₀]
      · change leftIndicator u - leftIndicator u = 0
        exact sub_self _
  have hsum := sum_leftProfile n j id rfl
  simp only [id_eq] at hsum
  rw [hsum, Finset.sum_filter]
  calc
    _ = ∑ e ∈ edges n, j e * drop leftIndicator e := by
      exact Finset.sum_congr rfl fun e he => by
        rw [hedge e he]
        by_cases h : e ∈ leftLinks n <;> simp [h]
    _ = 1 := hj leftIndicator (isCrossingPotential_leftIndicator hn)

theorem leftProfile_energy_le {n : ℕ} (j : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ) :
    (∑ t ∈ Finset.range (3 ^ n), leftProfile n j t ^ 2) ≤ currentEnergy (edges n) j := by
  rw [sum_leftProfile n j (· ^ 2) (by simp), currentEnergy]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun e _ _ => sq_nonneg (j e))

/-- The equilibrium current supplies a unit-mass seam profile whose squared
norm is bounded by the crossing resistance. -/
theorem exists_normalized_seam_profile {n : ℕ} (hn : 0 < n) :
    ∃ p : ℕ → ℝ, (∑ t ∈ Finset.range (3 ^ n), p t) = 1 ∧
      (∑ t ∈ Finset.range (3 ^ n), p t ^ 2) ≤ crossingResistance n := by
  obtain ⟨_, j, _, hj, _, he⟩ :=
    exists_optimal_crossing (isCrossingPotential_leftIndicator hn) (crossingCapacity_pos hn)
  exact ⟨leftProfile n j, leftProfile_sum hn hj, (leftProfile_energy_le j).trans_eq he⟩

/-- Stitch local potentials by evaluating the potential assigned to each block. -/
def gluePotential (m : ℕ) (u : (ℕ × ℕ) → (ℕ × ℕ) → ℝ) (v : ℕ × ℕ) : ℝ :=
  u (block m v) (offset m v)

theorem energy_interior_glue {n m : ℕ} {b : ℕ × ℕ} (hb : Occupied n b)
    (u : (ℕ × ℕ) → (ℕ × ℕ) → ℝ) :
    energy (interiorEdges n m b) (gluePotential m u) = energy (edges m) (u b) := by
  rw [energy, interiorEdges_eq_map hb, Finset.sum_map, energy]
  apply Finset.sum_congr rfl
  rintro ⟨x, y⟩ he
  obtain ⟨hx, hy, _⟩ := mem_edges.mp he
  change (u (block m (join m b x)) (offset m (join m b x)) -
      u (block m (join m b y)) (offset m (join m b y))) ^ 2 = _
  rw [block_join b x hx.1 hx.2.1, offset_join b x hx.1 hx.2.1,
    block_join b y hy.1 hy.2.1, offset_join b y hy.1 hy.2.1]
  rfl

theorem drop_east_seam_glue {n m : ℕ} {b : ℕ × ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)}
    (hb : (b, east b) ∈ edges n) (he : e ∈ seamEdges n m (b, east b))
    {u : (ℕ × ℕ) → (ℕ × ℕ) → ℝ}
    (hmatch : ∀ t < 3 ^ m, u b (3 ^ m - 1, t) = u (east b) (0, t)) :
    drop (gluePotential m u) e = 0 := by
  obtain ⟨t, ht, rfl⟩ := (mem_east_seam hb).mp he
  have hx := occupied_right ht
  have hy := occupied_left ht
  change (u (block m (join m b (3 ^ m - 1, t))) (offset m (join m b (3 ^ m - 1, t))) -
    u (block m (join m (east b) (0, t))) (offset m (join m (east b) (0, t)))) = 0
  rw [block_join _ _ hx.1 hx.2.1, offset_join _ _ hx.1 hx.2.1,
    block_join _ _ hy.1 hy.2.1, offset_join _ _ hy.1 hy.2.1, hmatch t ht, sub_self]

theorem drop_north_seam_glue {n m : ℕ} {b : ℕ × ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)}
    (hb : (b, north b) ∈ edges n) (he : e ∈ seamEdges n m (b, north b))
    {u : (ℕ × ℕ) → (ℕ × ℕ) → ℝ}
    (hmatch : ∀ t < 3 ^ m, u b (t, 3 ^ m - 1) = u (north b) (t, 0)) :
    drop (gluePotential m u) e = 0 := by
  obtain ⟨t, ht, rfl⟩ := (mem_north_seam hb).mp he
  have hx : Occupied m (t, 3 ^ m - 1) := occupied_swap.mpr (occupied_right ht)
  have hy : Occupied m (t, 0) := occupied_swap.mpr (occupied_left ht)
  change (u (block m (join m b (t, 3 ^ m - 1))) (offset m (join m b (t, 3 ^ m - 1))) -
    u (block m (join m (north b) (t, 0))) (offset m (join m (north b) (t, 0)))) = 0
  rw [block_join _ _ hx.1 hx.2.1, offset_join _ _ hx.1 hx.2.1,
    block_join _ _ hy.1 hy.2.1, offset_join _ _ hy.1 hy.2.1, hmatch t ht, sub_self]

/-- Use a block's local current on its interior edges and the given
tangential profile on each seam. -/
def glueCurrent (m : ℕ)
    (localCurrent : (ℕ × ℕ) → ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ)
    (seamCurrent : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ → ℝ)
    (e : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  let b := block m e.1
  let c := block m e.2
  let x := offset m e.1
  if b = c then localCurrent b (x, offset m e.2)
  else seamCurrent (b, c) (if c = east b then x.2 else x.1)

theorem sum_interior_glueCurrent {A : Type*} [AddCommMonoid A] {n m : ℕ} {b : ℕ × ℕ}
    (hb : Occupied n b)
    (localCurrent : (ℕ × ℕ) → ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ)
    (seamCurrent : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ → ℝ)
    (F : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ → A) :
    (∑ e ∈ interiorEdges n m b, F e (glueCurrent m localCurrent seamCurrent e)) =
      ∑ e ∈ edges m, F (join m b e.1, join m b e.2) (localCurrent b e) := by
  rw [interiorEdges_eq_map hb, Finset.sum_map]
  apply Finset.sum_congr rfl
  rintro ⟨x, y⟩ he
  obtain ⟨hx, hy, _⟩ := mem_edges.mp he
  change F (join m b x, join m b y)
      (glueCurrent m localCurrent seamCurrent (join m b x, join m b y)) = _
  simp [glueCurrent, block_join _ _ hx.1 hx.2.1, block_join _ _ hy.1 hy.2.1,
    offset_join _ _ hx.1 hx.2.1, offset_join _ _ hy.1 hy.2.1]

theorem sum_east_glueCurrent {A : Type*} [AddCommMonoid A] {n m : ℕ} {b : ℕ × ℕ}
    (hb : (b, east b) ∈ edges n)
    (localCurrent : (ℕ × ℕ) → ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ)
    (seamCurrent : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ → ℝ)
    (F : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ → A) :
    (∑ e ∈ seamEdges n m (b, east b), F e (glueCurrent m localCurrent seamCurrent e)) =
      ∑ t ∈ Finset.range (3 ^ m),
        F (join m b (3 ^ m - 1, t), join m (east b) (0, t)) (seamCurrent (b, east b) t) := by
  rw [sum_east_seam hb]
  apply Finset.sum_congr rfl
  intro t ht
  have hx := occupied_right (Finset.mem_range.mp ht)
  have hy := occupied_left (Finset.mem_range.mp ht)
  simp [glueCurrent, block_join _ _ hx.1 hx.2.1, block_join _ _ hy.1 hy.2.1,
    offset_join _ _ hx.1 hx.2.1, edge_endpoints_ne hb]

theorem sum_north_glueCurrent {A : Type*} [AddCommMonoid A] {n m : ℕ} {b : ℕ × ℕ}
    (hb : (b, north b) ∈ edges n)
    (localCurrent : (ℕ × ℕ) → ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ)
    (seamCurrent : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ → ℝ)
    (F : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ → A) :
    (∑ e ∈ seamEdges n m (b, north b), F e (glueCurrent m localCurrent seamCurrent e)) =
      ∑ t ∈ Finset.range (3 ^ m),
        F (join m b (t, 3 ^ m - 1), join m (north b) (t, 0)) (seamCurrent (b, north b) t) := by
  rw [sum_north_seam hb]
  apply Finset.sum_congr rfl
  intro t ht
  have hx : Occupied m (t, 3 ^ m - 1) := occupied_swap.mpr (occupied_right (Finset.mem_range.mp ht))
  have hy : Occupied m (t, 0) := occupied_swap.mpr (occupied_left (Finset.mem_range.mp ht))
  have hne : north b ≠ east b := by
    intro h
    have := congrArg Prod.fst h
    simp [north, east] at this
  simp [glueCurrent, block_join _ _ hx.1 hx.2.1, block_join _ _ hy.1 hy.2.1,
    offset_join _ _ hx.1 hx.2.1, edge_endpoints_ne hb, hne]

/-- A seam carrying a coarse edge's flux times a fixed profile contributes
the squared coarse flux times the squared norm of the profile. -/
theorem currentEnergy_seam_glue {n m : ℕ} {a : (ℕ × ℕ) × (ℕ × ℕ)} (ha : a ∈ edges n)
    (localCurrent : (ℕ × ℕ) → ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ)
    (j : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ) (profile : ℕ → ℝ) :
    currentEnergy (seamEdges n m a)
      (glueCurrent m localCurrent (fun e t => j e * profile t)) =
      j a ^ 2 * ∑ t ∈ Finset.range (3 ^ m), profile t ^ 2 := by
  rcases a with ⟨b, c⟩
  rcases (mem_edges.mp ha).2.2 with rfl | rfl
  · rw [currentEnergy, sum_east_glueCurrent ha _ _ (fun _ x => x ^ 2)]
    simp only [mul_pow, Finset.mul_sum]
  · rw [currentEnergy, sum_north_glueCurrent ha _ _ (fun _ x => x ^ 2)]
    simp only [mul_pow, Finset.mul_sum]

/-- The endpoint sum charges every coarse edge exactly twice. -/
theorem sum_incident_edges {A : Type*} [AddCommMonoid A] (n : ℕ)
    (F : ((ℕ × ℕ) × (ℕ × ℕ)) → A) :
    (∑ b ∈ squares n, ∑ a ∈ edges n with a.1 = b, F a) +
      (∑ b ∈ squares n, ∑ a ∈ edges n with a.2 = b, F a) =
      (∑ a ∈ edges n, F a) + ∑ a ∈ edges n, F a := by
  rw [Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (fun a ha =>
    mem_squares.mpr (mem_edges.mp ha).1) F]
  rw [Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (fun a ha =>
    mem_squares.mpr (mem_edges.mp ha).2.1) F]

/-- Matching seam traces make the work of the glued current equal the work
of the coarse current. The two traces are the profile averages of the
test potential on the respective sides of the seam. -/
theorem isCrossingCurrent_of_gluing (n m : ℕ)
    {j J : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ}
    (hj : IsCrossingCurrent (edges n) (leftFace n) (rightFace n) j)
    (htrace : ∀ f, IsCrossingPotential (leftFace (n + m)) (rightFace (n + m)) f →
      ∃ (g : ℕ × ℕ → ℝ) (traceOut traceIn : (ℕ × ℕ) × (ℕ × ℕ) → ℝ),
        IsCrossingPotential (leftFace n) (rightFace n) g ∧
        (∀ b ∈ squares n,
          (∑ e ∈ interiorEdges n m b, J e * drop f e) =
            (∑ a ∈ edges n with a.1 = b, j a * (g b - traceOut a)) +
            ∑ a ∈ edges n with a.2 = b, j a * (traceIn a - g b)) ∧
        (∀ a ∈ edges n,
          (∑ e ∈ seamEdges n m a, J e * drop f e) = j a * (traceOut a - traceIn a))) :
    IsCrossingCurrent (edges (n + m)) (leftFace (n + m)) (rightFace (n + m)) J := by
  intro f hf
  obtain ⟨g, traceOut, traceIn, hg, hi, hs⟩ := htrace f hf
  have hout (b : ℕ × ℕ) :
      (∑ a ∈ edges n with a.1 = b, j a * (g b - traceOut a)) =
        ∑ a ∈ edges n with a.1 = b, j a * (g a.1 - traceOut a) := by
    exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
  have hin (b : ℕ × ℕ) :
      (∑ a ∈ edges n with a.2 = b, j a * (traceIn a - g b)) =
        ∑ a ∈ edges n with a.2 = b, j a * (traceIn a - g a.2) := by
    exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
  have hiSum : (∑ b ∈ squares n, ∑ e ∈ interiorEdges n m b, J e * drop f e) =
      (∑ a ∈ edges n, j a * (g a.1 - traceOut a)) +
        ∑ a ∈ edges n, j a * (traceIn a - g a.2) := by
    calc
      _ = ∑ b ∈ squares n,
          ((∑ a ∈ edges n with a.1 = b, j a * (g a.1 - traceOut a)) +
           ∑ a ∈ edges n with a.2 = b, j a * (traceIn a - g a.2)) :=
        Finset.sum_congr rfl fun b hb => by rw [hi b hb, hout, hin]
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
          (fun a ha => mem_squares.mpr (mem_edges.mp ha).1),
          Finset.sum_fiberwise_of_maps_to (g := Prod.snd)
          (fun a ha => mem_squares.mpr (mem_edges.mp ha).2.1)]
  rw [sum_edges_split n m, hiSum, Finset.sum_congr rfl hs, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  calc
    _ = ∑ a ∈ edges n, j a * drop g a := by
      exact Finset.sum_congr rfl fun a _ => by unfold drop; ring
    _ = 1 := hj g hg

/-- Global Thomson bound from local routing and seam energy estimates.
The factor 19 charges at most nine times each incident squared coarse
current inside a block and once on each seam. -/
theorem crossingResistance_le_of_current_gluing {n m : ℕ} (hnm : 0 < n + m)
    {j J : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ}
    (hj : currentEnergy (edges n) j = crossingResistance n)
    (hJ : IsCrossingCurrent (edges (n + m)) (leftFace (n + m)) (rightFace (n + m)) J)
    (hi : ∀ b ∈ squares n, currentEnergy (interiorEdges n m b) J ≤
      (9 * crossingResistance m) *
        ((∑ a ∈ edges n with a.1 = b, j a ^ 2) + ∑ a ∈ edges n with a.2 = b, j a ^ 2))
    (hs : ∀ a ∈ edges n,
      currentEnergy (seamEdges n m a) J ≤ crossingResistance m * j a ^ 2) :
    crossingResistance (n + m) ≤ 19 * crossingResistance n * crossingResistance m := by
  have henergy : currentEnergy (edges (n + m)) J ≤
      19 * crossingResistance n * crossingResistance m := by
    unfold currentEnergy at hi hs ⊢
    rw [sum_edges_split n m]
    calc
      _ ≤ (∑ b ∈ squares n, (9 * crossingResistance m) *
              ((∑ a ∈ edges n with a.1 = b, j a ^ 2) + ∑ a ∈ edges n with a.2 = b, j a ^ 2)) +
            ∑ a ∈ edges n, crossingResistance m * j a ^ 2 :=
        add_le_add (Finset.sum_le_sum hi) (Finset.sum_le_sum hs)
      _ = _ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, sum_incident_edges]
        change (9 * crossingResistance m) *
          (currentEnergy (edges n) j + currentEnergy (edges n) j) +
            crossingResistance m * currentEnergy (edges n) j = _
        rw [hj]
        ring
  exact (resistance_le_currentEnergy hJ (isCrossingPotential_leftIndicator hnm)).trans henergy

/-- Global Dirichlet bound from seam matching and a local interpolation budget.
The coarse energy charged to individual blocks can overlap. The column bound
limits the total charge to any one coarse edge. -/
theorem crossingResistance_ge_of_potential_gluing {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {f F : ℕ × ℕ → ℝ}
    (hf : energy (edges n) f = capacity (edges n) (leftFace n) (rightFace n))
    (hF : IsCrossingPotential (leftFace (n + m)) (rightFace (n + m)) F)
    (w : (ℕ × ℕ) → ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ)
    (hi : ∀ b ∈ squares n,
      energy (interiorEdges n m b) F ≤ ∑ a ∈ edges n, w b a * drop f a ^ 2)
    (hs : ∀ a ∈ edges n, ∀ e ∈ seamEdges n m a, drop F e = 0)
    (hw : ∀ a ∈ edges n, (∑ b ∈ squares n, w b a) ≤ 129600 / crossingResistance m) :
    crossingResistance n * crossingResistance m / 129600 ≤ crossingResistance (n + m) := by
  have hsSum (a) (ha : a ∈ edges n) : (∑ e ∈ seamEdges n m a, drop F e ^ 2) = 0 := by
    exact Finset.sum_eq_zero fun e he => by rw [hs a ha e he, zero_pow (by decide : 2 ≠ 0)]
  have he : energy (edges (n + m)) F ≤
      (129600 / crossingResistance m) * energy (edges n) f := by
    unfold energy at hi ⊢
    rw [sum_edges_split n m, Finset.sum_eq_zero hsSum, add_zero]
    calc
      _ ≤ ∑ b ∈ squares n, ∑ a ∈ edges n, w b a * drop f a ^ 2 :=
        Finset.sum_le_sum hi
      _ = ∑ a ∈ edges n, (∑ b ∈ squares n, w b a) * drop f a ^ 2 := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (hw a ha) (sq_nonneg _)
  rw [hf] at he
  have hnm : 0 < n + m := by omega
  have hp := crossingCapacity_pos hnm
  have hinv := inv_anti₀ hp ((capacity_le_energy hF).trans he)
  change _ ≤ (capacity (edges (n + m)) (leftFace (n + m)) (rightFace (n + m)))⁻¹
  rw [div_mul_eq_mul_div, inv_div] at hinv
  simpa [crossingResistance, resistance, div_eq_mul_inv, mul_inv, mul_comm, mul_left_comm, mul_assoc] using hinv

end WeakMono.Carpet
