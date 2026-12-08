import WeakMono.CarpetRouting
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Nat

/-!
# Free resistance under carpet exhaustion

The free conductance is the least uniform bound on the energies of an
admissible potential on all the finite blocks. Compactness of bounded
potentials shows that it is the supremum of the finite conductances.
-/

open Filter Topology
open scoped BigOperators

namespace WeakMono.Carpet

section Exhaustion

variable {V : Type*}

theorem energy_mono_edges {s t : Finset (V × V)} (hst : s ⊆ t) (f : V → ℝ) :
    energy s f ≤ energy t f :=
  Finset.sum_le_sum_of_subset_of_nonneg hst fun _ _ _ => sq_nonneg _

private abbrev BoundedVoltage (V : Type*) := V → Set.Icc (0 : ℝ) 1

private def voltage (f : BoundedVoltage V) (x : V) : ℝ := (f x).val

private noncomputable def clippedVoltage (f : V → ℝ) : BoundedVoltage V :=
  fun x => ⟨clip01 (f x), le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

private theorem clippedVoltage_admissible {f : V → ℝ} {left right : Set V}
    (hf : IsCrossingPotential left right f) :
    IsCrossingPotential left right (voltage (clippedVoltage f)) := by
  constructor
  · intro x hx
    simp [voltage, clippedVoltage, clip01, hf.1 x hx]
  · intro x hx
    simp [voltage, clippedVoltage, clip01, hf.2 x hx]

private theorem continuous_voltage (x : V) : Continuous (fun f : BoundedVoltage V => voltage f x) :=
  continuous_subtype_val.comp (continuous_apply x)

private theorem continuous_voltage_energy (s : Finset (V × V)) :
    Continuous (fun f : BoundedVoltage V => energy s (voltage f)) := by
  unfold energy drop
  exact continuous_finsetSum s fun e _ => ((continuous_voltage e.1).sub (continuous_voltage e.2)).pow 2

private def admissible (left right : Set V) : Set (BoundedVoltage V) :=
  {f | IsCrossingPotential left right (voltage f)}

private theorem isClosed_admissible (left right : Set V) :
    IsClosed (admissible left right) := by
  have heq : admissible left right =
      (⋂ x ∈ left, {f | voltage f x = 1}) ∩ (⋂ x ∈ right, {f | voltage f x = 0}) := by
    ext f
    simp [admissible, IsCrossingPotential]
  rw [heq]
  exact (isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_eq (continuous_voltage x) continuous_const).inter
    (isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (continuous_voltage x) continuous_const)

/-- The finite Dirichlet minimum is attained even if the electrodes are disconnected. -/
theorem exists_capacity_minimizer {s : Finset (V × V)} {left right : Set V}
    {f₀ : V → ℝ} (hf₀ : IsCrossingPotential left right f₀) :
    ∃ f : V → ℝ, IsCrossingPotential left right f ∧ (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      energy s f = capacity s left right := by
  obtain ⟨u, hu, hmin⟩ := (isClosed_admissible left right).isCompact.exists_isMinOn
    ⟨clippedVoltage f₀, clippedVoltage_admissible hf₀⟩ (continuous_voltage_energy s).continuousOn
  refine ⟨voltage u, hu, fun x => (u x).property, le_antisymm ?_ (capacity_le_energy hu)⟩
  unfold capacity
  refine le_csInf ⟨energy s (voltage u), voltage u, hu, rfl⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  have h := hmin (a := clippedVoltage f) (clippedVoltage_admissible hf)
  exact h.trans (energy_clip01_le s f)

theorem capacity_mono_edges {s t : Finset (V × V)} (hst : s ⊆ t)
    {left right : Set V} {f₀ : V → ℝ} (hf₀ : IsCrossingPotential left right f₀) :
    capacity s left right ≤ capacity t left right := by
  obtain ⟨u, hu, _, hE⟩ := exists_capacity_minimizer (s := t) hf₀
  exact (capacity_le_energy hu).trans ((energy_mono_edges hst u).trans_eq hE)

/-- The capacity of a free exhaustion, defined by a uniform bound over all its edge sets. -/
noncomputable def exhaustionCapacity (s : ℕ → Finset (V × V)) (left right : Set V) : ℝ :=
  sInf {c | ∃ f, IsCrossingPotential left right f ∧ ∀ n, energy (s n) f ≤ c}

/-- Finite capacities increase to the infinite free capacity. A bounded
voltage furnishes the limiting energy bound on every finite block. -/
theorem exhaustionCapacity_eq_iSup {s : ℕ → Finset (V × V)} (hs : Monotone s)
    {left right : Set V} {f₀ : V → ℝ} (hf₀ : IsCrossingPotential left right f₀)
    {C : ℝ} (hC : ∀ n, energy (s n) f₀ ≤ C) :
    exhaustionCapacity s left right = ⨆ n, capacity (s n) left right := by
  let c := ⨆ n, capacity (s n) left right
  have hbdd : BddAbove (Set.range fun n => capacity (s n) left right) :=
    ⟨C, by rintro _ ⟨n, rfl⟩; exact (capacity_le_energy hf₀).trans (hC n)⟩
  have hle (n) : capacity (s n) left right ≤ c := le_ciSup hbdd n
  let K (n : ℕ) : Set (BoundedVoltage V) :=
    admissible left right ∩ {f | energy (s n) (voltage f) ≤ c}
  have hclosed (n) : IsClosed (K n) :=
    (isClosed_admissible _ _).inter (isClosed_le (continuous_voltage_energy _) continuous_const)
  have hK (n) : (K n).Nonempty := by
    obtain ⟨f, hf, hr, hE⟩ := exists_capacity_minimizer (s := s n) hf₀
    exact ⟨fun x => ⟨f x, hr x⟩, hf, hE.trans_le (hle n)⟩
  obtain ⟨f, hmem⟩ := CompactSpace.iInter_nonempty hclosed (by
    intro t
    obtain ⟨u, hu⟩ := hK (t.sup id)
    refine ⟨u, Set.mem_iInter.mpr fun n => Set.mem_iInter.mpr fun hn => ?_⟩
    exact ⟨hu.1, (energy_mono_edges (hs (Finset.le_sup hn)) _).trans hu.2⟩)
  have hmem' (n) : f ∈ K n := Set.mem_iInter.mp hmem n
  have hadd : IsCrossingPotential left right (voltage f) := (hmem' 0).1
  have hE (n : ℕ) : energy (s n) (voltage f) ≤ c := (hmem' n).2
  change exhaustionCapacity s left right = c
  unfold exhaustionCapacity
  apply le_antisymm
  · exact csInf_le ⟨0, by rintro _ ⟨g, _, hg⟩; exact (energy_nonneg _ _).trans (hg 0)⟩
      ⟨voltage f, hadd, hE⟩
  · refine le_csInf ?_ ?_
    · exact ⟨C, f₀, hf₀, hC⟩
    · rintro a ⟨g, hg, ha⟩
      exact ciSup_le fun n => (capacity_le_energy hg).trans (ha n)

/-- Once a finite block has positive capacity, reciprocals converge to
the effective resistance with free boundary on the exhaustion. -/
theorem tendsto_exhaustionResistance {s : ℕ → Finset (V × V)} (hs : Monotone s)
    {left right : Set V} {f₀ : V → ℝ} (hf₀ : IsCrossingPotential left right f₀)
    {C : ℝ} (hC : ∀ n, energy (s n) f₀ ≤ C)
    {n₀ : ℕ} (hpos : 0 < capacity (s n₀) left right) :
    Tendsto (fun n => resistance (s n) left right) atTop
      (𝓝 (exhaustionCapacity s left right)⁻¹) := by
  have hbdd : BddAbove (Set.range fun n => capacity (s n) left right) :=
    ⟨C, by rintro _ ⟨n, rfl⟩; exact (capacity_le_energy hf₀).trans (hC n)⟩
  rw [exhaustionCapacity_eq_iSup hs hf₀ hC]
  exact (tendsto_atTop_ciSup (fun _ _ hnm => capacity_mono_edges (hs hnm) hf₀) hbdd).inv₀
    (hpos.trans_le (le_ciSup hbdd n₀)).ne'

end Exhaustion


private abbrev Cell := ℕ × ℕ
private abbrev Edge := Cell × Cell

/-- Each finite square-centre carpet is a subgraph at every larger level. -/
theorem occupied_mono {n m : ℕ} (hnm : n ≤ m) {u : Cell} (hu : Occupied n u) :
    Occupied m u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  have hzero : Occupied k (0, 0) := occupied_bottom (by positivity)
  have heq : join n (0, 0) u = u := by simp [join]
  simpa only [heq, Nat.add_comm] using occupied_join hzero hu

theorem edges_monotone : Monotone edges := by
  intro n m hnm e he
  obtain ⟨hu, hv, hstep⟩ := mem_edges.mp he
  exact mem_edges.mpr ⟨occupied_mono hnm hu, occupied_mono hnm hv, hstep⟩

private theorem eq_origin_levelOne {T : Type*} (f : Cell → T)
    (h : ∀ e ∈ edges 1, f e.1 = f e.2) {u : Cell} (hu : Occupied 1 u) :
    f u = f (0, 0) := by
  have hocc (a b : ℕ) (ha : a < 3) (hb : b < 3) (h₁ : a ≠ 1 ∨ b ≠ 1) :
      Occupied 1 (a,b) := by
    refine ⟨by simpa using ha, by simpa using hb, fun k hk => ?_⟩
    have hk₀ : k = 0 := by omega
    subst k
    simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h₁
  have hstep {a b : Cell} (ha : Occupied 1 a) (hb : Occupied 1 b)
      (hs : b = east a ∨ b = north a) : f a = f b :=
    h (a,b) (mem_edges.mpr ⟨ha,hb,hs⟩)
  have h00 := hocc 0 0 (by decide) (by decide) (by decide)
  have h10 := hocc 1 0 (by decide) (by decide) (by decide)
  have h20 := hocc 2 0 (by decide) (by decide) (by decide)
  have h01 := hocc 0 1 (by decide) (by decide) (by decide)
  have h21 := hocc 2 1 (by decide) (by decide) (by decide)
  have h02 := hocc 0 2 (by decide) (by decide) (by decide)
  have h12 := hocc 1 2 (by decide) (by decide) (by decide)
  have h22 := hocc 2 2 (by decide) (by decide) (by decide)
  have e10 := (hstep h00 h10 (Or.inl rfl)).symm
  have e20 := (hstep h10 h20 (Or.inl rfl)).symm.trans e10
  have e21 := (hstep h20 h21 (Or.inr rfl)).symm.trans e20
  have e22 := (hstep h21 h22 (Or.inr rfl)).symm.trans e21
  have e01 := (hstep h00 h01 (Or.inr rfl)).symm
  have e02 := (hstep h01 h02 (Or.inr rfl)).symm.trans e01
  have e12 := (hstep h02 h12 (Or.inl rfl)).symm.trans e02
  rcases u with ⟨x,y⟩
  have hx : x < 3 := by simpa using hu.1
  have hy : y < 3 := by simpa using hu.2.1
  have hd : x ≠ 1 ∨ y ≠ 1 := by
    simpa only [pow_zero, Nat.div_one, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
      using hu.2.2 0 (by decide)
  have hcases : x = 0 ∧ y = 0 ∨ x = 1 ∧ y = 0 ∨ x = 2 ∧ y = 0 ∨
      x = 0 ∧ y = 1 ∨ x = 2 ∧ y = 1 ∨ x = 0 ∧ y = 2 ∨ x = 1 ∧ y = 2 ∨
      x = 2 ∧ y = 2 := by omega
  rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact e10
  · exact e20
  · exact e01
  · exact e21
  · exact e02
  · exact e12
  · exact e22

/-- A function constant on each edge of a finite carpet is constant on its vertices. -/
theorem eq_origin_of_edge_eq {T : Type*} (n : ℕ) (f : Cell → T)
    (h : ∀ e ∈ edges n, f e.1 = f e.2) {u : Cell} (hu : Occupied n u) :
    f u = f (0, 0) := by
  induction n generalizing f u with
  | zero =>
    have h₁ := hu.1
    have h₂ := hu.2.1
    have heq : u = (0,0) := Prod.ext (by simpa using h₁) (by simpa using h₂)
    rw [heq]
  | succ n ih =>
    let g : Cell → T := fun b => f (join 1 b (0,0))
    have hlocal (b : Cell) (hb : Occupied n b) (v : Cell) (hv : Occupied 1 v) :
        f (join 1 b v) = g b := by
      exact eq_origin_levelOne (fun z => f (join 1 b z)) (fun e he =>
        h _ (Finset.mem_filter.mp (show (join 1 b e.1, join 1 b e.2) ∈ interiorEdges n 1 b by
          rw [interiorEdges_eq_map hb]
          exact Finset.mem_map.mpr ⟨e, he, rfl⟩)).1) hv
    have hg (e : Edge) (he : e ∈ edges n) : g e.1 = g e.2 := by
      rcases e with ⟨b,c⟩
      obtain ⟨hb,hc,hstep⟩ := mem_edges.mp he
      rcases hstep with rfl | rfl
      · let a : Edge := (join 1 b (3 ^ 1 - 1,0), join 1 (east b) (0,0))
        have ha : a ∈ seamEdges n 1 (b,east b) :=
          (mem_east_seam he).2 ⟨0, by decide, rfl⟩
        exact (hlocal b hb _ (occupied_right (by decide : 0 < 3 ^ 1))).symm.trans
          (h a (Finset.mem_filter.mp ha).1)
      · let a : Edge := (join 1 b (0,3 ^ 1 - 1), join 1 (north b) (0,0))
        have ha : a ∈ seamEdges n 1 (b,north b) :=
          (mem_north_seam he).2 ⟨0, by decide, rfl⟩
        exact (hlocal b hb _ (occupied_swap.mpr (occupied_right (by decide : 0 < 3 ^ 1)))).symm.trans
          (h a (Finset.mem_filter.mp ha).1)
    obtain ⟨hb,hv⟩ := (occupied_iff_block_offset n 1 u).mp hu
    calc
      f u = f (join 1 (block 1 u) (offset 1 u)) := congrArg f (join_block_offset 1 u).symm
      _ = g (block 1 u) := hlocal _ hb _ hv
      _ = g (0,0) := ih g hg hb
      _ = f (0,0) := rfl

noncomputable def pointVoltage (x : Cell) (u : Cell) : ℝ :=
  if u = x then 1 else 0

theorem pointVoltage_admissible {x y : Cell} (hxy : x ≠ y) :
    IsCrossingPotential ({x} : Set Cell) {y} (pointVoltage x) := by
  constructor
  · intro u hu
    have h : u = x := hu
    simp [pointVoltage, h]
  · intro u hu
    have h : u = y := hu
    simp [pointVoltage, h, hxy.symm]

theorem energy_pointVoltage_le (n : ℕ) (x : Cell) : energy (edges n) (pointVoltage x) ≤ 4 := by
  unfold energy
  rw [← Finset.sum_subset (Finset.filter_subset _ _ : incident n x ⊆ edges n)]
  · calc
      _ ≤ ∑ _e ∈ incident n x, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro e _
        by_cases h₁ : e.1 = x <;> by_cases h₂ : e.2 = x <;>
          norm_num [drop, pointVoltage, h₁, h₂]
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast incident_card_le n x
  · intro e he hei
    have h₁ : e.1 ≠ x := fun h => hei (Finset.mem_filter.mpr ⟨he, Or.inl h⟩)
    have h₂ : e.2 ≠ x := fun h => hei (Finset.mem_filter.mpr ⟨he, Or.inr h⟩)
    simp [drop, pointVoltage, h₁, h₂]

/-- Distinct occupied vertices have strictly positive two-point capacity. -/
theorem pointCapacity_pos {n : ℕ} {x y : Cell}
    (hx : Occupied n x) (hy : Occupied n y) (hxy : x ≠ y) :
    0 < capacity (edges n) {x} {y} := by
  obtain ⟨f, hf, _, hE⟩ := exists_capacity_minimizer (s := edges n) (pointVoltage_admissible hxy)
  rw [← hE]
  refine lt_of_le_of_ne (energy_nonneg _ _) ?_
  intro hzero
  have h (e : Edge) (he : e ∈ edges n) : f e.1 = f e.2 := by
    have he' := Finset.single_le_sum (f := fun a => drop f a ^ 2)
      (fun a _ => sq_nonneg _) he
    change drop f e ^ 2 ≤ energy (edges n) f at he'
    rw [← hzero] at he'
    unfold drop at he'
    nlinarith
  have heq := (eq_origin_of_edge_eq n f h hx).trans (eq_origin_of_edge_eq n f h hy).symm
  rw [hf.1 x rfl, hf.2 y rfl] at heq
  norm_num at heq

/-- The free effective resistance on the union of the finite square-centre carpets. -/
noncomputable def freePointResistance (x y : Cell) : ℝ :=
  (exhaustionCapacity edges {x} {y})⁻¹

/-- The finite free point resistances converge whenever both distinct points
belong to some finite carpet block. -/
theorem tendsto_freePointResistance {N : ℕ} {x y : Cell}
    (hx : Occupied N x) (hy : Occupied N y) (hxy : x ≠ y) :
    Tendsto (fun n => resistance (edges n) {x} {y}) atTop (𝓝 (freePointResistance x y)) :=
  tendsto_exhaustionResistance edges_monotone (pointVoltage_admissible hxy)
    (fun n => energy_pointVoltage_le n x) (pointCapacity_pos hx hy hxy)

/-- Once both points are present, enlarging the free network decreases resistance. -/
theorem pointResistance_antitone {n m : ℕ} {x y : Cell} (hnm : n ≤ m)
    (hx : Occupied n x) (hy : Occupied n y) (hxy : x ≠ y) :
    resistance (edges m) {x} {y} ≤ resistance (edges n) {x} {y} :=
  inv_anti₀ (pointCapacity_pos hx hy hxy) (capacity_mono_edges (edges_monotone hnm)
    (pointVoltage_admissible hxy))

/-- The simple graph of positive and negative side adjacencies at a finite level. -/
def finiteGraph (n : ℕ) : SimpleGraph Cell where
  Adj u v := (u,v) ∈ edges n ∨ (v,u) ∈ edges n
  symm := ⟨by intro u v h; exact Or.symm h⟩
  loopless := ⟨by intro u h; exact edge_endpoints_ne (h.elim id id) rfl⟩

/-- The infinite square-centre carpet graph. Vertices outside the union of
occupied blocks are isolated. -/
def infiniteGraph : SimpleGraph Cell where
  Adj u v := ∃ n, (finiteGraph n).Adj u v
  symm := ⟨by rintro u v ⟨n,h⟩; exact ⟨n,h.symm⟩⟩
  loopless := ⟨by rintro u ⟨n,h⟩; exact (finiteGraph n).loopless.irrefl u h⟩

theorem finiteGraph_mono {n N : ℕ} (h : n ≤ N) : finiteGraph n ≤ finiteGraph N :=
  fun _ _ h' => h'.imp (fun he => edges_monotone h he) (fun he => edges_monotone h he)

theorem finiteGraph_le_infinite (n : ℕ) : finiteGraph n ≤ infiniteGraph :=
  fun _ _ h => ⟨n,h⟩

theorem reachable_finite {n : ℕ} {x y : Cell} (hx : Occupied n x) (hy : Occupied n y) :
    (finiteGraph n).Reachable x y := by
  let f (z : Cell) := (finiteGraph n).Reachable (0,0) z
  have hedge (e : Edge) (he : e ∈ edges n) : f e.1 = f e.2 := by
    have hr : (finiteGraph n).Reachable e.1 e.2 :=
      SimpleGraph.Adj.reachable (show (finiteGraph n).Adj e.1 e.2 from Or.inl he)
    exact propext ⟨fun h => h.trans hr, fun h => h.trans hr.symm⟩
  have h₀ : f (0,0) := SimpleGraph.Reachable.rfl
  have h₁ : f x := (eq_origin_of_edge_eq n f hedge hx).symm ▸ h₀
  have h₂ : f y := (eq_origin_of_edge_eq n f hedge hy).symm ▸ h₀
  exact h₁.symm.trans h₂

def blockWindow (b : Cell) : Finset Cell :=
  (Finset.Icc (b.1 - 1) (b.1 + 1)) ×ˢ (Finset.Icc (b.2 - 1) (b.2 + 1))

theorem blockWindow_card (b : Cell) : (blockWindow b).card ≤ 9 := by
  unfold blockWindow
  rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
  exact (Nat.mul_le_mul (by omega : b.1 + 1 + 1 - (b.1 - 1) ≤ 3)
    (by omega : b.2 + 1 + 1 - (b.2 - 1) ≤ 3))

end WeakMono.Carpet
