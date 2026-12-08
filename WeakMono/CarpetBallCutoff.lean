import WeakMono.CarpetSpatial

/-!
# Cutoffs in graph balls of the infinite carpet
-/

open Filter Topology
open scoped BigOperators

namespace WeakMono.Carpet

private abbrev Cell := ℕ × ℕ
private abbrev Edge := Cell × Cell

private theorem walk_along_nat {V : Type*} {G : SimpleGraph V} (u : ℕ → V)
    (L : ℕ) (h : ∀ t < L, G.Adj (u t) (u (t+1))) :
    ∃ w : G.Walk (u 0) (u L), w.length = L := by
  induction L with
  | zero => exact ⟨.nil,rfl⟩
  | succ L ih =>
    obtain ⟨w,hw⟩ := ih (fun t ht => h t (by omega))
    exact ⟨w.concat (h L (by omega)), by rw [SimpleGraph.Walk.length_concat,hw]⟩

private theorem start_of_block_east {n m : ℕ} {b : Cell} (hb : (b,east b) ∈ edges n) :
    ∃ w : (finiteGraph (n+m)).Walk (join m b (0,0)) (join m (east b) (0,0)),
      w.length = 3 ^ m := by
  have hp : (0 : ℕ) < 3 ^ m := by positivity
  have hb' := (mem_edges.mp hb).1
  obtain ⟨w,hw⟩ := walk_along_nat (G := finiteGraph (n+m)) (fun t => join m b (t,0))
    (3 ^ m - 1) (by
      intro t ht
      apply Or.inl
      have hlocal : ((t,0),(t+1,0)) ∈ edges m :=
        mem_edges.mpr ⟨occupied_bottom (by omega),occupied_bottom (by omega),Or.inl rfl⟩
      have hmem : (join m b (t,0),join m b (t+1,0)) ∈ interiorEdges n m b := by
        rw [interiorEdges_eq_map hb']
        exact Finset.mem_map.mpr ⟨_,hlocal,rfl⟩
      exact (Finset.mem_filter.mp hmem).1)
  have he : (join m b (3 ^ m - 1,0),join m (east b) (0,0)) ∈ seamEdges n m (b,east b) :=
    (mem_east_seam hb).2 ⟨0,hp,rfl⟩
  have ha : (finiteGraph (n+m)).Adj (join m b (3 ^ m - 1,0)) (join m (east b) (0,0)) :=
    Or.inl (Finset.mem_filter.mp he).1
  exact ⟨w.concat ha,by rw [SimpleGraph.Walk.length_concat,hw]; omega⟩

private theorem start_of_block_north {n m : ℕ} {b : Cell} (hb : (b,north b) ∈ edges n) :
    ∃ w : (finiteGraph (n+m)).Walk (join m b (0,0)) (join m (north b) (0,0)),
      w.length = 3 ^ m := by
  have hp : (0 : ℕ) < 3 ^ m := by positivity
  have hb' := (mem_edges.mp hb).1
  obtain ⟨w,hw⟩ := walk_along_nat (G := finiteGraph (n+m)) (fun t => join m b (0,t))
    (3 ^ m - 1) (by
      intro t ht
      apply Or.inl
      have hlocal : ((0,t),(0,t+1)) ∈ edges m :=
        mem_edges.mpr ⟨occupied_left (by omega),occupied_left (by omega),Or.inr rfl⟩
      have hmem : (join m b (0,t),join m b (0,t+1)) ∈ interiorEdges n m b := by
        rw [interiorEdges_eq_map hb']
        exact Finset.mem_map.mpr ⟨_,hlocal,rfl⟩
      exact (Finset.mem_filter.mp hmem).1)
  have he : (join m b (0,3 ^ m - 1),join m (north b) (0,0)) ∈ seamEdges n m (b,north b) :=
    (mem_north_seam hb).2 ⟨0,hp,rfl⟩
  have ha : (finiteGraph (n+m)).Adj (join m b (0,3 ^ m - 1)) (join m (north b) (0,0)) :=
    Or.inl (Finset.mem_filter.mp he).1
  exact ⟨w.concat ha,by rw [SimpleGraph.Walk.length_concat,hw]; omega⟩

private theorem start_of_block_step {n m : ℕ} {x y : Cell} (h : (finiteGraph n).Adj x y) :
    ∃ w : (finiteGraph (n+m)).Walk (join m x (0,0)) (join m y (0,0)),
      w.length = 3 ^ m := by
  have forward {a b : Cell} (he : (a,b) ∈ edges n) :
      ∃ w : (finiteGraph (n+m)).Walk (join m a (0,0)) (join m b (0,0)), w.length = 3 ^ m := by
    rcases (mem_edges.mp he).2.2 with rfl | rfl
    · exact start_of_block_east he
    · exact start_of_block_north he
  rcases h with he | he
  · exact forward he
  · obtain ⟨v,hv⟩ := forward he
    exact ⟨v.reverse,by rw [SimpleGraph.Walk.length_reverse,hv]⟩

private theorem lift_origin_walk {n : ℕ} (m : ℕ) {x y : Cell} (w : (finiteGraph n).Walk x y) :
    ∃ v : (finiteGraph (n+m)).Walk (join m x (0,0)) (join m y (0,0)),
      v.length = w.length * 3 ^ m := by
  induction w with
  | nil => exact ⟨.nil,by simp⟩
  | @cons a b c hab w ih =>
    obtain ⟨q,hq⟩ := start_of_block_step (m := m) hab
    obtain ⟨p,hp⟩ := ih
    refine ⟨q.append p,?_⟩
    rw [SimpleGraph.Walk.length_append,hq,hp,SimpleGraph.Walk.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem walk_support_occupied {n : ℕ} {x y : Cell}
    (w : (finiteGraph n).Walk x y) (hx : Occupied n x) :
    ∀ z ∈ w.support, Occupied n z := by
  induction w with
  | nil =>
    intro z hz
    obtain rfl := SimpleGraph.Walk.mem_support_nil_iff.mp hz
    exact hx
  | @cons a b c hab w ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx
    · have hbo : Occupied n b :=
        hab.elim (fun h => (mem_edges.mp h).2.1) (fun h => (mem_edges.mp h).1)
      exact ih hbo z hz

private theorem levelOne_origin_walk {x : Cell} (hx : Occupied 1 x) :
    ∃ w : (finiteGraph 1).Walk x (0,0), w.length ≤ 7 := by
  have hr := reachable_finite hx (occupied_bottom (n := 1) (a := 0) (by decide))
  obtain ⟨w⟩ := hr
  let s := squares 1
  have hw (z : Cell) (hz : z ∈ w.support) : z ∈ (↑s : Set Cell) :=
    mem_squares.mpr (walk_support_occupied w hx z hz)
  let q := w.induce (↑s : Set Cell) hw
  have hqr : ((finiteGraph 1).induce (↑s : Set Cell)).Reachable
      ⟨x,hw _ w.start_mem_support⟩ ⟨(0,0),hw _ w.end_mem_support⟩ := ⟨q⟩
  obtain ⟨p,hp⟩ := hqr.exists_isPath
  have hcard : Fintype.card ↥(↑s : Set Cell) = 8 := by
    change Fintype.card ↥s = 8
    rw [Fintype.card_coe,squares_card]
    decide
  have hlen := hp.length_lt
  rw [hcard] at hlen
  let I : ((finiteGraph 1).induce (↑s : Set Cell)) →g finiteGraph 1 :=
    ⟨Subtype.val, fun {_ _} he => he⟩
  exact ⟨p.map I,by rw [SimpleGraph.Walk.length_map]; omega⟩

theorem translate_walk {n m : ℕ} {b : Cell} (hb : Occupied n b) {u v : Cell}
    (w : (finiteGraph m).Walk u v) :
    ∃ p : (finiteGraph (n+m)).Walk (join m b u) (join m b v), p.length = w.length := by
  let I : finiteGraph m →g finiteGraph (n+m) := ⟨join m b, by
    intro x y he
    have forward {c d : Cell} (h : (c,d) ∈ edges m) : (join m b c, join m b d) ∈ edges (n+m) := by
      have hi : (join m b c, join m b d) ∈ interiorEdges n m b := by
        rw [interiorEdges_eq_map hb]
        exact Finset.mem_map.mpr ⟨_,h,rfl⟩
      exact (Finset.mem_filter.mp hi).1
    exact he.imp forward forward⟩
  exact ⟨w.map I,SimpleGraph.Walk.length_map _ _⟩

/-- Each occupied vertex has a short path to the origin within its own block. -/
theorem exists_origin_walk {n : ℕ} {x : Cell} (hx : Occupied n x) :
    ∃ w : (finiteGraph n).Walk x (0,0), w.length ≤ 4 * 3 ^ n := by
  induction n generalizing x with
  | zero =>
    have heq : x = (0,0) := Prod.ext (by simpa using hx.1) (by simpa using hx.2.1)
    subst x
    exact ⟨.nil,by simp⟩
  | succ n ih =>
    have hn : n + 1 = 1 + n := Nat.add_comm _ _
    rw [hn] at hx ⊢
    obtain ⟨hb,hu⟩ := (occupied_iff_block_offset 1 n x).mp hx
    obtain ⟨w,hw⟩ := ih hu
    obtain ⟨p,hp⟩ := translate_walk hb w
    obtain ⟨w₁,hw₁⟩ := levelOne_origin_walk hb
    obtain ⟨q,hq⟩ := lift_origin_walk n w₁
    have h₀ : join n (0,0) (0,0) = (0,0) := by simp [join]
    refine ⟨(p.append q).copy (join_block_offset n x) h₀,?_⟩
    rw [SimpleGraph.Walk.length_copy,SimpleGraph.Walk.length_append,hp,hq,pow_add,pow_one]
    have hprod := Nat.mul_le_mul_right (3 ^ n) hw₁
    omega


private theorem occupied_of_inside {n N : ℕ} {u : Cell} (hu : Occupied N u)
    (hx : u.1 < 3 ^ n) (hy : u.2 < 3 ^ n) : Occupied n u := by
  by_cases hn : N ≤ n
  · exact occupied_mono hn hu
  · exact ⟨hx,hy,fun k hk => hu.2.2 k (by omega)⟩

private theorem inside_of_blockWindow_margin {n m : ℕ} {b u : Cell}
    (h₁ : b.1 + 2 < 3 ^ n) (h₂ : b.2 + 2 < 3 ^ n)
    (h : block m u ∈ blockWindow b) :
    u.1 + 1 < 3 ^ (n+m) ∧ u.2 + 1 < 3 ^ (n+m) := by
  have hp : (0 : ℕ) < 3 ^ m := by positivity
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
  have hx' : u.1 / 3 ^ m ≤ b.1 + 1 := (Finset.mem_Icc.mp hx).2
  have hy' : u.2 / 3 ^ m ≤ b.2 + 1 := (Finset.mem_Icc.mp hy).2
  have helper (a b : ℕ) (hab : a / 3 ^ m ≤ b+1) (hb : b+2 < 3 ^ n) :
      a + 1 < 3 ^ (n+m) := by
    have hu : a < (a / 3 ^ m + 1) * 3 ^ m :=
      (Nat.div_lt_iff_lt_mul hp).1 (Nat.lt_succ_self _)
    have hlt : a / 3 ^ m + 1 < 3 ^ n := by omega
    have hmul := Nat.mul_lt_mul_of_pos_right hlt hp
    rw [pow_add]
    omega
  exact ⟨helper u.1 b.1 hx' h₁, helper u.2 b.2 hy' h₂⟩

private theorem cutoff_energy_exhaustion {n m : ℕ} {b : Cell} {F : Cell → ℝ}
    (h₁ : b.1 + 2 < 3 ^ n) (h₂ : b.2 + 2 < 3 ^ n)
    (hF : ∀ u, F u ≠ 0 → block m u ∈ blockWindow b) (N : ℕ) :
    energy (edges N) F ≤ energy (edges (n+m)) F := by
  let common := (edges N).filter (· ∈ edges (n+m))
  have hsub : common ⊆ edges N := Finset.filter_subset _ _
  have hedge {x y : Cell} (he : (x,y) ∈ edges N) (hnz : F x ≠ 0 ∨ F y ≠ 0) :
      (x,y) ∈ edges (n+m) := by
    obtain ⟨hx,hy,hstep⟩ := mem_edges.mp he
    have hinside :
        (x.1 < 3 ^ (n+m) ∧ x.2 < 3 ^ (n+m)) ∧ y.1 < 3 ^ (n+m) ∧ y.2 < 3 ^ (n+m) := by
      rcases hnz with h | h
      · obtain ⟨h₁',h₂'⟩ := inside_of_blockWindow_margin h₁ h₂ (hF x h)
        rcases hstep with rfl | rfl <;> simp only [east,north] <;> omega
      · obtain ⟨h₁',h₂'⟩ := inside_of_blockWindow_margin h₁ h₂ (hF y h)
        rcases hstep with rfl | rfl <;> simp only [east,north] at * <;> omega
    exact mem_edges.mpr
      ⟨occupied_of_inside hx hinside.1.1 hinside.1.2,
        occupied_of_inside hy hinside.2.1 hinside.2.2,hstep⟩
  have heq : energy (edges N) F = energy common F := by
    unfold energy
    symm
    apply Finset.sum_subset hsub
    rintro ⟨x,y⟩ he hnon
    have h0 : ¬ (F x ≠ 0 ∨ F y ≠ 0) := fun hnz => hnon (Finset.mem_filter.mpr ⟨he,hedge he hnz⟩)
    have hx : F x = 0 := Classical.byContradiction fun h => h0 (Or.inl h)
    have hy : F y = 0 := Classical.byContradiction fun h => h0 (Or.inr h)
    simp [drop,hx,hy]
  rw [heq]
  exact energy_mono_edges (fun _ he => (Finset.mem_filter.mp he).2) F

private theorem reach_block_origin {n m : ℕ} {x : Cell} (hx : Occupied (n+m) x) :
    ∃ w : (finiteGraph (n+m)).Walk x (join m (block m x) (0,0)), w.length ≤ 4 * 3 ^ m := by
  obtain ⟨hb,hu⟩ := (occupied_iff_block_offset n m x).mp hx
  obtain ⟨p,hp⟩ := exists_origin_walk hu
  obtain ⟨w,hw⟩ := translate_walk hb p
  refine ⟨w.copy (join_block_offset m x) rfl,?_⟩
  rwa [SimpleGraph.Walk.length_copy,hw]

private theorem cutoff_dist_le {n m : ℕ} {x y : Cell}
    (hx : Occupied (n+m) x) (hy : Occupied (n+m) y)
    (r : (finiteGraph n).Walk (block m y) (block m x)) (hr : r.length ≤ 3) :
    infiniteGraph.dist y x ≤ 11 * 3 ^ m := by
  obtain ⟨p,hp⟩ := reach_block_origin hy
  obtain ⟨q,hq⟩ := reach_block_origin hx
  obtain ⟨s,hs⟩ := lift_origin_walk m r
  let w := ((p.append s).append q.reverse).mapLe (finiteGraph_le_infinite (n+m))
  apply (SimpleGraph.dist_le w).trans
  dsimp only [w]
  rw [SimpleGraph.Walk.length_mapLe,SimpleGraph.Walk.length_append,
    SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_reverse,hs]
  have hprod := Nat.mul_le_mul_right (3 ^ m) hr
  omega

/-- A block cutoff on the infinite carpet, supported within graph distance
eleven times the side length from the chosen vertex. -/
theorem exists_infinite_block_cutoff {N m : ℕ} {y : Cell} (hy : Occupied N y) (hm : 0 < m) :
    ∃ F : Cell → ℝ, F y = 1 ∧
      (∀ u, 0 ≤ F u ∧ F u ≤ 1) ∧
      (∀ {K : ℕ} {u : Cell}, Occupied K u → F u ≠ 0 → infiniteGraph.dist y u ≤ 11 * 3 ^ m) ∧
      (∀ K, energy (edges K) F ≤ 576 / crossingResistance m) := by
  let b := block m y
  let n := max N (max b.1 b.2 + 3)
  have hn : N ≤ n + m := (le_max_left N _).trans (Nat.le_add_right n m)
  have hyn := occupied_mono hn hy
  have hb : Occupied n b := ((occupied_iff_block_offset n m y).mp hyn).1
  have hlarge : n < (3 : ℕ) ^ n := Nat.lt_pow_self (by decide)
  have hb₁ : b.1 + 2 < 3 ^ n :=
    (Nat.lt_of_lt_of_le (by omega : b.1 + 2 < max b.1 b.2 + 3) (le_max_right N _)).trans hlarge
  have hb₂ : b.2 + 2 < 3 ^ n :=
    (Nat.lt_of_lt_of_le (by omega : b.2 + 2 < max b.1 b.2 + 3) (le_max_right N _)).trans hlarge
  obtain ⟨F,hF,hcenter,hsupport,hE⟩ := exists_block_cutoff hm (n := n) hb
  refine ⟨F,hcenter y rfl,hF,?_,?_⟩
  · intro K u hu hnon
    obtain ⟨hwin,w,hw⟩ := hsupport u hnon
    obtain ⟨hu₁,hu₂⟩ := inside_of_blockWindow_margin hb₁ hb₂ hwin
    exact cutoff_dist_le (occupied_of_inside hu (by omega) (by omega)) hyn w hw
  · intro K
    exact (cutoff_energy_exhaustion hb₁ hb₂ (fun u hu => (hsupport u hu).1) K).trans hE

/-- At each triadic radius a cutoff equals one at the center, vanishes off
the closed ball of radius four times that radius, and has uniformly bounded
energy on the exhaustion at the inverse crossing scale. -/
theorem exists_triadic_ball_cutoff {N : ℕ} {y : Cell} (hy : Occupied N y) (k : ℕ) :
    ∃ F : Cell → ℝ, F y = 1 ∧
      (∀ u, 0 ≤ F u ∧ F u ≤ 1) ∧
      (∀ {K : ℕ} {u : Cell}, Occupied K u → 4 * 3 ^ k < infiniteGraph.dist y u → F u = 0) ∧
      (∀ K, energy (edges K) F ≤ 20000 / crossingScale ^ k) := by
  by_cases hk : k ≤ 1
  · refine ⟨pointVoltage y,by simp [pointVoltage],?_,?_,?_⟩
    · intro u
      by_cases he : u = y <;> simp [pointVoltage,he]
    · intro K u _ hd
      have hne : u ≠ y := by
        intro he
        subst u
        simp at hd
      simp [pointVoltage,hne]
    · intro K
      refine (energy_pointVoltage_le K y).trans ?_
      apply (le_div_iff₀ (pow_pos crossingScale_pos _)).2
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · norm_num
      · rw [pow_one]
        linarith [crossingScale_le_three_halves]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hm : 0 < m := by omega
  obtain ⟨F,hyF,hFrange,hsupport,hE⟩ := exists_infinite_block_cutoff hy hm
  refine ⟨F,hyF,hFrange,?_,?_⟩
  · intro K u hu he
    by_contra hn
    have hdist := hsupport hu hn
    rw [pow_succ] at he
    omega
  · intro K
    refine (hE K).trans ?_
    have hp : 0 < crossingScale ^ m := pow_pos crossingScale_pos _
    have hlower := (crossingResistance_scale_bounds hm).1
    calc
      _ ≤ 576 / (crossingScale ^ m / 19) :=
        div_le_div_of_nonneg_left (by norm_num) (div_pos hp (by norm_num)) hlower
      _ ≤ _ := by
        rw [div_div_eq_mul_div, pow_succ]
        apply (div_le_div_iff₀ hp (mul_pos hp crossingScale_pos)).2
        have hmul := mul_le_mul_of_nonneg_right crossingScale_le_three_halves hp.le
        nlinarith

/-- The capacity between the center and the exterior of the closed triadic ball
has the uniform inverse-scale bound. -/
theorem triadic_ball_capacity_le {N : ℕ} {y : Cell} (hy : Occupied N y) (k : ℕ) :
    exhaustionCapacity edges {y}
      {u | (∃ L, Occupied L u) ∧ 4 * 3 ^ k < infiniteGraph.dist y u} ≤
      20000 / crossingScale ^ k := by
  obtain ⟨F,hyF,_,hF,hE⟩ := exists_triadic_ball_cutoff hy k
  unfold exhaustionCapacity
  refine csInf_le ?_ ⟨F, ?_, hE⟩
  · exact ⟨0, by
      rintro a ⟨g,_,hg⟩
      exact (energy_nonneg _ _).trans (hg 0)⟩
  · constructor
    · intro u hu
      have h : u = y := hu
      rwa [h]
    · rintro u ⟨⟨L,hu⟩,hd⟩
      exact hF hu hd

end WeakMono.Carpet
