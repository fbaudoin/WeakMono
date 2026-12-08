import WeakMono.Basic
import WeakMono.CarpetBallCutoff

/-!
# The weighted graph of the infinite carpet

The vertex set consists of occupied cell centres. Side adjacency defines the
unweighted graph, and adding a holding conductance equal to the degree makes
its simple random walk lazy.
-/

open scoped BigOperators NNReal ENNReal Classical

namespace WeakMono.Carpet

private abbrev Cell := ℕ × ℕ

/-- The vertices of the carpet, represented by the lower-left corners of its
unit squares. -/
abbrev Vertex := {x : Cell // ∃ n, Occupied n x}

private theorem adj_occupied {x y : Cell} (h : infiniteGraph.Adj x y) :
    (∃ n, Occupied n x) ∧ (∃ n, Occupied n y) := by
  obtain ⟨n,h⟩ := h
  rcases h with h | h
  · exact ⟨⟨n,(mem_edges.mp h).1⟩,⟨n,(mem_edges.mp h).2.1⟩⟩
  · exact ⟨⟨n,(mem_edges.mp h).2.1⟩,⟨n,(mem_edges.mp h).1⟩⟩

private def candidates (x : Cell) : Finset Cell :=
  {east x, north x, (x.1-1,x.2), (x.1,x.2-1)}

private theorem adj_mem_candidates {x y : Cell} (h : infiniteGraph.Adj x y) : y ∈ candidates x := by
  obtain ⟨n,h⟩ := h
  rcases h with h | h
  · rcases (mem_edges.mp h).2.2 with rfl | rfl <;> simp [candidates]
  · rcases (mem_edges.mp h).2.2 with rfl | rfl <;> simp [candidates,east,north]

private noncomputable def neighborCells (x : Vertex) : Finset Cell := by
  classical
  exact (candidates x).filter (infiniteGraph.Adj x)

private theorem mem_neighborCells (x : Vertex) (y : Cell) :
    y ∈ neighborCells x ↔ infiniteGraph.Adj x y := by
  classical
  simp only [neighborCells,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨adj_mem_candidates h,h⟩⟩

private noncomputable def neighbors (x : Vertex) : Finset Vertex :=
  (neighborCells x).attach.map
    ⟨fun y : ↥(neighborCells x) => ⟨y,(adj_occupied ((mem_neighborCells x y).mp y.property)).2⟩,
      fun _ _ h => Subtype.ext (congrArg (fun z : Vertex => z.val) h)⟩

private theorem mem_neighbors (x y : Vertex) : y ∈ neighbors x ↔ infiniteGraph.Adj x y := by
  unfold neighbors
  rw [Finset.mem_map]
  constructor
  · rintro ⟨z,_,hz⟩
    have he : z.val = y.val := congrArg Subtype.val hz
    exact he ▸ (mem_neighborCells x z).mp z.property
  · intro h
    let z : ↥(neighborCells x) := ⟨y,(mem_neighborCells x y).mpr h⟩
    exact ⟨z,Finset.mem_attach _ _,Subtype.ext rfl⟩

private noncomputable def degree (x : Vertex) : ℕ := (neighbors x).card

private theorem degree_le_four (x : Vertex) : degree x ≤ 4 := by
  classical
  have h : (candidates x).card ≤ 4 := by
    unfold candidates
    have h₁ := Finset.card_insert_le (a := east (x : Cell))
      (s := ({north x, ((x : Cell).1-1,(x : Cell).2), ((x : Cell).1,(x : Cell).2-1)} : Finset Cell))
    have h₂ := Finset.card_insert_le (a := north (x : Cell))
      (s := ({((x : Cell).1-1,(x : Cell).2), ((x : Cell).1,(x : Cell).2-1)} : Finset Cell))
    have h₃ := Finset.card_insert_le (a := ((x : Cell).1-1,(x : Cell).2))
      (s := ({((x : Cell).1,(x : Cell).2-1)} : Finset Cell))
    simp only [Finset.card_singleton] at h₃
    omega
  unfold degree neighbors
  rw [Finset.card_map, Finset.card_attach]
  exact (Finset.card_filter_le _ _).trans h

private theorem infinite_reachable (x y : Vertex) : infiniteGraph.Reachable x y := by
  obtain ⟨n,hx⟩ := x.property
  obtain ⟨m,hy⟩ := y.property
  exact (reachable_finite (occupied_mono (le_max_left n m) hx) (occupied_mono (le_max_right n m) hy)).map
    (SimpleGraph.Hom.ofLE (finiteGraph_le_infinite (max n m)))

private theorem degree_pos (x : Vertex) : 0 < degree x := by
  let o : Vertex := ⟨(0,0),⟨1,occupied_bottom (n := 1) (by decide)⟩⟩
  let u : Vertex := ⟨(1,0),⟨1,occupied_bottom (n := 1) (by decide)⟩⟩
  have hou : (o : Cell) ≠ u := by decide
  have hex {a b : Cell} (w : infiniteGraph.Walk a b) (hab : a ≠ b) : ∃ c, infiniteGraph.Adj a c := by
    cases w with
    | nil => exact (hab rfl).elim
    | cons h _ => exact ⟨_,h⟩
  have h (z : Vertex) (hz : (x : Cell) ≠ z) : 0 < degree x := by
    obtain ⟨w⟩ := infinite_reachable x z
    obtain ⟨y,hy⟩ := hex w hz
    exact Finset.card_pos.mpr ⟨⟨y,(adj_occupied hy).2⟩,(mem_neighbors x _).mpr hy⟩
  by_cases hx : (x : Cell) = o
  · exact h u (hx ▸ hou)
  · exact h o hx

private noncomputable def carpetConductance (x y : Vertex) : ℝ≥0 := by
  classical
  exact if x = y then (degree x : ℝ≥0) else if infiniteGraph.Adj x y then 1 else 0

private theorem carpetConductance_self (x : Vertex) : carpetConductance x x = degree x := by
  classical
  simp [carpetConductance]

private theorem carpetConductance_of_ne {x y : Vertex} (h : x ≠ y) :
    carpetConductance x y = if infiniteGraph.Adj x y then 1 else 0 := by
  classical
  simp [carpetConductance,h]

private theorem self_not_mem_neighbors (x : Vertex) : x ∉ neighbors x :=
  fun h => infiniteGraph.loopless.irrefl x ((mem_neighbors x x).mp h)

private theorem sum_carpetConductance (x : Vertex) :
    ∑ y ∈ insert x (neighbors x), carpetConductance x y = 2*(degree x : ℝ≥0) := by
  rw [Finset.sum_insert (self_not_mem_neighbors x),carpetConductance_self]
  have he (y : Vertex) (hy : y ∈ neighbors x) : carpetConductance x y = 1 := by
    have h := (mem_neighbors x y).mp hy
    have hn : x ≠ y := fun e => infiniteGraph.loopless.irrefl x (e.symm ▸ h)
    simp [carpetConductance_of_ne hn,h]
  rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, mul_one, degree,two_mul]

/-- The lazy simple random walk on the carpet. Off-diagonal conductances are
one, and each loop has conductance equal to the vertex degree. -/
noncomputable def graph : WeightedGraph Vertex where
  c := carpetConductance
  symm := by
    intro x y
    by_cases h : x = y
    · subst y
      rfl
    · rw [carpetConductance_of_ne h,carpetConductance_of_ne (Ne.symm h)]
      have he : infiniteGraph.Adj x y ↔ infiniteGraph.Adj y x := ⟨fun h => h.symm,fun h => h.symm⟩
      simp only [he]
  nbr x := insert x (neighbors x)
  c_eq_zero := by
    intro x y hy
    have hne : x ≠ y := fun h => hy (h ▸ Finset.mem_insert_self _ _)
    have hadj : ¬ infiniteGraph.Adj x y :=
      fun h => hy (Finset.mem_insert_of_mem ((mem_neighbors x y).mpr h))
    simp [carpetConductance_of_ne hne,hadj]
  mass_pos x := by
    rw [sum_carpetConductance]
    have hd := degree_pos x
    positivity

theorem graph_m (x : Vertex) : graph.m x = 2*(degree x : ℝ≥0) := sum_carpetConductance x

theorem graph_m_ge_two (x : Vertex) : (2 : ℝ) ≤ graph.m x := by
  have hm : (graph.m x : ℝ) = 2*(degree x : ℝ) := by exact_mod_cast graph_m x
  have hd : (1 : ℝ) ≤ degree x := by exact_mod_cast degree_pos x
  linarith

theorem graph_adj (x y : Vertex) : graph.toSimpleGraph.Adj x y ↔ infiniteGraph.Adj x y := by
  constructor
  · rintro ⟨hne,h⟩
    by_contra hbad
    exact h (by change carpetConductance x y = 0; simp [carpetConductance_of_ne hne,hbad])
  · intro h
    have hne : x ≠ y := fun e => infiniteGraph.loopless.irrefl x (e.symm ▸ h)
    exact ⟨hne,by change carpetConductance x y ≠ 0; simp [carpetConductance_of_ne hne,h]⟩

theorem graph_c_of_ne (x y : Vertex) (h : x ≠ y) :
    graph.c x y = if infiniteGraph.Adj x y then 1 else 0 := carpetConductance_of_ne h

/-- The carpet graph has holding probability exactly one half. -/
theorem graph_trans_self (x : Vertex) : graph.trans x x = 1/2 := by
  rw [WeightedGraph.trans,graph_m]
  change carpetConductance x x / (2*(degree x : ℝ≥0)) = 1/2
  rw [carpetConductance_self]
  have hd : (degree x : ℝ≥0) ≠ 0 := by exact_mod_cast (degree_pos x).ne'
  field_simp [hd]

theorem graph_diagLB : graph.DiagLB (1/2) := ⟨by norm_num,fun x => (graph_trans_self x).ge⟩

/-- Every off-diagonal transition along an edge has probability at least `1/8`. -/
theorem graph_edgeLB : graph.EdgeLB (1/8) := by
  refine ⟨by norm_num,fun x y h => ?_⟩
  have hm : 0 < graph.m x := graph.m_pos x
  have hc : graph.c x y = 1 := by
    change carpetConductance x y = 1
    simp [carpetConductance_of_ne h.1,(graph_adj x y).mp h]
  rw [WeightedGraph.trans,hc]
  apply one_div_le_one_div_of_le hm
  rw [graph_m]
  have hd : (degree x : ℝ≥0) ≤ 4 := by exact_mod_cast degree_le_four x
  exact (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ≥0) ≤ 2)).trans (by norm_num)

private def graphHom : graph.toSimpleGraph →g infiniteGraph :=
  ⟨Subtype.val, fun h => (graph_adj _ _).mp h⟩

private theorem lift_walk {x y : Cell} (w : infiniteGraph.Walk x y)
    (hx : ∃ n, Occupied n x) (hy : ∃ n, Occupied n y) :
    ∃ v : graph.toSimpleGraph.Walk ⟨x,hx⟩ ⟨y,hy⟩, v.length = w.length := by
  induction w with
  | nil => exact ⟨.nil,rfl⟩
  | @cons a b c hab w ih =>
    obtain ⟨v,hv⟩ := ih (adj_occupied hab).2 hy
    exact ⟨.cons ((graph_adj _ _).2 hab) v,by simp [hv]⟩

theorem graph_connected : graph.Connected := by
  have : Nonempty Vertex := ⟨⟨(0,0),⟨1,occupied_bottom (n := 1) (by decide)⟩⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨w⟩ := infinite_reachable x y
  obtain ⟨v,_⟩ := lift_walk w x.property y.property
  exact ⟨v⟩

/-- Removing isolated unoccupied sites preserves distances between vertices. -/
theorem graph_dist (x y : Vertex) : graph.dist x y = infiniteGraph.dist x y := by
  refine le_antisymm ?_ ?_
  · obtain ⟨w,hw⟩ := (infinite_reachable x y).exists_walk_length_eq_dist
    obtain ⟨v,hv⟩ := lift_walk w x.property y.property
    exact (SimpleGraph.dist_le v).trans_eq (hv.trans hw)
  · obtain ⟨v,hv⟩ := graph_connected.exists_walk_length_eq_dist x y
    exact (SimpleGraph.dist_le (v.map graphHom)).trans_eq (by simpa only [SimpleGraph.Walk.length_map, WeightedGraph.dist] using hv)

end WeakMono.Carpet

namespace WeakMono.Carpet

/-- The volume dimension of the carpet. -/
noncomputable def volumeDimension : ℝ := Real.log 8 / Real.log 3

theorem volumeDimension_pos : 0 < volumeDimension := by
  unfold volumeDimension
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

private theorem three_pow_volumeDimension : (3 : ℝ)^volumeDimension = 8 := by
  rw [volumeDimension, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h : Real.log 3 * (Real.log 8 / Real.log 3) = Real.log 8 := by
    rw [mul_comm,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne']
  rw [h, Real.exp_log (by norm_num : (0 : ℝ) < 8)]

private theorem triadic_card_power (m : ℕ) : ((3 : ℝ)^m)^volumeDimension = (8 : ℝ)^m := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm, Real.rpow_mul_natCast
    (by norm_num : (0 : ℝ) ≤ 3), three_pow_volumeDimension]

private theorem occupied_block_offset (m : ℕ) (x : Vertex) :
    (∃ n, Occupied n (block m x)) ∧ Occupied m (offset m x) := by
  obtain ⟨k,hx⟩ := x.property
  obtain ⟨hb,ho⟩ := (occupied_iff_block_offset k m x).mp (occupied_mono (Nat.le_add_right k m) hx)
  exact ⟨⟨k,hb⟩,ho⟩

private theorem graph_ball_card_upper (x : Vertex) (l m : ℕ) (hl : l ≤ 3^m) :
    (graph.ballF l x).card ≤ 9 * 8^m := by
  let F : Vertex → Cell × Cell := fun y => (block m y,offset m y)
  have hmaps : Set.MapsTo F (↑(graph.ballF l x) : Set Vertex)
      (↑(blockWindow (block m x) ×ˢ squares m) : Set (Cell × Cell)) := by
    intro y hy
    have hd := (graph.mem_ballF graph_connected).mp hy
    rw [graph_dist] at hd
    obtain ⟨w,hw⟩ := (infinite_reachable x y).exists_walk_length_eq_dist
    obtain ⟨k,v,hv⟩ := walk_in_finite_graph w
    have hv' : v.length ≤ 3^m := (hv.trans hw).le.trans (hd.trans hl)
    obtain ⟨a,b⟩ := walk_support_coordinate v Prod.fst (Or.inl rfl) y v.end_mem_support
    obtain ⟨c,d⟩ := walk_support_coordinate v Prod.snd (Or.inr rfl) y v.end_mem_support
    refine Finset.mem_product.mpr ⟨?_,mem_squares.mpr (occupied_block_offset m y).2⟩
    unfold blockWindow
    apply Finset.mem_product.mpr
    rw [Finset.mem_Icc,Finset.mem_Icc]
    exact ⟨coarse_coord_bounds (by positivity : 0 < (3 : ℕ)^m) (by omega : (y : Cell).1 ≤ (x : Cell).1+3^m)
      (by omega : (x : Cell).1 ≤ (y : Cell).1+3^m),
      coarse_coord_bounds (by positivity : 0 < (3 : ℕ)^m) (by omega : (y : Cell).2 ≤ (x : Cell).2+3^m)
      (by omega : (x : Cell).2 ≤ (y : Cell).2+3^m)⟩
  have hinj : (↑(graph.ballF l x) : Set Vertex).InjOn F := by
    intro y _ z _ he
    have hb : block m y = block m z := congrArg Prod.fst he
    have ho : offset m y = offset m z := congrArg Prod.snd he
    apply Subtype.ext
    simpa only [join_block_offset] using congrArg₂ (join m) hb ho
  calc
    _ ≤ (blockWindow (block m x) ×ˢ squares m).card := Finset.card_le_card_of_injOn F hmaps hinj
    _ ≤ _ := by
      rw [Finset.card_product,squares_card]
      exact Nat.mul_le_mul_right _ (blockWindow_card _)

private theorem graph_ball_card_lower (x : Vertex) (l m : ℕ) (hl : 8*3^m ≤ l) :
    8^m ≤ (graph.ballF l x).card := by
  obtain ⟨⟨k,hb⟩,hx⟩ := occupied_block_offset m x
  let F : ↥(squares m) → Vertex := fun u => ⟨join m (block m x) u,
    ⟨k+m,occupied_join hb (mem_squares.mp u.property)⟩⟩
  have hmaps : Set.MapsTo F (↑((squares m).attach) : Set ↥(squares m))
      (↑(graph.ballF l x) : Set Vertex) := by
    intro u _
    apply (graph.mem_ballF graph_connected).mpr
    rw [graph_dist]
    obtain ⟨p,hp⟩ := exists_origin_walk hx
    obtain ⟨q,hq⟩ := exists_origin_walk (mem_squares.mp u.property)
    obtain ⟨w₁,hw₁⟩ := translate_walk hb p
    obtain ⟨w₂,hw₂⟩ := translate_walk hb q
    have he := SimpleGraph.dist_le ((w₁.append w₂.reverse).mapLe (finiteGraph_le_infinite (k+m)))
    simp only [SimpleGraph.Walk.length_mapLe,SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_reverse,
      hw₁,hw₂,join_block_offset] at he
    exact he.trans (by omega)
  have hinj : (↑((squares m).attach) : Set ↥(squares m)).InjOn F := by
    intro u _ v _ h
    apply Subtype.ext
    exact (joinEmbedding m (block m x)).injective (congrArg Subtype.val h)
  have h := Finset.card_le_card_of_injOn F hmaps hinj
  simpa only [Finset.card_attach,squares_card] using h

private theorem graph_VB_card (x : Vertex) (l : ℕ) :
    2*((graph.ballF l x).card : ℝ) ≤ graph.VB l x ∧
      graph.VB l x ≤ 8*((graph.ballF l x).card : ℝ) := by
  have hm (y : Vertex) : (graph.m y : ℝ) = 2*(degree y : ℝ) := by exact_mod_cast graph_m y
  have hlo (y : Vertex) : (2 : ℝ) ≤ graph.m y := by
    rw [hm]
    have h : 1 ≤ (degree y : ℝ) := by exact_mod_cast degree_pos y
    linarith
  have hup (y : Vertex) : (graph.m y : ℝ) ≤ 8 := by
    rw [hm]
    have h : (degree y : ℝ) ≤ 4 := by exact_mod_cast degree_le_four y
    linarith
  constructor
  · calc
      _ = ∑ _ ∈ graph.ballF l x, (2 : ℝ) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun y _ => hlo y
  · calc
      _ ≤ ∑ _ ∈ graph.ballF l x, (8 : ℝ) := Finset.sum_le_sum fun y _ => hup y
      _ = _ := by simp [mul_comm]

private theorem exists_triadic_gt (r : ℝ) : ∃ k : ℕ, r < (3 : ℝ)^k := by
  have hpow (k : ℕ) : (k : ℝ) ≤ (3 : ℝ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      push_cast
      have h : (1 : ℝ) ≤ 3^k := one_le_pow₀ (by norm_num)
      linarith
  obtain ⟨k,hk⟩ := exists_nat_gt r
  exact ⟨k,hk.trans_le (hpow k)⟩

private theorem graph_Vol_floor (x : Vertex) (r : ℝ) (hr : 0 ≤ r) :
    graph.Vol x r = ENNReal.ofReal (graph.VB ⌊r⌋₊ x) := by
  rw [← graph.Vol_eq_ofReal_VB graph_connected,graph.Vol_eq_tsum,graph.Vol_eq_tsum]
  refine tsum_congr fun y => ?_
  by_cases hy : (graph.dist x y : ℝ) ≤ r
  · rw [ite_eq_left hy, ite_eq_left (show (graph.dist x y : ℝ) ≤ (⌊r⌋₊ : ℝ) from by
      exact_mod_cast Nat.le_floor hy)]
  · rw [ite_eq_right hy, ite_eq_right (fun h => hy (h.trans (Nat.floor_le hr)))]

/-- The weighted carpet has uniform two-sided volume growth with dimension
`log(8)/log(3)`. -/
theorem graph_volGrowth : graph.VolGrowth volumeDimension := by
  let c : ℝ := 2/(24 : ℝ)^volumeDimension
  let C : ℝ := 72*(3 : ℝ)^volumeDimension
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨c.toNNReal,C.toNNReal,by simpa using hc,?_⟩
  intro x r hr
  have hr' : 0 < r := by linarith
  rw [graph_Vol_floor x r hr'.le, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ hc.le, Real.coe_toNNReal _ hC.le, ← ENNReal.ofReal_mul hc.le,
    ← ENNReal.ofReal_mul hC.le]
  have hv := graph_VB_card x ⌊r⌋₊
  constructor <;> apply ENNReal.ofReal_le_ofReal
  · have hex : ∃ k : ℕ, r < 24*(3 : ℝ)^k := by
      obtain ⟨k,hk⟩ := exists_triadic_gt (r/24)
      exact ⟨k,by linarith⟩
    let m := Nat.find hex
    have hm : r < 24*(3 : ℝ)^m := Nat.find_spec hex
    have hpow : r^volumeDimension ≤ (24 : ℝ)^volumeDimension*(8 : ℝ)^m := by
      have h := Real.rpow_le_rpow hr'.le hm.le volumeDimension_pos.le
      rwa [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 24) (by positivity),triadic_card_power] at h
    have hcard : 8^m ≤ (graph.ballF ⌊r⌋₊ x).card := by
      rcases Nat.eq_zero_or_pos m with hz | hp
      · have hx : x ∈ graph.ballF ⌊r⌋₊ x := (graph.mem_ballF graph_connected).mpr (by simp [graph.dist_self'])
        simpa [hz] using (Finset.card_pos.mpr ⟨x,hx⟩)
      · have hnot := Nat.find_min hex (show m-1 < m by omega)
        have hle : 8*(3 : ℝ)^m ≤ r := by
          have he : (3 : ℝ)^m = (3 : ℝ)^(m-1)*3 := by
            conv_lhs => rw [show m=m-1+1 by omega, pow_succ]
          rw [he]
          linarith [le_of_not_gt hnot]
        exact graph_ball_card_lower x _ m (Nat.le_floor (by exact_mod_cast hle))
    calc
      _ ≤ c*((24 : ℝ)^volumeDimension*(8 : ℝ)^m) := mul_le_mul_of_nonneg_left hpow hc.le
      _ = 2*(8 : ℝ)^m := by dsimp only [c]; rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by norm_num)).trans hv.1
  · have hex : ∃ k : ℕ, r ≤ (3 : ℝ)^k := by
      obtain ⟨k,hk⟩ := exists_triadic_gt r
      exact ⟨k,hk.le⟩
    let m := Nat.find hex
    have hm : r ≤ (3 : ℝ)^m := Nat.find_spec hex
    have hmr : (3 : ℝ)^m ≤ 3*r := by
      rcases Nat.eq_zero_or_pos m with hz | hp
      · rw [hz,pow_zero]
        linarith
      · have hnot := Nat.find_min hex (show m-1 < m by omega)
        have he : (3 : ℝ)^m = (3 : ℝ)^(m-1)*3 := by
          conv_lhs => rw [show m=m-1+1 by omega,pow_succ]
        rw [he]
        linarith [lt_of_not_ge hnot]
    have hl : ⌊r⌋₊ ≤ 3^m := by
      exact_mod_cast ((Nat.floor_le hr'.le).trans hm)
    have hcard := graph_ball_card_upper x ⌊r⌋₊ m hl
    have hpow : (8 : ℝ)^m ≤ (3 : ℝ)^volumeDimension*r^volumeDimension := by
      have h := Real.rpow_le_rpow (show 0 ≤ (3 : ℝ)^m by positivity) hmr volumeDimension_pos.le
      rwa [triadic_card_power,Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hr'.le] at h
    calc
      _ ≤ 8*((graph.ballF ⌊r⌋₊ x).card : ℝ) := hv.2
      _ ≤ 8*(9*(8 : ℝ)^m) := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by norm_num)
      _ ≤ _ := by dsimp only [C]; linarith [hpow]

end WeakMono.Carpet
