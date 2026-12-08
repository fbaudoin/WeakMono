import WeakMono.GasketEnergy

/-! Gasket cell exhaustions and uniform volume estimates. -/

open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace WeakMono.Gasket

def rawPoints (n : ℕ) : Finset Cell := (anchors n).biUnion fun a => cornerSet a 1

@[simp] theorem mem_rawPoints (n : ℕ) (u : Cell) : u∈rawPoints n ↔ InCell n u := by
  simp only [rawPoints,Finset.mem_biUnion,DigitCells.mem_cells,InCell]

theorem cornerSet_card_le (a : Cell) (W : ℕ) : (cornerSet a W).card ≤ 3 := by
  unfold cornerSet
  calc
    _ ≤ ({east a W,north a W} : Finset Cell).card + 1 := Finset.card_insert_le _ _
    _ ≤ 3 := Nat.add_le_add_right ((Finset.card_insert_le _ _).trans_eq (by simp)) 1

theorem rawPoints_card_le (n : ℕ) : (rawPoints n).card ≤ 3*3^n := by
  unfold rawPoints
  calc
    _ ≤ (anchors n).card*3 := Finset.card_biUnion_le_card_mul _ _ _ (fun a _ => cornerSet_card_le a 1)
    _ = _ := by rw [anchors_card,mul_comm]

def vertexEmbedding (n : ℕ) : ↥(rawPoints n) ↪ Vertex :=
  ⟨fun x => ⟨x,⟨n,(mem_rawPoints n x).mp x.property⟩⟩,
    fun _ _ h => Subtype.ext (congrArg (fun x : Vertex => x.val) h)⟩

def points (n : ℕ) : Finset Vertex := (rawPoints n).attach.map (vertexEmbedding n)

@[simp] theorem mem_points (n : ℕ) (x : Vertex) : x∈points n ↔ InCell n x := by
  rw [points,Finset.mem_map]
  constructor
  · rintro ⟨u,_,h⟩
    have he : (u : Cell)=(x : Cell) := congrArg (fun y : Vertex => y.val) h
    exact he ▸ (mem_rawPoints n u).mp u.property
  · intro hx
    let u : ↥(rawPoints n) := ⟨x,(mem_rawPoints n x).mpr hx⟩
    exact ⟨u,Finset.mem_attach _ _,Subtype.ext rfl⟩

theorem exists_level (F : Finset Vertex) : ∃ n, F ⊆ points n := by
  let lev (x : Vertex) := Nat.find x.property
  exact ⟨F.sup lev,fun x hx => (mem_points _ _).mpr
    (inCell_mono (Finset.le_sup (f := lev) hx) (Nat.find_spec x.property))⟩

/-- All vertices lie in a cell at each prescribed scale. -/
theorem exists_macro (m : ℕ) (x : Vertex) :
    ∃ b u : Cell, (∃ n, Anchored n b) ∧ InCell m u ∧ join m b u=x := by
  obtain ⟨n,hx⟩ := x.property
  obtain ⟨b,u,hb,hu,he⟩ := (cell_split n m x).mp (inCell_mono (Nat.le_add_right n m) hx)
  exact ⟨b,u,⟨n,hb⟩,hu,he⟩

def place (m : ℕ) (b : Cell) (hb : ∃ n, Anchored n b) (u : Cell) (hu : InCell m u) : Vertex :=
  ⟨join m b u,by
    obtain ⟨n,hn⟩ := hb
    exact ⟨n+m,(cell_split n m _).mpr ⟨b,u,hn,hu,rfl⟩⟩⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem dist_place_le (m : ℕ) (b : Cell) (hb : ∃ n, Anchored n b) {u v : Cell}
    (hu : InCell m u) (hv : InCell m v) :
    graph.dist (place m b hb u hu) (place m b hb v hv) ≤ 2^m := by
  obtain ⟨n,hn⟩ := hb
  obtain ⟨w,hw⟩ := exists_cell_walk hu hv
  let w' := w.map (translateHom hn)
  obtain ⟨p,hp⟩ := lift_walk w' (place m b ⟨n,hn⟩ u hu).property (place m b ⟨n,hn⟩ v hv).property
  change unitLazy.graph.dist _ _ ≤ 2^m
  rw [unitLazy.dist_eq]
  exact (SimpleGraph.dist_le p).trans (hp.le.trans ((SimpleGraph.Walk.length_map (translateHom hn) w).le.trans hw))

theorem cellDistance_le {m : ℕ} {b u v : Cell} {x y : Vertex}
    (hb : ∃ n, Anchored n b) (hu : InCell m u) (hv : InCell m v)
    (hx : join m b u=(x : Cell)) (hy : join m b v=(y : Cell)) :
    graph.dist x y ≤ 2^m := by
  have hx' : place m b hb u hu=x := Subtype.ext hx
  have hy' : place m b hb v hv=y := Subtype.ext hy
  rw [← hx',← hy']
  exact dist_place_le m b hb hu hv

theorem walk_coords {x y : Vertex} (w : infiniteGraph.Walk x y) :
    (y:Cell).1≤(x:Cell).1+w.length ∧ (x:Cell).1≤(y:Cell).1+w.length ∧
    (y:Cell).2≤(x:Cell).2+w.length ∧ (x:Cell).2≤(y:Cell).2+w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab w ih =>
    obtain ⟨N,hN⟩ := hab
    obtain ⟨c,hc,he⟩ := (show ∃ c, Anchored N c ∧ Tile c (a : Cell) (b : Cell) from hN)
    obtain ⟨h₁,h₂,h₃,h₄⟩ := tile_bounds he
    simp only [SimpleGraph.Walk.length_cons]
    omega

def window (b : Cell) : Finset Cell :=
  Finset.Icc (b.1-2) (b.1+2) ×ˢ Finset.Icc (b.2-2) (b.2+2)

theorem window_card (b : Cell) : (window b).card ≤ 25 := by
  unfold window
  rw [Finset.card_product,Nat.card_Icc,Nat.card_Icc]
  exact Nat.mul_le_mul (by omega : b.1+2+1-(b.1-2)≤5) (by omega : b.2+2+1-(b.2-2)≤5)

theorem coarse_mem_window {m : ℕ} {x y : Vertex} {b u : Cell} (hd : graph.dist x y ≤ 2^m)
    (hu : InCell m u) (hy : join m b u=(y : Cell)) :
    b∈window (DigitCells.block 2 m x) := by
  obtain ⟨w,hw⟩ := infinite_connected.exists_walk_length_eq_dist x y
  have hw' : w.length ≤ 2^m := hw.le.trans ((unitLazy.dist_eq x y).symm.le.trans hd)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := walk_coords w
  have H := inCell_bounds hu
  let W := (2 : ℕ)^m
  have hW : 0 < W := by dsimp [W]; positivity
  have coord (a q t z : ℕ) (he : q*W+t=z) (ht : t≤W) (h₁ : z≤a+w.length) (h₂ : a≤z+w.length) :
      a/W-2 ≤ q ∧ q ≤ a/W+2 := by
    have h₃ : q*W≤a+2*W := by change w.length≤W at hw'; omega
    have h₄ : a≤q*W+2*W := by change w.length≤W at hw'; omega
    have h₃' := Nat.div_le_div_right (c := W) h₃
    have h₄' := Nat.div_le_div_right (c := W) h₄
    rw [Nat.mul_div_cancel _ hW, mul_comm 2 W,Nat.add_mul_div_left _ _ hW] at h₃'
    rw [← Nat.add_mul,Nat.mul_div_cancel _ hW] at h₄'
    omega
  have he₁ : b.1*W+u.1=(y:Cell).1 := congrArg Prod.fst hy
  have he₂ : b.2*W+u.2=(y:Cell).2 := congrArg Prod.snd hy
  simp only [window,DigitCells.block,Finset.mem_product,Finset.mem_Icc]
  exact ⟨coord _ _ _ _ he₁ (by dsimp only [W]; omega) h₁ h₂,
    coord _ _ _ _ he₂ (by dsimp only [W]; omega) h₃ h₄⟩

private theorem ball_card_upper (x : Vertex) (l m : ℕ) (hl : l≤2^m) :
    (graph.ballF l x).card≤75*3^m := by
  let A := window (DigitCells.block 2 m x)
  let F := (A ×ˢ rawPoints m).image fun t => join m t.1 t.2
  have hsub : (graph.ballF l x).image (fun y : Vertex => y.val) ⊆ F := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨b,u,hb,hu,he⟩ := exists_macro m y
    have hd := ((graph.mem_ballF graph_connected).mp hy).trans hl
    exact Finset.mem_image.mpr ⟨(b,u),Finset.mem_product.mpr
      ⟨coarse_mem_window hd hu he,(mem_rawPoints _ _).mpr hu⟩,he⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at h
  exact h.trans (Finset.card_image_le.trans (by
    rw [Finset.card_product]
    exact (Nat.mul_le_mul (window_card _) (rawPoints_card_le m)).trans_eq (by ring)))

theorem ball_card_lower (x : Vertex) (l m : ℕ) (hl : 1*2^m ≤ l) :
    3^m ≤ (graph.ballF l x).card := by
  obtain ⟨b,u,hb,hu,he⟩ := exists_macro m x
  let F (a : ↥(anchors m)) : Vertex := place m b hb a (inCell_anchor (DigitCells.mem_cells.mp a.property))
  have hmap : Set.MapsTo F (↑((anchors m).attach) : Set ↥(anchors m)) (↑(graph.ballF l x) : Set Vertex) := by
    intro a _
    apply (graph.mem_ballF graph_connected).mpr
    exact (cellDistance_le hb hu (inCell_anchor (DigitCells.mem_cells.mp a.property)) he
      (show join m b a=(F a : Cell) from rfl)).trans (by simpa using hl)
  have hinj : (↑((anchors m).attach) : Set ↥(anchors m)).InjOn F := by
    intro a _ c _ h
    exact Subtype.ext (join_injective m b (congrArg (fun z : Vertex => z.val) h))
  simpa only [Finset.card_attach,anchors_card] using Finset.card_le_card_of_injOn F hmap hinj

def volumeDimension : ℝ := Real.log 3 / Real.log 2

def resistanceExponent : ℝ := Real.log resistanceScale / Real.log 2

def walkDimension : ℝ := volumeDimension+resistanceExponent

theorem volumeDimension_pos : 0 < volumeDimension :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem resistanceExponent_pos : 0 < resistanceExponent :=
  div_pos (Real.log_pos (by norm_num [resistanceScale])) (Real.log_pos (by norm_num))

private theorem two_pow_log (x : ℝ) (hx : 0 < x) : (2 : ℝ)^(Real.log x / Real.log 2)=x := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_comm,
    div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',Real.exp_log hx]

theorem two_pow_volumeDimension : (2 : ℝ)^volumeDimension=3 := two_pow_log _ (by norm_num)

theorem two_pow_resistanceExponent : (2 : ℝ)^resistanceExponent=resistanceScale :=
  two_pow_log _ resistanceScale_pos

theorem walkDimension_eq_log : walkDimension = Real.log 5 / Real.log 2 := by
  unfold walkDimension volumeDimension resistanceExponent
  rw [← add_div,← Real.log_mul (by norm_num) resistanceScale_pos.ne']
  norm_num [resistanceScale]

theorem resistanceExponent_lt_one : resistanceExponent < 1 := by
  apply (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ)<2)).mp
  rw [two_pow_resistanceExponent,Real.rpow_one]
  norm_num [resistanceScale]

theorem two_le_walkDimension : 2 ≤ walkDimension := by
  apply (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp
  rw [walkDimension_eq_log,two_pow_log _ (by norm_num),Real.rpow_two]
  norm_num

theorem graph_volGrowth : graph.VolGrowth volumeDimension :=
  graph.volGrowth_of_cell_counts graph_connected (by decide : 2 ≤ 2) (by decide : 1 ≤ 1) (by decide : 1 ≤ 75)
    volumeDimension_pos (by simpa using two_pow_volumeDimension) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2*(9 : ℕ)) (fun x => ⟨unitLazy.mass_lower x,unitLazy.mass_upper degree_le_nine x⟩)
    ball_card_lower ball_card_upper

theorem resistanceScale_pow_eq (n : ℕ) : resistanceScale^n = ((2 : ℝ)^n)^resistanceExponent := by
  rw [← two_pow_resistanceExponent,← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
    mul_comm,Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]

end WeakMono.Gasket
