import WeakMono.Vicsek
import WeakMono.UnitLazyEnergy

/-!
# Vicsek cutoff interpolation

A corner-to-center diagonal grows by a factor three plus one edge per level.
A voltage can have prescribed slopes on those diagonals while spending zero
energy on the other branches.
-/

open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace WeakMono.Vicsek

/-- Directed energy on a finite Vicsek cell. -/
def cellEnergy (p : ℝ) (n : ℕ) (f : Cell → ℝ) : ℝ :=
  ∑ x ∈ cells n, ∑ y ∈ cells n, if step x y then |f x-f y|^p else 0

private theorem step_join_iff (m : ℕ) (b u v : Cell) : step (join m b u) (join m b v) ↔ step u v := by
  simp only [step,DigitCells.join]
  omega

private theorem step_join_different {m : ℕ} {a b u v : Cell} (hne : a ≠ b)
    (hu : Occupied m u) (hv : Occupied m v) : step (join m a u) (join m b v) ↔
      step a b ∧ u=gate m a b ∧ v=gate m b a := by
  constructor
  · intro h
    have hb₁ : block m (join m a u) = a := DigitCells.block_join (by decide : 0 < 3) a u hu.1 hu.2.1
    have hb₂ : block m (join m b v) = b := DigitCells.block_join (by decide : 0 < 3) b v hv.1 hv.2.1
    have ho₁ : offset m (join m a u) = u := DigitCells.offset_join (base := 3) a u hu.1 hu.2.1
    have ho₂ : offset m (join m b v) = v := DigitCells.offset_join (base := 3) b v hv.1 hv.2.1
    have hu' : Occupied m (offset m (join m a u)) := by rwa [ho₁]
    have hv' : Occupied m (offset m (join m b v)) := by rwa [ho₂]
    have hh := step_offset_gate hu' hv' h (by rwa [hb₁,hb₂])
    rwa [hb₁,hb₂,ho₁,ho₂] at hh
  · rintro ⟨h,rfl,rfl⟩
    exact step_join_gate m h

/-- The energy splits into the interiors of the subcells plus the single
edge connecting each pair of neighboring subcells. -/
theorem cellEnergy_split (p : ℝ) (n m : ℕ) (f : Cell → ℝ) :
    cellEnergy p (n+m) f = (∑ a ∈ cells n, cellEnergy p m (f ∘ join m a)) +
      ∑ a ∈ cells n, ∑ b ∈ cells n, if step a b then
        |f (join m a (gate m a b))-f (join m b (gate m b a))|^p else 0 := by
  unfold cellEnergy
  rw [DigitCells.sum_cells_split (by decide : 0 < 3) pattern n m]
  simp_rw [DigitCells.sum_cells_split (by decide : 0 < 3) pattern n m]
  simp_rw [Finset.sum_comm (s := cells m) (t := cells n)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  let E := ∑ u ∈ cells m, ∑ v ∈ cells m, if step u v then |(f ∘ join m a) u-(f ∘ join m a) v|^p else 0
  let J (b : Cell) := if step a b then |f (join m a (gate m a b))-f (join m b (gate m b a))|^p else 0
  change (∑ b ∈ cells n, ∑ u ∈ cells m, ∑ v ∈ cells m, if step (join m a u) (join m b v) then
    |f (join m a u)-f (join m b v)|^p else 0) = E+∑ b ∈ cells n,J b
  have hE : E = ∑ b ∈ cells n, if a=b then E else 0 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      simp [Ne.symm hba]
    · exact fun h => (h ha).elim
  rw [hE, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : a=b
  · subst b
    have hs : ¬ step a a := fun h => by have h' := h.1; omega
    simp only [ite_true, J,ite_eq_right hs,add_zero,E,Function.comp_apply,step_join_iff]
  · simp only [ite_eq_right hab,zero_add,J]
    by_cases h : step a b
    · rw [ite_eq_left h]
      have h₁ : gate m a b ∈ cells m := DigitCells.mem_cells.mpr (occupied_gate m a b)
      have h₂ : gate m b a ∈ cells m := DigitCells.mem_cells.mpr (occupied_gate m b a)
      rw [Finset.sum_eq_single (gate m a b)]
      · rw [Finset.sum_eq_single (gate m b a)]
        · rw [ite_eq_left (step_join_gate m h)]
        · intro v hv hne
          have hh : ¬step (join m a (gate m a b)) (join m b v) := fun hh =>
            hne ((step_join_different hab (occupied_gate m a b) (DigitCells.mem_cells.mp hv)).mp hh).2.2
          rw [ite_eq_right hh]
        · exact fun hne => (hne h₂).elim
      · intro u hu hne
        apply Finset.sum_eq_zero
        intro v hv
        have hh : ¬step (join m a u) (join m b v) := fun hh =>
          hne ((step_join_different hab (DigitCells.mem_cells.mp hu) (DigitCells.mem_cells.mp hv)).mp hh).2.1
        rw [ite_eq_right hh]
      · exact fun hne => (hne h₁).elim
    · rw [ite_eq_right h]
      apply Finset.sum_eq_zero
      intro u hu
      apply Finset.sum_eq_zero
      intro v hv
      have hh : ¬step (join m a u) (join m b v) := fun hh =>
        h ((step_join_different hab (DigitCells.mem_cells.mp hu) (DigitCells.mem_cells.mp hv)).mp hh).1
      rw [ite_eq_right hh]

private def flipCorner (d : Bool × Bool) : Bool × Bool := (!d.1,!d.2)

private theorem flipCorner_ne (d : Bool × Bool) : flipCorner d ≠ d := by
  obtain ⟨x,y⟩ := d
  cases x <;> cases y <;> decide

private theorem corner_one_inj : Function.Injective (corner 1) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  cases x <;> cases y <;> cases u <;> cases v <;> simp [corner] at *

private def cornerEmbed : (Bool × Bool) ↪ Cell := ⟨corner 1,corner_one_inj⟩

private theorem cells_one_eq : cells 1 = insert (1,1) (Finset.univ.map cornerEmbed) := by
  ext u
  rw [DigitCells.mem_cells]
  change Occupied 1 u ↔ _
  rw [occupied_one,Finset.mem_insert,Finset.mem_map]
  constructor
  · intro hu
    simp only [pattern,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr ⟨(false,false),Finset.mem_univ _,rfl⟩
    · exact Or.inr ⟨(false,true),Finset.mem_univ _,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨(true,false),Finset.mem_univ _,rfl⟩
    · exact Or.inr ⟨(true,true),Finset.mem_univ _,rfl⟩
  · rintro (rfl | ⟨⟨a,b⟩,_,rfl⟩)
    · decide
    · cases a <;> cases b <;> decide

private theorem sum_cells_one {β : Type*} [AddCommMonoid β] (F : Cell → β) :
    ∑ a ∈ cells 1,F a = F (1,1)+∑ d : Bool × Bool,F (corner 1 d) := by
  rw [cells_one_eq,Finset.sum_insert,Finset.sum_map]
  · rfl
  · rw [Finset.mem_map]
    rintro ⟨⟨a,b⟩,_,h⟩
    cases a <;> cases b <;> contradiction

private theorem step_center_corner (d : Bool × Bool) : step (1,1) (corner 1 d) := by
  obtain ⟨a,b⟩ := d
  cases a <;> cases b <;> simp [step,corner] <;> omega

private theorem step_corner_corner (a b : Bool × Bool) : ¬ step (corner 1 a) (corner 1 b) := by
  rcases a with ⟨a₁,a₂⟩
  rcases b with ⟨b₁,b₂⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp [step,corner] <;> omega

private theorem gate_center_corner (m : ℕ) (d : Bool × Bool) : gate m (1,1) (corner 1 d) = corner m d := by
  obtain ⟨a,b⟩ := d
  cases a <;> cases b <;> simp [corner,gate]

private theorem gate_corner_center (m : ℕ) (d : Bool × Bool) : gate m (corner 1 d) (1,1) = corner m (flipCorner d) := by
  obtain ⟨a,b⟩ := d
  cases a <;> cases b <;> simp [corner,gate,flipCorner]

/-- The center-to-corner distance along a diagonal. -/
def halfSide (m : ℕ) := (3^m-1)/2

def center (m : ℕ) : Cell := (halfSide m,halfSide m)

private theorem halfSide_succ (m : ℕ) : halfSide (m+1)=3*halfSide m+1 := by
  dsimp only [halfSide]
  rw [pow_succ]
  have h : (3^m : ℕ)%2=1 := by
    induction m with
    | zero => decide
    | succ k ih => rw [pow_succ,Nat.mul_mod,ih]
  omega

private theorem halfSide_lt (m : ℕ) : halfSide m < 3^m := by
  have h : 0 < (3 : ℕ)^m := by positivity
  dsimp only [halfSide]
  omega

private theorem join_center_succ (m : ℕ) : join m (1,1) (center m) = center (m+1) := by
  have hw : 0 < (3 : ℕ)^m := by positivity
  have he : 3^m+halfSide m=halfSide (m+1) := by
    rw [halfSide_succ]
    dsimp only [halfSide]
    have h := three_pow_odd m
    omega
  exact Prod.ext (by simp [DigitCells.join,center,he]) (by simp [DigitCells.join,center,he])

private theorem join_corner_succ' (m : ℕ) (d : Bool × Bool) :
    join m (corner 1 d) (corner m d) = corner (m+1) d := by
  have hw : 0 < (3 : ℕ)^m := by positivity
  have he : 2*3^m+(3^m-1)=3^(m+1)-1 := by rw [pow_succ]; omega
  obtain ⟨a,b⟩ := d
  cases a <;> cases b <;> exact Prod.ext (by simp [corner,DigitCells.join,he,pow_one])
    (by simp [corner,DigitCells.join,he,pow_one])

private theorem corner_bounds (m : ℕ) (d : Bool × Bool) : (corner m d).1 < 3^m ∧ (corner m d).2 < 3^m :=
  ⟨(occupied_corner m d).1,(occupied_corner m d).2.1⟩

private def glue (m : ℕ) (g : Cell → Cell → ℝ) (x : Cell) : ℝ := g (block m x) (offset m x)

private theorem glue_at (m : ℕ) (g : Cell → Cell → ℝ) (a u : Cell) (h₁ : u.1<3^m) (h₂ : u.2<3^m) :
    glue m g (join m a u)=g a u := by
  simp only [glue,DigitCells.block_join (by decide : 0 < 3) _ _ h₁ h₂,DigitCells.offset_join _ _ h₁ h₂]

end WeakMono.Vicsek

namespace WeakMono.Vicsek

private def childSlope (S : Bool × Bool → ℝ) (d e : Bool × Bool) : ℝ :=
  if e=d then S d else if e=flipCorner d then -S d else 0

private theorem sum_childSlope {p : ℝ} (hp : 0 < p) (S : Bool × Bool → ℝ) (d : Bool × Bool) :
    ∑ e : Bool × Bool, |childSlope S d e|^p = 2*|S d|^p := by
  have he (e : Bool × Bool) : |childSlope S d e|^p =
      (if e=d then |S d|^p else 0)+(if e=flipCorner d then |S d|^p else 0) := by
    by_cases h : e=d
    · subst e
      simp [childSlope,(flipCorner_ne d).symm]
    · by_cases h' : e=flipCorner d
      · subst e
        simp [childSlope,flipCorner_ne]
      · simp [childSlope,h,h',Real.zero_rpow hp.ne']
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq']
  simp [two_mul]

private theorem cellEnergy_zero (p : ℝ) (f : Cell → ℝ) : cellEnergy p 0 f = 0 := by
  unfold cellEnergy
  simp [DigitCells.cells_zero,step]

/-- Prescribed center-to-corner slopes can be extended to the complete cell.
Only the four diagonals contribute to the energy bound. -/
theorem exists_cell_slopes {p : ℝ} (hp : 0 < p) (m : ℕ) (A : ℝ) (S : Bool × Bool → ℝ) :
    ∃ f : Cell → ℝ, f (center m)=A ∧ (∀ d, f (corner m d)=A+(halfSide m : ℝ)*S d) ∧
      cellEnergy p m f ≤ 2*(halfSide m : ℝ)*∑ d : Bool × Bool, |S d|^p := by
  induction m generalizing A S with
  | zero =>
    refine ⟨fun _ => A,rfl,?_,?_⟩
    · intro d
      simp [halfSide]
    · rw [cellEnergy_zero]
      simp [halfSide]
  | succ m ih =>
    obtain ⟨gC,hC,hCornerC,hEnergyC⟩ := ih A S
    let H := (halfSide m : ℝ)
    let L (d : Bool × Bool) := A+(2*H+1)*S d
    choose gP hP hCornerP hEnergyP using fun d : Bool × Bool => ih (L d) (childSlope S d)
    let family (b : Cell) : Cell → ℝ := if b=(1,1) then gC else if h : ∃ d, corner 1 d=b then
      gP (Classical.choose h) else fun _ => 0
    have hFamC : family (1,1)=gC := by simp [family]
    have hFamP (d : Bool × Bool) : family (corner 1 d)=gP d := by
      have hd : corner 1 d ≠ (1,1) := by
        obtain ⟨a,b⟩ := d
        cases a <;> cases b <;> decide
      have h : ∃ e, corner 1 e=corner 1 d := ⟨d,rfl⟩
      dsimp only [family]
      rw [ite_eq_right hd,dite_eq_left h]
      exact congrArg gP (corner_one_inj (Classical.choose_spec h))
    let f := glue m family
    have hfC : f (center (m+1))=A := by
      rw [← join_center_succ m]
      change glue m family (join m (1,1) (center m))=A
      rw [glue_at _ _ _ _ (halfSide_lt m) (halfSide_lt m),hFamC,hC]
    have hfP (d : Bool × Bool) : f (corner (m+1) d)=A+(halfSide (m+1) : ℝ)*S d := by
      rw [← join_corner_succ' m d]
      change glue m family (join m (corner 1 d) (corner m d))=_
      rw [glue_at _ _ _ _ (corner_bounds m d).1 (corner_bounds m d).2,hFamP,hCornerP,halfSide_succ]
      simp only [childSlope,ite_true,L,H,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
      ring
    refine ⟨f,hfC,hfP,?_⟩
    have hE (b : Cell) : cellEnergy p m (f ∘ join m b)=cellEnergy p m (family b) := by
      unfold cellEnergy
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro v hv
      have hu' := DigitCells.mem_cells.mp hu
      have hv' := DigitCells.mem_cells.mp hv
      simp only [Function.comp_apply,f,glue_at m family b u hu'.1 hu'.2.1,glue_at m family b v hv'.1 hv'.2.1]
    have hInner : (∑ b ∈ cells 1, cellEnergy p m (f ∘ join m b)) ≤ 6*H*∑ d : Bool × Bool, |S d|^p := by
      simp_rw [hE]
      rw [sum_cells_one,hFamC]
      have hb (d : Bool × Bool) : cellEnergy p m (family (corner 1 d)) ≤ 4*H*|S d|^p := by
        rw [hFamP]
        refine (hEnergyP d).trans_eq ?_
        rw [sum_childSlope hp]
        dsimp only [H]
        ring
      calc
        _ ≤ 2*H*(∑ d : Bool × Bool, |S d|^p)+∑ d : Bool × Bool,4*H*|S d|^p :=
          add_le_add hEnergyC (Finset.sum_le_sum fun d _ => hb d)
        _ = _ := by rw [← Finset.mul_sum]; ring
    let J (a b : Cell) := if step a b then
      |f (join m a (gate m a b))-f (join m b (gate m b a))|^p else 0
    have hJ (d : Bool × Bool) : J (1,1) (corner 1 d) = |S d|^p := by
      dsimp only [J]
      rw [ite_eq_left (step_center_corner d),gate_center_corner,gate_corner_center]
      change |glue m family (join m (1,1) (corner m d))-
        glue m family (join m (corner 1 d) (corner m (flipCorner d)))|^p = _
      rw [glue_at _ _ _ _ (corner_bounds m d).1 (corner_bounds m d).2,
        glue_at _ _ _ _ (corner_bounds m (flipCorner d)).1 (corner_bounds m (flipCorner d)).2,
        hFamC,hFamP,hCornerC,hCornerP]
      simp only [childSlope,ite_eq_right (flipCorner_ne d),ite_true,L,H]
      have he : A + ↑(halfSide m) * S d -
          (A+(2*↑(halfSide m)+1)*S d+↑(halfSide m)*(-S d)) = -S d := by ring
      rw [he,abs_neg]
    have hJR (d : Bool × Bool) : J (corner 1 d) (1,1) = |S d|^p := by
      have he : J (corner 1 d) (1,1)=J (1,1) (corner 1 d) := by
        dsimp only [J]
        rw [ite_eq_left (step_symm (step_center_corner d)),ite_eq_left (step_center_corner d),abs_sub_comm]
      rw [he,hJ]
    have hSeam : (∑ a ∈ cells 1, ∑ b ∈ cells 1,J a b) = 2*∑ d : Bool × Bool,|S d|^p := by
      rw [sum_cells_one]
      simp_rw [sum_cells_one]
      have hcc : J (1,1) (1,1) = 0 := by simp [J,step]
      have hpp (a b : Bool × Bool) : J (corner 1 a) (corner 1 b) = 0 := ite_eq_right (step_corner_corner a b)
      simp only [hcc,hJ,hJR,hpp,Finset.sum_const_zero,zero_add,add_zero,two_mul]
    rw [add_comm m 1, cellEnergy_split]
    change _ + (∑ a ∈ cells 1, ∑ b ∈ cells 1,J a b) ≤ _
    rw [hSeam]
    have hside : halfSide (1+m)=3*halfSide m+1 := by rw [add_comm,halfSide_succ]
    rw [hside]
    refine (add_le_add_left hInner _).trans_eq ?_
    push_cast
    dsimp only [H]
    ring

end WeakMono.Vicsek

namespace WeakMono.Vicsek

def vertexEmbedding (n : ℕ) : ↥(cells n) ↪ Vertex :=
  ⟨fun u => ⟨u,⟨n,DigitCells.mem_cells.mp u.property⟩⟩,
    fun _ _ h => Subtype.ext (congrArg (fun z : Vertex => z.val) h)⟩

noncomputable def points (n : ℕ) := (cells n).attach.map (vertexEmbedding n)

theorem mem_points (n : ℕ) (u : Vertex) : u ∈ points n ↔ Occupied n u := by
  unfold points
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a,_,he⟩
    exact (congrArg (fun z : Vertex => z.val) he) ▸ DigitCells.mem_cells.mp a.property
  · intro h
    let a : ↥(cells n) := ⟨u,DigitCells.mem_cells.mpr h⟩
    exact ⟨a,Finset.mem_attach _ _,Subtype.ext rfl⟩

private theorem exists_level (F : Finset Vertex) : ∃ n, F ⊆ points n := by
  let lev (u : Vertex) := Nat.find u.property
  refine ⟨F.sup lev,fun u hu => (mem_points _ _).mpr ?_⟩
  exact occupied_mono (Finset.le_sup (f := lev) hu) (Nat.find_spec u.property)

private theorem gradNorm_raw (p : ℝ) (hp : 0 < p) (f : Cell → ℝ) :
    graph.gradNorm p (fun u : Vertex => f u)^p = ⨆ n, ENNReal.ofReal (cellEnergy p n f) := by
  change unitLazy.graph.gradNorm p (fun u : Vertex => f u)^p = _
  rw [unitLazy.gradNorm_exhaustion hp points exists_level]
  congr 1
  funext n
  rw [UnitLazy.finiteEnergy]
  unfold cellEnergy points
  simp_rw [Finset.sum_map]
  rw [← Finset.sum_attach (s := cells n)]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_attach (s := cells n)]
  rfl

private theorem cellEnergy_mono (p : ℝ) (f : Cell → ℝ) {n m : ℕ} (h : n ≤ m) :
    cellEnergy p n f ≤ cellEnergy p m f := by
  have hs : cells n ⊆ cells m := fun x hx => DigitCells.mem_cells.mpr (occupied_mono h (DigitCells.mem_cells.mp hx))
  unfold cellEnergy
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg hs (fun y _ _ => ?_)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => ?_))
  · split_ifs <;> positivity
  · exact Finset.sum_nonneg fun y _ => by split_ifs <;> positivity

private theorem direction_injective {a b c : Cell} (hb : step a b) (hc : step a c)
    (h : direction a b=direction a c) : b=c := by
  have h₁' : a.1<b.1 ↔ a.1<c.1 := by simpa [direction] using congrArg Prod.fst h
  have h₂' : a.2<b.2 ↔ a.2<c.2 := by simpa [direction] using congrArg Prod.snd h
  exact Prod.ext (by have hb' := hb.1; have hc' := hc.1; omega)
    (by have hb' := hb.2; have hc' := hc.2; omega)

private theorem halfSide_pos {m : ℕ} (hm : 0 < m) : 0 < halfSide m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [halfSide_succ]
  omega

private theorem cellEnergy_agree (p : ℝ) (n : ℕ) {f g : Cell → ℝ}
    (h : ∀ u ∈ cells n, f u=g u) : cellEnergy p n f=cellEnergy p n g := by
  unfold cellEnergy
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  rw [h u hu,h v hv]

private theorem cellEnergy_const (p : ℝ) (hp : 0 < p) (m : ℕ) (A : ℝ) :
    cellEnergy p m (fun _ => A) = 0 := by
  unfold cellEnergy
  simp only [sub_self,abs_zero,Real.zero_rpow hp.ne',ite_self,Finset.sum_const_zero]

/-- A unit cutoff on an entire block, extended through neighboring blocks
with the prescribed corner slopes. -/
theorem graph_block_cutoff {p : ℝ} (hp : 1 ≤ p) {m : ℕ} (hm : 0 < m) (y : Vertex) :
    ∃ f : Vertex → ℝ, (∀ x : Vertex, block m x=block m y → f x=1) ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x, f x ≠ 0 → x ∈ graph.ballF (2*3^m) y) ∧
      graph.gradNorm p f ^ p ≤ ENNReal.ofReal (8*3^(p-1)*((3 : ℝ)^m)^(1-p)) := by
  have hp' : 0 < p := by linarith
  let a := block m y
  let H := (halfSide m : ℝ)
  have hH : 0 < H := by dsimp only [H]; exact_mod_cast halfSide_pos hm
  let slope (b : Cell) (d : Bool × Bool) : ℝ := if d=direction b a then 1/H else 0
  choose g hC hG hE using fun b : Cell => exists_cell_slopes hp' m 0 (slope b)
  let family (b : Cell) : Cell → ℝ := if b=a then fun _ => 1 else if step b a then g b else fun _ => 0
  let F := glue m family
  let f : Vertex → ℝ := fun x => F x
  let f' : Vertex → ℝ := fun x => Carpet.clip01 (f x)
  have h1 (x : Vertex) (hx : block m x=a) : f x=1 := by simp [f,F,glue,family,hx]
  have h0 (x : Vertex) (hx : block m x≠a) (hs : ¬step (block m x) a) : f x=0 := by
    simp [f,F,glue,family,hx,hs]
  refine ⟨f',fun x hx => by simp [f', h1 x hx,Carpet.clip01],
    fun x => ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩,?_ ,?_⟩
  · intro x hx
    apply (graph.mem_ballF graph_connected).mpr
    apply dist_le_of_block_step m y x
    by_contra hn
    have he : f x=0 := h0 x (fun h => hn (Or.inl h.symm)) (fun h => hn (Or.inr (step_symm h)))
    exact hx (by simp [f',Carpet.clip01,he])
  have hGate (b c : Cell) (h : step b c) : F (join m b (gate m b c)) = if b=a ∨ c=a then 1 else 0 := by
    have hg₁ := (occupied_gate m b c).1
    have hg₂ := (occupied_gate m b c).2.1
    change glue m family (join m b (gate m b c)) = _
    rw [glue_at _ _ _ _ hg₁ hg₂]
    by_cases hb : b=a
    · simp [family,hb]
    · dsimp only [family]
      rw [ite_eq_right hb]
      by_cases hba : step b a
      · rw [ite_eq_left hba,gate_eq_corner,hG]
        by_cases hc : c=a
        · subst c
          simp [slope, ← show H = (halfSide m : ℝ) from rfl, hH.ne']
        · have hd : direction b c ≠ direction b a := fun e => hc (direction_injective h hba e)
          simp [slope,hd,hb,hc]
      · have hc : c≠a := fun e => hba (e ▸ h)
        simp [hba,hb,hc]
  have hCell (k : ℕ) : cellEnergy p (k+m) F ≤ 8*H*(1/H)^p := by
    rw [cellEnergy_split]
    have hSeam : (∑ b ∈ cells k, ∑ c ∈ cells k, if step b c then
        |F (join m b (gate m b c))-F (join m c (gate m c b))|^p else 0)=0 := by
      apply Finset.sum_eq_zero
      intro b _
      apply Finset.sum_eq_zero
      intro c _
      by_cases h : step b c
      · rw [ite_eq_left h,hGate b c h,hGate c b (step_symm h)]
        have he : (c=a ∨ b=a) = (b=a ∨ c=a) := propext or_comm
        simp only [he,sub_self,abs_zero,Real.zero_rpow hp'.ne']
      · rw [ite_eq_right h]
    rw [hSeam,add_zero]
    have hSub (b : Cell) : cellEnergy p m (F ∘ join m b) = cellEnergy p m (family b) :=
      cellEnergy_agree p m (fun u hu => by
        change glue m family (join m b u) = family b u
        exact glue_at m family b u (DigitCells.mem_cells.mp hu).1 (DigitCells.mem_cells.mp hu).2.1)
    have hLoc (b : Cell) : cellEnergy p m (family b) ≤ if step b a then 2*H*(1/H)^p else 0 := by
      by_cases hb : b=a
      · subst b
        have hs : ¬ step a a := fun h => by have he := h.1; omega
        simp [family,hs,cellEnergy_const p hp']
      · dsimp only [family]
        rw [ite_eq_right hb]
        by_cases hs : step b a
        · rw [ite_eq_left hs,ite_eq_left hs]
          refine (hE b).trans_eq ?_
          congr 1
          simp only [slope]
          have he (d : Bool × Bool) : |(if d=direction b a then 1/H else 0)|^p =
              if d=direction b a then (1/H)^p else 0 := by
            split_ifs <;> simp [Real.zero_rpow hp'.ne',abs_of_pos hH]
          simp only [he,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
        · simp [hs,cellEnergy_const p hp']
    calc
      _ = ∑ b ∈ cells k,cellEnergy p m (family b) := Finset.sum_congr rfl fun b _ => hSub b
      _ ≤ ∑ b ∈ cells k,if step b a then 2*H*(1/H)^p else 0 := Finset.sum_le_sum fun b _ => hLoc b
      _ = (((cells k).filter (fun b => step b a)).card : ℝ)*(2*H*(1/H)^p) := by
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        have hc : ((cells k).filter (fun b => step b a)).card ≤ 4 :=
          (Finset.card_le_card fun _ h => step_mem_candidates (step_symm (Finset.mem_filter.mp h).2)).trans
            (candidates_card_le a)
        have h : (((cells k).filter (fun b => step b a)).card : ℝ) ≤ 4 := by exact_mod_cast hc
        nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ 2*H*(1/H)^p by positivity)]
  have hFull : graph.gradNorm p f ^ p ≤ ENNReal.ofReal (8*H*(1/H)^p) := by
    rw [gradNorm_raw p hp' F]
    apply iSup_le
    intro j
    apply ENNReal.ofReal_le_ofReal
    by_cases hj : m ≤ j
    · have h := hCell (j-m)
      rwa [show j-m+m=j by omega] at h
    · exact (cellEnergy_mono p F (by omega : j ≤ 0+m)).trans (hCell 0)
  have hLip := graph.gradNorm_le_of_abs_le hp' (u := f') (v := f) fun u w => Carpet.abs_clip01_sub _ _
  refine (ENNReal.rpow_le_rpow hLip hp'.le).trans (hFull.trans (ENNReal.ofReal_le_ofReal ?_))
  have hW : (3 : ℝ)^m/3 ≤ H := by
    have h₀ : (3 : ℕ)^m ≤ 3*halfSide m := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      rw [halfSide_succ,pow_succ]
      have he : (3 : ℕ)^k = 2*halfSide k+1 := by
        have ho := three_pow_odd k
        have hpos : 0 < (3 : ℕ)^k := by positivity
        dsimp only [halfSide]
        omega
      have hmul : (3 : ℕ)^k * 3 = (2*halfSide k+1)*3 := congrArg (· * 3) he
      omega
    have hh : (3 : ℝ)^m ≤ 3*H := by dsimp only [H]; exact_mod_cast h₀
    linarith
  have h₁ : H*(1/H)^p = H^(1-p) := by
    rw [one_div,Real.inv_rpow hH.le,Real.rpow_sub hH,Real.rpow_one,div_eq_mul_inv]
  rw [mul_assoc,h₁]
  have h := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (3 : ℝ)^m/3) hW (by linarith : 1-p ≤ 0)
  rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 3),show 1-p=-(p-1) by ring,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),div_inv_eq_mul] at h
  have hh := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 8)
  convert hh using 1
  · congr 2
    ring
  · rw [show -(p-1)=1-p by ring]
    ring

end WeakMono.Vicsek
