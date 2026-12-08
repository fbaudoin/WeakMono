import WeakMono.GasketEnergy

/-! Harmonic interpolation and the oscillation estimate on gasket cells. -/

open scoped Classical BigOperators

noncomputable section

namespace WeakMono.Gasket

private def sixValue (W : ℕ) (a b c d e f : ℝ) (x : Cell) : ℝ :=
  if x=(0,0) then a else if x=(2*W,0) then b else if x=(0,2*W) then c else
    if x=(W,0) then d else if x=(0,W) then e else if x=(W,W) then f else 0

private theorem sixValue_values {W : ℕ} (hW : 0 < W) (a b c d e f : ℝ) :
    let T := sixValue W a b c d e f
    T (0,0)=a ∧ T (2*W,0)=b ∧ T (0,2*W)=c ∧ T (W,0)=d ∧ T (0,W)=e ∧ T (W,W)=f := by
  have h₁ : W≠0 := by omega
  have h₂ : (2*W : ℕ)≠0 := by omega
  have h₃ : W≠2*W := by omega
  simp [sixValue,h₁,h₂,h₃]

private theorem placed_child_corners (n : ℕ) :
    let W := (2 : ℕ)^n
    let A := (0,0)
    let B := (W,0)
    let C := (0,W)
    (join n (0,0) A=(0,0) ∧ join n (0,0) B=(W,0) ∧ join n (0,0) C=(0,W)) ∧
    (join n (1,0) A=(W,0) ∧ join n (1,0) B=(2*W,0) ∧ join n (1,0) C=(W,W)) ∧
    (join n (0,1) A=(0,W) ∧ join n (0,1) B=(W,W) ∧ join n (0,1) C=(0,2*W)) := by
  simp [DigitCells.join,two_mul]

/-- Every boundary triple has an extension that attains the renormalized
energy exactly. -/
theorem exists_harmonic (n : ℕ) (a b c : ℝ) :
    ∃ f : Cell → ℝ, f (0,0)=a ∧ f (2^n,0)=b ∧ f (0,2^n)=c ∧
      energy n f=conductanceScale^n*triangle a b c := by
  induction n generalizing a b c with
  | zero =>
    let f := sixValue 1 a 0 0 b c 0
    obtain ⟨h0,_,_,h1,h2,_⟩ := sixValue_values (by decide : 0 < (1 : ℕ)) a 0 0 b c 0
    refine ⟨f,h0,h1,h2,?_⟩
    dsimp only [f]
    rw [energy_zero,h0,h1,h2,pow_zero,one_mul]
  | succ n ih =>
    let W := (2 : ℕ)^n
    have hW : 0 < W := by dsimp [W]; positivity
    let d := harmonicEast a b c
    let e := harmonicNorth a b c
    let j := harmonicMiddle a b c
    obtain ⟨g0,g00,g01,g02,h0⟩ := ih a d e
    obtain ⟨g1,g10,g11,g12,h1⟩ := ih d b j
    obtain ⟨g2,g20,g21,g22,h2⟩ := ih e j c
    let g (t : Cell) := if t=(0,0) then g0 else if t=(1,0) then g1 else g2
    let T := sixValue W a b c d e j
    obtain ⟨t0,t1,t2,t3,t4,t5⟩ := sixValue_values hW a b c d e j
    obtain ⟨⟨p00,p01,p02⟩,⟨p10,p11,p12⟩,⟨p20,p21,p22⟩⟩ := placed_child_corners n
    have hg0 : g (0,0)=g0 := by simp [g]
    have hg1 : g (1,0)=g1 := by simp [g]
    have hg2 : g (0,1)=g2 := by simp [g]
    have hval (t : Cell) (ht : Anchored 1 t) (u : Cell) (hu : u∈cornerSet (0,0) (2^n)) :
        g t u=T (join n t u) := by
      have ht' : t∈pattern := anchors_one ▸ DigitCells.mem_cells.mpr ht
      simp only [pattern,Finset.mem_insert,Finset.mem_singleton] at ht'
      simp only [cornerSet,Finset.mem_insert,Finset.mem_singleton,east,north,zero_add] at hu
      dsimp only [T]
      rcases ht' with rfl|rfl|rfl <;> rcases hu with rfl|rfl|rfl
      · rw [hg0,g00,p00,t0]
      · rw [hg0,g01,p01,t3]
      · rw [hg0,g02,p02,t4]
      · rw [hg1,g10,p10,t3]
      · rw [hg1,g11,p11,t1]
      · rw [hg1,g12,p12,t5]
      · rw [hg2,g20,p20,t4]
      · rw [hg2,g21,p21,t5]
      · rw [hg2,g22,p22,t2]
    obtain ⟨f,hf,_⟩ := exists_pasted (Anchored 1) g T hval
    obtain ⟨hc0,hc1,hc2⟩ := corner_inCell n
    have kv₀ := hf (0,0) (anchored_origin 1) _ hc0
    have kv₁ := hf (1,0) one_zero_anchor _ hc1
    have kv₂ := hf (0,1) zero_one_anchor _ hc2
    rw [p00,hg0,g00] at kv₀
    rw [p11,hg1,g11] at kv₁
    rw [p22,hg2,g22] at kv₂
    have he : (2 : ℕ)^(n+1)=2*W := by rw [pow_succ,Nat.mul_comm]
    refine ⟨f,kv₀,he ▸ kv₁,he ▸ kv₂,?_⟩
    rw [energy_firstLevel]
    have e₀ : energy n (f ∘ join n (0,0))=energy n g0 :=
      energy_eq_of_agree (fun x hx => (hf (0,0) (anchored_origin 1) x hx).trans (congrFun hg0 x))
    have e₁ : energy n (f ∘ join n (1,0))=energy n g1 :=
      energy_eq_of_agree (fun x hx => (hf (1,0) one_zero_anchor x hx).trans (congrFun hg1 x))
    have e₂ : energy n (f ∘ join n (0,1))=energy n g2 :=
      energy_eq_of_agree (fun x hx => (hf (0,1) zero_one_anchor x hx).trans (congrFun hg2 x))
    rw [e₀,e₁,e₂,h0,h1,h2,← mul_add,← mul_add,triangle_harmonic,pow_succ,mul_assoc]

private theorem triangle_corner_difference (n : ℕ) (f : Cell → ℝ) {x y : Cell}
    (hx : x∈cornerSet (0,0) (2^n)) (hy : y∈cornerSet (0,0) (2^n)) :
    (f x-f y)^2 ≤ boundary n f := by
  simp only [cornerSet,Finset.mem_insert,Finset.mem_singleton,east,north,zero_add] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    unfold boundary triangle <;>
    nlinarith [sq_nonneg (f (0,0)-f (2^n,0)),sq_nonneg (f (0,0)-f (0,2^n)),
      sq_nonneg (f (2^n,0)-f (0,2^n))]

private theorem energy_boundary_le (n : ℕ) (f : Cell → ℝ) : boundary n f ≤ resistanceScale^n*energy n f := by
  have h := mul_le_mul_of_nonneg_left (boundary_energy_le n f) (pow_nonneg resistanceScale_pos.le n)
  rw [← mul_assoc,conductanceScale_eq_inv,← mul_pow,mul_inv_cancel₀ resistanceScale_pos.ne',one_pow,one_mul] at h
  exact h

private theorem square_root_scale_le (n : ℕ) (f : Cell → ℝ) {x y : Cell}
    (hx : x∈cornerSet (0,0) (2^n)) (hy : y∈cornerSet (0,0) (2^n)) :
    |f x-f y| ≤ (√resistanceScale)^n * √(energy n f) := by
  have h := (triangle_corner_difference n f hx hy).trans (energy_boundary_le n f)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,← pow_mul, Nat.mul_comm n, pow_mul,
    Real.sq_sqrt resistanceScale_pos.le,Real.sq_sqrt (energy_nonneg n f)]
  exact h

private theorem parent_corner_in_child {n : ℕ} {t : Cell} (ht : Anchored 1 t) :
    ∃ z, z∈cornerSet (0,0) (2^n) ∧ join n t z∈cornerSet (0,0) (2^(n+1)) := by
  have ht' : t∈pattern := anchors_one ▸ DigitCells.mem_cells.mpr ht
  simp only [pattern,Finset.mem_insert,Finset.mem_singleton] at ht'
  obtain ⟨⟨p00,_,_⟩,⟨_,p11,_⟩,⟨_,_,p22⟩⟩ := placed_child_corners n
  rcases ht' with rfl|rfl|rfl
  · exact ⟨(0,0),by simp [cornerSet],by rw [p00]; simp [cornerSet]⟩
  · refine ⟨(2^n,0),by simp [cornerSet,east],?_⟩
    rw [p11,pow_succ,Nat.mul_comm (2^n) 2]
    simp [cornerSet,east]
  · refine ⟨(0,2^n),by simp [cornerSet,north],?_⟩
    rw [p22,pow_succ,Nat.mul_comm (2^n) 2]
    simp [cornerSet,north]

theorem corner_mem_cell {n : ℕ} {x : Cell} (hx : x∈cornerSet (0,0) (2^n)) : InCell n x := by
  obtain ⟨h0,h1,h2⟩ := corner_inCell n
  simp only [cornerSet,Finset.mem_insert,Finset.mem_singleton,east,north,zero_add] at hx
  rcases hx with rfl|rfl|rfl <;> assumption

private theorem child_energy_le {n : ℕ} {t : Cell} (ht : Anchored 1 t) (f : Cell → ℝ) :
    energy n (f ∘ join n t) ≤ energy (n+1) f := by
  rw [Nat.add_comm n 1,energy_split]
  exact Finset.single_le_sum (fun a _ => energy_nonneg n (f ∘ join n a)) (DigitCells.mem_cells.mpr ht)

private theorem childFactor_le : (10 : ℝ) ≤ 9 * √resistanceScale := by
  have hs : (10 : ℝ)^2 ≤ (9*√resistanceScale)^2 := by
    rw [mul_pow,Real.sq_sqrt resistanceScale_pos.le]
    norm_num [resistanceScale]
  exact le_of_sq_le_sq hs (by positivity)

/-- Resistance controls the oscillation from an arbitrary vertex to an outer corner. -/
theorem oscillation_to_corner (n : ℕ) (f : Cell → ℝ) {x y : Cell}
    (hx : InCell n x) (hy : y∈cornerSet (0,0) (2^n)) :
    |f x-f y| ≤ 10*(√resistanceScale)^n*√(energy n f) := by
  induction n generalizing f x y with
  | zero =>
    obtain ⟨a,ha,hx⟩ := hx
    have he : a=(0,0) := by simpa [DigitCells.cells_zero] using DigitCells.mem_cells.mpr ha
    subst a
    have h := square_root_scale_le 0 f (by simpa using hx) hy
    simpa using h.trans (by simp only [pow_zero,mul_one,one_mul]; linarith [Real.sqrt_nonneg (energy 0 f)])
  | succ n ih =>
    have hx' : InCell (1+n) x := by simpa only [add_comm 1 n] using hx
    obtain ⟨t,u,ht,hu,rfl⟩ := (cell_split 1 n x).mp hx'
    obtain ⟨z,hz,hz'⟩ := parent_corner_in_child (n := n) ht
    have h := ih (f ∘ join n t) hu hz
    have h' := h.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (child_energy_le ht f)) (by positivity : 0 ≤ 10*(√resistanceScale)^n))
    have h'' := square_root_scale_le (n+1) f hz' hy
    calc
      _ ≤ |f (join n t u)-f (join n t z)|+|f (join n t z)-f y| := by
        simpa [sub_add_sub_cancel] using abs_add_le (f (join n t u)-f (join n t z)) (f (join n t z)-f y)
      _ ≤ 10*(√resistanceScale)^n*√(energy (n+1) f)+(√resistanceScale)^(n+1)*√(energy (n+1) f) :=
        add_le_add h' h''
      _ ≤ _ := by
        rw [pow_succ]
        have hK : 10+√resistanceScale ≤ 10*√resistanceScale := by linarith [childFactor_le]
        nlinarith only [mul_le_mul_of_nonneg_right hK
          (show 0 ≤ (√resistanceScale)^n*√(energy (n+1) f) by positivity)]

theorem oscillation_cell (n : ℕ) (f : Cell → ℝ) {x y : Cell}
    (hx : InCell n x) (hy : InCell n y) :
    |f x-f y| ≤ 20*(√resistanceScale)^n*√(energy n f) := by
  have hz : ((0,0) : Cell)∈cornerSet (0,0) (2^n) := by simp [cornerSet]
  have h₁ := oscillation_to_corner n f hx hz
  have h₂ := oscillation_to_corner n f hy hz
  rw [abs_sub_comm] at h₂
  have h := abs_add_le (f x-f (0,0)) (f (0,0)-f y)
  rw [sub_add_sub_cancel] at h
  exact (h.trans (add_le_add h₁ h₂)).trans_eq (by ring)

end WeakMono.Gasket
