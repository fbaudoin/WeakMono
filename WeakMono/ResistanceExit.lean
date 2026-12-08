import WeakMono.Poisson

/-!
# Green and exit-time estimates from resistance geometry

Pointwise energy bounds and ball cutoffs give, respectively, the upper and
lower Green diagonal estimates. Their combination controls harmonic functions
and the solution of the constant-source Dirichlet problem.
-/

open scoped BigOperators NNReal ENNReal Classical

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- The squared voltage difference is bounded by the directed energy times a
power of graph distance. -/
def PointVoltageBound (κ : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (f : V → ℝ) (x y : V),
    ENNReal.ofReal ((f x-f y)^2) ≤
      ENNReal.ofReal (C * (G.dist x y : ℝ)^κ) * (G.NH 2 1 f ^ (2 : ℝ))

/-- A ball admits a unit cutoff whose directed energy scales as `r⁻ᵏ`. -/
def BallCutoffBound (κ : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (x : V) (r : ℝ), 1 ≤ r →
    ∃ f : V → ℝ, f x = 1 ∧ (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧
      (∀ y, f y ≠ 0 → y ∈ G.ballF ⌊r⌋₊ x) ∧ G.NH 2 1 f ^ (2 : ℝ) ≤ ENNReal.ofReal (C*r^(-κ))

theorem voltage_bound_real {κ C : ℝ} (hC : 0 < C)
    (hv : ∀ (f : V → ℝ) (x y : V), ENNReal.ofReal ((f x-f y)^2) ≤
      ENNReal.ofReal (C * (G.dist x y : ℝ)^κ) * (G.NH 2 1 f ^ (2 : ℝ)))
    (f : V → ℝ) (x y : V) {E : ℝ} (hE : 0 ≤ E) (he : G.NH 2 1 f ^ (2 : ℝ) ≤ ENNReal.ofReal E) :
    (f x-f y)^2 ≤ C*(G.dist x y : ℝ)^κ*E := by
  have h := (hv f x y).trans (mul_le_mul_right he _)
  rw [← ENNReal.ofReal_mul (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

/-- Green dipoles inherit the resistance exponent on any finite domain. -/
theorem dirGreen_Holder_of_voltage (hconn : G.Connected) {κ : ℝ} (hV : G.PointVoltageBound κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Finset V) (hD : ∃ z, z ∉ D) (x y w : ↥D),
      |G.dirGreen hconn D hD x w-G.dirGreen hconn D hD y w| ≤ C*(G.dist x y : ℝ)^κ := by
  obtain ⟨C,hC,hvolt⟩ := hV
  refine ⟨2*C,by positivity,fun D hD x y w => ?_⟩
  let g := G.dirGreen hconn D hD
  let d := g x-g y
  let Q := 2*C*(G.dist x y : ℝ)^κ
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have h := G.dirGreen_diff_bounds hconn D hD x y w
  change min 0 (d y) ≤ dirExtend D d w ∧ dirExtend D d w ≤ max 0 (d x) ∧ d y ≤ 0 ∧ 0 ≤ d x at h
  rw [dirExtend_mem,min_eq_right h.2.2.1,max_eq_right h.2.2.2] at h
  have hxy : 0 ≤ d x-d y := sub_nonneg.mpr (h.2.2.1.trans h.2.2.2)
  have he := G.voltage_bound_real hC hvolt (dirExtend D d) x y (mul_nonneg (by norm_num) hxy)
    (G.dirGreen_dipole_energy hconn D hD x y).le
  change (dirExtend D d x-dirExtend D d y)^2 ≤ _ at he
  rw [dirExtend_mem,dirExtend_mem] at he
  have hb : d x-d y ≤ Q := by
    by_contra! hn
    have hh := mul_pos (sub_pos.mpr hn) (hQ.trans_lt hn)
    dsimp only [Q] at hh
    nlinarith
  change |d w| ≤ Q
  exact abs_le.mpr ⟨by linarith [h.1,h.2.2.2],by linarith [h.2.1,h.2.2.1]⟩

/-- A point outside the domain bounds the Green diagonal by point resistance. -/
theorem dirGreen_diag_upper_of_voltage (hconn : G.Connected) {κ : ℝ} (hV : G.PointVoltageBound κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Finset V) (hD : ∃ z, z ∉ D) (x : ↥D) (y : V), y ∉ D →
      G.dirGreen hconn D hD x x ≤ C*(G.dist x y : ℝ)^κ := by
  obtain ⟨C,hC,hvolt⟩ := hV
  refine ⟨2*C,by positivity,fun D hD x y hy => ?_⟩
  let g := G.dirGreen hconn D hD x
  have hg : 0 ≤ g x := G.dirGreen_nonneg hconn D hD x x
  have henergy : G.NH 2 1 (dirExtend D g) ^ (2 : ℝ) = ENNReal.ofReal (2*g x) := by
    rw [G.NH_two_dirExtend]
    change ENNReal.ofReal (2*G.dirPair D (G.dirGreen hconn D hD x) g) = _
    rw [G.dirPair_dirGreen]
  have h := G.voltage_bound_real hC hvolt (dirExtend D g) x y (by positivity) henergy.le
  change (dirExtend D g x-dirExtend D g y)^2 ≤ _ at h
  rw [dirExtend_mem,dirExtend_not_mem g hy,sub_zero] at h
  by_contra! hn
  have hpos : 0 ≤ 2*C*(G.dist x y : ℝ)^κ := by positivity
  have hh := mul_pos (sub_pos.mpr hn) (hpos.trans_lt hn)
  nlinarith

theorem has_vertex_succeeding_ball (hconn : G.Connected) {df : ℝ} (hdf : 0 < df)
    (hV : G.VolGrowth df) (x : V) (l : ℕ) : ∃ y, G.dist x y = l+1 := by
  obtain ⟨z,hz⟩ := G.exists_outside_of_volGrowth hdf hV x (G.ballF l x)
  have hd : l < G.dist x z := Nat.lt_of_not_ge (fun h => hz ((G.mem_ballF hconn).mpr h))
  obtain ⟨w,hw⟩ := hconn.exists_walk_length_eq_dist x z
  change w.length = G.dist x z at hw
  have h := G.geodesic_dist_getVert hconn w hw (a := 0) (b := l+1) (by omega) (by omega)
  exact ⟨w.getVert (l+1),by simpa only [SimpleGraph.Walk.getVert_zero,Nat.sub_zero] using h⟩

/-- Converting to the finite-ball mass preserves the bounds at real radii. -/
theorem VB_growth_real (hconn : G.Connected) {df : ℝ} (hV : G.VolGrowth df) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x (r : ℝ), 1 ≤ r →
      c*r^df ≤ G.VB ⌊r⌋₊ x ∧ G.VB ⌊r⌋₊ x ≤ C*r^df := by
  obtain ⟨c,C,hc,h⟩ := hV
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  refine ⟨c,1+C,hc',by positivity,fun x r hr => ?_⟩
  have hr' : 0 ≤ r := by linarith
  have he : G.Vol x r = ENNReal.ofReal (G.VB ⌊r⌋₊ x) := by
    rw [← G.Vol_eq_ofReal_VB hconn,G.Vol_eq_tsum,G.Vol_eq_tsum]
    refine tsum_congr fun y => ?_
    by_cases hy : (G.dist x y : ℝ) ≤ r
    · rw [ite_eq_left hy, ite_eq_left (show (G.dist x y : ℝ) ≤ (⌊r⌋₊ : ℝ) from by
        exact_mod_cast Nat.le_floor hy)]
    · rw [ite_eq_right hy,ite_eq_right (fun h => hy (h.trans (Nat.floor_le hr')))]
  obtain ⟨hl,hu⟩ := h x r hr
  rw [he, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)] at hl hu
  exact ⟨(ENNReal.ofReal_le_ofReal_iff (G.VB_pos hconn _ _).le).mp hl,
    ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hu).trans (by gcongr; linarith)⟩

/-- The finite Dirichlet solution with constant source one. -/
noncomputable def dirMeanExit (hconn : G.Connected) (D : Finset V) (hD : ∃ z, z ∉ D) : ↥D → ℝ :=
  G.dirSolve hconn D hD (fun _ => 1)

theorem dirMeanExit_eq_sum (hconn : G.Connected) (D : Finset V) (hD : ∃ z, z ∉ D) (x : ↥D) :
    G.dirMeanExit hconn D hD x = ∑ y : ↥D, G.dirGreen hconn D hD x y * (G.m y : ℝ) := by
  rw [← G.dirPair_dirGreen hconn D hD x (G.dirMeanExit hconn D hD),G.dirPair_symm]
  simp only [dirPair,dirMeanExit,G.dirLap_dirSolve,one_mul]

/-- The Green diagonal at the center of the ball is bounded below using a
unit-energy test voltage. -/
theorem dirGreen_diag_lower_of_cutoff (hconn : G.Connected) {κ : ℝ} (hC : G.BallCutoffBound κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (r : ℝ), 1 ≤ r → ∀ (x : V) (hD : ∃ z, z ∉ G.ballF ⌊r⌋₊ x)
      (a : ↥(G.ballF ⌊r⌋₊ x)), (a : V) = x →
        c*r^κ ≤ G.dirGreen hconn (G.ballF ⌊r⌋₊ x) hD a a := by
  obtain ⟨C,hC,hCut⟩ := hC
  refine ⟨1/(2*C),by positivity,fun r hr x hD a ha => ?_⟩
  have hr' : 0 < r := by linarith
  let D := G.ballF ⌊r⌋₊ x
  obtain ⟨f,hf,_,hs,henergy⟩ := hCut x r hr
  let v : ↥D → ℝ := fun z => f z
  have hev : dirExtend D v = f := by
    funext z
    by_cases hz : z ∈ D
    · exact dirExtend_mem v ⟨z,hz⟩
    · rw [dirExtend_not_mem v hz]
      by_contra hn
      exact hz (hs z (Ne.symm hn))
  have hvalue : (1/2 : ℝ) ≤ v a := by change _ ≤ f a; rw [ha,hf]; norm_num
  have h := G.dirGreen_diag_lower hconn D hD a v hvalue (show 0 < C*r^(-κ) by positivity)
    (hev ▸ henergy)
  have he : (1/(2*C))*r^κ = 1/(2*(C*r^(-κ))) := by
    rw [Real.rpow_neg hr'.le]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  rw [he]
  exact h

end WeakMono.WeightedGraph

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- The expected-exit Dirichlet solution is bounded above everywhere in a
ball and below at its center, with power `d_f+κ`. -/
theorem dirMeanExit_ball (hconn : G.Connected) {df κ : ℝ} (hdf : 0 < df) (hκ : 0 < κ)
    (hVol : G.VolGrowth df) (hmass : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x, m₀ ≤ (G.m x : ℝ))
    (hPoint : G.PointVoltageBound κ) (hCut : G.BallCutoffBound κ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (r : ℝ), 1 ≤ r → ∀ (x : V)
      (hD : ∃ z, z ∉ G.ballF ⌊r⌋₊ x),
      (∀ a : ↥(G.ballF ⌊r⌋₊ x), G.dirMeanExit hconn (G.ballF ⌊r⌋₊ x) hD a ≤ C*r^(df+κ)) ∧
      ∀ a : ↥(G.ballF ⌊r⌋₊ x), (a : V) = x → c*r^(df+κ) ≤ G.dirMeanExit hconn (G.ballF ⌊r⌋₊ x) hD a := by
  obtain ⟨cV,CV,hcV,hCV,hvol⟩ := G.VB_growth_real hconn hVol
  obtain ⟨m₀,hm₀,hm⟩ := hmass
  obtain ⟨A,hA,hup⟩ := G.dirGreen_diag_upper_of_voltage hconn hPoint
  obtain ⟨B,hB,hlow⟩ := G.dirGreen_diag_lower_of_cutoff hconn hCut
  obtain ⟨K,hK,hdiff⟩ := G.dirGreen_Holder_of_voltage hconn hPoint
  let ν := min (1 : ℝ) ((B/(2*K))^(κ⁻¹))
  have hν : 0 < ν := lt_min (by norm_num) (by positivity)
  have hν₁ : ν ≤ 1 := min_le_left _ _
  have hνκ : K*ν^κ ≤ B/2 := by
    have h := Real.rpow_le_rpow hν.le (show ν ≤ (B/(2*K))^(κ⁻¹) from min_le_right _ _) hκ.le
    rw [Real.rpow_inv_rpow (by positivity) hκ.ne'] at h
    have hh := mul_le_mul_of_nonneg_left h hK.le
    have he : K*(B/(2*K)) = B/2 := by field_simp [hK.ne']
    rwa [he] at hh
  let c := (B/2)*(min cV m₀)*ν^df
  let C := A*3^κ*CV
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨c,C,hc,hC,fun r hr x hD => ?_⟩
  let D := G.ballF ⌊r⌋₊ x
  let g := G.dirGreen hconn D hD
  have hr' : 0 < r := by linarith
  have hDV : G.VB ⌊r⌋₊ x ≤ CV*r^df := (hvol x r hr).2
  constructor
  · intro a
    obtain ⟨y,hy⟩ := G.has_vertex_succeeding_ball hconn hdf hVol x ⌊r⌋₊
    have hyD : y ∉ D := by
      intro hyD
      have hh := (G.mem_ballF hconn).mp hyD
      omega
    have hdist : (G.dist a y : ℝ) ≤ 3*r := by
      have ha := (G.mem_ballF hconn).mp a.property
      have hh := G.dist_triangle hconn a x y
      rw [G.dist_comm' a x,hy] at hh
      have hreal : (G.dist a y : ℝ) ≤ 2*(⌊r⌋₊ : ℝ)+1 := by
        exact_mod_cast (show G.dist a y ≤ 2*⌊r⌋₊+1 by omega)
      linarith [Nat.floor_le hr'.le]
    have hry : g a a ≤ A*(3^κ*r^κ) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hr'.le]
      exact (hup D hD a y hyD).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hdist hκ.le) hA.le)
    rw [G.dirMeanExit_eq_sum]
    calc
      _ ≤ ∑ z : ↥D, (A*(3^κ*r^κ))*(G.m z : ℝ) := Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_right ((G.dirGreen_le_diag hconn D hD a z).trans hry) (by positivity)
      _ = (A*(3^κ*r^κ)) * G.VB ⌊r⌋₊ x := by
        rw [← Finset.mul_sum,Finset.sum_coe_sort D (fun z => (G.m z : ℝ))]
        rfl
      _ ≤ (A*(3^κ*r^κ))*(CV*r^df) := mul_le_mul_of_nonneg_left hDV (by positivity)
      _ = C*r^(df+κ) := by rw [Real.rpow_add hr']; dsimp [C]; ring
  · intro a ha
    let s := ν*r
    have hs : 0 < s := mul_pos hν hr'
    have hsr : s ≤ r := by dsimp [s]; nlinarith [mul_le_mul_of_nonneg_right hν₁ hr'.le]
    let S := G.ballF ⌊s⌋₊ x
    have hsub : S ⊆ D := fun z hz => (G.mem_ballF hconn).mpr
      (((G.mem_ballF hconn).mp hz).trans (Nat.floor_mono hsr))
    have hS : (min cV m₀)*s^df ≤ G.VB ⌊s⌋₊ x := by
      by_cases hsl : 1 ≤ s
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hvol x s hsl).1
      · have hs0 : ⌊s⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_not_ge hsl)
        rw [hs0]
        have hl := G.m_le_VB hconn 0 x
        have hsdf : s^df ≤ 1 := Real.rpow_le_one hs.le (le_of_not_ge hsl) hdf.le
        exact ((mul_le_mul (min_le_right cV m₀) hsdf (by positivity) hm₀.le).trans_eq (mul_one _)).trans
          ((hm x).trans hl)
    have hnear (z : ↥D) (hz : (z : V) ∈ S) : (B/2)*r^κ ≤ g a z := by
      have hdist : (G.dist a z : ℝ) ≤ s := by
        rw [ha]
        have h : (G.dist x z : ℝ) ≤ ⌊s⌋₊ := by exact_mod_cast (G.mem_ballF hconn).mp hz
        exact h.trans (Nat.floor_le hs.le)
      have hdiff' := hdiff D hD a z a
      rw [G.dirGreen_symm hconn D hD z a] at hdiff'
      have hb : g a a - g a z ≤ (B/2)*r^κ := by
        calc
          _ ≤ K*(G.dist a z : ℝ)^κ := (le_abs_self _).trans hdiff'
          _ ≤ K*s^κ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hdist hκ.le) hK.le
          _ ≤ _ := by
            rw [show s=ν*r from rfl,Real.mul_rpow hν.le hr'.le, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right hνκ (by positivity)
      linarith [hlow r hr x hD a ha]
    rw [G.dirMeanExit_eq_sum]
    let F (z : V) : ℝ := dirExtend D (g a) z*(G.m z : ℝ)
    have he : ∑ z : ↥D, g a z*(G.m z : ℝ) = ∑ z ∈ D,F z := by
      rw [← Finset.sum_coe_sort D F]
      simp [F]
    rw [he]
    have hmass' : (B/2)*r^κ*G.VB ⌊s⌋₊ x ≤ ∑ z ∈ D,F z := by
      rw [VB,Finset.mul_sum]
      refine (Finset.sum_le_sum fun z hz => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z hz _ => ?_))
      · let b : ↥D := ⟨z,hsub hz⟩
        change (B/2)*r^κ*(G.m b : ℝ) ≤ dirExtend D (g a) b*(G.m b : ℝ)
        rw [dirExtend_mem]
        exact mul_le_mul_of_nonneg_right (hnear b hz) (by positivity)
      · let b : ↥D := ⟨z,hz⟩
        change 0 ≤ dirExtend D (g a) b*(G.m b : ℝ)
        rw [dirExtend_mem]
        exact mul_nonneg (G.dirGreen_nonneg hconn D hD a b) (by positivity)
    calc
      _ = (B/2)*r^κ*((min cV m₀)*s^df) := by
        rw [Real.rpow_add hr',show s=ν*r from rfl,Real.mul_rpow hν.le hr'.le]
        dsimp only [c]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hS (by positivity)).trans hmass'

end WeakMono.WeightedGraph
