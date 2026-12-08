import WeakMono.ResistanceExit

/-!
# Exit barriers for finite balls

Solving the Dirichlet problem for `L+ℓI` gives a Laplace barrier. A uniform
exit-time estimate gives a strict contraction of this barrier at the center
of each ball, which can be iterated across distance scales.
-/

open scoped BigOperators NNReal ENNReal

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

private noncomputable def dirLapPotential (D : Finset V) (ℓ : ℝ) :
    (↥D → ℝ) →ₗ[ℝ] (↥D → ℝ) := G.dirLap D + ℓ • LinearMap.id

private theorem dirLapPotential_apply (D : Finset V) (ℓ : ℝ) (u : ↥D → ℝ) (x : ↥D) :
    G.dirLapPotential D ℓ u x = G.lap (dirExtend D u) x + ℓ*u x := rfl

private theorem dirLapPotential_injective (hconn : G.Connected) (D : Finset V) (hD : ∃ z, z ∉ D)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : Function.Injective (G.dirLapPotential D ℓ) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro u hu
  have hL (x : V) (hx : x ∈ D) : G.lap (dirExtend D u) x + ℓ*dirExtend D u x = 0 := by
    have h := congrFun hu (⟨x,hx⟩ : ↥D)
    rw [dirLapPotential_apply] at h
    rw [show dirExtend D u x = u ⟨x,hx⟩ from dirExtend_mem u ⟨x,hx⟩]
    exact h
  have hpos := G.dirichlet_nonneg_potential hconn hD hℓ (u := dirExtend D u)
    (fun z hz => by simp [dirExtend_not_mem u hz]) (fun z hz => by rw [hL z hz])
  have hneg := G.dirichlet_nonneg_potential hconn hD hℓ (u := -(dirExtend D u))
    (fun z hz => by simp [dirExtend_not_mem u hz]) (fun z hz => by
      simp only [map_neg,Pi.neg_apply,mul_neg]
      rw [← neg_add,hL z hz,neg_zero])
  funext x
  have h₁ := hpos x
  have h₂ := hneg x
  simp only [Pi.neg_apply,dirExtend_mem] at h₁ h₂
  exact le_antisymm (neg_nonneg.mp h₂) h₁

private noncomputable def dirSolvePotential (hconn : G.Connected) (D : Finset V) (hD : ∃ z, z ∉ D)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : (↥D → ℝ) ≃ₗ[ℝ] (↥D → ℝ) :=
  (LinearEquiv.ofInjectiveEndo (G.dirLapPotential D ℓ) (G.dirLapPotential_injective hconn D hD hℓ)).symm

@[simp] private theorem dirLapPotential_dirSolvePotential (hconn : G.Connected) (D : Finset V)
    (hD : ∃ z, z ∉ D) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (u : ↥D → ℝ) :
    G.dirLapPotential D ℓ (G.dirSolvePotential hconn D hD hℓ u) = u :=
  (G.dirSolvePotential hconn D hD hℓ).symm_apply_apply u

/-- The exit barrier is one outside the domain and `(L+ℓ)`-harmonic inside. -/
noncomputable def exitBarrier (hconn : G.Connected) (D : Finset V) (hD : ∃ z, z ∉ D)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : V → ℝ :=
  (fun _ => 1) - ℓ • dirExtend D (G.dirSolvePotential hconn D hD hℓ (fun _ => 1))

section Barrier

variable (hconn : G.Connected) (D : Finset V) (hD : ∃ z, z ∉ D) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)

theorem exitBarrier_boundary (x : V) (hx : x ∉ D) : G.exitBarrier hconn D hD hℓ x = 1 := by
  simp [exitBarrier,dirExtend_not_mem _ hx]

theorem exitBarrier_equation (x : V) (hx : x ∈ D) :
    G.lap (G.exitBarrier hconn D hD hℓ) x + ℓ*G.exitBarrier hconn D hD hℓ x = 0 := by
  let v := G.dirSolvePotential hconn D hD hℓ (fun _ => 1)
  have h : G.lap (dirExtend D v) x + ℓ*dirExtend D v x = 1 := by
    have h := congrFun (G.dirLapPotential_dirSolvePotential hconn D hD hℓ (fun _ => 1)) (⟨x,hx⟩ : ↥D)
    rw [show dirExtend D v x = v ⟨x,hx⟩ from dirExtend_mem v ⟨x,hx⟩]
    simpa only [dirLapPotential_apply,dirExtend_mem] using h
  have he : G.exitBarrier hconn D hD hℓ = (fun _ => 1) - ℓ • dirExtend D v := rfl
  rw [he,map_sub,map_smul,G.lap_const]
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
  linear_combination -ℓ*h

theorem exitBarrier_range (x : V) : 0 ≤ G.exitBarrier hconn D hD hℓ x ∧
    G.exitBarrier hconn D hD hℓ x ≤ 1 := by
  let u := G.exitBarrier hconn D hD hℓ
  have hb (z : V) (hz : z ∉ D) : u z = 1 := G.exitBarrier_boundary hconn D hD hℓ z hz
  have he (z : V) (hz : z ∈ D) : G.lap u z + ℓ*u z = 0 := G.exitBarrier_equation hconn D hD hℓ z hz
  constructor
  · exact G.dirichlet_nonneg_potential hconn hD hℓ (u := u) (fun z hz => by rw [hb z hz]; norm_num)
      (fun z hz => (he z hz) ▸ le_rfl) x
  · have hh := G.dirichlet_nonneg_potential hconn hD hℓ (u := (fun _ => 1)-u)
      (fun z hz => by simp [hb z hz]) (fun z hz => by
        rw [map_sub,G.lap_const,Pi.sub_apply,Pi.zero_apply,Pi.sub_apply]
        linarith [he z hz]) x
    exact sub_nonneg.mp hh

/-- The constant-source Green solution bounds the discounted solution from
below, hence the exit barrier from above. -/
theorem exitBarrier_le_of_meanExit (x : ↥D) {M : ℝ} (hM : 0 ≤ M)
    (hmean : ∀ z : ↥D, G.dirMeanExit hconn D hD z ≤ M) :
    G.exitBarrier hconn D hD hℓ x ≤ 1 - ℓ*G.dirMeanExit hconn D hD x/(1+ℓ*M) := by
  let e := G.dirMeanExit hconn D hD
  let v := G.dirSolvePotential hconn D hD hℓ (fun _ => 1)
  let a := (1+ℓ*M)⁻¹
  have ha : 0 < 1+ℓ*M := by positivity
  have hV (z : V) (hz : z ∈ D) : G.lap (dirExtend D v) z + ℓ*dirExtend D v z = 1 := by
    have h := congrFun (G.dirLapPotential_dirSolvePotential hconn D hD hℓ (fun _ => 1)) (⟨z,hz⟩ : ↥D)
    rw [show dirExtend D v z = v ⟨z,hz⟩ from dirExtend_mem v ⟨z,hz⟩]
    simpa only [dirLapPotential_apply,dirExtend_mem] using h
  have hE (z : V) (hz : z ∈ D) : G.lap (dirExtend D e) z = 1 := by
    change G.dirLap D e ⟨z,hz⟩ = _
    exact congrFun (G.dirLap_dirSolve hconn D hD (fun _ => 1)) ⟨z,hz⟩
  let w := dirExtend D v - a • dirExtend D e
  have hb (z : V) (hz : z ∉ D) : 0 ≤ w z := by simp [w,dirExtend_not_mem _ hz]
  have hl (z : V) (hz : z ∈ D) : 0 ≤ G.lap w z + ℓ*w z := by
    dsimp only [w]
    rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,hE z hz,Pi.sub_apply,Pi.smul_apply]
    simp only [smul_eq_mul]
    have heM : dirExtend D e z ≤ M := by
      change dirExtend D e (⟨z,hz⟩ : ↥D) ≤ M
      rw [dirExtend_mem]
      exact hmean ⟨z,hz⟩
    have hh : a*(1+ℓ*dirExtend D e z) ≤ 1 := by
      dsimp only [a]
      rw [inv_mul_eq_div,div_le_one ha]
      linarith [mul_le_mul_of_nonneg_left heM hℓ]
    nlinarith [hV z hz]
  have h := G.dirichlet_nonneg_potential hconn hD hℓ hb hl x
  change 0 ≤ dirExtend D v x-a*dirExtend D e x at h
  rw [dirExtend_mem,dirExtend_mem] at h
  change 1-ℓ*dirExtend D v x ≤ 1-ℓ*e x/(1+ℓ*M)
  rw [dirExtend_mem]
  have hh := mul_le_mul_of_nonneg_left (sub_nonneg.mp h) hℓ
  dsimp only [a] at hh
  simp only [div_eq_mul_inv]
  nlinarith

end Barrier

end WeakMono.WeightedGraph

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- Boundary comparison only needs values at sites that can be reached in
one transition from the domain. -/
theorem exitBarrier_compare (hconn : G.Connected) {D : Finset V} (hD : ∃ z, z ∉ D)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {u : V → ℝ} {M : ℝ}
    (hu : ∀ z ∈ D, G.lap u z + ℓ*u z ≤ 0)
    (hB : ∀ x ∈ D, ∀ y ∉ D, G.trans x y ≠ 0 → u y ≤ M) (x : V) (hx : x ∈ D) :
    u x ≤ M*G.exitBarrier hconn D hD hℓ x := by
  let v : V → ℝ := fun z => if z ∈ D then u z else min M (u z)
  let w := G.exitBarrier hconn D hD hℓ
  have hv (z : V) (hz : z ∈ D) : G.lap v z = G.lap u z := by
    rw [lap_apply,lap_apply,show v z = u z by simp [v,hz]]
    congr 1
    simp only [Pn]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a ∈ D
    · simp [v,ha]
    · by_cases ht : G.trans z a = 0
      · simp [ht]
      · rw [show v a = u a by simp [v,ha,min_eq_right (hB z hz a ha ht)]]
  let F : V → ℝ := M • w-v
  have hF (z : V) (hz : z ∉ D) : 0 ≤ F z := by
    change 0 ≤ M*w z-v z
    rw [show w z = 1 from G.exitBarrier_boundary hconn D hD hℓ z hz,mul_one]
    exact sub_nonneg.mpr (by simp [v,hz])
  have hL (z : V) (hz : z ∈ D) : 0 ≤ G.lap F z+ℓ*F z := by
    have hl := G.exitBarrier_equation hconn D hD hℓ z hz
    change G.lap w z+ℓ*w z = 0 at hl
    have hvz : v z = u z := by simp [v,hz]
    dsimp only [F]
    rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,hv z hz,Pi.sub_apply,Pi.smul_apply,hvz]
    simp only [smul_eq_mul]
    have he : M*(G.lap w z+ℓ*w z) = 0 := by rw [hl,mul_zero]
    nlinarith [he,hu z hz]
  have h := G.dirichlet_nonneg_potential hconn hD hℓ hF hL x
  change 0 ≤ M*w x-v x at h
  rw [show v x = u x by simp [v,hx]] at h
  exact sub_nonneg.mp h

private theorem exitBarrier_Pn_le (hconn : G.Connected) {D : Finset V} (hD : ∃ z, z ∉ D)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (n : ℕ) (x : V) :
    G.Pn n (G.exitBarrier hconn D hD hℓ) x ≤ (1+ℓ)^n * G.exitBarrier hconn D hD hℓ x := by
  let u := G.exitBarrier hconn D hD hℓ
  have hstep (z : V) : G.Pn 1 u z ≤ (1+ℓ)*u z := by
    by_cases hz : z ∈ D
    · have h := G.exitBarrier_equation hconn D hD hℓ z hz
      change G.lap u z + ℓ*u z = 0 at h
      rw [lap_apply] at h
      linarith
    · have hu : u z = 1 := G.exitBarrier_boundary hconn D hD hℓ z hz
      rw [hu,mul_one]
      have hb (a : V) : |u a| ≤ 1 := by
        have h := G.exitBarrier_range hconn D hD hℓ a
        exact (abs_of_nonneg h.1).trans_le h.2
      linarith [G.abs_Pn_le 1 u 1 hb z,le_abs_self (G.Pn 1 u z)]
  change G.Pn n u x ≤ (1+ℓ)^n * u x
  induction n generalizing x with
  | zero => simp [Pn]
  | succ n ih =>
    have hp : 0 ≤ (1+ℓ)^n := by positivity
    calc
      _ = ∑ z ∈ G.nbr x, (G.trans x z : ℝ)*G.Pn n u z := rfl
      _ ≤ ∑ z ∈ G.nbr x, (G.trans x z : ℝ)*((1+ℓ)^n*u z) := Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (ih z) (by positivity)
      _ = (1+ℓ)^n*G.Pn 1 u x := by
        rw [Pn,Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by simp only [Pn]; ring
      _ ≤ (1+ℓ)^n*((1+ℓ)*u x) := mul_le_mul_of_nonneg_left (hstep x) hp
      _ = _ := by rw [pow_succ,mul_assoc]

/-- Iterating the local exit-barrier contraction gives exponential decay in
the number of balls needed to leave a large domain. -/
theorem ball_exit_barrier_iterate (hconn : G.Connected) {df ℓ q : ℝ} (hdf : 0 < df)
    (hVol : G.VolGrowth df) (hℓ : 0 ≤ ℓ) (hq : 0 ≤ q) {l : ℕ}
    (hloc : ∀ x (hD : ∃ z, z ∉ G.ballF l x), G.exitBarrier hconn (G.ballF l x) hD hℓ x ≤ q)
    (o : V) (L : ℕ) (hD : ∃ z, z ∉ G.ballF L o) (j : ℕ) (hj : j*(l+1) ≤ L) :
    G.exitBarrier hconn (G.ballF L o) hD hℓ o ≤ q^j := by
  let U := G.exitBarrier hconn (G.ballF L o) hD hℓ
  have h (i : ℕ) (x : V) (hi : G.dist o x+i*(l+1) ≤ L) : U x ≤ q^i := by
    induction i generalizing x with
    | zero => simpa only [pow_zero] using (G.exitBarrier_range hconn (G.ballF L o) hD hℓ x).2
    | succ i ih =>
      let D := G.ballF l x
      have hx : x ∈ D := (G.mem_ballF hconn).mpr (by simp [G.dist_self'])
      have hp := G.exists_outside_of_volGrowth hdf hVol x D
      have hbal (y : V) (hy : G.dist x y ≤ l+1) : G.dist o y+i*(l+1) ≤ L := by
        have ht := G.dist_triangle hconn o x y
        rw [Nat.succ_mul] at hi
        omega
      have hu (z : V) (hz : z ∈ D) : G.lap U z + ℓ*U z ≤ 0 := by
        have hdist := (G.mem_ballF hconn).mp hz
        have he : z ∈ G.ballF L o := (G.mem_ballF hconn).mpr (by
          have h := hbal z (by omega)
          omega)
        exact (G.exitBarrier_equation hconn (G.ballF L o) hD hℓ z he).le
      have hb (a : V) (ha : a ∈ D) (b : V) (_ : b ∉ D) (hab : G.trans a b ≠ 0) : U b ≤ q^i := by
        have hc : G.c a b ≠ 0 := fun h => hab (by simp [trans,h])
        have ht := (G.dist_triangle hconn x a b).trans
          (Nat.add_le_add (by exact (G.mem_ballF hconn).mp ha) (G.dist_le_one_of_c_ne_zero hc))
        exact ih b (hbal b ht)
      exact (G.exitBarrier_compare hconn hp hℓ hu hb x hx).trans
        (by rw [pow_succ]; exact mul_le_mul_of_nonneg_left (hloc x hp) (by positivity))
  exact h j o (by simpa only [G.dist_self',zero_add] using hj)

/-- A finite-time exit bound from any family of strictly contracting
unit-boundary barriers. -/
theorem ball_exit_tail_of_barriers (hconn : G.Connected) {df ℓ q : ℝ} (hdf : 0 < df)
    (hVol : G.VolGrowth df) (hℓ : 0 ≤ ℓ) (hq : 0 ≤ q) {l : ℕ}
    (hloc : ∀ x (hD : ∃ z, z ∉ G.ballF l x), G.exitBarrier hconn (G.ballF l x) hD hℓ x ≤ q)
    (o : V) (L n j : ℕ) (hj : j*(l+1) ≤ L) :
    G.Pn n (fun z => if L < G.dist o z then 1 else 0) o ≤ (1+ℓ)^n*q^j := by
  let D := G.ballF L o
  have hD := G.exists_outside_of_volGrowth hdf hVol o D
  let u := G.exitBarrier hconn D hD hℓ
  have h (z : V) : (if L < G.dist o z then (1 : ℝ) else 0) ≤ u z := by
    by_cases hz : L < G.dist o z
    · rw [ite_eq_left hz]
      exact (G.exitBarrier_boundary hconn D hD hℓ z
        (fun h => hz.not_ge ((G.mem_ballF hconn).mp h))).ge
    · rw [ite_eq_right hz]
      exact (G.exitBarrier_range hconn D hD hℓ z).1
  calc
    _ ≤ G.Pn n u o := by
      simp only [G.Pn_eq_sum]
      exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (by positivity)
    _ ≤ (1+ℓ)^n*u o := G.exitBarrier_Pn_le hconn hD hℓ n o
    _ ≤ _ := mul_le_mul_of_nonneg_left (G.ball_exit_barrier_iterate hconn hdf hVol hℓ hq hloc o L hD j hj)
      (by positivity)

end WeakMono.WeightedGraph

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- The sub-Gaussian tail for the probability of being outside a ball follows
from the two-sided exit-time estimates. -/
theorem ball_exit_tail_of_resistance (hconn : G.Connected) {df κ : ℝ} (hdf : 0 < df) (hκ : 0 < κ)
    (hVol : G.VolGrowth df) (hmass : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x, m₀ ≤ (G.m x : ℝ))
    (hPoint : G.PointVoltageBound κ) (hCut : G.BallCutoffBound κ) (hw : 2 ≤ df+κ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n L : ℕ), 1 ≤ n → ∀ o,
      G.Pn n (fun z => if L < G.dist o z then 1 else 0) o ≤
        C*Real.exp (-c*((L : ℝ)/(n : ℝ)^(1/(df+κ)))^((df+κ)/(df+κ-1))) := by
  obtain ⟨cE,CE,hcE,hCE,hmean⟩ := G.dirMeanExit_ball hconn hdf hκ hVol hmass hPoint hCut
  let β := df+κ
  have hβ : 0 < β := by dsimp [β]; linarith
  have hβ' : 0 < β-1 := by dsimp [β]; linarith
  let a := min (1/2 : ℝ) (cE/(2*CE))
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha₁ : a ≤ 1/2 := min_le_left _ _
  let q := 1-a
  have hq : 0 ≤ q := by dsimp [q]; linarith
  let M := max 1 (4/(CE*a))
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMa : 1/(CE*M) ≤ a/4 := by
    have h := (div_le_iff₀ (by positivity : 0 < CE*a)).mp (le_max_right (1 : ℝ) (4/(CE*a)))
    apply (div_le_iff₀ (by positivity : 0 < CE*M)).mpr
    nlinarith
  let b := a/(8*M^(1/(β-1)))
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨Real.exp a,b,Real.exp_pos _,hb,fun n L hn o => ?_⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  by_cases hL₀ : L = 0
  · subst L
    rw [Nat.cast_zero,zero_div, Real.zero_rpow (div_pos hβ hβ').ne']
    simp only [mul_zero,Real.exp_zero,mul_one]
    have h := G.abs_Pn_le n (fun z => if 0 < G.dist o z then 1 else 0) 1 (by intro z; split_ifs <;> norm_num) o
    exact ((le_abs_self _).trans h).trans (Real.one_le_exp_iff.mpr ha.le)
  by_cases hLn : n ≤ L
  · have he : G.Pn n (fun z => if L < G.dist o z then 1 else 0) o = 0 := by
      rw [G.Pn_eq_sum]
      apply Finset.sum_eq_zero
      intro y _
      by_cases hy : L < G.dist o y
      · have ht : G.transN n o y = 0 := by
          by_contra ht
          exact hy.not_ge ((G.dist_le_of_transN_ne_zero hconn n o y ht).trans hLn)
        simp [ht]
      · simp [hy]
    rw [he]
    positivity
  have hL : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hL₀
  let T := (M*(n : ℝ)/(L : ℝ))^(1/(β-1))
  have hT : 1 ≤ T := by
    have hm : 1 ≤ M := le_max_left _ _
    have hnl : (L : ℝ) ≤ n := by exact_mod_cast le_of_not_ge hLn
    apply Real.one_le_rpow _ (by positivity)
    rw [le_div_iff₀ hL,one_mul]
    exact hnl.trans (le_mul_of_one_le_left hn'.le hm)
  have hT' : 0 < T := by linarith
  let l := ⌈T⌉₊
  have hTl : T ≤ (l : ℝ) := Nat.le_ceil _
  have hl : 1 ≤ l := by exact_mod_cast hT.trans hTl
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have hlT : (l : ℝ) ≤ 2*T := by
    have h := Nat.ceil_lt_add_one hT'.le
    change (l : ℝ) < T+1 at h
    linarith
  let ℓ := 1/(CE*(l : ℝ)^β)
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  let j := L/(l+1)
  have hj : j*(l+1) ≤ L := Nat.div_mul_le_self _ _
  have hlaw (x : V) (hD : ∃ z, z ∉ G.ballF l x) :
      G.exitBarrier hconn (G.ballF l x) hD hℓ.le x ≤ q := by
    have hm : (∀ z : ↥(G.ballF l x), G.dirMeanExit hconn (G.ballF l x) hD z ≤ CE*(l : ℝ)^β) ∧
        ∀ z : ↥(G.ballF l x), (z : V) = x → cE*(l : ℝ)^β ≤ G.dirMeanExit hconn (G.ballF l x) hD z := by
      have hh := hmean (l : ℝ) (by exact_mod_cast hl) x
      rw [Nat.floor_natCast] at hh
      exact hh hD
    let z : ↥(G.ballF l x) := ⟨x,(G.mem_ballF hconn).mpr (by simp [G.dist_self'])⟩
    have hlow := hm.2 z rfl
    have h := G.exitBarrier_le_of_meanExit hconn (G.ballF l x) hD hℓ.le z
      (show 0 ≤ CE*(l : ℝ)^β by positivity) hm.1
    have hden : 1+ℓ*(CE*(l : ℝ)^β) = 2 := by
      dsimp only [ℓ]
      rw [one_div_mul_cancel (by positivity)]
      norm_num
    have hweight : ℓ*(cE*(l : ℝ)^β)/2 = cE/(2*CE) := by
      dsimp only [ℓ]
      field_simp [show ((l : ℝ)^β) ≠ 0 by positivity]
    rw [hden] at h
    have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlow hℓ.le) (by norm_num : (0 : ℝ) ≤ 2)
    rw [hweight] at hh
    exact h.trans (by dsimp only [q]; linarith [min_le_right (1/2 : ℝ) (cE/(2*CE))])
  have ht := G.ball_exit_tail_of_barriers hconn hdf hVol hℓ.le hq hlaw o L n j hj
  have hqexp : q ≤ Real.exp (-a) := by
    dsimp only [q]
    simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-a)
  have htexp : (1+ℓ)^n*q^j ≤ Real.exp ((n : ℝ)*ℓ-a*j) := by
    calc
      _ ≤ (Real.exp ℓ)^n*(Real.exp (-a))^j := by
        gcongr
        exact (add_comm _ _).le.trans (Real.add_one_le_exp ℓ)
      _ = _ := by
        rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
        congr 1
        ring
  have hj' : (L : ℝ)/(2*(l : ℝ))-1 ≤ (j : ℝ) := by
    have h₁ : (L : ℝ) ≤ ((j : ℝ)+1)*((l : ℝ)+1) := by
      have h₀ := Nat.mod_add_div L (l+1)
      have h₁ := Nat.mod_lt L (by omega : 0 < l+1)
      have h₂ : L ≤ (j+1)*(l+1) := by
        rw [Nat.add_mul,one_mul,Nat.mul_comm j]
        dsimp only [j]
        omega
      exact_mod_cast h₂
    have h₂ : (L : ℝ) ≤ ((j : ℝ)+1)*(2*(l : ℝ)) := h₁.trans
      (mul_le_mul_of_nonneg_left (by linarith [show (1 : ℝ) ≤ l by exact_mod_cast hl]) (by positivity))
    have h := (div_le_iff₀ (by positivity : 0 < 2*(l : ℝ))).mpr h₂
    linarith
  have hLℓ : (n : ℝ)*ℓ ≤ (a/4)*((L : ℝ)/l) := by
    have hTl' : M*(n : ℝ)/(L : ℝ) ≤ (l : ℝ)^(β-1) := by
      have h := Real.rpow_le_rpow hT'.le hTl hβ'.le
      dsimp only [T] at h
      rw [one_div, Real.rpow_inv_rpow (by positivity) hβ'.ne'] at h
      exact h
    have h := (div_le_iff₀ hL).mp hTl'
    have hn'': (n : ℝ) ≤ (L : ℝ)*(l : ℝ)^(β-1)/M := by
      exact (le_div_iff₀ hM).mpr (by nlinarith)
    calc
      _ ≤ ((L : ℝ)*(l : ℝ)^(β-1)/M)*ℓ := mul_le_mul_of_nonneg_right hn'' hℓ.le
      _ = (1/(CE*M))*((L : ℝ)/l) := by
        dsimp only [ℓ]
        rw [Real.rpow_sub hl',Real.rpow_one]
        field_simp [show ((l : ℝ)^β) ≠ 0 by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_right hMa (by positivity)
  have hratio : ((L : ℝ)/((n : ℝ)^(1/β)))^(β/(β-1)) ≤ 2*M^(1/(β-1))*((L : ℝ)/l) := by
    have hlower : (L : ℝ)/(2*T) ≤ (L : ℝ)/l := div_le_div_of_nonneg_left hL.le hl' hlT
    have he : (L : ℝ)/(2*T) =
        (1/(2*M^(1/(β-1))))*((L : ℝ)/((n : ℝ)^(1/β)))^(β/(β-1)) := by
      dsimp only [T]
      rw [Real.div_rpow (by positivity) hL.le,Real.mul_rpow hM.le hn'.le,
        Real.div_rpow hL.le (by positivity), ← Real.rpow_mul hn'.le,
        show 1/β*(β/(β-1)) = 1/(β-1) by field_simp,
        show β/(β-1) = 1+1/(β-1) by field_simp <;> ring, Real.rpow_add hL,Real.rpow_one]
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring
    rw [he] at hlower
    rw [one_div,mul_comm _ (((L : ℝ)/((n : ℝ)^(1/β)))^(β/(β-1))), ← div_eq_mul_inv] at hlower
    exact (by have h := (div_le_iff₀ (by positivity : 0 < 2*M^(1/(β-1)))).mp hlower; linarith)
  have hdelta : b*((L : ℝ)/((n : ℝ)^(1/β)))^(β/(β-1)) ≤ (a/4)*((L : ℝ)/l) := by
    have h := mul_le_mul_of_nonneg_left hratio hb.le
    convert h using 1
    dsimp only [b]
    field_simp
    ring
  apply ht.trans (htexp.trans ?_)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hj'' := mul_le_mul_of_nonneg_left hj' ha.le
  rw [show (L : ℝ)/(2*(l : ℝ)) = ((L : ℝ)/l)/2 by ring] at hj''
  rw [neg_mul,← sub_eq_add_neg]
  change (n : ℝ)*ℓ-a*j ≤ a-b*((L : ℝ)/(n : ℝ)^(1/β))^(β/(β-1))
  linarith

end WeakMono.WeightedGraph
