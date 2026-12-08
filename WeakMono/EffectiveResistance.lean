import WeakMono.UnitLazyEnergy
import WeakMono.CarpetBallCutoff

/-! Effective resistance of strongly recurrent sub-Gaussian graphs. -/

open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- The electrical energy counts each unoriented edge once. -/
def electricalEnergy (f : V → ℝ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹*(G.NH 2 1 f ^ (2 : ℝ))

/-- Finite-energy voltages with the specified boundary values. -/
def ResistanceTest (A B : Set V) :=
  {f : V → ℝ // G.electricalEnergy f < ⊤ ∧ (∀ x∈A, f x=1) ∧ (∀ x∈B, f x=0)}

/-- Effective resistance over the finite-energy class, for prescribed sets
at voltages one and zero. -/
def effectiveResistance (A B : Set V) : ℝ≥0∞ :=
  (⨅ f : G.ResistanceTest A B, G.electricalEnergy f.val)⁻¹

theorem electricalEnergy_le_directed (f : V → ℝ) :
    G.electricalEnergy f ≤ G.NH 2 1 f ^ (2 : ℝ) := by
  unfold electricalEnergy
  exact (mul_le_mul_left (show (2 : ℝ≥0∞)⁻¹≤1 by norm_num) _).trans_eq (one_mul _)

set_option maxHeartbeats 600000 in
private theorem resistance_lower_of_test {A B : Set V} {T : ℝ} (hT : 0 < T) (f : V → ℝ)
    (hA : ∀ x∈A, f x=1) (hB : ∀ x∈B, f x=0) (hE : G.electricalEnergy f≤ENNReal.ofReal T) :
    ENNReal.ofReal T⁻¹ ≤ G.effectiveResistance A B := by
  rw [ENNReal.ofReal_inv_of_pos hT,effectiveResistance,ENNReal.inv_le_inv]
  let f' : G.ResistanceTest A B := ⟨f,hE.trans_lt ENNReal.ofReal_lt_top,hA,hB⟩
  have h₀ : (⨅ u : G.ResistanceTest A B, G.electricalEnergy u.val) ≤ G.electricalEnergy f'.val :=
    iInf_le (fun u : G.ResistanceTest A B => G.electricalEnergy u.val) f'
  have h₁ : G.electricalEnergy f'.val ≤ ENNReal.ofReal T := hE
  exact h₀.trans h₁

private theorem resistance_upper_of_point {ε : ℝ≥0} (hconn : G.Connected) (hLB : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) (hdfw : df < dw) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A B : Set V} {x y : V}, x∈A → y∈B → x≠y →
      G.effectiveResistance A B ≤ ENNReal.ofReal (C*(G.dist x y : ℝ)^(dw-df)) := by
  obtain ⟨C,hC,h⟩ := G.point_resistance_upper_general_of_subGaussian hconn hLB hSG hdfw
  refine ⟨2*C,by positivity,?_⟩
  intro A B x y hx hy hne
  let d := (G.dist x y : ℝ)
  let κ := dw-df
  have hd : 0 < d := by
    dsimp only [d]
    have h : 0 < G.dist x y := Nat.pos_of_ne_zero (fun hn => hne (hconn.dist_eq_zero_iff.mp hn))
    exact_mod_cast h
  have hD : 0 < 2*C*d^κ := by positivity
  have hC' : 0 < C*d^κ := by positivity
  rw [← inv_inv (ENNReal.ofReal (2*C*d^κ)),effectiveResistance,ENNReal.inv_le_inv,
    ← ENNReal.ofReal_inv_of_pos hD]
  apply le_iInf
  intro f
  let E := G.NH 2 1 f.val ^ (2 : ℝ)
  have he : G.electricalEnergy f.val=(2:ℝ≥0∞)⁻¹*E := rfl
  have hE : E≠⊤ := by
    intro he'
    have hfin := f.property.1
    rw [he,he', ENNReal.mul_top (by norm_num)] at hfin
    exact (lt_irrefl _ hfin)
  have hrw : E=ENNReal.ofReal E.toReal := (ENNReal.ofReal_toReal hE).symm
  have hh := h f.val E.toReal ENNReal.toReal_nonneg hrw.le x y
  rw [f.property.2.1 x hx,f.property.2.2 y hy,sub_zero,one_pow] at hh
  rw [he,hrw,← show ENNReal.ofReal ((2:ℝ)⁻¹)=(2:ℝ≥0∞)⁻¹ by rw [ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rw [inv_eq_one_div,div_le_iff₀ hD]
  change 1 ≤ (2⁻¹*E.toReal)*(2*C*d^κ)
  convert hh using 1
  ring

private theorem mass_upper_from_volume (hconn : G.Connected) {df : ℝ} (hV : G.VolGrowth df) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, (G.m x : ℝ)≤M := by
  obtain ⟨_,M,_,hM,hV⟩ := G.VB_growth_real hconn hV
  refine ⟨M,hM,fun x => ?_⟩
  have hv := (hV x 1 le_rfl).2
  rw [Nat.floor_one,Real.one_rpow,mul_one] at hv
  exact (Finset.single_le_sum (fun y _ => show (0:ℝ)≤G.m y by positivity)
    ((G.mem_ballF hconn).mpr (by simp [G.dist_self']))) |>.trans hv

/-- Sub-Gaussian estimates give resistance-scale cutoffs in the closed ball
at every radius of at least one. -/
theorem ballCutoffBound_of_subGaussian (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) (hdfw : df < dw) : G.BallCutoffBound (dw-df) := by
  let κ := dw-df
  have hκ : 0 < κ := sub_pos.mpr hdfw
  obtain ⟨C,_,L,hC,_,hL,hcut⟩ := G.heat_cutoff_localized hconn hLB hSG le_rfl G.edgeSmoothing_zero
  obtain ⟨M,hM,hm⟩ := G.mass_upper_from_volume hconn (G.volGrowth_of_SG hLB hSG)
  let D := max (4*C) (2*M)*L^κ
  have hL' : 0 < L := by linarith
  have hD : 0 < D := mul_pos ((by positivity : 0 < 4*C).trans_le (le_max_left _ _)) (by positivity)
  refine ⟨D,hD,?_⟩
  intro x r hr
  have hr' : 0 < r := by linarith
  by_cases hs : r<L
  · let f : V → ℝ := fun y => if y=x then 1 else 0
    refine ⟨f,by simp [f],fun y => by dsimp only [f]; split_ifs <;> norm_num,?_ ,?_⟩
    · intro y hy
      have he : y=x := by simpa [f] using hy
      subst y
      exact (G.mem_ballF hconn).mpr (by simp [G.dist_self'])
    · calc
        _ ≤ 2*(G.m x : ℝ≥0∞) := G.singleton_energy_le x
        _ ≤ ENNReal.ofReal (D*r^(-κ)) := by
          rw [Real.rpow_neg hr'.le,← div_eq_mul_inv,← ENNReal.ofReal_coe_nnreal]
          rw [← show ENNReal.ofReal (2 : ℝ)=2 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
          apply ENNReal.ofReal_le_ofReal
          apply (le_div_iff₀ (by positivity)).mpr
          exact mul_le_mul
            ((mul_le_mul_of_nonneg_left (hm x) (by norm_num)).trans (le_max_right _ _))
            (Real.rpow_le_rpow hr'.le hs.le hκ.le) (by positivity)
            ((by positivity : 0 ≤ 2*M).trans (le_max_right _ _))
  · let R := r/L
    have hR : 1 ≤ R := (le_div_iff₀ hL').mpr (by linarith)
    obtain ⟨h,S,hsupp,hout,_,_,_,hh,_,hE,_⟩ := hcut x R hR
    let f : V → ℝ := fun y => Carpet.clip01 (2*h y)
    have hx : x∈G.ballF ⌊R⌋₊ x := (G.mem_ballF hconn).mpr (by simp [G.dist_self'])
    refine ⟨f,?_ ,fun y => ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩,?_ ,?_⟩
    · have hhalf := hh x hx
      simp only [f,Carpet.clip01]
      exact min_eq_right ((show 1≤2*(h x) by linarith).trans (le_max_left _ _))
    · intro y hy
      have he : h y≠0 := by
        intro hz
        exact hy (by simp [f,Carpet.clip01,hz])
      have hB := hout (hsupp y he)
      have hs : L*R=r := by dsimp [R]; field_simp
      rwa [hs] at hB
    · rw [G.NH_one (by norm_num)]
      have hl := G.gradNorm_le_of_abs_le (p := 2) (by norm_num) (u := f) (v := fun y => 2*h y)
        (fun a b => Carpet.abs_clip01_sub _ _)
      have hscale : G.gradNorm 2 (fun y => 2*h y) ^ (2:ℝ) = 4*G.gradNorm 2 h^(2:ℝ) := by
        unfold gradNorm
        simp only [← ENNReal.rpow_mul,show (1:ℝ)/2*2=1 by norm_num,ENNReal.rpow_one]
        simp only [← mul_sub]
        have he (a b : V) :
            (G.c a b : ℝ≥0∞)*ENNReal.ofReal |2*(h a-h b)|^(2:ℝ) =
              4*((G.c a b : ℝ≥0∞)*ENNReal.ofReal |h a-h b|^(2:ℝ)) := by
          rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_mul (by norm_num),
            ENNReal.rpow_two,ENNReal.rpow_two,mul_pow,ENNReal.ofReal_ofNat]
          ring
        simp_rw [he,ENNReal.tsum_mul_left]
      refine (ENNReal.rpow_le_rpow hl (by norm_num)).trans (hscale.le.trans ?_)
      refine (mul_le_mul_right hE 4).trans ?_
      rw [← show ENNReal.ofReal (4:ℝ)=4 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      rw [show df-dw = -κ by dsimp [κ]; ring,Real.rpow_neg (by positivity : 0 ≤ R),
        Real.div_rpow hr'.le hL'.le]
      have hreq : 4*(C*(r^κ/L^κ)⁻¹) = (4*C)*L^κ*r^(-κ) := by
        rw [div_eq_mul_inv,mul_inv_rev,inv_inv,Real.rpow_neg hr'.le]
        ring
      rw [hreq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)

/-- Point and annular resistance growth with exponent d_w - d_f. -/
theorem resistance_growth_of_subGaussian (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) (hdfw : df < dw) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ x y, x≠y →
        ENNReal.ofReal (c*(G.dist x y : ℝ)^(dw-df)) ≤ G.effectiveResistance {x} {y} ∧
          G.effectiveResistance {x} {y} ≤ ENNReal.ofReal (C*(G.dist x y : ℝ)^(dw-df))) ∧
      (∀ x (r : ℝ), 1≤r →
        ENNReal.ofReal (c*r^(dw-df)) ≤ G.effectiveResistance {x} (G.ball x r)ᶜ ∧
          G.effectiveResistance {x} (G.ball x r)ᶜ ≤ ENNReal.ofReal (C*r^(dw-df))) := by
  let κ := dw-df
  have hκ : 0 < κ := sub_pos.mpr hdfw
  obtain ⟨A,hA,hupper⟩ := G.resistance_upper_of_point hconn hLB hSG hdfw
  obtain ⟨B,hB,hcut⟩ := G.ballCutoffBound_of_subGaussian hconn hLB hSG hdfw
  have hV := G.volGrowth_of_SG hLB hSG
  obtain ⟨M,hM,hm⟩ := G.mass_upper_from_volume hconn hV
  let D := max (2*M) (B*2^κ)
  have hD : 0 < D := (by positivity : 0 < 2*M).trans_le (le_max_left _ _)
  have hBD : B≤D := (le_mul_of_one_le_right hB.le (Real.one_le_rpow (by norm_num) hκ.le)).trans
    (le_max_right _ _)
  let C := A*2^κ
  have hC : 0 < C := by dsimp [C]; positivity
  have hAC : A≤C := le_mul_of_one_le_right hA.le (Real.one_le_rpow (by norm_num) hκ.le)
  refine ⟨D⁻¹,C,by positivity,hC,?_ ,?_⟩
  · intro x y hxy
    let d := (G.dist x y : ℝ)
    have hd : 0 < d := by
      dsimp only [d]
      have h : 0 < G.dist x y := Nat.pos_of_ne_zero (fun hn => hxy (hconn.dist_eq_zero_iff.mp hn))
      exact_mod_cast h
    refine ⟨?_,(hupper (x := x) (y := y) (by simp) (by simp) hxy).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAC (by positivity)))⟩
    have test (f : V → ℝ) (hx : f x=1) (hy : f y=0)
        (hE : G.electricalEnergy f≤ENNReal.ofReal (D*d^(-κ))) :
        ENNReal.ofReal (D⁻¹*d^κ)≤G.effectiveResistance {x} {y} := by
      have h := G.resistance_lower_of_test (A := {x}) (B := {y}) (by positivity : 0<D*d^(-κ)) f
        (by simpa) (by simpa) hE
      rwa [Real.rpow_neg hd.le,mul_inv_rev,inv_inv,mul_comm (d^κ)] at h
    by_cases hsmall : G.dist x y=1
    · let f : V → ℝ := fun z => if z=x then 1 else 0
      refine test f (by simp [f]) (by simp [f,hxy.symm]) ?_
      refine (G.electricalEnergy_le_directed f).trans ((G.singleton_energy_le x).trans ?_)
      rw [show d=1 by dsimp only [d]; exact_mod_cast hsmall,Real.one_rpow,mul_one]
      rw [← ENNReal.ofReal_coe_nnreal,← show ENNReal.ofReal (2:ℝ)=2 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hm x) (by norm_num)).trans (le_max_left _ _))
    · have hdr : 1≤d/2 := by
        have h0 : G.dist x y≠0 := fun h => hxy (hconn.dist_eq_zero_iff.mp h)
        have h : 2≤G.dist x y := by omega
        have h' : (2:ℝ)≤d := by dsimp only [d]; exact_mod_cast h
        linarith
      obtain ⟨f,hf,_,hs,hE⟩ := hcut x (d/2) hdr
      have hy : f y=0 := by
        by_contra hn
        have hdist := (G.mem_ballF hconn).mp (hs y hn)
        have he : d≤(⌊d/2⌋₊ : ℝ) := by dsimp only [d]; exact_mod_cast hdist
        linarith [Nat.floor_le (show 0≤d/2 by positivity)]
      refine test f hf hy ((G.electricalEnergy_le_directed f).trans (hE.trans (ENNReal.ofReal_le_ofReal ?_)))
      rw [Real.div_rpow hd.le (by norm_num : (0:ℝ)≤2),Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul]
      change B*(d^(-κ)*2^κ)≤D*d^(-κ)
      rw [mul_comm (d^(-κ)),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · intro x r hr
    have hr' : 0 < r := by linarith
    obtain ⟨f,hf,_,hs,hE⟩ := hcut x r hr
    have hB' : ∀ y∈(G.ball x r)ᶜ, f y=0 := by
      intro y hy
      by_contra hn
      have hd := (G.mem_ballF hconn).mp (hs y hn)
      exact hy (show (G.dist x y : ℝ)≤r from (by exact_mod_cast hd : (G.dist x y:ℝ)≤⌊r⌋₊).trans
        (Nat.floor_le hr'.le))
    have hE' : G.electricalEnergy f≤ENNReal.ofReal (D*r^(-κ)) :=
      (G.electricalEnergy_le_directed f).trans (hE.trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hBD (by positivity))))
    have h := G.resistance_lower_of_test (A := {x}) (B := (G.ball x r)ᶜ) (by positivity : 0<D*r^(-κ))
      f (by simpa) hB' hE'
    refine ⟨?_,?_⟩
    · rwa [Real.rpow_neg hr'.le,mul_inv_rev,inv_inv,mul_comm (r^κ)] at h
    · obtain ⟨y,hy⟩ := G.has_vertex_succeeding_ball hconn hSG.1 hV x ⌊r⌋₊
      have hne : x≠y := by
        intro e
        subst y
        simp [G.dist_self'] at hy
      have hy' : y∈(G.ball x r)ᶜ := by
        change ¬ (G.dist x y : ℝ)≤r
        rw [hy,Nat.cast_succ]
        exact not_le.mpr (Nat.lt_floor_add_one r)
      refine (hupper (by simp : x∈({x} : Set V)) hy' hne).trans (ENNReal.ofReal_le_ofReal ?_)
      change A*(G.dist x y : ℝ)^κ≤(A*2^κ)*r^κ
      have hd : (G.dist x y : ℝ)≤2*r := by
        rw [hy,Nat.cast_succ]
        linarith [Nat.floor_le hr'.le]
      have hp := Real.rpow_le_rpow (by positivity : 0≤(G.dist x y:ℝ)) hd hκ.le
      rw [Real.mul_rpow (by norm_num) hr'.le] at hp
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hp hA.le

/-- The directed conductance sum with the electrical factor (1/2). -/
theorem electricalEnergy_eq (f : V → ℝ) :
    G.electricalEnergy f=(2:ℝ≥0∞)⁻¹*∑' x,∑' y,
      (G.c x y:ℝ≥0∞)*ENNReal.ofReal |f x-f y|^(2:ℝ) := by
  rw [electricalEnergy,G.NH_one (by norm_num),G.gradNorm_rpow_eq (by norm_num)]

theorem electricalEnergy_affine (a b : ℝ) (f : V → ℝ) :
    G.electricalEnergy (fun x => a*f x+b)=ENNReal.ofReal (a^2)*G.electricalEnergy f := by
  rw [G.electricalEnergy_eq,G.electricalEnergy_eq,← mul_assoc,mul_comm (ENNReal.ofReal (a^2)),mul_assoc]
  simp_rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => tsum_congr fun y => ?_
  rw [show a*f x+b-(a*f y+b)=a*(f x-f y) by ring, abs_mul,
    ENNReal.ofReal_mul (abs_nonneg _), ENNReal.rpow_two, ENNReal.rpow_two,mul_pow,
    ← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
  ac_rfl

/-- On a connected graph, zero energy implies equality at every pair of vertices. -/
theorem eq_of_electricalEnergy_zero (hconn : G.Connected) {f : V → ℝ} (hf : G.electricalEnergy f=0) :
    ∀ x y, f x=f y := by
  rw [G.electricalEnergy_eq,mul_eq_zero] at hf
  have hsum := hf.resolve_left (by norm_num)
  have he {x y : V} (h : G.toSimpleGraph.Adj x y) : f x=f y := by
    have H₁ := le_tsum (fun w => ∑' z, (G.c w z:ℝ≥0∞)*ENNReal.ofReal |f w-f z|^(2:ℝ)) x
    have H₂ := le_tsum (fun z => (G.c x z:ℝ≥0∞)*ENNReal.ofReal |f x-f z|^(2:ℝ)) y
    have hz := le_antisymm ((H₂.trans H₁).trans_eq hsum) zero_le
    have hc : (G.c x y:ℝ≥0∞)≠0 := by exact_mod_cast h.2
    have hd := (mul_eq_zero.mp hz).resolve_left hc
    rw [ENNReal.rpow_two,pow_eq_zero_iff (by decide : (2:ℕ)≠0),ENNReal.ofReal_eq_zero] at hd
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hd (abs_nonneg _)))
  intro x y
  obtain ⟨w⟩ := hconn.preconnected x y
  induction w with
  | nil => rfl
  | cons h _ ih => exact (he h).trans ih

/-- Variational duality for distinct vertices, over the complete finite-energy class. -/
theorem effectiveResistance_point_dual (hconn : G.Connected) {x y : V} (_hxy : x≠y) :
    G.effectiveResistance {x} {y} =
      ⨆ f : {f : V → ℝ // 0<G.electricalEnergy f ∧ G.electricalEnergy f<⊤},
        ENNReal.ofReal |f.val x-f.val y|^(2:ℝ)/G.electricalEnergy f.val := by
  rw [effectiveResistance, ENNReal.inv_iInf]
  apply le_antisymm
  · apply iSup_le
    intro f
    have hx := f.property.2.1 x (by simp)
    have hy := f.property.2.2 y (by simp)
    have hpos : 0<G.electricalEnergy f.val := by
      by_contra! h
      have hz := G.eq_of_electricalEnergy_zero hconn (le_antisymm h zero_le) x y
      rw [hx,hy] at hz
      norm_num at hz
    let u : {f : V → ℝ // 0<G.electricalEnergy f ∧ G.electricalEnergy f<⊤} :=
      ⟨f.val,hpos,f.property.1⟩
    refine le_iSup_of_le u ?_
    change _≤ENNReal.ofReal |f.val x-f.val y|^(2:ℝ)/G.electricalEnergy f.val
    rw [hx,hy,sub_zero,abs_one,ENNReal.ofReal_one,ENNReal.one_rpow,one_div]
  · apply iSup_le
    intro f
    let d := f.val x-f.val y
    by_cases hz : d=0
    · change ENNReal.ofReal |d|^(2:ℝ)/G.electricalEnergy f.val≤_
      simp [hz]
    let a := d⁻¹
    let g (z : V) := a*f.val z-a*f.val y
    have hx : g x=1 := by
      dsimp only [g]
      rw [← mul_sub]
      exact inv_mul_cancel₀ hz
    have hy : g y=0 := sub_self _
    have hE : G.electricalEnergy g=ENNReal.ofReal (a^2)*G.electricalEnergy f.val := by
      simpa only [g,sub_eq_add_neg] using G.electricalEnergy_affine a (-(a*f.val y)) f.val
    let u : G.ResistanceTest {x} {y} :=
      ⟨g,by rw [hE]; exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top f.property.2.ne).lt_top,
        fun z hz => (Set.mem_singleton_iff.mp hz).symm ▸ hx,
        fun z hz => (Set.mem_singleton_iff.mp hz).symm ▸ hy⟩
    refine le_iSup_of_le u ?_
    change ENNReal.ofReal |d|^(2:ℝ)/G.electricalEnergy f.val≤(G.electricalEnergy g)⁻¹
    have hd : 0<d^2 := sq_pos_of_ne_zero hz
    have H : ENNReal.ofReal |d|^(2:ℝ)=ENNReal.ofReal (d^2) := by
      rw [ENNReal.rpow_two,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
    have hA : ENNReal.ofReal (a^2)=(ENNReal.ofReal (d^2))⁻¹ := by
      rw [show a^2=(d^2)⁻¹ from inv_pow d 2,ENNReal.ofReal_inv_of_pos hd]
    rw [hE,hA,H,div_eq_mul_inv,ENNReal.mul_inv,inv_inv,mul_comm]
    · exact Or.inr f.property.2.ne
    · exact Or.inr f.property.1.ne'

end WeakMono.WeightedGraph
