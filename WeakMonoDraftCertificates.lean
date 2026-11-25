import WeakMono.Basic

/-!
Statement supplement for the 25 November 2026 weighted-graphs draft.
Run with `lake env lean WeakMonoDraftCertificates.lean` in the WeakMono project.
-/

open scoped ENNReal NNReal Real
open Set Filter Topology

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

private theorem vol_ne_top_of_connected (hconn : G.Connected) (x : V) (r : ℝ) :
    G.Vol x r ≠ ⊤ := by
  refine ne_top_of_le_ne_top (show G.Vol x (⌈r⌉₊ : ℝ) ≠ ⊤ by
    rw [G.Vol_eq_ofReal_VB hconn]
    exact ENNReal.ofReal_ne_top) ?_
  rw [G.Vol_eq_tsum, G.Vol_eq_tsum]
  refine tsum_le_tsum fun y => ?_
  split_ifs with hy hceil
  · exact le_rfl
  · exact (hceil (hy.trans (Nat.le_ceil r))).elim
  · exact zero_le
  · exact le_rfl

/-- The ball critical exponent with the paper's convention `inf ∅ = +∞`. -/
noncomputable def draftCritB (p : ℝ) : EReal :=
  sInf ((fun α : ℝ => (α : EReal)) '' {α : ℝ | 0 ≤ α ∧ G.BallAdmissible p α})

/- The cutoff argument in Basic only uses the volume upper bound to show
that a ball has finite mass. Local finiteness supplies this directly. -/
private theorem admissible_ge_of_cutoffs (hconn : G.Connected) {df : ℝ} (hdf : 0 < df)
    {cV : ℝ≥0} (hcV : 0 < cV)
    (hVol : ∀ x (r : ℝ), 1 ≤ r →
      (cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df) ≤ G.Vol x r)
    {p σ α : ℝ} (hp : 1 ≤ p) (hA : G.BallAdmissible p α) {c Cc : ℝ} (hc : 0 < c) (hCc : 0 < Cc)
    (hcut : ∀ K : ℝ, ∃ R : ℝ, K ≤ R ∧ 1 ≤ R ∧ ∃ (f : V → ℝ) (S : Finset V),
      (∀ x, f x ≠ 0 → x ∈ S) ∧ ∑ x ∈ S, (G.m x : ℝ) ≤ Cc * R ^ df ∧
      c * R ^ df ≤ ∑ x ∈ S, |f x| ^ p * (G.m x : ℝ) ∧
      G.gradNorm p f ≤ ENNReal.ofReal (Cc * R ^ (df / p - σ))) :
    σ ≤ α := by
  have hp0 : 0 < p := by linarith
  have hcV' : (0 : ℝ) < cV := by exact_mod_cast hcV
  obtain ⟨CA, hCA⟩ := hA
  set D : ℝ := max 1 ((2 * Cc / cV) ^ (1 / df)) with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD0 : 0 < D := by linarith
  have hDdf : 2 * Cc ≤ cV * D ^ df := by
    have h1 : 2 * Cc / cV ≤ D ^ df := by
      calc 2 * Cc / cV = ((2 * Cc / cV) ^ (1 / df)) ^ df := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdf.ne', Real.rpow_one]
        _ ≤ D ^ df := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hdf.le
    rw [div_le_iff₀ hcV'] at h1
    linarith
  by_contra hlt
  push Not at hlt
  set e := p * (σ - α) with he
  have he0 : 0 < e := by rw [he]; nlinarith
  set K : ℝ := 2 * (CA : ℝ) ^ p * D ^ (α * p) * Cc ^ p / c with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨R, hRK, hR1, f, S, hS, hSm, hfp, hgrad⟩ := hcut ((K + 1) ^ (1 / e))
  have hR0 : 0 < R := by linarith
  have hDR1 : 1 ≤ D * R := by nlinarith
  -- volume condition
  have hVolS : ∀ x, 2 * ∑ y ∈ S, (G.m y : ℝ≥0∞) ≤ G.Vol x (D * R) := by
    intro x
    have h2 := hVol x (D * R) hDR1
    have eS : ∑ y ∈ S, (G.m y : ℝ≥0∞) = ENNReal.ofReal (∑ y ∈ S, (G.m y : ℝ)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      simp_rw [ENNReal.ofReal_coe_nnreal]
    refine le_trans ?_ h2
    rw [eS, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (p := 2) (by norm_num),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow hD0.le hR0.le, ← mul_assoc]
    calc 2 * ∑ y ∈ S, (G.m y : ℝ) ≤ 2 * (Cc * R ^ df) := by linarith
      _ = 2 * Cc * R ^ df := by ring
      _ ≤ (cV : ℝ) * D ^ df * R ^ df := mul_le_mul_of_nonneg_right hDdf (by positivity)
  have hVt : ∀ x, G.Vol x (D * R) ≠ ⊤ := fun x =>
    vol_ne_top_of_connected G hconn x (D * R)
  have hlow := G.Bfun_lower_of_support hp0 f S hS hVolS hVt
  have hmem : MemEllp G.m p f := by
    unfold MemEllp ellpNorm
    apply ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp0).le
    rw [tsum_eq_sum (s := S) (fun x hx => by
      have : f x = 0 := by
        by_contra h
        exact hx (hS x h)
      simp [this, ENNReal.zero_rpow_of_pos hp0])]
    exact (ENNReal.sum_lt_top.mpr fun x _ => ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top) ENNReal.coe_lt_top).ne
  have hup := ENNReal.rpow_le_rpow (hCA f hmem (D * R) hDR1) hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le] at hup
  have hgp := ENNReal.rpow_le_rpow hgrad hp0.le
  have hDRα : 0 ≤ (D * R) ^ α := Real.rpow_nonneg (by positivity) _
  have chain : ENNReal.ofReal (2⁻¹ * (c * R ^ df)) ≤
      ENNReal.ofReal (((CA : ℝ) * (D * R) ^ α) ^ p * (Cc * R ^ (df / p - σ)) ^ p) := by
    calc ENNReal.ofReal (2⁻¹ * (c * R ^ df))
        ≤ ENNReal.ofReal (2⁻¹ * ∑ x ∈ S, |f x| ^ p * (G.m x : ℝ)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = 2⁻¹ * ∑ x ∈ S, ENNReal.ofReal |f x| ^ p * (G.m x : ℝ≥0∞) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
            ENNReal.ofReal_ofNat, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
      _ ≤ G.Bfun p (D * R) f ^ p := hlow
      _ ≤ ((CA : ℝ≥0∞) * ENNReal.ofReal ((D * R) ^ α)) ^ p * G.gradNorm p f ^ p := hup
      _ ≤ ((CA : ℝ≥0∞) * ENNReal.ofReal ((D * R) ^ α)) ^ p *
            ENNReal.ofReal (Cc * R ^ (df / p - σ)) ^ p := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg CA),
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (NNReal.coe_nonneg CA) hDRα) hp0.le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (NNReal.coe_nonneg CA) hDRα) _)]
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp chain
  -- simplify the right-hand side
  have eR : ((CA : ℝ) * (D * R) ^ α) ^ p * (Cc * R ^ (df / p - σ)) ^ p =
      (CA : ℝ) ^ p * D ^ (α * p) * Cc ^ p * (R ^ df * R ^ (-e)) := by
    rw [Real.mul_rpow (NNReal.coe_nonneg CA) hDRα, ← Real.rpow_mul (by positivity),
      Real.mul_rpow hD0.le hR0.le, Real.mul_rpow hCc.le (Real.rpow_nonneg hR0.le _),
      ← Real.rpow_mul hR0.le]
    have hexp : R ^ (α * p) * R ^ ((df / p - σ) * p) = R ^ df * R ^ (-e) := by
      rw [← Real.rpow_add hR0, ← Real.rpow_add hR0]
      congr 1
      rw [he]
      field_simp
      ring
    calc (CA : ℝ) ^ p * (D ^ (α * p) * R ^ (α * p)) * (Cc ^ p * R ^ ((df / p - σ) * p))
        = (CA : ℝ) ^ p * D ^ (α * p) * Cc ^ p * (R ^ (α * p) * R ^ ((df / p - σ) * p)) := by ring
      _ = _ := by rw [hexp]
  rw [eR] at hreal
  have hRdf : 0 < R ^ df := Real.rpow_pos_of_pos hR0 _
  have h3 : c / 2 ≤ (CA : ℝ) ^ p * D ^ (α * p) * Cc ^ p * R ^ (-e) := by
    have : 2⁻¹ * (c * R ^ df) = (c / 2) * R ^ df := by ring
    rw [this] at hreal
    have h4 : (c / 2) * R ^ df ≤ ((CA : ℝ) ^ p * D ^ (α * p) * Cc ^ p * R ^ (-e)) * R ^ df := by
      linarith [hreal]
    exact le_of_mul_le_mul_right h4 hRdf
  have hRe : K + 1 ≤ R ^ e := by
    calc K + 1 = ((K + 1) ^ (1 / e)) ^ e := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel he0.ne', Real.rpow_one]
      _ ≤ R ^ e := Real.rpow_le_rpow (by positivity) hRK he0.le
  have hRe' : R ^ (-e) = (R ^ e)⁻¹ := Real.rpow_neg hR0.le _
  rw [hRe'] at h3
  have hpos : 0 < R ^ e := by linarith
  have h5 : c / 2 * R ^ e ≤ (CA : ℝ) ^ p * D ^ (α * p) * Cc ^ p := by
    calc c / 2 * R ^ e ≤ (CA : ℝ) ^ p * D ^ (α * p) * Cc ^ p * (R ^ e)⁻¹ * R ^ e :=
          mul_le_mul_of_nonneg_right h3 hpos.le
      _ = (CA : ℝ) ^ p * D ^ (α * p) * Cc ^ p := by
          rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
  have hK' : (CA : ℝ) ^ p * D ^ (α * p) * Cc ^ p = K * c / 2 := by
    rw [hK]
    field_simp
  rw [hK'] at h5
  nlinarith

/-- `prop:critical-Poincare` in the revised draft. Only the lower volume bound is used. -/
theorem draft_critical_cutoffs (hconn : G.Connected) {df : ℝ} (hdf : 0 < df)
    {cV : ℝ≥0} (hcV : 0 < cV)
    (hVol : ∀ x (r : ℝ), 1 ≤ r →
      (cV : ℝ≥0∞) * ENNReal.ofReal (r ^ df) ≤ G.Vol x r)
    {p σ : ℝ} (hp : 1 ≤ p) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hcut : ∀ K : ℝ, ∃ R : ℝ, K ≤ R ∧ 1 ≤ R ∧ ∃ (f : V → ℝ) (S : Finset V),
      (∀ x, f x ≠ 0 → x ∈ S) ∧ ∑ x ∈ S, (G.m x : ℝ) ≤ C * R ^ df ∧
      c * R ^ df ≤ ∑ x ∈ S, |f x| ^ p * (G.m x : ℝ) ∧
      G.gradNorm p f ≤ ENNReal.ofReal (C * R ^ (df / p - σ))) :
    (σ : EReal) ≤ G.draftCritB p := by
  apply le_sInf
  rintro _ ⟨α, ⟨_, hα⟩, rfl⟩
  exact EReal.coe_le_coe (G.admissible_ge_of_cutoffs hconn hdf hcV hVol hp hα hc hC hcut)

/-- The walk-dimension restriction used for the product Sobolev exponent.
It follows already from the certified value of the ball exponent at `p = 2`. -/
theorem draft_walk_dimension_le (hconn : G.Connected) [Nonempty V]
    {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) :
    dw ≤ df + 1 := by
  have hp : (1 : ℝ) ≤ 2 := by norm_num
  have hle := G.critB_le (sigma_nonneg hp hSG.1) (G.ballAdmissible_sigma hconn hLB hSG hp)
  rw [(G.critical_two_and_limit hconn hLB hSG).2.1.2] at hle
  unfold sigma at hle
  linarith

/-- Positivity of the denominator in the product Sobolev exponent outside the
exceptional case. The number of factors is `n + 1`. -/
theorem draft_product_sobolev_range (hconn : G.Connected) [Nonempty V]
    {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hdf : 1 ≤ df) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (n : ℕ) (hn : 1 ≤ n) (hex : ¬ (n = 1 ∧ p = 2 ∧ df = 1 ∧ dw = 2)) :
    (p - 1) * (dw - df) < n * df := by
  have hκ : dw - df ≤ 1 := by linarith [G.draft_walk_dimension_le hconn hLB hSG]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hleft : (p - 1) * (dw - df) ≤ p - 1 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p - 1 by linarith)
      (show dw - df - 1 ≤ 0 by linarith)]
  have hright : (n : ℝ) ≤ n * df := by
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (show 0 ≤ df - 1 by linarith)]
  by_contra! h
  have hp : p = 2 := by linarith
  have hnEq' : (n : ℝ) = 1 := by linarith
  have hnEq : n = 1 := by exact_mod_cast hnEq'
  simp only [hp, hnEq, Nat.cast_one] at h
  have hdfEq : df = 1 := by linarith
  exact hex ⟨hnEq, hp, hdfEq, by linarith⟩


/-- The product Sobolev inequality in the form stated in the draft. The
remaining analytic inputs are the base weak Bakry–Émery estimate and interpolation. -/
theorem draft_product_sobolev (hconn : G.Connected) [Nonempty V]
    {ε ε₀ : ℝ≥0} (hLB : G.DiagLB ε) (hEdge : G.EdgeLB ε₀)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) (hdf : 1 ≤ df) (hdfw : df < dw)
    (hw : G.WeakBE dw (dw - df)) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hRT : 1 < p → RieszThorinHyp) (n : ℕ) (hn : 1 ≤ n)
    (hex : ¬ (n = 1 ∧ p = 2 ∧ df = 1 ∧ dw = 2)) :
    ∃ C : ℝ≥0, ∀ F : TPow V n → ℝ, MemEllp (G.tpow n).m p F →
      ellpNorm (G.tpow n).m (p * ((n + 1) * df) / (n * df - (p - 1) * (dw - df))) F ≤
        C * (G.tpow n).gradNorm p F :=
  G.sobolev_tpow hconn hLB hEdge hSG hdfw hw hp1 hp2 hRT n
    (G.draft_product_sobolev_range hconn hLB hSG hdf hp1 hp2 n hn hex)


/-- The heat admissibility set is nonempty on every weighted graph for every
`p ≥ 1`, independently of the stronger exponents in Theorem A. -/
theorem draft_heat_propP_one {p : ℝ} (hp : 1 ≤ p) : PropP G.m G.heatK p 1 := by
  refine ⟨1, fun f _ n _ => ?_⟩
  simpa [NH] using G.NH_mul_le hp n 1 f

omit [DecidableEq V] in
/-- The draft assigns `+∞` when no ball exponent is admissible. -/
theorem draft_critB_eq_top_of_no_admissible {p : ℝ}
    (h : ¬ ∃ α : ℝ, 0 ≤ α ∧ G.BallAdmissible p α) : G.draftCritB p = ⊤ := by
  have hempty : {α : ℝ | 0 ≤ α ∧ G.BallAdmissible p α} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    exact fun α hα => h ⟨α, hα⟩
  simp [draftCritB, hempty]

end WeakMono.WeightedGraph

#print axioms WeakMono.WeightedGraph.draft_critical_cutoffs
#print axioms WeakMono.WeightedGraph.draft_walk_dimension_le
#print axioms WeakMono.WeightedGraph.draft_product_sobolev_range
#print axioms WeakMono.WeightedGraph.draft_product_sobolev
#print axioms WeakMono.WeightedGraph.draft_heat_propP_one
#print axioms WeakMono.WeightedGraph.draft_critB_eq_top_of_no_admissible
