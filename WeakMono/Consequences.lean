import WeakMono.Certificates
import WeakMono.EffectiveResistance
import WeakMono.CriticalEndpoint
import WeakMono.KernelPerimeter
import WeakMono.Poisson
import WeakMono.ReversibleMoment

/-! Critical exponents and the strongly recurrent inequalities, from the
hypotheses of the corresponding manuscript statements. -/

open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- A connected locally finite graph has at most countably many vertices. -/
theorem countable_of_connected (hconn : G.Connected) : Countable V := by
  rcases isEmpty_or_nonempty V with h | h
  · letI := h
    infer_instance
  obtain ⟨o⟩ := h
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion (fun n : ℕ => (G.ballF n o).countable_toSet)).mono
  intro x _
  exact Set.mem_iUnion.mpr ⟨G.dist o x,(G.mem_ballF hconn).mpr le_rfl⟩

/-- Theorem 7.5(ii), including admissibility of both upper bounds. -/
theorem critical_heat_bounds [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) {p : ℝ} (hp : 1≤p) :
    max (1/dw) (1/max p 2)≤G.critH p ∧
      G.critH p≤min (1/min p 2) (sigma p df/dw) ∧
      PropP G.m G.heatK p (1/min p 2) ∧ PropP G.m G.heatK p (sigma p df/dw) := by
  have hdw : 0<dw := by linarith [hSG.2.1]
  have hσ := div_nonneg (sigma_nonneg hp hSG.1) hdw.le
  have hmin : 0≤1/min p 2 := by positivity
  obtain ⟨C,hC⟩ := thmA_propP_all hp
  have hP : PropP G.m G.heatK p (1/min p 2) := ⟨C,hC V G _ le_rfl⟩
  have hQ := (G.heat_weakMonotone_sigma hconn hLB hSG hp).propP
  refine ⟨G.le_critH hσ hQ (fun b hb hPb => max_le
    (G.inv_dw_le_of_propP hconn hLB hSG hp hb hPb) ?_),
    le_min (G.critH_le hmin hP) (G.critH_le hσ hQ), hP,hQ⟩
  rcases le_total p 2 with h | h
  · rw [max_eq_right h]
    exact G.heat_lower_half hconn hLB hSG hp h hb hPb
  · rw [max_eq_left h]
    exact G.heat_lower_inv_p hconn hLB hSG h hb hPb

/-- Theorem 7.5(iii), the attained upper bound for (1≤p≤2). -/
theorem critical_heat_upper_wBE (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df dw κ : ℝ} (hSG : G.SubGaussian df dw) (hκ : 0<κ) (hκw : κ<dw)
    (hBE : G.WeakBE dw κ) {p : ℝ} (hp : 1≤p) (hp₂ : p≤2) :
    G.critH p≤beta p κ dw ∧ PropP G.m G.heatK p (beta p κ dw) := by
  have hP := (G.thmB_weakMonotone hconn hLB hSG hκ hκw hBE hp hp₂).propP
  exact ⟨G.critH_le (beta_nonneg_of_le_two hp hp₂ (by linarith [hSG.2.1]) hκ.le hκw.le) hP,hP⟩

/-- Theorem 7.5(iii), the lower bound for (p≥2). -/
theorem critical_heat_lower_wBE [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw κ : ℝ} (hSG : G.SubGaussian df dw) (hκ : 0≤κ)
    (hBE : G.WeakBE dw κ) {p : ℝ} (hp : 2≤p) : beta p κ dw≤G.critH p :=
  G.le_critH (by norm_num : (0:ℝ)≤1) (G.draft_heat_propP_one (by linarith : 1≤p))
    (fun b hb hPb => G.heat_lower_beta hconn hLB hSG hκ hBE hp hb hPb)

/-- Corollary 7.6, including both critical exponents and both two-scale estimates. -/
theorem critical_of_walkDimension_eq_volume_add_one [Nonempty V] (hconn : G.Connected)
    {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hdim : dw=df+1) {p : ℝ} (hp : 2≤p) :
    WeakMonotone G.m G.heatK p (sigma p df/dw) ∧ G.critH p=sigma p df/dw ∧
      G.BallAdmissible p (sigma p df) ∧ G.critB p=(sigma p df:EReal) ∧
      ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m p f → ∀ r s : ℝ, 1≤s → s≤r →
        ENNReal.ofReal (s^sigma p df)*G.Bfun p r f≤C*ENNReal.ofReal (r^sigma p df)*G.Bfun p s f := by
  have hp₁ : 1≤p := by linarith
  have hdw : 0<dw := by linarith [hSG.2.1]
  have hs := div_nonneg (sigma_nonneg hp₁ hSG.1) hdw.le
  have hBE := G.wBE_strong_recurrence hconn hLB hSG (by linarith)
  rw [show dw-df=1 by linarith] at hBE
  obtain ⟨hWM,hlo⟩ := G.critical_dw_df_one hconn hLB hSG hdim hBE hp
  have he := le_antisymm (G.critH_le hs hWM.propP) (G.le_critH hs hWM.propP hlo)
  refine ⟨hWM,he,G.ballAdmissible_sigma hconn hLB hSG hp₁,?_,
    G.ball_weakMonotone hconn hSG.1 (G.mass_lower_of_SG hLB hSG) (G.volGrowth_of_SG hLB hSG) hp₁⟩
  rw [G.critB_eq_dw_mul_critH hconn hLB hSG hp₁, he, mul_div_cancel₀ _ hdw.ne']

private theorem edgeSmoothing_strongly_recurrent (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) (hrec : df<dw) :
    G.EdgeSmoothing ((dw-df)/dw) :=
  WeakBE.edgeSmoothing G (by linarith [hSG.2.1]) (G.wBE_strong_recurrence hconn hLB hSG hrec)

/-- The (L^1) endpoint of Corollary 8.2. -/
theorem linfty_sobolev_strongly_recurrent (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) (hrec : df<dw) :
    ∃ C : ℝ≥0, ∀ f : V → ℝ, MemEllp G.m 1 f → supNorm f≤C*G.gradNorm 1 f := by
  haveI := G.countable_of_connected hconn
  obtain ⟨C,hC⟩ := G.linfty_sobolev_heat hLB hSG hrec (G.edgeSmoothing_strongly_recurrent hconn hLB hSG hrec)
  exact ⟨C,fun f hf => iSup_le (hC f hf)⟩

/-- The (L^\infty) Gagliardo–Nirenberg inequality of Corollary 8.2 for (1<p≤2). -/
theorem linfty_gn_strongly_recurrent (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) (hrec : df<dw)
    {p : ℝ} (hp : 1<p) (hp₂ : p≤2) :
    ∃ C : ℝ, 0≤C ∧ ∀ f : V → ℝ, MemEllp G.m p f → ∀ x,
      |f x|≤C*(G.gradNorm p f).toReal^(df/(df+(p-1)*(dw-df)))*
        (ellpNorm G.m p f).toReal^(1-df/(df+(p-1)*(dw-df))) :=
  G.linfty_gn_heat_ellp hLB hSG hrec (G.edgeSmoothing_strongly_recurrent hconn hLB hSG hrec)
    rieszThorin_finite hp hp₂

/-- The Nash inequality of Corollary 8.2 on all (\ell^1) data. -/
theorem nash_strongly_recurrent (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) (hrec : df<dw)
    {p : ℝ} (hp : 1<p) (hp₂ : p≤2) :
    ∃ C : ℝ, 0≤C ∧ ∀ f : V → ℝ, MemEllp G.m 1 f →
      (ellpNorm G.m p f).toReal≤C*(G.gradNorm p f).toReal^((p-1)*df/(p*df+(p-1)*(dw-df)))*
        (ellpNorm G.m 1 f).toReal^(1-(p-1)*df/(p*df+(p-1)*(dw-df))) :=
  G.nash_heat_sr_ellp_one hLB hSG hrec (G.edgeSmoothing_strongly_recurrent hconn hLB hSG hrec)
    rieszThorin_finite hp hp₂

/-- The support-dependent inequality of Corollary 8.2, for every set of finite mass. -/
theorem supported_strongly_recurrent (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) (hrec : df<dw)
    {p : ℝ} (hp : 1≤p) (hp₂ : p≤2) :
    ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ (f : V → ℝ) (A : Set V), (∀ x, f x≠0 → x∈A) → atomMass G.m A<⊤ →
      ellpNorm G.m p f≤C*atomMass G.m A^((df+(p-1)*(dw-df))/(p*df))*G.gradNorm p f := by
  haveI := G.countable_of_connected hconn
  obtain ⟨m₀,hm₀,hm⟩ := G.mass_lower_of_SG hLB hSG
  have hm₀' : 0<(m₀:ℝ) := by exact_mod_cast hm₀
  have hm' (x : V) : (m₀:ℝ)≤G.m x := by exact_mod_cast hm x
  have hp' : 0<p := by linarith
  have hES := G.edgeSmoothing_strongly_recurrent hconn hLB hSG hrec
  have h (C : ℝ) (hC : 0≤C)
      (H : ∀ (f : V → ℝ) (F : Finset V), (∀ x, f x≠0 → x∈F) → G.gradNorm p f≠⊤ →
        (∑ x ∈ F,|f x|^p*(G.m x:ℝ))^(1/p)≤
          C*(∑ x ∈ F,(G.m x:ℝ))^((df+(p-1)*(dw-df))/(p*df))*(G.gradNorm p f).toReal) :
      ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ (f : V → ℝ) (A : Set V), (∀ x, f x≠0 → x∈A) → atomMass G.m A<⊤ →
        ellpNorm G.m p f≤C*atomMass G.m A^((df+(p-1)*(dw-df))/(p*df))*G.gradNorm p f := by
    refine ⟨ENNReal.ofReal C,ENNReal.ofReal_ne_top,fun f A hF hA => ?_⟩
    have hfin := finite_of_atomMass_lt_top G.m hm₀' hm' hA
    let F := hfin.toFinset
    have hFS : (F:Set V)=A := hfin.coe_toFinset
    have hs (x : V) (hx : f x≠0) : x∈F := by
      change x∈(F:Set V)
      rw [hFS]
      exact hF x hx
    have hf := memEllp_of_finsupp (m := G.m) hp' F hs
    have hN : G.gradNorm p f≠⊤ := by
      rw [← G.NH_one hp']
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hf.ne) (G.NH_le_two_ellpNorm hp 1 f)
    have hθ : 0≤(df+(p-1)*(dw-df))/(p*df) :=
      div_nonneg (add_nonneg hSG.1.le (mul_nonneg (by linarith) (by linarith))) (mul_nonneg hp'.le hSG.1.le)
    have h2 := ENNReal.ofReal_le_ofReal (H f F hs hN)
    rw [← ellpNorm_eq_ofReal_sum (m := G.m) hp' f F hs, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hN, ENNReal.ofReal_mul hC,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ, ← atomMass_finite G.m F, hFS] at h2
    exact h2
  rcases hp.eq_or_lt with he | hp
  · subst p
    obtain ⟨C,hC,h'⟩ := G.supported_heat_sr_one hLB hSG hrec hES
    apply h C hC
    intro f A hf hN
    simpa [hSG.1.ne'] using h' f A hf hN
  · obtain ⟨C,hC,h'⟩ := G.supported_heat_sr hLB hSG hrec hES rieszThorin_finite hp hp₂
    exact h C hC h'

/-- The regular product Sobolev inequality of Corollary 8.7. There are `n+1` factors. -/
theorem product_sobolev_strongly_recurrent [Nonempty V] (hconn : G.Connected)
    {ε ε₀ : ℝ≥0} (hLB : G.DiagLB ε) (hEdge : G.EdgeLB ε₀)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) (hdf : 1≤df) (hrec : df<dw)
    {p : ℝ} (hp₁ : 1≤p) (hp₂ : p≤2) (n : ℕ) (hn : 1≤n)
    (hex : ¬(n=1 ∧ p=2 ∧ df=1 ∧ dw=2)) :
    ∃ C : ℝ≥0, ∀ F : TPow V n → ℝ, MemEllp (G.tpow n).m p F →
      ellpNorm (G.tpow n).m (p*((n+1)*df)/(n*df-(p-1)*(dw-df))) F≤
        C*(G.tpow n).gradNorm p F :=
  G.draft_product_sobolev hconn hLB hEdge hSG hdf hrec (G.wBE_strong_recurrence hconn hLB hSG hrec)
    hp₁ hp₂ (fun _ => rieszThorin_finite) n hn hex

/-- The product Nash inequality of Corollary 8.7. -/
theorem product_nash_strongly_recurrent (hconn : G.Connected) {ε ε₀ : ℝ≥0}
    (hLB : G.DiagLB ε) (hEdge : G.EdgeLB ε₀) {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hrec : df<dw) {p : ℝ} (hp₁ : 1<p) (hp₂ : p≤2) (n : ℕ) :
    let η := (p-1)*((n+1)*df)/((p-1)*((n+1)*df)+df+(p-1)*(dw-df))
    ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ F : TPow V n → ℝ, MemEllp (G.tpow n).m 1 F →
      ellpNorm (G.tpow n).m p F≤C*(G.tpow n).gradNorm p F^η*ellpNorm (G.tpow n).m 1 F^(1-η) :=
  G.nash_tpow hconn hLB hEdge hSG hrec (G.wBE_strong_recurrence hconn hLB hSG hrec)
    rieszThorin_finite hp₁ hp₂ n

/-- The product isoperimetric inequality of Corollary 8.7 for all sets of finite mass. -/
theorem product_isoperimetry_strongly_recurrent (hconn : G.Connected) {ε ε₀ : ℝ≥0}
    (hLB : G.DiagLB ε) (hEdge : G.EdgeLB ε₀) {df dw : ℝ} (hSG : G.SubGaussian df dw)
    (hrec : df<dw) (n : ℕ) (hn : 1≤n) :
    ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ A : Set (TPow V n), atomMass (G.tpow n).m A<⊤ →
      atomMass (G.tpow n).m A^((n:ℝ)/(n+1))≤C*(G.tpow n).Per A := by
  let T := G.tpow n
  have hBE := G.wBE_strong_recurrence hconn hLB hSG hrec
  obtain ⟨C,hC,H⟩ := G.isoperimetric_tpow hconn hLB hEdge hSG hrec hBE n hn
  obtain ⟨_,hL,_,_,hS,_⟩ := G.tpow_product hconn hLB hEdge hSG (sub_nonneg.mpr hrec.le) hBE n
  obtain ⟨m₀,hm₀,hm⟩ := T.mass_lower_of_SG hL hS
  haveI := T.countable_of_connected (G.tpow_connected hconn hLB n)
  refine ⟨C,hC,fun A hA => ?_⟩
  have hfin := finite_of_atomMass_lt_top T.m (by exact_mod_cast hm₀ : 0<(m₀:ℝ))
    (fun x => by exact_mod_cast hm x) hA
  let F := hfin.toFinset
  have he : (F:Set (TPow V n))=A := hfin.coe_toFinset
  rw [← he, atomMass_finite, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  exact H F

/-- The (L^2) Nash inequality with the electrical-energy normalization. -/
theorem nash_two_strongly_recurrent (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) (hrec : df<dw) :
    ∃ C : ℝ, 0≤C ∧ ∀ f : V → ℝ, MemEllp G.m 1 f →
      (ellpNorm G.m 2 f).toReal^(2+2*dw/df)≤
        C*(G.electricalEnergy f).toReal*(ellpNorm G.m 1 f).toReal^(2*dw/df) := by
  obtain ⟨C,hC,H⟩ := G.nash_L2_sr hLB hSG hrec (G.edgeSmoothing_strongly_recurrent hconn hLB hSG hrec)
    rieszThorin_finite
  refine ⟨2*C,by positivity,fun f hf => (H f hf).trans_eq ?_⟩
  rw [electricalEnergy,G.NH_one (by norm_num),ENNReal.toReal_mul,← ENNReal.toReal_rpow,
    ENNReal.toReal_inv,ENNReal.toReal_ofNat]
  ring

/-- Faber–Krahn at the strongly recurrent walk dimension. -/
theorem faberKrahn_strongly_recurrent (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) (hrec : df<dw) :
    ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ (f : V → ℝ) (A : Set V), (∀ x, f x≠0 → x∈A) → atomMass G.m A<⊤ →
      ellpNorm G.m 2 f^(2:ℝ)≤C*atomMass G.m A^(dw/df)*G.electricalEnergy f := by
  obtain ⟨C,hC,H⟩ := G.supported_strongly_recurrent hconn hLB hSG hrec (p := 2) (by norm_num) le_rfl
  refine ⟨2*C^((2:ℝ)), ENNReal.mul_ne_top (by norm_num)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC),fun f A hF hA => ?_⟩
  have he : (df+(2-1)*(dw-df))/(2*df)*2=dw/df := by
    field_simp [hSG.1.ne'] <;> ring
  have h := ENNReal.rpow_le_rpow (H f A hF hA) (by norm_num : (0:ℝ)≤2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul,he] at h
  refine h.trans_eq ?_
  rw [electricalEnergy,G.NH_one (by norm_num)]
  have he' : (2:ℝ≥0∞)*(2:ℝ≥0∞)⁻¹=1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc
    _ = ((2:ℝ≥0∞)*(2:ℝ≥0∞)⁻¹)*(C^((2:ℝ))*atomMass G.m A^(dw/df)*G.gradNorm 2 f^(2:ℝ)) := by
      rw [he',one_mul]
    _ = _ := by ac_rfl

/-- The product's actual infimum of vertex masses, as in the logarithmic endpoint. -/
def infVertexMass : ℝ := sInf (Set.range fun x => (G.m x:ℝ))

theorem infVertexMass_le (x : V) : G.infVertexMass≤G.m x :=
  csInf_le ⟨0,fun _ ⟨y,hy⟩ => hy ▸ NNReal.coe_nonneg (G.m y)⟩ ⟨x,rfl⟩

theorem infVertexMass_pos [Nonempty V] {m₀ : ℝ≥0} (hm₀ : 0<m₀) (hm : ∀ x, m₀≤G.m x) :
    0 < G.infVertexMass := by
  have h : (m₀:ℝ)≤G.infVertexMass := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    exact_mod_cast hm x
  exact (by exact_mod_cast hm₀ : 0<(m₀:ℝ)).trans_le h

/-- The exceptional product logarithmic inequality of Corollary 8.7,
including the actual mass infimum and arbitrary finite-mass supports. -/
theorem critical_product_log_all_sets [Nonempty V] (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) (hSG : G.SubGaussian 1 2) :
    let T := G.tensor G
    ∃ C : ℝ, 0≤C ∧ ∀ (f : V × V → ℝ) (A : Set (V × V)),
      (∀ x, f x≠0 → x∈A) → atomMass T.m A<⊤ →
        supNorm f ≤ ENNReal.ofReal
          (C*(T.gradNorm 2 f).toReal*Real.log (Real.exp 1*(atomMass T.m A).toReal/T.infVertexMass)^(1/2:ℝ)) := by
  intro T
  have hL := G.tensor_DiagLB G hLB hLB
  have hS := G.tensor_SG G hconn hconn hLB hLB hSG hSG
  obtain ⟨m₀,hm₀,hm⟩ := T.mass_lower_of_SG hL hS
  have hmin := T.infVertexMass_pos hm₀ hm
  obtain ⟨CU,hCU,hU⟩ := T.heatK_ultra hS
  have hP : PropP T.m T.heatK 2 (1/2) := by
    obtain ⟨K,hK⟩ := thmA_propP_all (by norm_num : (1:ℝ)≤2)
    exact ⟨K,hK _ T _ (by norm_num)⟩
  obtain ⟨C,hC,H⟩ := critical_logarithmic T.heatK_isAveraging (by norm_num : (1:ℝ)<2)
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (2:ℝ)*(1/2)=(1+1)/2) hCU hU hmin
    T.infVertexMass_le hP
  haveI := G.countable_of_connected hconn
  refine ⟨C,hC,fun f A hF hA => ?_⟩
  have hfin := finite_of_atomMass_lt_top T.m hmin T.infVertexMass_le hA
  let F := hfin.toFinset
  have hFS : (F:Set (V × V))=A := hfin.coe_toFinset
  have hs (x : V × V) (hx : f x≠0) : x∈F := by
    change x∈(F:Set (V × V))
    rw [hFS]
    exact hF x hx
  have hf := memEllp_of_finsupp (m := T.m) (by norm_num : (0:ℝ)<2) F hs
  have hN : T.NH 2 1 f≠⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hf.ne)
      (T.NH_le_two_ellpNorm (by norm_num) 1 f)
  have he : (atomMass T.m A).toReal=∑ x ∈ F,(T.m x:ℝ) := by
    rw [← hFS,atomMass_finite,ENNReal.toReal_ofReal (by positivity)]
  rw [he]
  refine iSup_le fun x => ?_
  by_cases hx : f x=0
  · simp [hx]
  have H' := H f F hs hN x hx
  change _≤C*(T.NH 2 1 f).toReal*_ at H'
  rw [T.NH_one (by norm_num),show ((2:ℝ)-1)/2=1/2 by norm_num] at H'
  exact ENNReal.ofReal_le_ofReal H'

/-- Separate bounds on holding and edge probabilities are equivalent to a
single bound on `p₁(x,y)m(y)` on every pair at distance at most one. -/
theorem controlled_weights_iff (hconn : G.Connected) :
    ((∃ ε : ℝ≥0, G.EdgeLB ε) ∧ (∃ ε : ℝ≥0, G.DiagLB ε)) ↔
      ∃ ε : ℝ≥0, 0<ε ∧ ∀ x y, G.dist x y≤1 → ε≤G.heatKernel 1 x y*G.m y := by
  have htrans (x y : V) : G.heatKernel 1 x y*G.m y = G.trans x y := by
    rw [G.heatKernel_mul_m,G.transN_one]
  constructor
  · rintro ⟨⟨ε₀,h₀,H⟩,⟨ε₁,h₁,J⟩⟩
    refine ⟨min ε₀ ε₁,lt_min h₀ h₁,fun x y hxy => ?_⟩
    rw [htrans]
    rcases (G.eq_or_adj_of_dist_le_one hconn (by exact_mod_cast hxy)) with h | h
    · subst y
      exact (min_le_right _ _).trans (J x)
    · exact (min_le_left _ _).trans (H x y h)
  · rintro ⟨ε,hε,H⟩
    refine ⟨⟨ε,hε,fun x y hxy => ?_⟩,⟨ε,hε,fun x => ?_⟩⟩
    · rw [← htrans]
      exact H x y (SimpleGraph.dist_eq_one_iff_adj.mpr hxy).le
    · rw [← htrans]
      exact H x x (by simp [G.dist_self'])

/-- Uniform scale-one volume and edge control bound all atom masses and edge conductances. -/
theorem conductance_comparable_of_edgeLB (hconn : G.Connected) {ε : ℝ≥0}
    (hε : G.EdgeLB ε) {df : ℝ} (hV : G.VolGrowth df) :
    ∃ a b : ℝ≥0, 0<a ∧ (∀ x, a≤G.m x ∧ G.m x≤b) ∧
      ∀ x y, G.toSimpleGraph.Adj x y → a≤G.c x y ∧ G.c x y≤b := by
  obtain ⟨m₀,hm₀,hm⟩ := G.mass_lower_of_edgeLB hconn hε hV
  obtain ⟨_,b,_,hvol⟩ := hV
  have hmass (x : V) : G.m x≤b := by
    have h := (G.m_le_Vol x zero_le_one).trans (hvol x 1 le_rfl).2
    simpa only [Real.one_rpow,ENNReal.ofReal_one,mul_one,ENNReal.coe_le_coe] using h
  refine ⟨min m₀ (ε*m₀),b,lt_min hm₀ (mul_pos hε.1 hm₀),fun x =>
    ⟨(min_le_left _ _).trans (hm x),hmass x⟩, fun x y hxy => ⟨?_,?_⟩⟩
  · exact (min_le_right _ _).trans
      ((mul_le_mul_of_nonneg_left (hm y) zero_le).trans (G.edgeLB_mass hε hxy))
  · have hy : y∈G.nbr x := by
      by_contra hn
      exact hxy.2 (G.c_eq_zero x y hn)
    exact (Finset.single_le_sum (f := G.c x) (fun _ _ => zero_le) hy).trans (hmass x)

/-- The measure is doubling at every radius at least one, as in Proposition 3.4. -/
theorem doubling_of_volGrowth {df : ℝ} (hV : G.VolGrowth df) :
    ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ x r, 1≤r → G.Vol x (2*r)≤C*G.Vol x r := by
  obtain ⟨cV,CV,hcV,hV⟩ := hV
  let C := (CV:ℝ≥0∞)*ENNReal.ofReal ((2:ℝ)^df)*(cV:ℝ≥0∞)⁻¹
  have hc : (cV:ℝ≥0∞)≠0 := by exact_mod_cast hcV.ne'
  refine ⟨C,ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.mpr hc),fun x r hr => ?_⟩
  have H := (hV x (2*r) (by linarith)).2
  rw [Real.mul_rpow (by norm_num) (by linarith),ENNReal.ofReal_mul (by positivity)] at H
  refine H.trans ?_
  have h := mul_le_mul_right (hV x r hr).1 C
  have hcancel := ENNReal.mul_inv_cancel hc ENNReal.coe_ne_top
  refine (le_of_eq ?_).trans h
  dsimp only [C]
  calc
    _ = ((cV:ℝ≥0∞)*(cV:ℝ≥0∞)⁻¹)*((CV:ℝ≥0∞)*ENNReal.ofReal ((2:ℝ)^df)*ENNReal.ofReal (r^df)) := by
      rw [hcancel,one_mul,mul_assoc]
    _ = _ := by ac_rfl

/-- Proposition 3.4, with doubling at all nonnegative radii. -/
theorem doubling_of_subGaussian {ε : ℝ≥0} (hLB : G.DiagLB ε) {df dw : ℝ}
    (hSG : G.SubGaussian df dw) :
    ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ x r, 0≤r → G.Vol x (2*r)≤C*G.Vol x r := by
  obtain ⟨C,hC,H⟩ := G.doubling_of_volGrowth (G.volGrowth_of_SG hLB hSG)
  obtain ⟨U,hU⟩ := G.vol_upper_of_SG hSG
  obtain ⟨m₀,hm₀,hm⟩ := G.mass_lower_of_SG hLB hSG
  let D := (U:ℝ≥0∞)*ENNReal.ofReal ((2:ℝ)^df)*(m₀:ℝ≥0∞)⁻¹
  have hm₀' : (m₀:ℝ≥0∞)≠0 := by exact_mod_cast hm₀.ne'
  have hD : D≠⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) (ENNReal.inv_ne_top.mpr hm₀')
  refine ⟨max C D,by simp [max_eq_top,hC,hD],fun x r hr => ?_⟩
  by_cases h : 1≤r
  · exact (H x r h).trans (mul_le_mul_left (le_max_left _ _) _)
  have Hv : G.Vol x (2*r)≤G.Vol x 2 := by
    rw [G.Vol_eq_tsum,G.Vol_eq_tsum]
    refine tsum_le_tsum fun y => ?_
    by_cases hy : (G.dist x y : ℝ)≤2*r
    · rw [if_pos hy, if_pos (hy.trans (by linarith))]
    · rw [if_neg hy]
      exact zero_le
  have hv : (m₀:ℝ≥0∞)≤G.Vol x r :=
    (by exact_mod_cast hm x : (m₀:ℝ≥0∞)≤G.m x).trans (G.m_le_Vol x hr)
  calc
    _ ≤ G.Vol x 2 := Hv
    _ ≤ (U:ℝ≥0∞)*ENNReal.ofReal ((2:ℝ)^df) := hU x 2 (by norm_num)
    _ = D*(m₀:ℝ≥0∞) := by
      dsimp [D]
      rw [mul_assoc,ENNReal.inv_mul_cancel hm₀' ENNReal.coe_ne_top,mul_one]
    _ ≤ D*G.Vol x r := mul_le_mul_right hv _
    _ ≤ _ := mul_le_mul_left (le_max_right _ _) _

/-- The infimum of positive-time heat seminorms is equivalent to the edge gradient under (LB). -/
theorem infTimeEnergy_heat_gradient {p : ℝ} (hp : 1≤p) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) (f : V → ℝ) :
    (ε:ℝ≥0∞)^(1/p)/2*G.gradNorm p f ≤ infTimeEnergy G.m G.heatK p f ∧
      infTimeEnergy G.m G.heatK p f≤G.gradNorm p f := by
  have hp0 : 0<p := by linarith
  constructor
  · apply le_iInf
    intro s
    have H := G.NH_le_of_le hp hLB (r := 1) le_rfl s.property f
    rw [G.NH_one hp0] at H
    have h := mul_le_mul_right H (2:ℝ≥0∞)⁻¹
    change (2:ℝ≥0∞)⁻¹*((ε:ℝ≥0∞)^(1/p)*G.gradNorm p f)≤_ at h
    rw [← mul_assoc,mul_comm (2:ℝ≥0∞)⁻¹,← div_eq_mul_inv,
      ← mul_assoc,show (2:ℝ≥0∞)⁻¹*2=1 from ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul] at h
    exact h
  · have H := iInf_le (fun i : {n : ℕ // 1≤n} => G.NH p i.val f) ⟨1,le_rfl⟩
    rwa [G.NH_one hp0] at H

/-- The difference between the two prescribed heat weak-monotonicity exponents. -/
theorem sigma_div_sub_beta {p df dw : ℝ} (hp : 1≤p) (hdw : 0<dw) :
    sigma p df/dw-beta p (dw-df) dw=(1-(dw-df))*(1-1/p)/dw := by
  have hp0 : p≠0 := by linarith
  unfold sigma beta
  field_simp [hdw.ne'] <;> ring

/-- The improved exponent in the strictly subunit strongly recurrent range. -/
theorem beta_lt_sigma_div {p df dw : ℝ} (hp : 1<p) (hdw : 0<dw) (hk : dw-df<1) :
    beta p (dw-df) dw<sigma p df/dw := by
  apply sub_pos.mp
  rw [sigma_div_sub_beta hp.le hdw]
  have h : 1/p<1 := (div_lt_one (by linarith : 0<p)).mpr hp
  exact div_pos (mul_pos (sub_pos.mpr hk) (sub_pos.mpr h)) hdw

end WeakMono.WeightedGraph
