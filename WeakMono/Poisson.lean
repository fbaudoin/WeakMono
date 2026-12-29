import WeakMono.Dirichlet
import WeakMono.Basic
import WeakMono.Resistance

/-!
# Poisson regularity and Theorem C

The heat cutoff controls the Green diagonal, and the point-resistance estimate
controls the Green dipole. Their combination gives the local Poisson estimate
with the sharp exponent `d_w - d_f`.
-/

open scoped BigOperators NNReal ENNReal

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

omit [DecidableEq V] in
/-- Positive-dimensional volume growth forces every finite set to have a
nonempty complement. -/
theorem exists_outside_of_volGrowth {df : ℝ} (hdf : 0 < df) (hV : G.VolGrowth df)
    (o : V) (D : Finset V) : ∃ z, z ∉ D := by
  obtain ⟨c,_,hc,hvol⟩ := hV
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  by_contra! hD
  let M := ∑ x ∈ D, (G.m x : ℝ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let b := M/c+1
  have hb : 0 < b := by dsimp [b]; positivity
  let R := max 1 (b^(df⁻¹))
  have hR : 1 ≤ R := le_max_left _ _
  have hpower : b ≤ R^df := by
    have h := Real.rpow_le_rpow (by positivity) (show b^(df⁻¹) ≤ R from le_max_right _ _) hdf.le
    rwa [Real.rpow_inv_rpow hb.le hdf.ne'] at h
  have hupper : G.Vol o R ≤ ENNReal.ofReal M := by
    rw [G.Vol_eq_tsum, tsum_eq_sum (s := D) (fun z hz => (hz (hD z)).elim)]
    dsimp only [M]
    rw [ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
    exact Finset.sum_le_sum fun z _ => by split_ifs <;> simp
  have hle := (hvol o R hR).1.trans hupper
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hc'.le] at hle
  have hm := (ENNReal.ofReal_le_ofReal_iff hM).mp hle
  have h := (mul_le_mul_of_nonneg_left hpower hc'.le).trans hm
  have he : (c : ℝ)*b = M+c := by dsimp only [b]; field_simp [hc'.ne']
  rw [he] at h
  linarith

/-- The local Poisson estimate of Lemma 5.6. The constant depends only on the exponents and
the constants in (LB) and (SG). -/
theorem localPoissonEst_uniform {df dw c₁ c₂ c₃ c₄ : ℝ} (hdf : 0 < df) (hdw : 2 ≤ dw)
    (h1 : 0 < c₁) (h2 : 0 < c₂) (h3 : 0 < c₃) (h4 : 0 < c₄) {ε : ℝ≥0} (hε : 0 < ε)
    (hdfw : df < dw) :
    ∃ C : ℝ, ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V),
      G.Connected → G.DiagLB ε → G.SubGaussianWith df dw c₁ c₂ c₃ c₄ → G.LocalPoissonEstWith dw df C := by
  obtain ⟨A,hA,hpoint'⟩ := point_resistance_upper_uniform hdf hdw h1 h2 h3 h4 hε hdfw
  obtain ⟨B,_,_,hB,_,_,hcut'⟩ := heat_cutoff_localized_uniform hdf hdw h1 h2 h3 h4 hε
    (show (0 : ℝ) ≤ 0 from le_rfl) 2
  refine ⟨8*A*B,?_⟩
  intro V _ G hconn hLB hSG R hR x y hxy u M L hM hL
  have hpoint := hpoint' V G hconn hLB hSG
  have hcut := hcut' V G hconn hLB hSG G.edgeSmoothingWith_zero
  have hSG' : G.SubGaussian df dw := ⟨hdf, hdw, c₁, c₂, c₃, c₄, h1, h2, h3, h4, hSG⟩
  have hV := G.volGrowth_of_SG hLB hSG'
  have hm : 0 ≤ M := (abs_nonneg _).trans (hM x)
  have hl : 0 ≤ L := (abs_nonneg _).trans (hL x)
  have hR' : 0 < R := by linarith
  let r := (G.dist x y : ℝ)
  let κ := dw-df
  have hκ : 0 < κ := sub_pos.mpr hdfw
  obtain ⟨f,D,hsupp,_,hball,hvol,_,hhalf,_,henergy,_⟩ := hcut y R hR
  have hxD : x ∈ D := hball ((G.mem_ballF hconn).mpr (Nat.le_floor (by rwa [G.dist_comm' y x])))
  have hyB : y ∈ G.ballF ⌊R⌋₊ y := (G.mem_ballF hconn).mpr (by simp [G.dist_self'])
  have hyD : y ∈ D := hball hyB
  let a : ↥D := ⟨x,hxD⟩
  let b : ↥D := ⟨y,hyD⟩
  have hD := G.exists_outside_of_volGrowth hdf hV y D
  let g := G.dirGreen hconn D hD
  let d := g a - g b
  let Q := 2*A*r^κ
  have hQ : 0 ≤ Q := by dsimp [Q,r]; positivity
  have hDpos : 0 ≤ d a-d b := by
    have h := G.dirGreen_diff_bounds hconn D hD a b x
    exact sub_nonneg.mpr (h.2.2.1.trans h.2.2.2)
  have hDir := G.dirGreen_dipole_energy hconn D hD a b
  have hA' := hpoint (dirExtend D d) (2*(d a-d b))
    (by positivity) hDir.le x y
  change (dirExtend D d a-dirExtend D d b)^2 ≤ _ at hA'
  rw [dirExtend_mem,dirExtend_mem] at hA'
  have hdQ : d a-d b ≤ Q := by
    by_contra! hn
    have hs := mul_pos (sub_pos.mpr hn) (hQ.trans_lt hn)
    dsimp only [Q,r,κ] at hs
    nlinarith
  have hd (z : ↥D) : |g a z-g b z| ≤ Q := by
    have hh := G.dirGreen_diff_bounds hconn D hD a b z
    change min 0 (d b) ≤ dirExtend D d z ∧ dirExtend D d z ≤ max 0 (d a) ∧
      d b ≤ 0 ∧ 0 ≤ d a at hh
    rw [dirExtend_mem,min_eq_right hh.2.2.1,max_eq_right hh.2.2.2] at hh
    change |d z| ≤ Q
    exact abs_le.mpr ⟨by linarith [hh.1,hh.2.2.2],by linarith [hh.2.1,hh.2.2.1]⟩
  let F : ↥D → ℝ := fun z => f z
  have hF : dirExtend D F = f := by
    funext z
    by_cases hz : z ∈ D
    · exact dirExtend_mem F ⟨z,hz⟩
    · rw [dirExtend_not_mem F hz]
      by_contra h
      exact hz (hsupp z (Ne.symm h))
  let E := B*R^(df-dw)
  have hE : 0 < E := by dsimp [E]; positivity
  have henergyF : G.NH 2 1 (dirExtend D F) ^ (2 : ℝ) ≤ ENNReal.ofReal E := by
    rw [hF,G.NH_one (by norm_num)]
    exact henergy
  have hdiag : 1/(2*E) ≤ g b b := G.dirGreen_diag_lower hconn D hD b F (hhalf y hyB) hE henergyF
  have hdiag' : 0 < g b b := (by positivity : 0 < 1/(2*E)).trans_le hdiag
  have hrecip : 1/(g b b) ≤ 2*E := by
    rw [div_le_iff₀ hdiag']
    have h := (div_le_iff₀ (by positivity : 0 < 2*E)).mp hdiag
    simpa [mul_comm] using h
  have hP := G.dirPoisson_of_dirGreen hconn D hD a b hM (fun z => hL z) hd hdiag'
  have hH : (2*M)/(g b b) ≤ 4*B*R^(df-dw)*M := by
    dsimp only [E] at hrecip
    calc
      _ = 2*M*(1/(g b b)) := by ring
      _ ≤ 2*M*(2*(B*R^(df-dw))) := mul_le_mul_of_nonneg_left hrecip (by positivity)
      _ = _ := by ring
  change |u x-u y| ≤ (8*A*B)*r^κ*(R^(df-dw)*M+R^df*L)
  calc
    _ ≤ Q * ((2*M)/(g b b) + (∑ z ∈ D, (G.m z : ℝ))*L) := hP
    _ ≤ Q * (4*B*R^(df-dw)*M+(B*R^df)*L) :=
      mul_le_mul_of_nonneg_left (add_le_add hH (mul_le_mul_of_nonneg_right hvol hl)) hQ
    _ ≤ _ := by
      dsimp only [Q]
      nlinarith [mul_nonneg (show 0 ≤ 6*A*B*r^κ*R^df by positivity) hl]

/-- The local Poisson estimate on a fixed graph. -/
theorem localPoissonEst_of_subGaussian (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) (hdfw : df < dw) :
    G.LocalPoissonEst dw df := by
  obtain ⟨hdf, hdw, c₁, c₂, c₃, c₄, h1, h2, h3, h4, h⟩ := hSG
  obtain ⟨C, H⟩ := localPoissonEst_uniform hdf hdw h1 h2 h3 h4 hLB.1 hdfw
  exact ⟨C, H V G hconn hLB h⟩

/-- Theorem C, first part, with a constant that depends only on the exponents and the
constants in (LB) and (SG). -/
theorem thmC_wBE_uniform {df dw c₁ c₂ c₃ c₄ : ℝ} (hdf : 0 < df) (hdw : 2 ≤ dw)
    (h1 : 0 < c₁) (h2 : 0 < c₂) (h3 : 0 < c₃) (h4 : 0 < c₄) {ε : ℝ≥0} (hε : 0 < ε)
    (hdfw : df < dw) :
    ∃ C : ℝ, ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V),
      G.Connected → G.DiagLB ε → G.SubGaussianWith df dw c₁ c₂ c₃ c₄ → G.WeakBEWith dw (dw - df) C := by
  obtain ⟨C₀, H₀⟩ := localPoissonEst_uniform hdf hdw h1 h2 h3 h4 hε hdfw
  obtain ⟨C₁, H₁⟩ := temporalReg_uniform hdf hdw h1 h2 h3 h4 hε
  exact ⟨_, fun V _ G hconn hLB hSG => G.wBEWith_of_poisson (by linarith) (sub_pos.mpr hdfw)
    (H₀ V G hconn hLB hSG) (H₁ V G hconn hLB hSG)⟩

/-- Theorem C, second part, with a constant that depends only on `p`, the exponents and the
constants in (LB) and (SG). -/
theorem thmC_weakMonotone_uniform {df dw c₁ c₂ c₃ c₄ : ℝ} (hdf : 0 < df) (hdw : 2 ≤ dw)
    (h1 : 0 < c₁) (h2 : 0 < c₂) (h3 : 0 < c₃) (h4 : 0 < c₄) {ε : ℝ≥0} (hε : 0 < ε)
    (hdfw : df < dw) {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    ∃ C : ℝ≥0, ∀ (V : Type) [DecidableEq V] (G : WeightedGraph V),
      G.Connected → G.DiagLB ε → G.SubGaussianWith df dw c₁ c₂ c₃ c₄ →
      WeakMonotoneWith G.m G.heatK p (beta p (dw - df) dw) C := by
  obtain ⟨CB, HB⟩ := thmC_wBE_uniform hdf hdw h1 h2 h3 h4 hε hdfw
  obtain ⟨C, H⟩ := thmB_weakMonotone_uniform hdf hdw h1 h2 h3 h4 hε (sub_pos.mpr hdfw)
    (by linarith) CB hp₁ hp₂
  exact ⟨C, fun V _ G hconn hLB hSG => H V G hconn hLB hSG (HB V G hconn hLB hSG)⟩

/-- The sharp weak Bakry–Émery estimate in Theorem C. -/
theorem wBE_strong_recurrence (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) (hdfw : df < dw) :
    G.WeakBE dw (dw-df) :=
  G.wBE_of_poisson (by linarith [hSG.2.1]) (sub_pos.mpr hdfw)
    (G.localPoissonEst_of_subGaussian hconn hLB hSG hdfw)
    (G.temporalReg_of_subGaussian hconn hLB hSG)

/-- The heat weak-monotonicity conclusion of Theorem C from its graph hypotheses. -/
theorem thmC_weakMonotone_of_subGaussian (hconn : G.Connected) {ε : ℝ≥0}
    (hLB : G.DiagLB ε) {df dw : ℝ} (hSG : G.SubGaussian df dw) (hdfw : df < dw)
    {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    WeakMonotone G.m G.heatK p (beta p (dw-df) dw) :=
  G.thmC_weakMonotone hconn hLB hSG hdfw (G.localPoissonEst_of_subGaussian hconn hLB hSG hdfw)
    (G.temporalReg_of_subGaussian hconn hLB hSG) hp₁ hp₂

end WeakMono.WeightedGraph
