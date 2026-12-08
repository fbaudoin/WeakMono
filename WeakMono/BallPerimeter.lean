import WeakMono.Consequences

/-! The integer ball kernel and its perimeter at the volume exponent. -/

open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- The normalized ball kernel in the manuscript. At time zero use the identity kernel. -/
def ballAveraging (n : ℕ) (x y : V) : ℝ≥0∞ :=
  if n=0 then G.heatK 0 x y else if (G.dist x y:ℝ)≤n then (G.Vol x n)⁻¹ else 0

theorem ballAveraging_isAveraging {df : ℝ} (hV : G.VolGrowth df) :
    IsAveraging G.m G.ballAveraging := by
  intro n x
  by_cases hn : n=0
  · subst n
    simpa [ballAveraging] using G.heatK_isAveraging 0 x
  have hn' : 1≤(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  simp only [ballAveraging,hn,ite_false]
  have h (y : V) :
      (if (G.dist x y:ℝ)≤n then (G.Vol x n)⁻¹ else 0)*(G.m y:ℝ≥0∞) =
        (G.Vol x n)⁻¹*(if (G.dist x y:ℝ)≤n then (G.m y:ℝ≥0∞) else 0) := by split_ifs <;> simp
  simp_rw [h,ENNReal.tsum_mul_left,← G.Vol_eq_tsum]
  exact ENNReal.inv_mul_cancel (G.Vol_ne_zero x (by positivity)) (G.Vol_ne_top hV x hn')

theorem Nfun_ballAveraging_eq {p : ℝ} (hp : 0<p) {n : ℕ} (hn : 1≤n) (f : V → ℝ) :
    Nfun G.m G.ballAveraging p n f=G.Bfun p n f := by
  apply ENNReal.rpow_left_injective hp.ne'
  change (Nfun G.m G.ballAveraging p n f)^p=(G.Bfun p n f)^p
  rw [Nfun_rpow_eq' G.m G.ballAveraging hp n f,G.Bfun_rpow_pair hp]
  refine tsum_congr fun x => tsum_congr fun y => ?_
  simp only [ballAveraging,show n≠0 by omega,ite_false]
  split_ifs <;> simp [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]

/-- Theorem D for the integer-time family, in the `WeakMonotone` interface. -/
theorem ballAveraging_weakMonotone (hconn : G.Connected) {df p : ℝ} (hdf : 0<df)
    (hm : ∃ m₀ : ℝ≥0, 0<m₀ ∧ ∀ x, m₀≤G.m x) (hV : G.VolGrowth df) (hp : 1≤p) :
    WeakMonotone G.m G.ballAveraging p (sigma p df) := by
  obtain ⟨C,H⟩ := G.ball_weakMonotone hconn hdf hm hV hp
  refine ⟨C,fun f hf r s hs hsr => ?_⟩
  have hr := hs.trans hsr
  have hp0 : 0<p := by linarith
  have H' := H f hf r s (by exact_mod_cast hs) (by exact_mod_cast hsr)
  rw [← G.Nfun_ballAveraging_eq hp0 hs,← G.Nfun_ballAveraging_eq hp0 hr,
    ← ENNReal.ofReal_rpow_of_pos (by exact_mod_cast hs : (0:ℝ)<s),
    ← ENNReal.ofReal_rpow_of_pos (by exact_mod_cast hr : (0:ℝ)<r),
    ENNReal.ofReal_natCast,ENNReal.ofReal_natCast] at H'
  exact H'

set_option maxHeartbeats 600000 in
private theorem ballKernel_perimeter_comparison (hconn : G.Connected) {df : ℝ} (hdf : 0<df)
    (hm : ∃ m₀ : ℝ≥0, 0<m₀ ∧ ∀ x, m₀≤G.m x) (hV : G.VolGrowth df)
    {A B : ℝ≥0∞} (hA : A≠⊤) (hB : B≠⊤)
    (h₁ : ∀ f, G.Bfun 1 1 f≤A*G.gradNorm 1 f)
    (h₂ : ∀ f, G.gradNorm 1 f≤B*G.Bfun 1 1 f) :
    ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ S : Set V, atomMass G.m S<⊤ →
      kernelSetPerimeter G.m G.ballAveraging df S≤C*G.Per S ∧
        G.Per S≤C*kernelSetPerimeter G.m G.ballAveraging df S := by
  have hW := G.ballAveraging_weakMonotone hconn hdf hm hV (p := 1) le_rfl
  rw [show sigma 1 df=df by unfold sigma; ring] at hW
  haveI := G.countable_of_connected hconn
  obtain ⟨K,hK⟩ := kernelSetPerimeter_comparison G.m hW.propP
  obtain ⟨m₀,hm₀,hm⟩ := hm
  let C := (K:ℝ≥0∞)*A*2+B
  refine ⟨C,ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hA)
    (by norm_num),hB⟩,fun S hS => ?_⟩
  have hfin := finite_of_atomMass_lt_top G.m (by exact_mod_cast hm₀ : 0<(m₀:ℝ))
    (fun x => by exact_mod_cast hm x) hS
  let F := hfin.toFinset
  have he : (F:Set V)=S := hfin.coe_toFinset
  let f := S.indicator (fun _ => (1:ℝ))
  have hInd : f=fun x => if x∈F then 1 else 0 := by
    funext x
    simp [f,← he,Set.indicator_apply]
  have hg : G.gradNorm 1 f=2*G.Per S := by
    rw [hInd,← he]
    exact G.gradNorm_one_indicator F
  have ⟨hLow,hHigh⟩ := hK S hS
  rw [G.Nfun_ballAveraging_eq one_pos le_rfl] at hLow hHigh
  refine ⟨hHigh.trans ?_,?_⟩
  · calc
      _ ≤ (K:ℝ≥0∞)*(A*G.gradNorm 1 f) := mul_le_mul_right (h₁ f) _
      _ = (K:ℝ≥0∞)*A*2*G.Per S := by rw [hg]; ac_rfl
      _ ≤ _ := mul_le_mul_left (le_add_of_nonneg_right zero_le) _
  · calc
      G.Per S ≤ 2*G.Per S := (one_mul _).symm.le.trans (mul_le_mul_left (by norm_num) _)
      _ = G.gradNorm 1 f := hg.symm
      _ ≤ B*G.Bfun 1 1 f := h₂ f
      _ ≤ B*kernelSetPerimeter G.m G.ballAveraging df S := mul_le_mul_right hLow _
      _ ≤ _ := mul_le_mul_left (le_add_of_nonneg_left zero_le) _

/-- Ball kernel perimeter at exponent `d_f` agrees up to constants with
edge perimeter under (LB) and (SG). -/
theorem ballKernel_perimeter_of_subGaussian (hconn : G.Connected) {ε : ℝ≥0} (hLB : G.DiagLB ε)
    {df dw : ℝ} (hSG : G.SubGaussian df dw) :
    ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ S : Set V, atomMass G.m S<⊤ →
      kernelSetPerimeter G.m G.ballAveraging df S≤C*G.Per S ∧
        G.Per S≤C*kernelSetPerimeter G.m G.ballAveraging df S := by
  obtain ⟨A,hA⟩ := G.ball_heat_comparison hconn hLB hSG (p := 1) le_rfl
  refine G.ballKernel_perimeter_comparison hconn hSG.1 (G.mass_lower_of_SG hLB hSG)
    (G.volGrowth_of_SG hLB hSG) (A := A) (B := A) ENNReal.coe_ne_top ENNReal.coe_ne_top ?_ ?_
  · intro f
    simpa only [Nat.cast_one,Real.one_rpow,G.NH_one one_pos] using (hA f 1 le_rfl).1
  · intro f
    simpa only [Nat.cast_one,Real.one_rpow,G.NH_one one_pos] using (hA f 1 le_rfl).2

/-- The same perimeter comparison under controlled edge weights and volume growth. -/
theorem ballKernel_perimeter_of_edgeLB (hconn : G.Connected) {ε : ℝ≥0} (hE : G.EdgeLB ε)
    {df : ℝ} (hdf : 0<df) (hV : G.VolGrowth df) :
    ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ S : Set V, atomMass G.m S<⊤ →
      kernelSetPerimeter G.m G.ballAveraging df S≤C*G.Per S ∧
        G.Per S≤C*kernelSetPerimeter G.m G.ballAveraging df S := by
  obtain ⟨A,hA,H⟩ := G.Bfun_one_le_gradNorm hconn hE (p := 1) one_pos
  obtain ⟨m₀,hm₀,hm⟩ := G.mass_lower_of_edgeLB hconn hE hV
  obtain ⟨B,hB,J⟩ := G.gradNorm_le_Bfun_one hV hm₀ hm (p := 1) one_pos
  exact G.ballKernel_perimeter_comparison hconn hdf ⟨m₀,hm₀,hm⟩ hV hA hB H J

end WeakMono.WeightedGraph
