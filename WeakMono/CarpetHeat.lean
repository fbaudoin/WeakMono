import WeakMono.CarpetElectrical
import WeakMono.KernelChaining
import WeakMono.ReversibleMoment

/-!
# The heat semigroup of the graphical carpet

The crossing-resistance bounds determine the walk dimension. The point
resistance and cutoff estimates then establish the two-sided heat-kernel
bounds on exactly the weighted graph of the manuscript's carpet example.
-/

open scoped NNReal ENNReal

namespace WeakMono.Carpet

/-- The sub-Gaussian kernel bounds on the concrete lazy carpet graph. -/
theorem graph_subGaussian : graph.SubGaussian volumeDimension walkDimension :=
  graph.subGaussian_of_resistance graph_connected graph_diagLB graph_edgeLB volumeDimension_pos
    crossingExponent_pos_lt_one.1 graph_volGrowth ⟨2,by norm_num,graph_m_ge_two⟩
    graph_point_voltage_bound graph_ball_cutoff two_le_walkDimension

theorem volume_lt_walk : volumeDimension < walkDimension :=
  lt_add_of_pos_right _ crossingExponent_pos_lt_one.1

/-- Sharp semigroup regularity on the carpet. -/
theorem graph_weakBE : graph.WeakBE walkDimension crossingExponent := by
  have h := graph.wBE_strong_recurrence graph_connected graph_diagLB graph_subGaussian volume_lt_walk
  rwa [walkDimension_sub_volume] at h

/-- The heat weak-monotonicity bound on the concrete carpet for `1 ≤ p ≤ 2`. -/
theorem graph_weakMonotone {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    WeakMonotone graph.m graph.heatK p (beta p crossingExponent walkDimension) := by
  have h := graph.thmC_weakMonotone_of_subGaussian graph_connected graph_diagLB graph_subGaussian
    volume_lt_walk hp₁ hp₂
  rwa [walkDimension_sub_volume] at h

end WeakMono.Carpet

namespace WeakMono.Carpet

local instance : Nonempty Vertex := graph_connected.nonempty

/-- The carpet exponents at `p=2` and their limits as `p` tends to infinity. -/
theorem graph_critical_two_and_limit :
    (WeakMonotone graph.m graph.heatK 2 (1/2) ∧ graph.critH 2 = 1/2) ∧
    (graph.BallAdmissible 2 (walkDimension/2) ∧ graph.critB 2 = ((walkDimension/2 : ℝ) : EReal)) ∧
    Filter.Tendsto graph.critH Filter.atTop (nhds (1/walkDimension)) ∧
    Filter.Tendsto graph.critB Filter.atTop (nhds 1) :=
  graph.critical_two_and_limit graph_connected graph_diagLB graph_subGaussian

/-- Critical-exponent bounds on the concrete carpet for `1 ≤ p ≤ 2`. -/
theorem graph_critical_le_two {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    PropP graph.m graph.heatK p (beta p crossingExponent walkDimension) ∧ 1/2 ≤ graph.critH p ∧
      graph.critH p ≤ beta p crossingExponent walkDimension ∧
      graph.critB p = ((walkDimension*graph.critH p : ℝ) : EReal) := by
  have hw : graph.WeakBE walkDimension (walkDimension-volumeDimension) := by
    rw [walkDimension_sub_volume]
    exact graph_weakBE
  have h := graph.critical_strongly_recurrent_le_two graph_connected graph_diagLB graph_subGaussian
    volume_lt_walk hw hp₁ hp₂ (fun _ => WeightedGraph.rieszThorin_finite)
  rwa [walkDimension_sub_volume] at h

/-- Critical-exponent bounds on the concrete carpet for `p ≥ 2`. -/
theorem graph_critical_ge_two {p : ℝ} (hp : 2 ≤ p) :
    max (1/walkDimension) (beta p crossingExponent walkDimension) ≤ graph.critH p ∧
      graph.critH p ≤ min (1/2) (sigma p volumeDimension/walkDimension) ∧
      graph.critB p = ((walkDimension*graph.critH p : ℝ) : EReal) := by
  have hw : graph.WeakBE walkDimension (walkDimension-volumeDimension) := by
    rw [walkDimension_sub_volume]
    exact graph_weakBE
  obtain ⟨hl,hu⟩ := graph.critical_strongly_recurrent_ge_two graph_connected graph_diagLB
    graph_subGaussian volume_lt_walk.le hw hp (fun h => WeightedGraph.npssBound_real h)
  rw [walkDimension_sub_volume] at hl
  exact ⟨hl,hu,graph.critB_eq_dw_mul_critH graph_connected graph_diagLB graph_subGaussian (by linarith)⟩

end WeakMono.Carpet
