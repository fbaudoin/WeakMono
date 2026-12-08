import WeakMono.Basic

/-! Local Poincaré with the ball mean, on `ℓ^p` data. -/

open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace WeakMono.WeightedGraph

variable {V : Type} [DecidableEq V] (G : WeightedGraph V)

/-- The mean-value local Poincaré inequality in the remark after Corollary 7.6. -/
def MeanPoincare (p σ A : ℝ) : Prop :=
  ∃ CP : ℝ, 0≤CP ∧ ∀ (f : V → ℝ), MemEllp G.m p f → ∀ w r, 1≤r →
    (∑' z, if (G.dist w z:ℝ)≤r then ENNReal.ofReal |f z-G.avgB ⌊r⌋₊ w f|^p *
      (G.m z:ℝ≥0∞) else 0)≤
      ENNReal.ofReal (CP*r^(p*σ))*(∑' z, if (G.dist w z:ℝ)≤A*r then
        ∑' y,(G.c z y:ℝ≥0∞)*ENNReal.ofReal |f z-f y|^p else 0)

/-- Restricting to `ℓ^p` in the local hypothesis suffices because every
term of the local inequality is determined by one finite neighborhood. -/
theorem localPoincare_of_meanPoincare (hconn : G.Connected) {p σ A : ℝ}
    (hp : 0<p) (hP : G.MeanPoincare p σ A) : G.LocalPoincare p σ A := by
  obtain ⟨C,hC,H⟩ := hP
  refine ⟨C,hC,fun f w r hr => ?_⟩
  let R := max r (A*r+1)
  let F := G.ballF ⌊R⌋₊ w
  let g (z : V) := if z∈F then f z else 0
  have hh (z : V) (hz : (G.dist w z:ℝ)≤R) : g z=f z :=
    ite_eq_left ((G.mem_ballF hconn).mpr (Nat.le_floor hz))
  have hg : MemEllp G.m p g := memEllp_of_finsupp hp F
    (fun z hz => by by_contra hn; exact hz (ite_eq_right hn))
  refine ⟨G.avgB ⌊r⌋₊ w g,?_⟩
  have h₁ :
      (∑' z, if (G.dist w z:ℝ)≤r then ENNReal.ofReal |g z-G.avgB ⌊r⌋₊ w g|^p*
        (G.m z:ℝ≥0∞) else 0) =
      ∑' z, if (G.dist w z:ℝ)≤r then ENNReal.ofReal |f z-G.avgB ⌊r⌋₊ w g|^p*
        (G.m z:ℝ≥0∞) else 0 := by
    refine tsum_congr fun z => ?_
    split_ifs with h
    · rw [hh z (h.trans (le_max_left _ _))]
    · rfl
  have h₂ : (∑' z, if (G.dist w z:ℝ)≤A*r then
      ∑' y,(G.c z y:ℝ≥0∞)*ENNReal.ofReal |g z-g y|^p else 0) =
      ∑' z, if (G.dist w z:ℝ)≤A*r then
        ∑' y,(G.c z y:ℝ≥0∞)*ENNReal.ofReal |f z-f y|^p else 0 := by
    refine tsum_congr fun z => ?_
    split_ifs with hz
    · refine tsum_congr fun y => ?_
      by_cases hc : G.c z y=0
      · simp [hc]
      have hd : (G.dist z y:ℝ)≤1 := by
        by_cases he : z=y
        · simp [he,G.dist_self']
        · exact_mod_cast (SimpleGraph.dist_eq_one_iff_adj.mpr (show G.toSimpleGraph.Adj z y from ⟨he,hc⟩)).le
      have ht : (G.dist w y:ℝ)≤(G.dist w z:ℝ)+(G.dist z y:ℝ) := by
        exact_mod_cast G.dist_triangle hconn w z y
      have hY : (G.dist w y:ℝ)≤R := (show (G.dist w y:ℝ)≤A*r+1 by linarith).trans (le_max_right _ _)
      have hZ : (G.dist w z:ℝ)≤R := (show (G.dist w z:ℝ)≤A*r+1 by linarith).trans (le_max_right _ _)
      rw [hh z hZ,hh y hY]
    · rfl
  have h := H g hg w r hr
  rwa [h₁,h₂] at h

theorem ballAdmissible_of_meanPoincare (hconn : G.Connected) {df p σ A : ℝ}
    (hdf : 0<df) (hV : G.VolGrowth df) (hp : 1≤p) (hA : 1≤A)
    (hP : G.MeanPoincare p σ A) : G.BallAdmissible p σ :=
  G.ballAdmissible_of_poincare hconn hdf hV hp hA (G.localPoincare_of_meanPoincare hconn (by linarith) hP)

end WeakMono.WeightedGraph
