import WeakMono.Basic.RoughIsometry

/-!
# Ball averages on lazy Cayley graphs

The first display of Theorem 8.1, deduced from Gaussian estimates.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace WeakMono

namespace WeightedGraph

section Cayley2

variable {Γ : Type} [Group Γ] [DecidableEq Γ]

/-- Theorem 8.1, first display: `r^{-1} ℬ_{p,r}(f) ≤ C_p s^{-1} ℬ_{p,s}(f)` for
`r ≥ s ≥ 1` on the lazy Cayley graph, deduced from the Gaussian estimates.
`Cayley.weakMonotone` derives those from polynomial volume growth. -/
theorem cayley_ball_twoScale (S : Finset Γ) (hS1 : (1 : Γ) ∉ S) (hSs : ∀ a ∈ S, a⁻¹ ∈ S)
    (hne : S.Nonempty) (hconn : (cayley S hS1 hSs).Connected) {D : ℝ}
    (hSG : (cayley S hS1 hSs).SubGaussian D 2) (hwBE : (cayley S hS1 hSs).WeakBE 2 1) {p : ℝ}
    (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Γ → ℝ, MemEllp (cayley S hS1 hSs).m p f →
      ∀ r s : ℝ, 1 ≤ s → s ≤ r →
        ENNReal.ofReal s * (cayley S hS1 hSs).Bfun p r f ≤
          C * ENNReal.ofReal r * (cayley S hS1 hSs).Bfun p s f := by
  have : Nonempty Γ := ⟨1⟩
  exact (cayley S hS1 hSs).gaussian_ball_twoScale hconn (cayley_DiagLB S hS1 hSs hne) hSG hwBE hp

end Cayley2

end WeightedGraph
end WeakMono
