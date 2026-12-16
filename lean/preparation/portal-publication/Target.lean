import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Computability.RE

def eval37237 {G : Type} [Group G] {k : ℕ} (s : Fin k → G)
    (w : List (Fin k × Bool)) : G :=
  (w.map fun i => if i.2 then s i.1 else (s i.1)⁻¹).prod

def bad37237 (G : Type) [Group G] : Prop :=
  ∃ (k : ℕ) (s : Fin k → G),
    (∀ g : G, ∃ w, eval37237 s w = g) ∧
    ¬ ComputablePred (fun w => eval37237 s w = 1)

open scoped ContDiff RealInnerProductSpace

abbrev E37237 (d : ℕ) := EuclideanSpace ℝ (Fin d)

def wishpool_target_prop : Prop :=
  ∃ f : E37237 3 → E37237 4, ContDiff ℝ ∞ f ∧
    Set.InjOn f (Metric.sphere 0 1) ∧
    (∀ x, ‖x‖ = 1 → ∀ v, ⟪x, v⟫ = 0 → fderiv ℝ f x v = 0 → v = 0) ∧
    ∃ x : ↥((f '' Metric.sphere 0 1)ᶜ),
      bad37237 (FundamentalGroup ↥((f '' Metric.sphere 0 1)ᶜ) x)