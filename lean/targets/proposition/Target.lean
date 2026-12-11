import Mathlib

def wishpool_target_prop : Prop :=
  let fullSpan := fun (D d k : ℕ) (A : Fin d → Matrix (Fin D) (Fin D) ℂ) =>
    Submodule.span ℂ
      (Set.range fun w : Fin k → Fin d =>
        (List.ofFn fun i : Fin k => A (w i)).prod) = ⊤
  ∃ C : ℝ, 0 < C ∧
    ∃ D₀ : ℕ, 2 ≤ D₀ ∧
      ∀ D : ℕ, D₀ ≤ D →
        ∀ d : ℕ, 2 ≤ d → d ≤ D ^ 2 →
          ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ C * Real.log (D : ℝ) ∧
            ∃ A : Fin d → Matrix (Fin D) (Fin D) ℂ,
              LinearIndependent ℂ A ∧ fullSpan D d k A
