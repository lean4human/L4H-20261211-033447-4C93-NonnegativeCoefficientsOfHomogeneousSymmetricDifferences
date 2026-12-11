import Mathlib

def wishpool_target_prop : Prop :=
  ∀ x : ℕ → Polynomial ℝ,
    (∀ i r : ℕ, i ≤ r → ∀ k : ℕ,
      0 ≤ (x (i + 1) * x r - x i * x (r + 1)).coeff k) →
    ∀ n p j : ℕ, 1 ≤ j → j ≤ p → p ≤ n →
      let h : ℕ → ℕ → Polynomial ℝ := fun m d =>
        MvPolynomial.eval (fun t : Fin m => x (t.val + 1))
          (MvPolynomial.hsymm (Fin m) (Polynomial ℝ) d)
      let difference :=
        h p (n - p) * h j (p - j) * h (j + 1) (n - j) -
          h (p + 1) (n - p) * h (j + 1) (p - j) * h j (n - j)
      ∀ k : ℕ, 0 ≤ difference.coeff k
