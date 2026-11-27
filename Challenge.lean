module

public import Mathlib.Data.Nat.Prime.Basic

/-!
# The two questions in OEIS A389150

Juri-Stepan Gerasimov listed eleven positive nonprimes and four midpoints of
twin primes in 2025. The two equivalences below assert that these lists are
complete. The solution module provides independent proof bodies.
-/

@[expose] public section

namespace A389150

/-- Every proper positive divisor of `n` has a square congruent to 1 modulo
some prime dividing `n`. For positive `n`, every natural divisor is positive. -/
def Good (n : ℕ) : Prop :=
  ∀ d : ℕ, d ∣ n → d < n → 1 < Nat.gcd (d ^ 2 - 1) n

/-- Exactly eleven positive nonprimes satisfy the defining divisor condition. -/
theorem classification (n : ℕ) :
    (0 < n ∧ ¬ n.Prime ∧
      ∀ d : ℕ, d ∣ n → d < n → 1 < Nat.gcd (d ^ 2 - 1) n) ↔
    n ∈ [1, 6, 30, 42, 870, 930, 1722, 1806, 863970, 2963562, 2967006] := by
  sorry

/-- Exactly four of the eleven terms are midpoints of twin primes. -/
theorem twin_prime_intersection (n : ℕ) :
    ((0 < n ∧ ¬ n.Prime ∧ Good n) ∧ (n - 1).Prime ∧ (n + 1).Prime) ↔
    n ∈ [6, 30, 42, 1722] := by
  sorry

end A389150
