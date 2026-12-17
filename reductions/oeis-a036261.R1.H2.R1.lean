import OMAReductions.R_oeis_a036261_R1

-- Credit: @Gonhog-Creator
/-!
Move the checks away from the leading column. In row k+1 test only the
inclusive interval [1 + floor(k²/4), 1 + floor((k+1)²/4)]. The left
endpoint is needed because taking differences costs one good column.
Each test involves primes strictly to the right of the initial prime.
The open number-theoretic assertion H2 is sufficient, possibly stronger
than the original conjecture. H1 is a propagation result for any array.
-/

namespace OMA.R_oeis_a036261_R1_H2_R1

open OMA.S_oeis_a036261 (gilbreath)

def H1 : Prop :=
  ∀ (a : ℕ → ℕ → ℕ) (w : ℕ → ℕ), w 0 = 1 → (∀ k, 1 ≤ w k) →
    a 0 0 = 1 →
    (∀ k j, a (k + 1) j = Nat.dist (a k (j + 1)) (a k j)) →
    (∀ k j, w k ≤ j → j ≤ w (k + 1) → a k j = 0 ∨ a k j = 2) →
    ∀ k, a k 0 = 1 ∧ ∀ j, 1 ≤ j → j ≤ w (k + 1) → a k j = 0 ∨ a k j = 2

def H2 : Prop :=
  ∀ k j : ℕ, 1 + k * k / 4 ≤ j → j ≤ 1 + (k + 1) * (k + 1) / 4 →
    gilbreath (k + 1) j = 0 ∨ gilbreath (k + 1) j = 2

theorem main : H1 → H2 → OMA.R_oeis_a036261_R1.H2 := by
  intro propagate strip n _
  have seed : gilbreath 1 0 = 1 := by
    change Nat.dist (Nat.nth Nat.Prime 1) (Nat.nth Nat.Prime 0) = 1
    rw [Nat.nth_prime_one_eq_three, Nat.nth_prime_zero_eq_two]
    rfl
  exact (propagate (fun k => gilbreath (k + 1)) (fun k => 1 + k * k / 4)
    rfl (fun k => by omega) seed (fun _ _ => rfl) strip n).1

end OMA.R_oeis_a036261_R1_H2_R1
