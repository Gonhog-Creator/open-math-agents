import OMAStatements.S_oeis_a036261

-- Credit: @Gonhog-Creator
-- A036261, https://oeis.org/A036261. Columns are numbered from zero.
-- The two tests below are jointly necessary and sufficient. They inspect
-- column 2 and a linear transform of the original odd-prime gaps.
-- The transformation uses addition only and can be computed modulo 4.
-- The parity observation also appears in @hafidh561's desk note on A036261.

namespace OMA.R_oeis_a036261_R2
open OMA.S_oeis_a036261

def H1 : Prop := ∀ n : ℕ, gilbreath (n + 1) 2 ≤ 4

def H2 : Prop :=
  ∀ n : ℕ, gilbreath (n + 1) 2 = 4 →
    ((fun f : ℕ → ℕ => fun j => f (j + 1) + f j)^[n]
      (fun j => Nat.nth Nat.Prime (j + 2) - Nat.nth Nat.Prime (j + 1)) 0) % 4 = 2

lemma oddTail (j : ℕ) : Nat.nth Nat.Prime (j + 1) % 2 = 1 := by
  have h := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.zero_lt_succ j)
  rw [Nat.nth_prime_zero_eq_two] at h
  rcases (Nat.prime_nth_prime (j + 1)).eq_two_or_odd with he | ho
  · lia
  · exact ho

lemma linear (n j : ℕ) :
    gilbreath (n + 1) (j + 1) % 2 = 0 ∧
    gilbreath (n + 1) (j + 1) % 4 =
      ((fun f : ℕ → ℕ => fun i => f (i + 1) + f i)^[n]
        (fun i => Nat.nth Nat.Prime (i + 2) - Nat.nth Nat.Prime (i + 1)) j) % 4 := by
  induction n generalizing j with
  | zero =>
    have h := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self (j + 1))
    have h₁ := oddTail j
    have h₂ := oddTail (j + 1)
    change Nat.dist (Nat.nth Nat.Prime (j + 2)) (Nat.nth Nat.Prime (j + 1)) % 2 = 0 ∧
      Nat.dist (Nat.nth Nat.Prime (j + 2)) (Nat.nth Nat.Prime (j + 1)) % 4 =
        (Nat.nth Nat.Prime (j + 2) - Nat.nth Nat.Prime (j + 1)) % 4
    unfold Nat.dist
    lia
  | succ n ih =>
    have h := ih j
    have h' := ih (j + 1)
    rw [Function.iterate_succ_apply', gilbreath]
    unfold Nat.dist
    lia

lemma edge (hp : ∀ n : ℕ, gilbreath (n + 1) 0 = 1) (n : ℕ) :
    gilbreath (n + 1) 1 ≤ 2 := by
  have h := hp (n + 1)
  rw [gilbreath, hp n] at h
  unfold Nat.dist at h
  lia

lemma necessary (hp : ∀ n : ℕ, gilbreath (n + 1) 0 = 1) : H1 ∧ H2 := by
  constructor
  · intro n
    have ha := edge hp n
    have hb := edge hp (n + 1)
    rw [gilbreath] at hb
    unfold Nat.dist at hb
    lia
  · intro n he
    have ha := edge hp n
    have hb := edge hp (n + 1)
    rw [gilbreath, he] at hb
    unfold Nat.dist at hb
    rw [← (linear n 0).2]
    lia

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a036261.main := by
  intro h₁ h₂
  have start : gilbreath 1 0 = 1 ∧ gilbreath 1 1 ≤ 2 := by
    simp [gilbreath, Nat.dist]
  have bound (n : ℕ) : gilbreath (n + 1) 1 ≤ 2 := by
    induction n with
    | zero => exact start.2
    | succ n ih =>
      have hb := h₁ n
      have he := (linear n 1).1
      rw [gilbreath]
      unfold Nat.dist
      by_cases hc : gilbreath (n + 1) 2 = 4
      · have hl := (linear n 0).2.trans (h₂ n hc)
        lia
      · lia
  intro n
  induction n with
  | zero => exact start.1
  | succ n ih =>
    have hb := bound n
    have he := (linear n 0).1
    rw [gilbreath, ih]
    unfold Nat.dist
    lia

end OMA.R_oeis_a036261_R2
