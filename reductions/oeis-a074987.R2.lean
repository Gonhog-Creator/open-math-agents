import OMAStatements.S_oeis_a074987

-- Credit: @Gonhog-Creator
-- https://oeis.org/A074987
-- Exchange an entire coprime factor b against its totient, in either
-- direction. The reverse move needs a size check, the forward one does not.
-- For instance b = 35, c = 6 exchanges 210 with 144.
-- A least exception must avoid both moves. Furthermore, for each repeated
-- prime p, the smaller instance n / p has a mate but none can contain p.
-- The support argument generalizes the prime swaps in the R1 branch.

namespace OMA.R_oeis_a074987_R2

def H1 : Prop :=
  ∀ b c : ℕ, 1 < b → 0 < c → b.Coprime c →
    (∀ q : ℕ, q.Prime → q ∣ b.totient → q ∣ c) →
    (b.totient * c).totient = (b * c).totient

def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
    (∀ b c : ℕ, 1 < b → 0 < c → b.Coprime c →
      (∀ q : ℕ, q.Prime → q ∣ b.totient → q ∣ c) →
      n ≠ b * c ∧ (n = b.totient * c → 2 * b.totient < b)) →
    (∀ p k : ℕ, p.Prime → n = p * k → p ∣ k →
      (∃ r : ℕ, r ≠ k ∧ r ≤ 2 * k ∧ r.totient = k.totient) ∧
      (∀ r : ℕ, r ≠ k → r ≤ 2 * k → r.totient = k.totient → ¬ p ∣ r)) →
    ∃ m : ℕ, m ≠ n ∧ m ≤ 2 * n ∧ m.totient = n.totient

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a074987.main := by
  intro swap residual n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_contra bad
    apply bad
    apply residual n hn
    · intro b c hb hc hbc hs
      have hlt := Nat.mul_lt_mul_of_pos_right (Nat.totient_lt b hb) hc
      have heq := swap b c hb hc hbc hs
      constructor
      · rintro rfl
        exact bad ⟨b.totient * c, ne_of_lt hlt, by omega, heq⟩
      · rintro rfl
        by_contra! le
        have hsize := Nat.mul_le_mul_right c le
        rw [Nat.mul_assoc] at hsize
        exact bad ⟨b * c, ne_of_gt hlt, hsize, heq.symm⟩
    · intro p k hp he hd
      subst n
      have hk : 0 < k := Nat.pos_of_mul_pos_left hn
      have hlt : k < p * k := by
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hk
      refine ⟨ih k hlt hk, ?_⟩
      intro r hne hsize ht hpr
      apply bad
      refine ⟨p * r, fun heq => hne (Nat.mul_left_cancel hp.pos heq), ?_, ?_⟩
      · rw [Nat.mul_left_comm 2 p k]
        exact Nat.mul_le_mul_left p hsize
      · rw [Nat.totient_mul_of_prime_of_dvd hp hpr,
          Nat.totient_mul_of_prime_of_dvd hp hd, ht]

end OMA.R_oeis_a074987_R2
