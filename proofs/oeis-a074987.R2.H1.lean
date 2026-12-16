import OMAReductions.R_oeis_a074987_R2

-- Credit: @Gonhog-Creator
-- A074987. Exchange the whole block even when it is composite.
-- Related support lemma in the R1 branch (independent proof below).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/de30dcb3a5c2dcb6ba54257cde43e042988111b0/reductions/oeis-a074987.R1.H1.R1.H2.R1.lean#L58-L82 (via LTS Wiki)

namespace OMA.BlockExchange

lemma scale (c d : ℕ) (h : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ c) :
    (d * c).totient = d * c.totient := by
  induction d using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    have hpc : p ∣ c := h p hp (dvd_mul_right p a)
    have ha : ∀ q : ℕ, q.Prime → q ∣ a → q ∣ c :=
      fun q hq hqa => h q hq (dvd_mul_of_dvd_right hqa p)
    rw [Nat.mul_assoc, Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_of_dvd_right hpc a),
      ih ha, Nat.mul_assoc]

end OMA.BlockExchange

theorem OMA.solution : OMA.R_oeis_a074987_R2.H1 := by
  intro b c _ _ hbc hs
  rw [OMA.BlockExchange.scale c b.totient hs, Nat.totient_mul hbc]
