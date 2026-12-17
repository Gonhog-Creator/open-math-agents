import OMAReductions.R_oeis_a337347_R2

-- Credit: @Gonhog-Creator

lemma sieve_product_lower (b : ℕ) (ps : List ℕ) (h : ∀ p ∈ ps, b < p) :
    (b+1)^ps.length ≤ ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.length_cons, pow_succ, List.prod_cons, Nat.mul_comm p]
    exact Nat.mul_le_mul (ih fun q hq => h q (List.mem_cons_of_mem p hq))
      (h p List.mem_cons_self)

theorem OMA.solution : OMA.R_oeis_a337347_R2.H2 := by
  intro b t ht small cop
  have large (p : ℕ) (hp : p ∈ t.primeFactorsList) : b < p := by
    have prime := Nat.prime_of_mem_primeFactorsList hp
    have c := Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactorsList hp) cop
    by_contra! le
    exact prime.ne_one (c.eq_one_of_dvd (Nat.dvd_factorial prime.pos le))
  have h := sieve_product_lower b _ large
  rw [Nat.prod_primeFactorsList (by omega)] at h
  refine ⟨List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil t).mpr ht), ?_⟩
  by_contra! many
  exact (Nat.not_le_of_lt small) ((Nat.pow_le_pow_right (by omega : b+1 > 0)
    (by omega : 4 ≤ t.primeFactorsList.length)).trans h)
