import OMAReductions.R_oeis_a337347_R2

-- Credit: @Gonhog-Creator

lemma sieve_nonzero {t : ℕ} (h : 1 ≤ t.primeFactorsList.length) : t ≠ 0 := by
  rintro rfl
  simp [Nat.primeFactorsList_zero] at h

lemma sieve_prime_iff {t : ℕ} (ht : t ≠ 0) :
    Nat.Prime t ↔ t.primeFactorsList.length = 1 := by
  constructor
  · intro hp
    rw [Nat.primeFactorsList_prime hp]
    rfl
  · intro h
    obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp h
    have hprime : Nat.Prime p :=
      Nat.prime_of_mem_primeFactorsList (n := t) (by rw [hp]; exact List.mem_cons_self)
    have eq := Nat.prod_primeFactorsList ht
    rw [hp, List.prod_singleton] at eq
    exact eq ▸ hprime

theorem OMA.solution : OMA.R_oeis_a337347_R2.H3 := by
  intro s hs
  induction s with
  | nil => simp [Nat.primeFactorsList_one]
  | cons t ts ih =>
    have bounds := hs t List.mem_cons_self
    have tail := fun u (hu : u ∈ ts) => hs u (List.mem_cons_of_mem t hu)
    specialize ih tail
    have tn := sieve_nonzero bounds.1
    have nz : ts.prod ≠ 0 := by
      exact List.prod_ne_zero (fun h => sieve_nonzero (tail 0 h).1 rfl)
    have add := (Nat.perm_primeFactorsList_mul tn nz).length_eq
    rw [List.length_append] at add
    rw [List.prod_cons, add, List.filter_cons, List.filter_cons, List.length_cons]
    simp only [decide_eq_true_eq, sieve_prime_iff tn]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega
