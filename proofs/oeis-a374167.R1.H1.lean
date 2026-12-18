import OMAReductions.R_oeis_a374167_R1

-- Credit: @Gonhog-Creator

theorem OMA.solution : OMA.R_oeis_a374167_R1.H1 := by
  intro m K _
  let t := K.factorial
  let q := 1 + (m+1)*t
  have ht : 0 < t := Nat.factorial_pos K
  have hq : 0 < q := by unfold q; omega
  have hc : (m+1).Coprime q :=
    (Nat.coprime_add_mul_left_right (m+1) 1 t).mpr (Nat.coprime_one_right _)
  refine ⟨t, q.totient * t, ht, Nat.mul_pos (Nat.totient_pos.mpr hq) ht, ?_, ?_⟩
  · simpa only [pow_mul, one_pow] using (Nat.ModEq.pow_totient hc).pow t
  · intro p hp hK
    refine ⟨Nat.dvd_factorial hp.pos hK, ?_⟩
    intro b
    by_cases h : p ∣ b
    · exact Or.inl h
    right
    have hc' := (hp.coprime_iff_not_dvd.mpr h).symm
    have hd : p - 1 ∣ q.totient * t :=
      dvd_mul_of_dvd_right (Nat.dvd_factorial (by have := hp.two_le; omega)
        (by omega : p - 1 ≤ K)) _
    obtain ⟨r,hr⟩ := hd
    rw [hr, pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_card_sub_one_eq_one hp hc').pow r
