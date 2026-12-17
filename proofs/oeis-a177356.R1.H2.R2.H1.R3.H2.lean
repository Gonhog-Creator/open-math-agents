import OMAReductions.R_oeis_a177356_R1_H2_R2_H1_R3

-- Credit: @Gonhog-Creator
theorem OMA.solution : OMA.R_oeis_a177356_R1_H2_R2_H1_R3.H2 := by
  intro b m L d start finish step
  by_contra noPeak
  have grow (i : ℕ) (hi : i < L) : b*d i ≤ d (i+1) := by
    rcases step i hi with h | h
    · exact h
    exfalso
    apply noPeak
    rw [Nat.mul_add, Nat.mul_one] at h
    rcases le_total (d i) (d (i+1)) with le | le
    · refine ⟨i+1, hi, ?_⟩
      rw [Nat.succ_mul]
      have := Nat.mul_le_mul_left b le
      omega
    · refine ⟨i, hi.le, ?_⟩
      rw [Nat.succ_mul]
      omega
  have bound (i : ℕ) (hi : i ≤ L) : b^i ≤ d i := by
    induction i with
    | zero => rw [Nat.pow_zero]; omega
    | succ i ih =>
      rw [Nat.pow_succ, Nat.mul_comm]
      exact (Nat.mul_le_mul_left b (ih (by omega))).trans (grow i hi)
  apply noPeak
  exact ⟨L, le_rfl, finish.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left (b+1) (bound L le_rfl)) b)⟩
