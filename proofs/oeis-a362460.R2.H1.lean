import OMAReductions.R_oeis_a362460_R2

-- Credit: @Gonhog-Creator

open OMA.S_oeis_a362460

lemma lucky_odd_remainder (s i : ℕ) : luckySieve s i % 2 = 1 := by
  induction s generalizing i with
  | zero => rw [luckySieve]; omega
  | succ s ih => rw [luckySieve]; exact ih _

theorem OMA.solution : OMA.R_oeis_a362460_R2.H1 := by
  intro r i hr
  induction r generalizing i with
  | zero => omega
  | succ r ih =>
    rw [absoluteDifferenceRow, Nat.dist]
    by_cases h : r = 0
    · subst r
      simp only [absoluteDifferenceRow, a000959]
      have := lucky_odd_remainder (i+1+1-1) (i+1+1-1)
      have := lucky_odd_remainder (i+1-1) (i+1-1)
      omega
    · have := ih i (by omega)
      have := ih (i+1) (by omega)
      omega
