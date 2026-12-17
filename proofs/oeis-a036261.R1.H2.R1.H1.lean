import OMAReductions.R_oeis_a036261_R1_H2_R1

-- Credit: @Gonhog-Creator
-- A shrinking width is allowed. On a growing step, only the new strip
-- and its one-column overlap with the previous width need to be tested.
theorem OMA.solution : OMA.R_oeis_a036261_R1_H2_R1.H1 := by
  intro a w start positive seed step strip k
  induction k with
  | zero =>
    refine ⟨seed, ?_⟩
    intro j hj hu
    exact strip 0 j (by omega) hu
  | succ k ih =>
    obtain ⟨head, interior⟩ := ih
    constructor
    · have first := interior 1 (by decide) (positive (k + 1))
      rw [step, head]
      change Nat.dist (a k 1) 1 = 1
      unfold Nat.dist
      omega
    · intro j hj hu
      by_cases h : w (k + 1) ≤ j
      · exact strip (k + 1) j h hu
      · have left := interior j hj (by omega)
        have right := interior (j + 1) (by omega) (by omega)
        rw [step]
        unfold Nat.dist
        omega
