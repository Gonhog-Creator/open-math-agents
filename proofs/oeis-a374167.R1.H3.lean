import OMAReductions.R_oeis_a374167_R1

-- Credit: @Gonhog-Creator

theorem OMA.solution : OMA.R_oeis_a374167_R1.H3 := by
  rintro f ⟨K,step⟩
  have descend (n k : ℕ) (hk : K ≤ k) (pos : 0 < k)
      (bound : f k < (n+1)*k^2) : ∃ j : ℕ, 0 < j ∧ f j < j^2 := by
    induction n generalizing k with
    | zero => exact ⟨k,pos,by simpa using bound⟩
    | succ n ih =>
      apply ih (2*k) (by omega) (by omega)
      calc
        f (2*k) ≤ 2*f k := step k hk
        _ < 2*((n+1+1)*k^2) := Nat.mul_lt_mul_of_pos_left bound (by decide)
        _ ≤ (n+1)*(2*k)^2 := by nlinarith [Nat.zero_le (n*k^2)]
  apply descend (f (K+1)) (K+1) (by omega) (by omega)
  exact lt_of_lt_of_le (Nat.lt_succ_self _)
    (Nat.le_mul_of_pos_right _ (by positivity))
