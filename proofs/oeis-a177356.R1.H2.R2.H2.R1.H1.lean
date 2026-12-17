import OMAReductions.R_oeis_a177356_R1_H2_R2_H2_R1

-- Credit: @Gonhog-Creator
-- The stride-p second difference kills the linear modulus whenever
-- all three quotient digits agree. Its absolute value then grows by b.
theorem OMA.solution : OMA.R_oeis_a177356_R1_H2_R2_H2_R1.H1 := by
  intro b n p L x q bound step rep size
  have grow (i : ℕ) (hi : i ≤ L) :
      x (i+p+p) + x i + b^i * (2*x p) =
        2*x (i+p) + b^i * (x (p+p) + x 0) := by
    induction i with
    | zero => simp; ring
    | succ i ih =>
      have a := step i
      have c := step (i+p)
      have e := step (i+p+p)
      rw [rep (i+p) (by omega), rep i (by omega)] at e
      rw [rep i (by omega)] at c
      have prev := congrArg (fun t : ℕ => b*t) (ih (by omega))
      rw [show i+1+p = i+p+1 by omega, show i+p+1+p = i+p+p+1 by omega, pow_succ]
      linarith only [a, c, e, prev]
  have h := grow L le_rfl
  have h₀ := bound L
  have h₁ := bound (L+p)
  have h₂ := bound (L+p+p)
  rcases lt_trichotomy (x (p+p) + x 0) (2*x p) with lt | eq | gt
  · have m := Nat.mul_le_mul_left (b^L) (show x (p+p) + x 0 + 1 ≤ 2*x p by omega)
    rw [Nat.mul_add, Nat.mul_one] at m
    omega
  · exact eq
  · have m := Nat.mul_le_mul_left (b^L) (show 2*x p + 1 ≤ x (p+p) + x 0 by omega)
    rw [Nat.mul_add, Nat.mul_one] at m
    omega
