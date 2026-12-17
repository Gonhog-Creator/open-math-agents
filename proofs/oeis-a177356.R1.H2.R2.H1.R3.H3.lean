import OMAReductions.R_oeis_a177356_R1_H2_R2_H1_R3

-- Credit: @Gonhog-Creator
private theorem entry_le_total (f : ℕ → ℕ) (i L : ℕ) (hi : i ≤ L) :
    f i ≤ ∑ j ∈ Finset.range (L+1), f j := by
  induction L with
  | zero => simp [show i = 0 by omega]
  | succ L ih =>
    rw [Finset.sum_range_succ]
    by_cases h : i = L+1
    · rw [h]
      exact Nat.le_add_left _ _
    · exact (ih (by omega)).trans (Nat.le_add_right _ _)

theorem OMA.solution : OMA.R_oeis_a177356_R1_H2_R2_H1_R3.H3 := by
  intro b m L K d
  induction K with
  | zero => simp
  | succ K ih =>
    intro peaks
    have prev := ih (fun j hj => peaks j (by omega))
    obtain ⟨i,hi,h⟩ := peaks K (by omega)
    have one := Nat.mul_le_mul_left (b+1)
      (entry_le_total (fun j => d (K*(L+1)+j)) i L hi)
    rw [Finset.sum_range_succ, Nat.succ_mul K (L+1), Finset.sum_range_add,
      Nat.mul_add (b+1), Nat.succ_mul K b]
    omega
