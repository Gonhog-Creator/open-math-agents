import OMAReductions.R_oeis_a374167_R1

-- Credit: @Gonhog-Creator

namespace SpacedDigits

/-- A word for the geometric sum with t terms and spacing D. -/
lemma blocks (D t : ℕ) (hD : 0 < D) (ht : 0 < t) :
    ∃ v : List ℕ, (∀ x ∈ v, x < 2) ∧ (∀ h : v ≠ [], v.getLast h ≠ 0) ∧
      v.sum = t ∧ ∀ b p : ℕ, b^D ≡ 1 [MOD p] → Nat.ofDigits b v ≡ t [MOD p] := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases z : t = 0
    · subst t
      exact ⟨[1], by simp, by simp, by simp, by intro b p _; rw [Nat.ofDigits_singleton]⟩
    obtain ⟨v,bits,last,total,eval⟩ := ih (by omega)
    have ne : v ≠ [] := by intro e; simp [e] at total; omega
    let u := 1 :: List.replicate (D-1) 0
    have width : u.length = D := by simp [u]; omega
    refine ⟨u ++ v, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hu|hv
      · simp [u] at hu
        omega
      · exact bits x hv
    · intro h
      rw [List.getLast_append_of_ne_nil h ne]
      exact last ne
    · simp [u,total,Nat.add_comm]
    · intro b p hb
      have valU : Nat.ofDigits b u = 1 := by
        rw [Nat.ofDigits_cons, Nat.ofDigits_replicate_zero, mul_zero, add_zero]
      rw [Nat.ofDigits_append, valU, width]
      simpa only [one_mul, Nat.add_comm 1 t] using (hb.mul (eval b p hb)).add_left 1

end SpacedDigits

theorem OMA.solution : OMA.R_oeis_a374167_R1.H2 := by
  intro t D ht hD
  obtain ⟨v,bits,last,total,eval⟩ := SpacedDigits.blocks D t hD ht
  have ne : v ≠ [] := by intro e; simp [e] at total; omega
  let u := 1 :: List.replicate D 0
  refine ⟨u ++ v, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hu|hv
    · simp [u] at hu
      omega
    · exact bits x hv
  · intro h
    rw [List.getLast_append_of_ne_nil h ne]
    exact last ne
  · intro b hb
    have valU : Nat.ofDigits b u = 1 := by
      rw [Nat.ofDigits_cons, Nat.ofDigits_replicate_zero, mul_zero, add_zero]
    have width : u.length = D+1 := by simp [u]
    rw [Nat.ofDigits_append, valU, width, pow_succ', mul_assoc]
    constructor
    · have vbound := Nat.sum_le_ofDigits v (by omega : 1 ≤ b)
      rw [total] at vbound
      have large : t < b^D * Nat.ofDigits b v := calc
        t = 1*t := (one_mul _).symm
        _ < b^D*t := Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow hD.ne' hb) ht
        _ ≤ _ := Nat.mul_le_mul_left _ vbound
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left large (by omega : 0 < b)) _
    · intro p h
      apply Nat.ModEq.add_left
      rcases h with div|pow
      · have hz := Nat.modEq_zero_iff_dvd.mpr div
        exact (hz.mul_right _).trans (by simpa only [zero_mul] using (hz.mul_right t).symm)
      · apply Nat.ModEq.mul_left
        simpa only [one_mul] using pow.mul (eval b p pow)
