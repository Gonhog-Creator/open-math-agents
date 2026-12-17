import OMAReductions.R_oeis_a376942_R1

-- Credit: @Gonhog-Creator
theorem OMA.solution : OMA.R_oeis_a376942_R1.H2 := by
  intro a f k back
  let g := fun i => if i = 0 then 1 else Nat.gcd (a i) (a (f i))
  change ∀ j ≤ k, ∀ i < j, a i ∣ ∏ t ∈ Finset.range j, (a t / g t)
  intro j hj
  induction j with
  | zero => intro i hi; omega
  | succ j ih =>
    intro i hi
    rw [Finset.prod_range_succ]
    have prev := ih (by omega)
    by_cases h : i < j
    · exact dvd_mul_of_dvd_left (prev i h) _
    have hd : g j ∣ a j ∧ g j ∣ ∏ t ∈ Finset.range j, (a t / g t) := by
      by_cases e : j = 0
      · simp [g, e]
      · have hp := prev (f j) (back j hj (by omega))
        rw [show g j = Nat.gcd (a j) (a (f j)) by simp [g, e]]
        exact ⟨Nat.gcd_dvd_left _ _, (Nat.gcd_dvd_right _ _).trans hp⟩
    have hh := Nat.mul_dvd_mul hd.2 (dvd_refl (a j / g j))
    rw [Nat.mul_div_cancel' hd.1] at hh
    rw [show i = j by omega]
    exact hh
