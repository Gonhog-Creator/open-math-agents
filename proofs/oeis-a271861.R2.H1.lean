import OMAReductions.R_oeis_a271861_R2

-- Credit: @Gonhog-Creator

open OMA.S_oeis_a271861

namespace ReversalPrefix

lemma stage (n : ℕ) : Function.Injective (state n) ∧ state n 0 = 0 := by
  induction n with
  | zero => exact ⟨fun _ _ h => h, rfl⟩
  | succ n ih =>
    let w := state n (address (n+1))
    let p := fun i : ℕ => if n+2 ≤ i ∧ i < n+2+w then
      2*(n+2)+w-1-i else i
    have rev : Function.Involutive p := by
      intro i
      dsimp [p]
      split_ifs <;> omega
    have step (i : ℕ) : state (n+1) i = state n (p i) := by
      rw [state]
      dsimp only [p,w]
      split <;> rfl
    constructor
    · intro i j h
      rw [step, step] at h
      exact rev.injective (ih.1 h)
    · rw [step, show p 0 = 0 by simp [p]]
      exact ih.2

lemma fixed (i n : ℕ) (h : i ≤ n) : state n (i+1) = term i := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    by_cases e : i = n+1
    · subst i
      rfl
    rw [state]
    dsimp only
    rw [if_neg (by omega)]
    exact ih (by omega)

end ReversalPrefix

open ReversalPrefix

theorem OMA.solution : OMA.R_oeis_a271861_R2.H1 := by
  constructor
  · intro i j eq
    rw [← fixed i (i+j) (by omega), ← fixed j (i+j) (by omega)] at eq
    exact Nat.succ.inj ((stage (i+j)).1 eq)
  · intro i
    have h := stage i
    by_contra! e
    have bad : state i (i+1) = state i 0 := by rw [h.2]; exact Nat.eq_zero_of_le_zero e
    have := h.1 bad
    omega
