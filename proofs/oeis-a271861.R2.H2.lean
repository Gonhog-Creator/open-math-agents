import OMAReductions.R_oeis_a271861_R2

-- Credit: @Gonhog-Creator
-- The triangular boundary estimate is related to @thehalvo's note #602726.

open OMA.S_oeis_a271861

namespace ReversalBounds

lemma address_bounds (s : ℕ) :
    2 * address s ≤ s+1 ∧ ∀ r : ℕ, s ≤ r*(r+1)/2 → address s ≤ r := by
  let m := (Nat.sqrt (8*s-7)-1)/2
  change 2 * (s-m*(m+1)/2) ≤ s+1 ∧ ∀ r : ℕ, s ≤ r*(r+1)/2 → s-m*(m+1)/2 ≤ r
  have hs : Nat.sqrt (8*s-7) < 2*m+3 := by dsimp [m]; omega
  have hsq := Nat.sqrt_lt.mp hs
  have upper : s ≤ m*(m+1)/2 + m + 1 := by
    have eq : 2*(m*(m+1)/2) = m*(m+1) := by
      rcases (show m=2*(m/2) ∨ m=2*(m/2)+1 by omega) with h | h
      · have : m*(m+1) = 2*((m/2)*(m+1)) := by rw [← mul_assoc, ← h]
        omega
      · have : m*(m+1) = 2*(m*(m/2+1)) := by
          calc
            _ = m*(2*(m/2+1)) := by congr 1; omega
            _ = _ := by ring
        omega
    have ht : 8*s ≤ (2*m+3)*(2*m+3)+6 := by omega
    by_contra! bad
    have : m*(m+1)/2+m+2 ≤ s := by omega
    nlinarith
  constructor
  · have mt : m ≤ m*(m+1)/2 := by
      have : 2*m ≤ m*(m+1) := by
        by_cases h : m = 0
        · simp [h]
        rw [Nat.mul_comm 2]
        exact Nat.mul_le_mul_left m (by omega)
      omega
    omega
  intro r hr
  by_cases h : r ≤ m
  · have : r*(r+1) ≤ m*(m+1) := Nat.mul_le_mul h (Nat.succ_le_succ h)
    omega
  omega

/-- The two estimates reinforce each other. The position bound controls
the next reversal width, and the time bound controls labels reflected
back towards the start of the block. -/
lemma joint (s i : ℕ) : state s i ≤ 2*i ∧ state s i ≤ max i (2*s+1) := by
  induction s generalizing i with
  | zero => simp [state]; omega
  | succ s ih =>
    let w := state s (address (s+1))
    have hw : w ≤ s+2 := (ih _).1.trans (address_bounds (s+1)).1
    rw [state]
    dsimp only
    split
    · have bound := (ih (2*(s+2)+w-1-i)).2
      unfold w at *
      omega
    · have := ih i
      omega

lemma support (r s : ℕ) (hs : s ≤ r*(r+1)/2) (i : ℕ) :
    state s i ≤ max i (s+1+2*r) := by
  induction s generalizing i with
  | zero => simp [state]
  | succ s ih =>
    let w := state s (address (s+1))
    have ha := (address_bounds (s+1)).2 r hs
    have hw : w ≤ 2*r := (joint s _).1.trans (Nat.mul_le_mul_left 2 ha)
    rw [state]
    dsimp only
    split
    · have bound := ih (by omega) (2*(s+2)+w-1-i)
      unfold w at *
      omega
    · have := ih (by omega) i
      omega

end ReversalBounds

theorem OMA.solution : OMA.R_oeis_a271861_R2.H2 := by
  intro r i hi
  unfold term
  have := ReversalBounds.support r i hi (i+1)
  omega
