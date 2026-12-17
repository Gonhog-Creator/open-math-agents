import OMAReductions.R_oeis_a362460_R2

-- Credit: @Gonhog-Creator
-- Related observation by @wzwzwz9394 in desk note #2442915.

open OMA.S_oeis_a362460

lemma endpoint_transfer (x y M : ℕ) (hx : x ≤ M)
    (hd : Nat.dist x y = 0 ∨ Nat.dist x y = M) (h : y = 0 ∨ y = M) :
    x = 0 ∨ x = M := by
  unfold Nat.dist at hd
  omega

/-- An extremal child controls the window except possibly its far
endpoint. Applying the induction hypothesis one row higher controls
the adjacent difference at that endpoint as well. -/
theorem OMA.solution : OMA.R_oeis_a362460_R2.H2 := by
  intro r w
  induction w generalizing r with
  | zero =>
    intro i M h
    refine ⟨h i le_rfl le_rfl, ?_⟩
    intro top j lo hi
    have : j = i := by omega
    subst j
    exact Or.inr top
  | succ w ih =>
    intro i M h
    have left := ih r i M (fun j lo hi => h j lo (by omega))
    have right := ih r (i+1) M (fun j lo hi => h j (by omega) (by omega))
    rw [← Nat.add_assoc, absoluteDifferenceRow]
    constructor
    · unfold Nat.dist
      omega
    intro top
    have adjacent : ∀ j, i ≤ j → j ≤ i+w →
        Nat.dist (absoluteDifferenceRow r (j+1)) (absoluteDifferenceRow r j) = 0 ∨
        Nat.dist (absoluteDifferenceRow r (j+1)) (absoluteDifferenceRow r j) = M := by
      have higher := ih (r+1) i M (by
        intro j lo hi
        rw [absoluteDifferenceRow, Nat.dist]
        have := h j lo (by omega)
        have := h (j+1) (by omega) (by omega)
        omega)
      have hit : absoluteDifferenceRow (r+1+w) i = M := by
        rw [Nat.add_right_comm, absoluteDifferenceRow]
        exact top
      intro j lo hi
      simpa only [absoluteDifferenceRow] using higher.2 hit j lo hi
    have sides : absoluteDifferenceRow (r+w) i = M ∨
        absoluteDifferenceRow (r+w) (i+1) = M := by
      unfold Nat.dist at top
      omega
    intro j lo hi
    rcases sides with l | r'
    · by_cases inside : j ≤ i+w
      · exact left.2 l j lo inside
      have e : j = i+w+1 := by omega
      subst j
      exact endpoint_transfer _ _ M (h _ (by omega) (by omega))
        (adjacent (i+w) (by omega) le_rfl)
        (left.2 l (i+w) (by omega) le_rfl)
    · by_cases inside : i+1 ≤ j
      · exact right.2 r' j inside (by omega)
      have e : j = i := by omega
      subst j
      have edge := adjacent i le_rfl (by omega)
      rw [Nat.dist_comm] at edge
      exact endpoint_transfer _ _ M (h _ le_rfl (by omega))
        edge (right.2 r' _ le_rfl (by omega))
