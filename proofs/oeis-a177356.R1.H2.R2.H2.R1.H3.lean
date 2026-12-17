import OMAReductions.R_oeis_a177356_R1_H2_R2_H2_R1

-- Credit: @Gonhog-Creator
-- Cycle the p slopes. Each value determines both the next slope
-- (by reduction modulo p) and the digit. There are only p-1 states.
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_oeis_a177356_R1_H2_R2_H2_R1.H3 := by
  intro b p L d q hp cycle interior step rep
  let u := fun i => d (i%p)
  let a := fun i => q (i%p)
  have small (i : ℕ) : u i < p := (interior _ (Nat.mod_lt _ hp)).2
  have law (i : ℕ) : u (i+1) + p*a i = b*u i := by
    have hi := Nat.mod_lt i hp
    have next : u (i+1) = d (i%p+1) := by
      unfold u
      rw [← Nat.mod_add_mod i p 1]
      rcases (show i%p+1 ≤ p by omega).eq_or_lt with e | l
      · rw [e, Nat.mod_self, cycle]
      · rw [Nat.mod_eq_of_lt l]
    rw [next]
    exact step _ hi
  have advance (i j : ℕ) (same : u i = u j) :
      u (i+1) = u (j+1) ∧ a i = a j := by
    have h := law i
    rw [same, ← law j] at h
    have next := congrArg (fun z => z % p) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (small (i+1)),
      Nat.mod_eq_of_lt (small (j+1))] at next
    exact ⟨next, Nat.eq_of_mul_eq_mul_left hp (by omega)⟩
  have fewer : (Finset.range (p-1)).card < (Finset.range p).card := by
    rw [Finset.card_range, Finset.card_range]
    omega
  have maps : Set.MapsTo (fun i => d i - 1) (↑(Finset.range p)) (↑(Finset.range (p-1))) := by
    intro i hi
    have h := interior i (Finset.mem_range.mp hi)
    exact Finset.mem_range.mpr (show d i - 1 < p - 1 by omega)
  obtain ⟨r, hr, s, hs, ne, eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to fewer maps
  have rr := Finset.mem_range.mp hr
  have ss := Finset.mem_range.mp hs
  have same : u r = u s := by
    unfold u
    rw [Nat.mod_eq_of_lt rr, Nat.mod_eq_of_lt ss]
    change d r - 1 = d s - 1 at eq
    have := interior r rr
    have := interior s ss
    omega
  obtain ⟨i, j, hij, hj, equal⟩ : ∃ i j, i < j ∧ j < p ∧ u i = u j := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨r, s, lt, ss, same⟩
    · exact ⟨s, r, gt, rr, same.symm⟩
  have propagate (t : ℕ) : u (i+t) = u (j+t) := by
    induction t with
    | zero => exact equal
    | succ t ih => exact (advance _ _ ih).1
  have shorter (k : ℕ) : a (k+(j-i)) = a k := by
    have e := (advance _ _ (propagate (p-i+k))).2
    rw [show i+(p-i+k) = k+p by omega, show j+(p-i+k) = k+(j-i)+p by omega] at e
    unfold a at e
    rw [Nat.add_mod_right, Nat.add_mod_right] at e
    exact e.symm
  have agree (t : ℕ) (ht : t < p+p+L) : q t = a t := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases lt : t < p
      · exact congrArg q (Nat.mod_eq_of_lt lt).symm
      · have e := rep (t-p) (by omega)
        rw [Nat.sub_add_cancel (by omega : p ≤ t)] at e
        rw [e, ih (t-p) (by omega) (by omega)]
        unfold a
        rw [← Nat.mod_eq_sub_mod (by omega : p ≤ t)]
  refine ⟨j-i, by omega, by omega, ?_⟩
  intro k hk
  rw [agree (k+(j-i)) (by omega), agree k (by omega), shorter]
