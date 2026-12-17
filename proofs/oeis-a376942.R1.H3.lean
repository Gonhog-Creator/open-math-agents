import OMAReductions.R_oeis_a376942_R1

-- Credit: @Gonhog-Creator
open OMA.S_oeis_a376942

private theorem greedy_bounds (r m : ℚ) (hr : 0 < r) (hm : 0 < m) :
    let a := ⌈1 / (m*r)⌉₊
    0 < a ∧ 0 ≤ r - 1 / (m*a) ∧ (r - 1 / (m*a))*a < r := by
  intro a
  have pos := one_div_pos.mpr (mul_pos hm hr)
  have ha : 0 < a := Nat.ceil_pos.mpr pos
  have low : 1 ≤ (a : ℚ) * (m*r) :=
    (div_le_iff₀ (mul_pos hm hr)).mp (Nat.le_ceil _)
  have high : (a : ℚ) < 1 / (m*r) + 1 := Nat.ceil_lt_add_one pos.le
  have h : ((a : ℚ)-1)*(m*r) < 1 := (lt_div_iff₀ (mul_pos hm hr)).mp (by linarith)
  refine ⟨ha, sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr ?_), ?_⟩
  · linarith only [low]
  · rw [sub_mul, show 1 / (m*(a : ℚ)) * a = 1 / m by field_simp]
    apply sub_lt_iff_lt_add.mpr
    rw [add_comm]
    apply sub_lt_iff_lt_add.mp
    apply (lt_div_iff₀ hm).mpr
    linarith only [h]

theorem OMA.solution : OMA.R_oeis_a376942_R1.H3 := by
  intro n k M g hn hM live a
  let D := fun i => M * ∏ t ∈ Finset.range i, (a t / g t)
  let G := fun i => ∏ t ∈ Finset.range i, g t
  intro divides cover
  have inv (i : ℕ) (hi : i ≤ k) :
      ∃ p : ℕ, 0 < p ∧ rem n i * (D i : ℚ) = p ∧
        (∑ j ∈ Finset.range i, G j) + G i * p ≤ M := by
    induction i with
    | zero => exact ⟨M, hM, by simp [rem,D], by simp [G]⟩
    | succ i ih =>
      obtain ⟨p,hp,eq,paid⟩ := ih (by omega)
      have pos : 0 < rem n i := by
        by_contra h
        have hle := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (Nat.cast_nonneg (D i) : (0 : ℚ) ≤ _)
        rw [eq] at hle
        exact (not_le_of_gt (Nat.cast_pos.mpr hp)) hle
      let m := n+i
      have hm : 0 < m := by unfold m; omega
      have nxt : rem n (i+1) = rem n i - 1 / ((m : ℚ) * a i) := by
        rw [rem,show (m : ℚ) = (n : ℚ)+i by simp [m]]
      have am : a i = ⌈1 / ((m : ℚ)*rem n i)⌉₊ := by simp [a,m]
      have gb := greedy_bounds (rem n i) m pos (Nat.cast_pos.mpr hm)
      dsimp only at gb
      rw [← am, ← nxt] at gb
      obtain ⟨ha,nonneg,strict⟩ := gb
      have hnxt := lt_of_le_of_ne nonneg (Ne.symm (live (i+1) hi))
      have hd : g i ∣ a i := divides i hi
      let b := a i / g i
      have hb : g i * b = a i := Nat.mul_div_cancel' hd
      have bp : 0 < b := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hb; omega)
      have dp : 0 < D i := by
        by_contra h
        rw [show D i = 0 by omega, Nat.cast_zero,mul_zero] at eq
        exact (not_le_of_gt (Nat.cast_pos.mpr hp : (0 : ℚ) < _)) eq.ge
      have ds : D (i+1) = D i * b := by simp only [D,Finset.prod_range_succ,b,Nat.mul_assoc]
      have dp' : 0 < D (i+1) := ds.symm ▸ Nat.mul_pos dp bp
      obtain ⟨c,hc⟩ := (show m*a i ∣ D (i+1) from cover i hi)
      have val : rem n (i+1) * (D (i+1) : ℚ) = (p : ℚ)*b - c := by
        rw [nxt, sub_mul]
        have cost : 1 / ((m : ℚ)*a i) * D (i+1) = c := by
          rw [hc,Nat.cast_mul,Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ (by positivity),one_mul]
        rw [cost,ds,Nat.cast_mul,← mul_assoc,eq]
      have hpos := mul_pos hnxt (Nat.cast_pos.mpr dp')
      rw [val,← Nat.cast_mul] at hpos
      have cp : c < p*b := Nat.cast_lt.mp (sub_pos.mp hpos)
      have neweq : rem n (i+1) * (D (i+1) : ℚ) = ((p*b-c : ℕ) : ℚ) := by
        rw [val,Nat.cast_sub cp.le,Nat.cast_mul]
      refine ⟨p*b-c, by omega, neweq, ?_⟩
      have loss : g i * (p*b-c) < p := by
        apply (Nat.cast_lt (α := ℚ)).mp
        rw [Nat.cast_mul, ← neweq, ← eq, ds, Nat.cast_mul]
        have h' := mul_lt_mul_of_pos_right strict (Nat.cast_pos.mpr dp)
        rw [← hb, Nat.cast_mul] at h'
        linarith only [h']
      have charge := Nat.mul_le_mul_left (G i) loss
      change G i * (g i * (p*b-c)+1) ≤ G i * p at charge
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at charge
      rw [Finset.sum_range_succ, show G (i+1) = G i * g i from Finset.prod_range_succ g i]
      omega
  obtain ⟨p,hp,_,paid⟩ := inv k le_rfl
  change (∑ j ∈ Finset.range (k+1), G j) ≤ M
  rw [Finset.sum_range_succ]
  exact (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hp) _).trans paid
