import OMAReductions.R_oeis_a177356_R1_H2_R2_H1_R3

-- Credit: @Gonhog-Creator

private theorem rotate_gap (p a c z : ℕ) (ha : a < p) (hz : z < p)
    (hc : (a+z)%p = c) :
    min (a-c+(c-a)) (p-(a-c+(c-a))) = min z (p-z) := by
  by_cases h : a+z < p
  · rw [Nat.mod_eq_of_lt h] at hc
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hc
    omega

private theorem ordered (b m x y : ℕ) (hxy : x ≤ y) (hy : y < m) :
    let d := min (y-x) (m-(y-x))
    let a := b*x%(m+1)
    let c := b*y%(m+1)
    let e := min (a-c+(c-a)) (m+1-(a-c+(c-a)))
    b*d ≤ e ∨ m+1 ≤ b*(d+1)+e := by
  intro d a c e
  by_cases h : m+1 ≤ b*(d+1)+e
  · exact Or.inr h
  left
  rw [Nat.mul_add, Nat.mul_one] at h
  by_cases near : y-x ≤ m-(y-x)
  · have hd : d = y-x := min_eq_left near
    have he : e = min (b*d) (m+1-b*d) := by
      apply rotate_gap (m+1) a c (b*d) (Nat.mod_lt _ (by omega)) (by omega)
      unfold a c
      rw [Nat.mod_add_mod, ← Nat.mul_add, hd, Nat.add_sub_of_le hxy]
    omega
  · have hd : d = m-(y-x) := min_eq_right (by omega)
    have he : e = min (b*d+b) (m+1-(b*d+b)) := by
      have diff : a-c+(c-a) = c-a+(a-c) := Nat.add_comm _ _
      unfold e
      rw [diff]
      apply rotate_gap (m+1) c a (b*d+b) (Nat.mod_lt _ (by omega)) (by omega)
      unfold a c
      rw [Nat.mod_add_mod, ← Nat.mul_succ, ← Nat.mul_add,
        show y+d.succ = x+(m+1) by omega, Nat.mul_add, Nat.add_mul_mod_self_right]
    omega

theorem OMA.solution : OMA.R_oeis_a177356_R1_H2_R2_H1_R3.H1 := by
  intro b m x y hx hy
  rcases le_total x y with h | h
  · simpa only [Nat.sub_eq_zero_of_le h, Nat.zero_add] using ordered b m x y h hy
  · have eq := Nat.add_comm (b*x%(m+1)-b*y%(m+1)) (b*y%(m+1)-b*x%(m+1))
    simpa only [Nat.sub_eq_zero_of_le h, Nat.add_zero, eq] using ordered b m y x h hx
