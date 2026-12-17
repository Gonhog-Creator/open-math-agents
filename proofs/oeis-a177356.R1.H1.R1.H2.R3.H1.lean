import OMAReductions.R_oeis_a177356_R1_H1_R1_H2_R3

-- Credit: @Gonhog-Creator
namespace OMA.BinaryReflection
open OMA.S_oeis_a177356

lemma wrap (m a : ℕ) (ha : a ≤ m) :
    (2*a % (m+1) = 2*a ∧ 2*a < m+1) ∨
    (2*a % (m+1) = 2*a - (m+1) ∧ m+1 ≤ 2*a) := by
  by_cases h : 2*a < m+1
  · exact Or.inl ⟨Nat.mod_eq_of_lt h, h⟩
  · exact Or.inr ⟨by rw [Nat.mod_eq_sub_mod (by omega : m+1 ≤ 2*a),
                          Nat.mod_eq_of_lt (by omega : 2*a-(m+1) < m+1)], by omega⟩

lemma reflect (m a b : ℕ) (ha : a ≤ m) (hb : b ≤ m) (hs : a+b = m+2)
    (safe : 3 ≤ 2*a % (m+1)) :
    2*a % (m+1) + 2*b % (m+1) = m+1+2 ∧ 2 ≤ Nat.dist a b := by
  unfold Nat.dist
  rcases wrap m a ha with h | h <;> rcases wrap m b hb with g | g <;> omega

lemma bound (n x : ℕ) (hx : x ≤ n) (k : ℕ) : rumorSeq 2 n x k ≤ n+k := by
  cases k with
  | zero => exact hx
  | succ k =>
    rw [rumorSeq]
    have h := Nat.mod_lt (2 * rumorSeq 2 n x k) (by omega : 0 < k+1+n)
    omega

end OMA.BinaryReflection

open OMA.S_oeis_a177356 OMA.BinaryReflection

theorem OMA.solution : OMA.R_oeis_a177356_R1_H1_R1_H2_R3.H1 := by
  intro n x y hn hx hy hs live avoid
  have safe (k : ℕ) : 3 ≤ rumorSeq 2 n x k := by
    have hz := live k
    have ht := avoid k
    have ho : rumorSeq 2 n x k ≠ 1 := by
      intro h
      apply avoid (k+1)
      rw [rumorSeq, h, Nat.mod_eq_of_lt (by omega : 2*1 < k+1+n)]
    omega
  have advance (k : ℕ) (h : rumorSeq 2 n x k + rumorSeq 2 n y k = n+k+2) :
      rumorSeq 2 n x (k+1) + rumorSeq 2 n y (k+1) = n+(k+1)+2 ∧
      2 ≤ Nat.dist (rumorSeq 2 n x k) (rumorSeq 2 n y k) := by
    have s := safe (k+1)
    rw [rumorSeq, show k+1+n = n+k+1 by omega] at s
    change 2 * rumorSeq 2 n x k % (k+1+n) + 2 * rumorSeq 2 n y k % (k+1+n) =
      n+(k+1)+2 ∧ _
    rw [show k+1+n = n+k+1 by omega]
    exact reflect (n+k) _ _ (bound n x hx k) (bound n y hy k) h s
  have track (k : ℕ) : rumorSeq 2 n x k + rumorSeq 2 n y k = n+k+2 := by
    induction k with
    | zero => exact hs
    | succ k ih => exact (advance k ih).1
  intro k
  refine ⟨track k, ?_, (advance k (track k)).2⟩
  have t := track k
  have b := bound n x hx k
  omega
