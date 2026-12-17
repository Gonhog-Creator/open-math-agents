import OMAReductions.R_oeis_a177356_R1_H2_R2

-- Credit: @Gonhog-Creator
/-!
# Separation of distinct rumor trajectories

At modulus m put d = min(|x-y|, m-|x-y|). A pair which has yet to
coalesce must pay a definite total distance in each block of L+1
observations, provided (b+1)b^L+b reaches the first modulus plus one. More precisely,
the peak d in a block starting at modulus m satisfies (b+1)d+b ≥ m+1.
The additive b accounts for the change of modulus across the cut.

H1-H3 are independent of the finite base range. The open H4 asks
for a low total distance to some smaller seed. The comparison seed,
time, and number of blocks can all depend on the starting seed.
-/

namespace OMA.R_oeis_a177356_R1_H2_R2_H1_R3

open OMA.S_oeis_a177356

/-- Local expansion or a large weighted separation at consecutive times. -/
def H1 : Prop :=
  let D := fun (m x y : ℕ) => min (x-y+(y-x)) (m-(x-y+(y-x)))
  ∀ (b m x y : ℕ), x < m → y < m →
    let d := D m x y
    let e := D (m+1) (b*x % (m+1)) (b*y % (m+1))
    b*d ≤ e ∨ m+1 ≤ b*(d+1)+e

/-- Every positive initial separation forces a peak within a finite block. -/
def H2 : Prop :=
  ∀ (b m L : ℕ) (d : ℕ → ℕ), 0 < d 0 → m+1 ≤ (b+1)*b^L+b →
    (∀ i < L, b*d i ≤ d (i+1) ∨ m+1 ≤ b*(d i+1)+d (i+1)) →
    ∃ i ≤ L, m+1 ≤ (b+1)*d i+b

/-- Accumulate peak bounds at the increasing block moduli. -/
def H3 : Prop :=
  ∀ (b m L K : ℕ) (d : ℕ → ℕ),
    (∀ j < K, ∃ i ≤ L, m+j*(L+1)+1 ≤ (b+1)*d (j*(L+1)+i)+b) →
    (∑ j ∈ Finset.range K, (m+j*(L+1)+1)) ≤
      (b+1)*(∑ i ∈ Finset.range (K*(L+1)), d i)+K*b

/-- A finite average-distance criterion with freedom to compare to a nonzero seed. -/
def H4 : Prop :=
  let D := fun (m x y : ℕ) => min (x-y+(y-x)) (m-(x-y+(y-x)))
  ∀ (b n s : ℕ), 3 ≤ b → b ≤ 256 → 257 ≤ n → 0 < s → s ≤ n →
    ∃ t r L K : ℕ, t < s ∧ 0 < r ∧ n+r+K*(L+1) ≤ (b+1)*b^L+b ∧
      (b+1)*(∑ i ∈ Finset.range (K*(L+1)),
        D (n+r+i) (rumorSeq b n s (r+i)) (rumorSeq b n t (r+i))) + K*b <
        ∑ j ∈ Finset.range K, (n+r+j*(L+1)+1)

private theorem follows (b n x y k : ℕ) (h : rumorSeq b n x k = rumorSeq b n y k)
    (i : ℕ) (hi : k ≤ i) : rumorSeq b n x i = rumorSeq b n y i := by
  induction i, hi using Nat.le_induction with
  | base => exact h
  | succ i _ ih => rw [rumorSeq, rumorSeq, ih]

private theorem stays_zero (b n t a : ℕ) (h : rumorSeq b n t a = 0)
    (i : ℕ) (hi : a ≤ i) : rumorSeq b n t i = 0 := by
  induction i, hi using Nat.le_induction with
  | base => exact h
  | succ i _ ih => simp [rumorSeq, ih]

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a177356_R1_H2_R2.H1 := by
  intro localBound peak total close b n s hb hu hn hs hsn
  induction s using Nat.strong_induction_on with
  | h s ih =>
    obtain ⟨t,r,L,K,ht,hr,hpow,small⟩ := close b n s hb hu hn hs hsn
    have earlier : ∃ a, rumorSeq b n t a = 0 := by
      by_cases h : t = 0
      · exact ⟨0,h⟩
      · exact ih t ht (by omega) (by omega)
    obtain ⟨a,ha⟩ := earlier
    by_contra never
    let X := fun (u i : ℕ) => rumorSeq b n u (r+i)
    let d := fun i => min (X s i-X t i+(X t i-X s i))
      (n+r+i-(X s i-X t i+(X t i-X s i)))
    have bound (u i : ℕ) : X u i < n+r+i := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show r+i ≠ 0 by omega)
      unfold X
      rw [hk, rumorSeq, show n+r+i = k+1+n by omega]
      exact Nat.mod_lt _ (by omega)
    have pos (i : ℕ) : 0 < d i := by
      have ne : X s i ≠ X t i := by
        intro eq
        apply never
        refine ⟨r+i+a, ?_⟩
        rw [follows b n s t (r+i) eq _ (by omega)]
        exact stays_zero b n t a ha _ (by omega)
      have bs := bound s i
      have bt := bound t i
      unfold d
      omega
    have step (i : ℕ) : b*d i ≤ d (i+1) ∨ n+r+i+1 ≤ b*(d i+1)+d (i+1) := by
      have nxt (u : ℕ) : X u (i+1) = b*X u i % (n+r+i+1) := by
        unfold X
        rw [← Nat.add_assoc, rumorSeq, show r+i+1+n = n+r+i+1 by omega]
      unfold d
      rw [nxt, nxt]
      exact localBound b (n+r+i) _ _ (bound s i) (bound t i)
    apply (Nat.not_le_of_lt small)
    apply total b (n+r) L K d
    intro j hj
    let q := j*(L+1)
    apply peak b (n+r+q) L (fun i => d (q+i)) (pos q)
    · have hq := Nat.mul_le_mul_right (L+1) (show j+1 ≤ K by omega)
      rw [Nat.succ_mul] at hq
      unfold q
      omega
    · intro i _
      rcases step (q+i) with h | h
      · exact Or.inl h
      · exact Or.inr (le_trans (by omega) h)

end OMA.R_oeis_a177356_R1_H2_R2_H1_R3
