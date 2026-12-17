import OMAReductions.R_mo_484996_R1

-- Step mo-484996.R1.H1: hypothesis H1 of reduction mo-484996.R1
-- Credit: @Gonhog-Creator
-- H1 := Irrational (liouvilleNumber 3) ∧     ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →       digit (liouvilleNumber 3) (3 ^ k) n = 0 ∨       digit (liouvilleNumber 3) (3 ^ k) n = 1

namespace OMA.R_mo_484996_R1_H1

open OMA.S_mo_484996 (digit)
open OMA.R_mo_484996_R1 (floor_factorial_series)
open LiouvilleNumber
open scoped BigOperators

/-- For a sufficiently late block, all included terms except possibly the
one with exponent exactly at the block end are multiples of `3^k`. -/
private theorem factorial_block (k n : ℕ) (hk : 0 < k) (hn : k.factorial + 2 ≤ n) :
    digit (liouvilleNumber 3) (3 ^ k) n = 0 ∨
    digit (liouvilleNumber 3) (3 ^ k) n = 1 := by
  let t := k * n
  have hbound : k.factorial + k ≤ t := by
    have hmul := Nat.mul_le_mul_right (n - 1) (show 1 ≤ k by omega)
    have heq : t = k * (n - 1) + k := by
      dsimp [t]
      rw [← Nat.mul_succ]
      change k * n = k * ((n - 1) + 1)
      rw [Nat.sub_add_cancel (show 1 ≤ n by omega)]
    simp only [Nat.one_mul] at hmul
    omega
  have ht2 : 2 ≤ t := by
    have := Nat.factorial_pos k
    omega
  have hex : ∃ i : ℕ, t < i.factorial :=
    ⟨t + 1, (Nat.lt_succ_self t).trans_le (Nat.self_le_factorial _)⟩
  have hfind : t < (Nat.find hex).factorial := Nat.find_spec hex
  have hlarge : 2 < Nat.find hex := by
    by_contra! hle
    have hf := Nat.factorial_le hle
    norm_num at hf
    omega
  let m := Nat.find hex - 1
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  have hnext : m + 1 = Nat.find hex := by dsimp [m]; omega
  have hmt : m.factorial ≤ t := by
    exact Nat.le_of_not_gt (Nat.find_min hex (by omega : m < Nat.find hex))
  have htm : t < (m + 1).factorial := by simpa only [hnext] using hfind
  have hdiv (j : ℕ) (hj : j.factorial < t) : (3 : ℤ) ^ k ∣ (3 : ℤ) ^ (t - j.factorial) := by
    apply pow_dvd_pow
    by_cases hjk : j ≤ k
    · have := Nat.factorial_le hjk
      omega
    · have htdiv : k ∣ t := ⟨n, rfl⟩
      exact Nat.le_of_dvd (Nat.sub_pos_of_lt hj)
        (Nat.dvd_sub htdiv (Nat.dvd_factorial hk (by omega)))
  have hs : (3 : ℤ) ^ k ∣ ∑ j ∈ Finset.range m, (3 : ℤ) ^ (t - j.factorial) := by
    apply Finset.dvd_sum
    intro j hj
    have hjm := Finset.mem_range.mp hj
    apply hdiv
    apply lt_of_lt_of_le _ hmt
    by_cases hj0 : j = 0
    · simpa [hj0] using (Nat.one_lt_factorial.mpr (show 1 < m by omega))
    · exact Nat.factorial_lt_of_lt (Nat.pos_of_ne_zero hj0) hjm
  have hbase : (1 : ℤ) < (3 : ℤ) ^ k := one_lt_pow₀ (by norm_num) (by omega)
  unfold digit
  push_cast
  rw [← pow_mul, floor_factorial_series t m hmt htm, Finset.sum_range_succ,
    Int.add_emod, Int.emod_eq_zero_of_dvd hs, zero_add, Int.emod_emod]
  by_cases he : m.factorial = t
  · right
    rw [he, Nat.sub_self, pow_zero, Int.emod_eq_of_lt (by norm_num) hbase]
  · left
    exact Int.emod_eq_zero_of_dvd (hdiv m (lt_of_le_of_ne hmt he))

end OMA.R_mo_484996_R1_H1

open OMA.S_mo_484996 (digit)
open OMA.R_mo_484996_R1_H1 (factorial_block)
open LiouvilleNumber
open scoped BigOperators

theorem OMA.solution : OMA.R_mo_484996_R1.H1 := by
  refine ⟨?_, fun k hk ↦ ⟨k.factorial + 2, fun n hn ↦ factorial_block k n hk hn⟩⟩
  exact (liouville_liouvilleNumber (m := 3) (by norm_num)).irrational

