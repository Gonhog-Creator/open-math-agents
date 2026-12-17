import OMAReductions.R_oeis_a177356_R1_H1_R1_H2_R3

-- Credit: @Gonhog-Creator
namespace OMA.BinaryReturns

open OMA.S_oeis_a177356

-- The total modulus removed by the first k digits, including later doublings.
def weight (n : ℕ) (d : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, 2^(k-1-i)*((i+1+n)*d i)

lemma nextWeight (n : ℕ) (d : ℕ → ℕ) (k : ℕ) :
    weight n d (k+1) = 2 * weight n d k + (k+1+n)*d k := by
  unfold weight
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [show k+1-1-i = k-1-i+1 by omega, pow_succ]
    ring
  · simp

lemma small (n : ℕ) (hn : 54 < n) (k : ℕ) : rumorSeq 2 n 2 k < n+k := by
  cases k with
  | zero => change 2 < n+0; omega
  | succ k =>
    rw [rumorSeq, show n+(k+1) = k+1+n by omega]
    exact Nat.mod_lt _ (by omega)

lemma encode (n : ℕ) (hn : 54 < n) :
    ∃ d : ℕ → ℕ, (∀ i, d i ≤ 1) ∧
      ∀ k, 2^(k+1) = rumorSeq 2 n 2 k + weight n d k := by
  let d := fun i => (2 * rumorSeq 2 n 2 i) / (i+1+n)
  refine ⟨d, ?_, ?_⟩
  · intro i
    have h := small n hn i
    have ht : d i < 2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < i+1+n)).mpr (by omega)
    omega
  · intro k
    induction k with
    | zero => simp [weight, rumorSeq]
    | succ k ih =>
      rw [nextWeight, pow_succ _ (k+1), ih, rumorSeq]
      have h : 2 * rumorSeq 2 n 2 k % (k+1+n) + (k+1+n)*d k = 2 * rumorSeq 2 n 2 k :=
        Nat.mod_add_div _ _
      omega

-- No invalid intermediate residue can occur. The final equation bounds
-- each earlier weight from above, and the prefix condition bounds the
-- remainder strictly below its modulus. Congruence then identifies it.
lemma decode (n : ℕ) (d : ℕ → ℕ) (k : ℕ)
    (cap : ∀ j ≤ k, 2^(j+1) < n+j + weight n d j)
    (budget : weight n d k ≤ 2^(k+1)) :
    2^(k+1) = rumorSeq 2 n 2 k + weight n d k := by
  induction k with
  | zero => simp [weight, rumorSeq]
  | succ k ih =>
    have h := cap (k+1) le_rfl
    rw [nextWeight, pow_succ _ (k+1)] at budget h ⊢
    have prev := ih (fun j hj => cap j (by omega)) (by omega)
    let r := 2^(k+1)*2 - (2 * weight n d k + (k+1+n)*d k)
    have hr : r < k+1+n := by unfold r; omega
    have eq : 2 * rumorSeq 2 n 2 k = r + (k+1+n)*d k := by unfold r; omega
    rw [rumorSeq, eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    unfold r
    omega

end OMA.BinaryReturns

open OMA.BinaryReturns OMA.S_oeis_a177356

theorem OMA.solution : OMA.R_oeis_a177356_R1_H1_R1_H2_R3.H4 := by
  intro n k hn
  constructor
  · intro ret
    obtain ⟨d, bits, eq⟩ := OMA.BinaryReturns.encode n hn
    refine ⟨d, fun i _ => bits i, ?_, ?_⟩
    · intro j _
      change 2^(j+1) < n+j + weight n d j
      rw [eq j]
      exact Nat.add_lt_add_right (small n hn j) _
    · change 2^(k+1) = 2 + weight n d k
      rw [eq k, ret]
  · rintro ⟨d, _, cap, last⟩
    change 2^(k+1) = 2 + weight n d k at last
    have h := OMA.BinaryReturns.decode n d k cap (by omega)
    omega
