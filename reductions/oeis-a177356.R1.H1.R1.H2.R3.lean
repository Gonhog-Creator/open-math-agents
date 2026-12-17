import OMAReductions.R_oeis_a177356_R1_H1_R1

-- Credit: @Gonhog-Creator
/-!
A177356, binary tail. At modulus n start two walks with sum n+2.
When passing to modulus n+1 at least one doubles past the modulus.
If exactly one wraps, the sum tracks the modulus plus two. If both
wrap, the new sum is two. Hence a walk avoiding zero and two forces
a persistent, separated pair (H1, proved in the companion file).

H2 asks only for cofinally many even checkpoints where positive
even complementary pairs approach within one or either path dies.
H3 is a purely arithmetic finiteness question for binary words. The
prefix inequality rules out false remainders at or above the modulus.
H4, proved in the second companion file, identifies the represented
lengths exactly with return times to two. H2 and H3 remain open.
Conversely extinction implies both properties, since zero is absorbing.
-/

namespace OMA.R_oeis_a177356_R1_H1_R1_H2_R3

open OMA.S_oeis_a177356

def H1 : Prop :=
  ∀ n x y : ℕ, 54 < n → x ≤ n → y ≤ n → x + y = n + 2 →
    (∀ i, rumorSeq 2 n x i ≠ 0) → (∀ i, rumorSeq 2 n x i ≠ 2) →
    ∀ k, rumorSeq 2 n x k + rumorSeq 2 n y k = n + k + 2 ∧
      rumorSeq 2 n y k ≠ 0 ∧ 2 ≤ Nat.dist (rumorSeq 2 n x k) (rumorSeq 2 n y k)

def H2 : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, B < n ∧ n % 2 = 0 ∧
    ∀ x y : ℕ, x % 2 = 0 → y % 2 = 0 → 2 ≤ x → x ≤ n → y ≤ n → x + y = n + 2 →
      ∃ k, rumorSeq 2 n x k = 0 ∨ rumorSeq 2 n y k = 0 ∨
        Nat.dist (rumorSeq 2 n x k) (rumorSeq 2 n y k) ≤ 1

def H3 : Prop :=
  ∀ n : ℕ, 54 < n → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ¬ (∃ d : ℕ → ℕ, (∀ i < k, d i ≤ 1) ∧
         (∀ j ≤ k, 2^(j+1) < n+j + ∑ i ∈ Finset.range j, 2^(j-1-i)*((i+1+n)*d i)) ∧
         2^(k+1) = 2 + ∑ i ∈ Finset.range k, 2^(k-1-i)*((i+1+n)*d i))

def H4 : Prop :=
  ∀ n k : ℕ, 54 < n → (rumorSeq 2 n 2 k = 2 ↔
    ∃ d : ℕ → ℕ, (∀ i < k, d i ≤ 1) ∧
      (∀ j ≤ k, 2^(j+1) < n+j + ∑ i ∈ Finset.range j, 2^(j-1-i)*((i+1+n)*d i)) ∧
      2^(k+1) = 2 + ∑ i ∈ Finset.range k, 2^(k-1-i)*((i+1+n)*d i))

lemma restart (n x i j : ℕ) :
    rumorSeq 2 (n+i) (rumorSeq 2 n x i) j = rumorSeq 2 n x (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change 2 * rumorSeq 2 (n+i) (rumorSeq 2 n x i) j % (j+1+(n+i)) =
      2 * rumorSeq 2 n x (i+j) % (i+j+1+n)
    rw [ih]
    rw [show j + 1 + (n+i) = i + j + 1 + n by omega]

lemma checkpoint (n x i : ℕ) (he : (n+i+1) % 2 = 0) :
    rumorSeq 2 n x (i+1) < n+i+1 ∧ rumorSeq 2 n x (i+1) % 2 = 0 := by
  rw [rumorSeq, show i+1+n = n+i+1 by omega]
  refine ⟨Nat.mod_lt _ (by omega), ?_⟩
  have hd : 2 ∣ n+i+1 := Nat.dvd_iff_mod_eq_zero.mpr he
  rw [Nat.mod_mod_of_dvd _ hd]
  omega

lemma revisit (h : H1) (g : H2) (n x : ℕ) (hn : 54 < n)
    (live : ∀ i, rumorSeq 2 n x i ≠ 0) (B : ℕ) :
    ∃ t, B ≤ t ∧ rumorSeq 2 n x t = 2 := by
  obtain ⟨m, hm, he, close⟩ := g (n+B)
  obtain ⟨i, hi⟩ : ∃ i : ℕ, m = n+i+1 := ⟨m-n-1, by omega⟩
  have pair := checkpoint n x i (by omega)
  let u := rumorSeq 2 n x (i+1)
  let v := m+2-u
  have hu : u < m ∧ u % 2 = 0 := by simpa only [hi] using pair
  have hpos : u ≠ 0 := live _
  have hv : u + v = m + 2 := by unfold v; omega
  have shift : ∀ j, rumorSeq 2 m u j = rumorSeq 2 n x (i+1+j) := by
    intro j
    rw [show m = n + (i+1) by omega]
    exact restart n x (i+1) j
  have nonzero : ∀ j, rumorSeq 2 m u j ≠ 0 := by
    intro j
    rw [shift]
    exact live _
  by_contra none
  have avoid : ∀ j, rumorSeq 2 m u j ≠ 2 := by
    intro j hj
    exact none ⟨i+1+j, by omega, (shift j).symm.trans hj⟩
  obtain ⟨k, hk⟩ := close u v hu.2 (by omega) (by omega) hu.1.le (by omega) hv
  obtain ⟨_, hy, hd⟩ := h m u v (by omega) hu.1.le (by omega) hv nonzero avoid k
  rcases hk with hzero | hzero | hnear
  · exact nonzero k hzero
  · exact hy hzero
  · omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a177356_R1_H1_R1.H2 := by
  intro h g r code n x hn _ _
  by_contra ht
  have live : ∀ i, rumorSeq 2 n x i ≠ 0 := fun i hi => ht ⟨i, hi⟩
  obtain ⟨s, _, hs⟩ := revisit h g n x hn live 0
  obtain ⟨K, hK⟩ := r (n+s) (by omega)
  obtain ⟨t, hst, htwo⟩ := revisit h g n x hn live (s+K)
  apply hK (t-s) (by omega)
  apply (code (n+s) (t-s) (by omega)).mp
  have eq := restart n x s (t-s)
  rw [hs, show s + (t-s) = t by omega, htwo] at eq
  exact eq

end OMA.R_oeis_a177356_R1_H1_R1_H2_R3
