import OMAStatements.S_oeis_a376942

-- Credit: @Gonhog-Creator
-- Related desk notes on modular evaluation by @vavo (1920263) and
-- the denominator product estimate by @mrkombat (2394519).
/-!
# Repeated factors in the greedy Egyptian fraction rows

Let a i be the greedy multiplier at denominator index n+i. Connect each
positive i to any earlier index f i and write g i for the gcd along
that edge, with g 0 = 1. Put G j = the product of g i for i < j.

If a row survives k subtractions and M is a positive common multiple
of the k indices n through n+k-1, then the sum of G 0 through G k
is at most M. The edges can use large, changing factors and can share
vertices. In particular a single pair with gcd at least M suffices
to force termination by this point.

H2 constructs a common denominator incrementally from the tree.
H3 uses integer rounding at every step, retaining the full sum of
prefix products. H4 is the open arithmetic question for the tail.
H1 checks the first hundred rows by exact integer and modular computation.
-/

namespace OMA.R_oeis_a376942_R1

open OMA.S_oeis_a376942

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 100 → ∃ k ≤ 3*n, rem n k = 0

/-- Each new multiplier need only contribute its quotient by the edge gcd. -/
def H2 : Prop :=
  ∀ (a f : ℕ → ℕ) (k : ℕ),
    (∀ i < k, 0 < i → f i < i) →
    let g := fun i => if i = 0 then 1 else Nat.gcd (a i) (a (f i))
    ∀ j ≤ k, ∀ i < j, a i ∣ ∏ t ∈ Finset.range j, (a t / g t)

/-- Dividing out shared factors gives a bound on the sum of prefix products. -/
def H3 : Prop :=
  ∀ (n k M : ℕ) (g : ℕ → ℕ), 1 ≤ n → 0 < M →
    (∀ i ≤ k, rem n i ≠ 0) →
    let a := fun i : ℕ => ⌈1 / (((n : ℚ) + i) * rem n i)⌉₊
    (∀ i < k, g i ∣ a i) →
    (∀ i < k, (n+i)*a i ∣ M * ∏ t ∈ Finset.range (i+1), (a t / g t)) →
    (∑ j ∈ Finset.range (k+1), ∏ i ∈ Finset.range j, g i) ≤ M

/-- Find one finite tree of shared factors beating the cost of the indices. -/
def H4 : Prop :=
  ∀ n : ℕ, 100 < n →
    let a := fun i : ℕ => ⌈1 / (((n : ℚ) + i) * rem n i)⌉₊
    ∃ (k M : ℕ) (f : ℕ → ℕ), 0 < M ∧ (∀ i < k, n+i ∣ M) ∧
      (∀ i < k, 0 < i → f i < i) ∧
      M < ∑ j ∈ Finset.range (k+1), ∏ i ∈ Finset.range j,
        (if i = 0 then 1 else Nat.gcd (a i) (a (f i)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a376942.main := by
  intro small tree cost large n hn
  by_cases h : n ≤ 100
  · obtain ⟨k,_,e⟩ := small n hn h
    exact ⟨k,e⟩
  obtain ⟨k,M,f,hM,cover,back,over⟩ := large n (by omega)
  by_contra never
  have nz (i : ℕ) : rem n i ≠ 0 := fun e => never ⟨i,e⟩
  let a := fun i : ℕ => ⌈1 / (((n : ℚ) + i) * rem n i)⌉₊
  let g := fun i => if i = 0 then 1 else Nat.gcd (a i) (a (f i))
  apply Nat.not_le_of_lt over
  apply cost n k M g hn hM (fun i _ => nz i)
  · intro i _
    change g i ∣ a i
    unfold g
    split
    · exact one_dvd _
    · exact Nat.gcd_dvd_left _ _
  · intro i hi
    exact Nat.mul_dvd_mul (cover i hi) (tree a f k back (i+1) hi i (by omega))

end OMA.R_oeis_a376942_R1
