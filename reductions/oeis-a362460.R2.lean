import OMAStatements.S_oeis_a362460

-- Credit: @Gonhog-Creator
-- The extremal block observation in H2 also appears in desk note
-- #2442915 by @wzwzwz9394. See #779193 by @vovakirdan for numerical work.
/-!
# Variable windows for the lucky-number difference triangle

An apex at the original upper bound M forces every entry of the
underlying window to be 0 or M. Thus a single interior entry in each
window of width w+1 forces a strict drop after w differences. Evenness
turns this into a drop of at least two.

H4 asks for a schedule of rows starting at the gaps. When the current
bound is M, hit each window with some value strictly between 0 and M.
The width can vary from row to row. No hits are required once the
bound reaches two. A single schedule for 2m gaps ending by row m+1 covers every
apex from m+1 through 2m, so it suffices to treat dyadic scales.
-/

namespace OMA.R_oeis_a362460_R2

open OMA.S_oeis_a362460

def H1 : Prop :=
  ∀ r i : ℕ, 1 ≤ r → absoluteDifferenceRow r i % 2 = 0

def H2 : Prop :=
  ∀ r w i M : ℕ, (∀ j, i ≤ j → j ≤ i+w → absoluteDifferenceRow r j ≤ M) →
    absoluteDifferenceRow (r+w) i ≤ M ∧
    (absoluteDifferenceRow (r+w) i = M →
      ∀ j, i ≤ j → j ≤ i+w →
        absoluteDifferenceRow r j = 0 ∨ absoluteDifferenceRow r j = M)

def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 512 → a362460 n = 0 ∨ a362460 n = 1

def H4 : Prop :=
  ∀ q : ℕ, let m := 512 * 2^q
    ∃ (b : ℕ) (t : ℕ → ℕ),
    t 0 = 1 ∧ t b ≤ m+1 ∧
    (∀ i < 2*m, absoluteDifferenceRow 1 i ≤ 2*b+2) ∧
    ∀ k < b, t k < t (k+1) ∧
      ∀ i, i + t (k+1) ≤ 2*m →
        ∃ j, i ≤ j ∧ j + t k ≤ i + t (k+1) ∧
          0 < absoluteDifferenceRow (t k) j ∧
          absoluteDifferenceRow (t k) j < 2*(b-k)+2

lemma dyadic_cover (n : ℕ) (hn : 512 < n) :
    ∃ q : ℕ, 512 * 2^q < n ∧ n ≤ 2 * (512 * 2^q) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases first : n ≤ 512
    · exact ⟨0, by simp; omega⟩
    obtain ⟨q,lo,hi⟩ := ih (by omega)
    by_cases same : n+1 ≤ 2 * (512 * 2^q)
    · exact ⟨q, by omega, same⟩
    refine ⟨q+1, ?_⟩
    rw [pow_succ]
    omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a362460.main := by
  intro parity rigid initial schedule n hn
  by_cases small : n ≤ 512
  · exact initial n hn small
  obtain ⟨q,loN,hiN⟩ := dyadic_cover n (by omega)
  obtain ⟨b,t,start,finish,gaps,hits⟩ := schedule q
  have doneBy : t b ≤ n := by omega
  have descend (k : ℕ) (hk : k ≤ b) :
      1 ≤ t k ∧ ∀ i, i + t k ≤ n → absoluteDifferenceRow (t k) i ≤ 2*(b-k)+2 := by
    induction k with
    | zero =>
      rw [start]
      exact ⟨le_rfl, fun i hi => gaps i (by omega)⟩
    | succ k ih =>
      obtain ⟨pos,prev⟩ := ih (by omega)
      obtain ⟨inc,hit⟩ := hits k hk
      refine ⟨by omega, ?_⟩
      intro i hi
      obtain ⟨j,lo,hi',a,c⟩ := hit i (by omega)
      obtain ⟨bound,eq⟩ := rigid (t k) (t (k+1)-t k) i (2*(b-k)+2)
        (fun x hx hx' => prev x (by omega))
      rw [Nat.add_sub_of_le inc.le] at bound eq
      have ne : absoluteDifferenceRow (t (k+1)) i ≠ 2*(b-k)+2 := by
        intro e
        have := eq e j lo (by omega)
        omega
      have := parity (t (k+1)) i (by omega)
      omega
  obtain ⟨_,last⟩ := descend b le_rfl
  have h := (rigid (t b) (n-t b) 0 2 (by
    intro j _ hj
    have := last j (by omega)
    omega)).1
  rw [Nat.add_sub_of_le doneBy] at h
  have := parity n 0 hn
  have z : absoluteDifferenceRow n 0 = 0 ∨ absoluteDifferenceRow n 0 = 2 := by omega
  rcases z with e | e <;> simp [a362460, encodeHalf, a054978, e]

end OMA.R_oeis_a362460_R2
