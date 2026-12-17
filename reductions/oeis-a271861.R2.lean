import OMAStatements.S_oeis_a271861

-- Credit: @Gonhog-Creator
-- Related desk notes by @thehalvo on the first moment (#603330)
-- and the triangular boundary (#602726, #607529).
/-!
# A quadratic test for the successive reversals

At the end of row r, the first N = r(r+1)/2 + 1 entries are frozen
and lie in [1,U] for U = N + 2r. Give each label x weight (U-x)^2.
A missing label below U/4 costs more than U^2/2 in lost weight.
Consequently one aggregate inequality at this checkpoint certifies
every label through U/4, without tracking individual trajectories.

H4 asks for this inequality at arbitrarily large rows. The quadratic
weight allows many omissions close to U. For instance, 2r omissions
within a fixed multiple of r of U cost only order r^3, whereas the
budget is of order r^4.
-/

namespace OMA.R_oeis_a271861_R2

open OMA.S_oeis_a271861 Finset

def H1 : Prop :=
  Function.Injective term ∧ ∀ i, 0 < term i

def H2 : Prop :=
  ∀ r i : ℕ, i ≤ r*(r+1)/2 → term i ≤ r*(r+1)/2 + 1 + 2*r

/-- A quantitative prefix coverage lemma for arbitrary injections. -/
def H3 : Prop :=
  ∀ (f : ℕ → ℕ) (N U : ℕ), Function.Injective f →
    (∀ i < N, 0 < f i ∧ f i ≤ U) →
    2 * (∑ x ∈ (range (U+1)).erase 0, (U-x)^2) ≤
      U^2 + 2 * (∑ i ∈ range N, (U-f i)^2) →
    ∀ m : ℕ, 0 < m → 4*m ≤ U → ∃ i < N, f i = m

/-- Only the quadratic sums of the frozen output and the full interval occur. -/
def H4 : Prop :=
  ∀ R : ℕ, ∃ r ≥ R,
    let N := r*(r+1)/2 + 1
    let U := N + 2*r
    2 * (∑ x ∈ (range (U+1)).erase 0, (U-x)^2) ≤
      U^2 + 2 * (∑ i ∈ range N, (U-term i)^2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a271861.main := by
  rintro ⟨inj,pos⟩ bound cover moments
  refine ⟨inj, Set.ext fun m => ?_⟩
  constructor
  · rintro ⟨i,rfl⟩
    exact pos i
  · intro hm
    obtain ⟨r,hr,weight⟩ := moments (2*m)
    obtain ⟨i,_,e⟩ := cover term (r*(r+1)/2+1) (r*(r+1)/2+1+2*r) inj
      (fun j hj => ⟨pos j, bound r j (by omega)⟩) weight m hm (by omega)
    exact ⟨i,e⟩

end OMA.R_oeis_a271861_R2
