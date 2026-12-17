import OMAStatements.S_oeis_a337347

-- Credit: @Gonhog-Creator
/-!
# A fourth-root sieve for the prime corrections

Sieve the entire list of candidate sums by the primes up to the fourth
root of the last sum. Write S for the survivors and Omega for the number
of prime factors with multiplicity. Every survivor has one, two or three
factors. Hence the deficit 2 |S| - Omega(product S) counts prime entries
minus three-factor entries, with semiprimes cancelling exactly.

H4 asks for a strictly positive deficit on the tail of the actual orbit.
This sufficient condition is stronger than just finding a prime. At the
early state (3,5) the list [8,10,11] gives a tie despite containing 11.
H1 handles the opening segment directly.
-/

namespace OMA.R_oeis_a337347_R2

open OMA.S_oeis_a337347

def H1 : Prop := state 17 = some (11168887, 21510131)

def H2 : Prop :=
  ∀ b t : ℕ, 1 < t → t < (b+1)^4 → t.Coprime b.factorial →
    1 ≤ t.primeFactorsList.length ∧ t.primeFactorsList.length ≤ 3

def H3 : Prop :=
  ∀ s : List ℕ, (∀ t ∈ s, 1 ≤ t.primeFactorsList.length ∧ t.primeFactorsList.length ≤ 3) →
    s.prod.primeFactorsList.length + (s.filter Nat.Prime).length =
      2 * s.length + (s.filter fun t => decide (t.primeFactorsList.length = 3)).length

def H4 : Prop :=
  ∀ n x y : ℕ, 17 ≤ n → state n = some (x,y) →
    let b := Nat.sqrt (Nat.sqrt (x+y+(addends x).sum))
    let s := (candidates x y).filter fun t => decide (1 < t ∧ t.Coprime b.factorial)
    s.prod.primeFactorsList.length < 2 * s.length

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a337347.main := by
  intro start bound count deficit n
  have early (i : ℕ) (hi : i ≤ 17) : state i ≠ none := by
    intro e
    have dead (k : ℕ) : state (i+k) = none := by
      induction k with
      | zero => exact e
      | succ k ih => rw [← Nat.add_assoc, state, ih]; rfl
    have h := dead (17-i)
    rw [Nat.add_sub_of_le hi] at h
    unfold H1 at start
    have bad := h.symm.trans start
    cases bad
  have live : ∃ p, state n = some p := by
    induction n with
    | zero => exact ⟨(1,1), rfl⟩
    | succ i ih =>
      obtain ⟨⟨x,y⟩, hxy⟩ := ih
      by_cases hi : i < 17
      · cases e : state (i+1) with
        | none => exact (early _ hi e).elim
        | some p => exact ⟨p,rfl⟩
      let m := x+y+(addends x).sum
      let b := m.sqrt.sqrt
      let s := (candidates x y).filter fun t => decide (1 < t ∧ t.Coprime b.factorial)
      have upper : m < (b+1)^4 := by
        rw [show (b+1)^4 = ((b+1)*(b+1))*((b+1)*(b+1)) by ring]
        exact Nat.sqrt_lt.mp (Nat.sqrt_lt.mp (Nat.lt_succ_self b))
      have sizes (t : ℕ) (ht : t ∈ s) :
          1 ≤ t.primeFactorsList.length ∧ t.primeFactorsList.length ≤ 3 := by
        obtain ⟨hc,hg⟩ := List.mem_filter.mp ht
        obtain ⟨hl,hr⟩ := of_decide_eq_true hg
        apply bound b t hl _ hr
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
        apply lt_of_le_of_lt _ upper
        apply Nat.add_le_add_left
        have h := congrArg List.sum (List.take_append_drop j (addends x))
        rw [List.sum_append] at h
        omega
      have bal := count s sizes
      have gap : s.prod.primeFactorsList.length < 2*s.length :=
        deficit i x y (by omega) hxy
      have pos : 0 < (s.filter Nat.Prime).length := by omega
      obtain ⟨t,ht⟩ := List.length_pos_iff_exists_mem.mp pos
      obtain ⟨hs,hp⟩ := List.mem_filter.mp ht
      cases he : OMA.S_oeis_a337347.next x y with
      | none => exact (List.find?_eq_none.mp he t (List.mem_filter.mp hs).1 hp).elim
      | some z =>
        refine ⟨(y,z), ?_⟩
        simp only [state, hxy, Option.bind_some, he, Option.map_some]
  obtain ⟨p,hp⟩ := live
  exact ⟨p.2, by simp [a,hp]⟩

end OMA.R_oeis_a337347_R2
