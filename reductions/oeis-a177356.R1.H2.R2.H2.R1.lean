import OMAReductions.R_oeis_a177356_R1_H2_R2

-- Credit: @Gonhog-Creator
/-!
A finite repetition obstruction for the running modulus recurrence.

Write q_i for the quotient discarded in going from x_i to x_(i+1).
Dearden and Metzger, Running Modulus Recursions (2010), Theorem 2,
use eventual periodicity of these digits. Here a single finite block
of length 2p+L and period p suffices if b^L > 2(n+2p+L).

H1 amplifies the second difference of stride p until its initial
value is forced to vanish. H2 traps the first differences strictly
between zero and p for a nonzero start. H3 uses the p positions and
only p-1 possible differences to shorten the period. These steps
are independent of the cutoff on b. H4, existence of the block, is open.
-/

namespace OMA.R_oeis_a177356_R1_H2_R2_H2_R1

open OMA.S_oeis_a177356

def H1 : Prop :=
  ∀ (b n p L : ℕ) (x q : ℕ → ℕ),
    (∀ i, x i < n+i) →
    (∀ i, x (i+1) + (n+i+1)*q i = b*x i) →
    (∀ i < p+L, q (i+p) = q i) →
    2*(n+2*p+L) < b^L →
    x (p+p) + x 0 = 2*x p

def H2 : Prop :=
  ∀ (b n p : ℕ) (x q : ℕ → ℕ), 2 ≤ b → 0 < p → 0 < x 0 →
    (∀ i, x i < n+i) → (∀ i, q i < b) →
    (∀ i, x (i+1) + (n+i+1)*q i = b*x i) →
    (∀ i < p, q (i+p) = q i) →
    x (p+p) + x 0 = 2*x p →
    ∀ i < p, x i < x (i+p) ∧ x (i+p) < x i + p

def H3 : Prop :=
  ∀ (b p L : ℕ) (d q : ℕ → ℕ), 0 < p → d p = d 0 →
    (∀ i < p, 0 < d i ∧ d i < p) →
    (∀ i < p, d (i+1) + p*q i = b*d i) →
    (∀ i < p+L, q (i+p) = q i) →
    ∃ h, 0 < h ∧ h < p ∧ ∀ i < h+L, q (i+h) = q i

def H4 : Prop :=
  ∀ b n s : ℕ, 257 ≤ b → b ≤ n → 0 < s → s ≤ n →
    ∃ r p L : ℕ, 0 < r ∧ 0 < p ∧ 2*(n+r+2*p+L) < b^L ∧
      ∀ i < p+L,
        (b * rumorSeq b n s (r+(i+p))) / (n+r+(i+p)+1) =
        (b * rumorSeq b n s (r+i)) / (n+r+i+1)

lemma block (amp : H1) (trap : H2) (shorten : H3)
    (b n L : ℕ) (x q : ℕ → ℕ) (hb : 2 ≤ b)
    (bound : ∀ i, x i < n+i) (digit : ∀ i, q i < b)
    (step : ∀ i, x (i+1) + (n+i+1)*q i = b*x i)
    (p : ℕ) (hp : 0 < p) (size : 2*(n+2*p+L) < b^L)
    (rep : ∀ i < p+L, q (i+p) = q i) : x 0 = 0 := by
  by_contra nz
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have eq := amp b n p L x q bound step rep size
    have tight := trap b n p x q hb hp (by omega) bound digit step
      (fun i hi => rep i (by omega)) eq
    let d := fun i => x (i+p) - x i
    have cycle : d p = d 0 := by unfold d; rw [zero_add]; omega
    have inside : ∀ i < p, 0 < d i ∧ d i < p := by
      intro i hi
      have := tight i hi
      unfold d
      omega
    have sub : ∀ i ≤ p, x (i+p) = d i + x i := by
      intro i hi
      rcases hi.eq_or_lt with rfl | lt
      · have h := tight 0 hp
        rw [zero_add] at h
        unfold d
        omega
      · exact (Nat.sub_add_cancel (tight i lt).1.le).symm
    have trans : ∀ i < p, d (i+1) + p*q i = b*d i := by
      intro i hi
      have v := step (i+p)
      rw [show i+p+1 = i+1+p by omega, sub _ hi, sub i hi.le, rep i (by omega)] at v
      linarith only [v, step i]
    obtain ⟨h, pos, lt, small⟩ := shorten b p L d q hp cycle inside trans rep
    exact ih h lt pos (by omega) small

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a177356_R1_H2_R2.H2 := by
  intro amp trap shorten find b n s hb hn hs hsn
  obtain ⟨r, p, L, hr, hp, size, rep⟩ := find b n s hb hn hs hsn
  let x := fun i => rumorSeq b n s (r+i)
  let q := fun i => b*x i / (n+r+i+1)
  have bound : ∀ i, x i < n+r+i := by
    intro i
    unfold x
    obtain ⟨k, hk⟩ : ∃ k, r+i=k+1 := ⟨r+i-1, by omega⟩
    rw [hk, rumorSeq, show n+r+i = k+1+n by omega]
    exact Nat.mod_lt _ (by omega)
  have digit : ∀ i, q i < b := by
    intro i
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < n+r+i+1)).mpr
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_lt (bound i)) (by omega)
  have step : ∀ i, x (i+1) + (n+r+i+1)*q i = b*x i := by
    intro i
    change b * x i % (r+i+1+n) + (n+r+i+1)*q i = b*x i
    rw [show r+i+1+n = n+r+i+1 by omega]
    exact Nat.mod_add_div _ _
  exact ⟨r, block amp trap shorten b (n+r) L x q (by omega) bound digit step p hp size rep⟩

end OMA.R_oeis_a177356_R1_H2_R2_H2_R1
