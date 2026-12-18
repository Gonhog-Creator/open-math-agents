import OMAStatements.S_oeis_a374167

-- Credit: @Gonhog-Creator
-- Related witness criterion by @saphitv (LeftToSolve desk note 957395).
/-!
# A374167 via a simultaneous sieve on binary words

Sift the base evaluations for 2 through m against proper prime
divisors at most K, requiring genuine compositeness at m+1.
Let F(K) be the least base-m value left. The sieve never empties.
Use t = K!, q = 1 + (m+1)t and D = t * totient(q). Take ones at
zero and at 1 + jD for j = 1,...,t. The last evaluation is a
proper multiple of q. All earlier evaluations are 1 modulo
each prime up to K.

The outstanding estimate in H4 concerns growth across adjacent
dyadic scales. A missing m would force F(K) above K squared
for every K, so it would more than double infinitely often.
-/

namespace OMA.R_oeis_a374167_R1

open OMA.S_oeis_a374167

def H1 : Prop :=
  ∀ m K : ℕ, 2 ≤ m → ∃ t D : ℕ, 0 < t ∧ 0 < D ∧
    (m + 1)^D ≡ 1 [MOD 1 + (m+1)*t] ∧
    ∀ p : ℕ, p.Prime → p ≤ K → p ∣ t ∧
      ∀ b : ℕ, p ∣ b ∨ b^D ≡ 1 [MOD p]

def H2 : Prop :=
  ∀ t D : ℕ, 0 < t → 0 < D → ∃ w : List ℕ,
    (∀ x ∈ w, x < 2) ∧ (∀ h : w ≠ [], w.getLast h ≠ 0) ∧
    ∀ b : ℕ, 2 ≤ b → 1 + b*t < Nat.ofDigits b w ∧
      ∀ p : ℕ, (p ∣ b ∨ b^D ≡ 1 [MOD p]) →
        Nat.ofDigits b w ≡ 1 + b*t [MOD p]

def H3 : Prop :=
  ∀ f : ℕ → ℕ, (∃ K : ℕ, ∀ k ≥ K, f (2*k) ≤ 2*f k) →
    ∃ k : ℕ, 0 < k ∧ f k < k^2

def H4 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    let F := fun K : ℕ => sInf {y : ℕ | ∃ w : List ℕ,
      (∀ x ∈ w, x < 2) ∧ (∀ h : w ≠ [], w.getLast h ≠ 0) ∧
      y = Nat.ofDigits m w ∧ ¬ (Nat.ofDigits (m+1) w).Prime ∧
      ∀ b : ℕ, 2 ≤ b → b ≤ m → 2 ≤ Nat.ofDigits b w ∧
        ∀ p : ℕ, p.Prime → p ≤ K → p ∣ Nat.ofDigits b w → p = Nat.ofDigits b w}
    ∃ K : ℕ, ∀ k ≥ K, F (2*k) ≤ 2*F k

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a374167.main := by
  intro params words cross growth m hm
  let S := fun K : ℕ => {y : ℕ | ∃ w : List ℕ,
    (∀ x ∈ w, x < 2) ∧ (∀ h : w ≠ [], w.getLast h ≠ 0) ∧
    y = Nat.ofDigits m w ∧ ¬ (Nat.ofDigits (m+1) w).Prime ∧
    ∀ b : ℕ, 2 ≤ b → b ≤ m → 2 ≤ Nat.ofDigits b w ∧
      ∀ p : ℕ, p.Prime → p ≤ K → p ∣ Nat.ofDigits b w → p = Nat.ofDigits b w}
  obtain ⟨K, _, small⟩ := cross (fun k => sInf (S k)) (growth m hm)
  have feasible : (S K).Nonempty := by
    obtain ⟨t,D,ht,hD,hq,localTest⟩ := params m K hm
    obtain ⟨w,bits,last,ev⟩ := words t D ht hD
    refine ⟨Nat.ofDigits m w,w,bits,last,rfl,?_,?_⟩
    · obtain ⟨big,cong⟩ := ev (m+1) (by omega)
      have hd := (cong (1+(m+1)*t) (Or.inr hq)).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
      exact Nat.not_prime_of_dvd_of_ne (Nat.modEq_zero_iff_dvd.mp hd)
        (by have hpos : 0 < (m+1)*t := Nat.mul_pos (by omega) ht; omega) (ne_of_lt big)
    · intro b hb _
      obtain ⟨big,cong⟩ := ev b hb
      refine ⟨by omega, ?_⟩
      intro p hp hK hd
      obtain ⟨pt,pow⟩ := localTest p hp hK
      have hzero := (Nat.modEq_zero_iff_dvd.mpr pt).mul_left b
      have hone : Nat.ofDigits b w ≡ 1 [MOD p] :=
        (cong p (pow b)).trans (by simpa using hzero.add_left 1)
      exact (hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp
        (hone.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))).elim
  obtain ⟨w,bits,last,hval,stop,sift⟩ := Nat.sInf_mem feasible
  change sInf (S K) < K^2 at small
  rw [hval] at small
  have prime (b : ℕ) (hb : 2 ≤ b) (hbm : b ≤ m) : (Nat.ofDigits b w).Prime := by
    obtain ⟨lo,test⟩ := sift b hb hbm
    have hi := lt_of_le_of_lt (Nat.ofDigits_monotone w hbm) small
    by_contra bad
    have sq := Nat.minFac_sq_le_self (by omega) bad
    have lim : (Nat.ofDigits b w).minFac ≤ K := by
      by_contra! h
      have := Nat.pow_le_pow_left h.le 2
      omega
    rw [test _ (Nat.minFac_prime (by omega)) lim (Nat.minFac_dvd _)] at sq
    nlinarith
  obtain ⟨i,_,hi⟩ := Nat.exists_lt_card_nth_eq (prime 2 le_rfl hm)
  have evalEq (b : ℕ) : val (i+1) b = Nat.ofDigits b w := by
    simp only [val, Nat.add_sub_cancel, hi, Nat.digits_ofDigits 2 (by decide) w bits last]
  have least : IsLeast {b : ℕ | 2 ≤ b ∧ ¬ (val (i+1) b).Prime} (m+1) := by
    constructor
    · exact ⟨by omega, by rw [evalEq]; exact stop⟩
    · rintro b ⟨hb,fail⟩
      rw [evalEq] at fail
      by_contra! h
      exact fail (prime b hb (by omega))
  exact ⟨i+1, Nat.succ_pos _, by rw [a, least.csInf_eq, Nat.add_sub_cancel]⟩

end OMA.R_oeis_a374167_R1
