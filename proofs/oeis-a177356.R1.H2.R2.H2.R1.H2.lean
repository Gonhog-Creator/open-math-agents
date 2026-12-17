import OMAReductions.R_oeis_a177356_R1_H2_R2_H2_R1

-- Credit: @Gonhog-Creator
namespace OMA.RumorSlopes

-- A cyclic list with one-sided expansion is either strictly positive
-- throughout or identically zero. Apply this to both D and p-D.
lemma barrier (p b : ℕ) (hp : 0 < p) (hb : 2 ≤ b) (D : ℕ → ℤ)
    (cycle : D p = D 0) (step : ∀ i < p, D (i+1) ≤ (b : ℤ) * D i)
    (i : ℕ) (hi : i < p) (low : D i ≤ 0) : ∀ j ≤ p, D j = 0 := by
  have falls (s : ℕ) (hs : D s ≤ 0) (t : ℕ) (hst : s ≤ t) (ht : t ≤ p) : D t ≤ D s := by
    induction t, hst using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      have a := ih (by omega)
      have h := mul_le_mul_of_nonpos_right (show (1:ℤ) ≤ b by omega) (a.trans hs)
      linarith only [step k ht, a, h]
  have z : D 0 ≤ 0 := by
    rw [← cycle]
    exact (falls i low p hi.le le_rfl).trans low
  have hz : D 0 = 0 := by
    have a := falls 0 z 1 (by omega) hp
    have c := falls 1 (a.trans z) p hp le_rfl
    have e := mul_le_mul_of_nonpos_right (show (2:ℤ) ≤ b by omega) z
    linarith only [cycle, step 0 hp, c, e, z]
  intro j hj
  have a := falls 0 z j (by omega) hj
  have c := falls j (a.trans z) p hj le_rfl
  omega

end OMA.RumorSlopes

open OMA.RumorSlopes

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_oeis_a177356_R1_H2_R2_H2_R1.H2 := by
  intro b n p x q hb hp hx bound digit step rep eq
  let D := fun i => (x (i+p) : ℤ) - x i
  have cycle : D p = D 0 := by unfold D; rw [zero_add]; omega
  have law (i : ℕ) (hi : i < p) : D (i+1) + (p : ℤ) * q i = (b : ℤ) * D i := by
    have h := step (i+p)
    rw [rep i hi, show i+p+1 = i+1+p by omega] at h
    have a := congrArg (fun t : ℕ => (t : ℤ)) h
    have c := congrArg (fun t : ℕ => (t : ℤ)) (step i)
    push_cast at a c
    unfold D
    linarith only [a, c]
  intro i hi
  constructor
  · by_contra bad
    have zero := barrier p b hp hb D cycle (fun j hj => by
      have u : 0 ≤ (p : ℤ) * q j := mul_nonneg (by omega) (by omega)
      linarith only [law j hj, u]) i hi (by unfold D; omega)
    have grow (j : ℕ) (hj : j ≤ p) : x 0 + j ≤ x j := by
      induction j with
      | zero => omega
      | succ j ih =>
        have a := ih (by omega)
        have u := law j hj
        rw [zero j (by omega), zero (j+1) hj, mul_zero, zero_add] at u
        have qz : q j = 0 := by
          rcases mul_eq_zero.mp u with h | h <;> omega
        have r := step j
        rw [qz, mul_zero, add_zero] at r
        have := Nat.mul_le_mul_right (x j) hb
        omega
    have z := zero 0 (by omega)
    unfold D at z
    rw [zero_add] at z
    have := grow p le_rfl
    omega
  · by_contra bad
    let E := fun j => (p : ℤ) - D j
    have cap (j : ℕ) (hj : j < p) : E (j+1) ≤ (b : ℤ)*E j := by
      have a := digit j
      have c := mul_le_mul_of_nonneg_left (show (q j : ℤ)+1 ≤ b by omega)
        (show (0:ℤ) ≤ p by omega)
      unfold E
      linarith only [c, law j hj]
    have full := barrier p b hp hb E (by unfold E; rw [cycle]) cap i hi
      (by unfold E D; omega)
    have shrink (j : ℕ) (hj : j ≤ p) : x j ≤ x 0 := by
      induction j with
      | zero => omega
      | succ j ih =>
        have a := ih (by omega)
        have dj : D j = p := by have := full j (by omega); unfold E at this; omega
        have dn : D (j+1) = p := by have := full (j+1) hj; unfold E at this; omega
        have u := law j hj
        rw [dj, dn] at u
        have qmax : q j + 1 = b := by
          have c : (p : ℤ)*((q j : ℤ)+1) = (p : ℤ)*b := by linarith only [u]
          have := mul_left_cancel₀ (show (p : ℤ) ≠ 0 by omega) c
          omega
        have c := Nat.mul_le_mul_right (q j) (show x j ≤ n+j+1 by have := bound j; omega)
        have v := step j
        rw [← qmax] at v
        linarith only [a, c, v]
    have z := full 0 (by omega)
    unfold E D at z
    rw [zero_add] at z
    have := shrink p le_rfl
    omega
