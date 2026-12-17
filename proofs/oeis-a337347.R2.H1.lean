import OMAReductions.R_oeis_a337347_R2

-- Credit: @Gonhog-Creator

open OMA.S_oeis_a337347

namespace CorrectionCheck

def clearFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, k => if n < k*k then true else
    decide (n % k ≠ 0) && clearFrom n fuel (k+1)

def test (n : ℕ) : Bool := decide (2 ≤ n) && clearFrom n n 2

lemma spec (n f k : ℕ) (big : n < k+f) :
    clearFrom n f k = true ↔ ∀ d, k ≤ d → d ≤ n.sqrt → ¬ d ∣ n := by
  induction f generalizing k with
  | zero =>
    have := Nat.sqrt_le_self n
    simp only [clearFrom, true_iff]
    intro d h hd
    omega
  | succ f ih =>
    rw [clearFrom]
    split
    next h =>
      simp only [true_iff]
      intro d h1 h2
      exact (Nat.not_le_of_lt h ((Nat.mul_le_mul h1 h1).trans (Nat.le_sqrt.mp h2))).elim
    next h =>
      rw [Bool.and_eq_true, decide_eq_true_eq, ih (k+1) (by omega)]
      constructor
      · rintro ⟨hk,hs⟩ d h1 h2
        rcases eq_or_lt_of_le h1 with rfl | lt
        · exact fun hd => hk (Nat.dvd_iff_mod_eq_zero.mp hd)
        · exact hs d lt h2
      · intro hd
        exact ⟨fun e => hd k le_rfl (Nat.le_sqrt.mpr (by omega))
          (Nat.dvd_iff_mod_eq_zero.mpr e), fun d l => hd d (by omega)⟩

lemma correct : (fun n => decide (Nat.Prime n)) = test := by
  funext n
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.prime_def_le_sqrt, test,
    Bool.and_eq_true, decide_eq_true_eq, spec n n 2 (by omega)]


/-- Only inspect a short window at the high end of the prime list.
An exhausted window gives no conclusion about the full step. -/
def window (x : ℕ) : List ℕ :=
  if x ≤ 256 then (1 :: (List.range (x+1)).filter test).reverse.drop 1
  else ((List.range' (x-256) 257).filter test).reverse.drop 1

lemma window_prefix (x : ℕ) : List.IsPrefix (window x) (addends x) := by
  unfold addends primeList Nat.primeCounting Nat.primeCounting' Nat.count
  rw [List.countP_eq_length_filter, correct, List.reverse_take, List.length_cons,
    Nat.add_sub_cancel_left]
  unfold window
  split
  · exact List.prefix_refl _
  next hx =>
    apply List.IsPrefix.drop
    rw [show x+1 = (x-256)+257 by omega, List.range_add, ← List.range'_eq_map_range,
        List.filter_append, List.reverse_cons, List.reverse_append, List.append_assoc]
    exact ⟨_,rfl⟩

def sums (x y : ℕ) (ds : List ℕ) :=
  (List.range (ds.length+1)).map fun j => x+y+(ds.take j).sum

lemma extend (x y : ℕ) {ds es : List ℕ} (h : List.IsPrefix ds es) :
    List.IsPrefix (sums x y ds) (sums x y es) := by
  obtain ⟨tail,rfl⟩ := h
  unfold sums
  have sub : List.IsPrefix (List.range (ds.length+1)) (List.range ((ds ++ tail).length+1)) := by
    rw [List.length_append, Nat.add_right_comm ds.length tail.length 1,
      List.range_add (n := ds.length+1) (m := tail.length)]
    exact ⟨_,rfl⟩
  have eq : (List.range (ds.length+1)).map (fun j => x+y+(ds.take j).sum) =
      (List.range (ds.length+1)).map (fun j => x+y+((ds ++ tail).take j).sum) := by
    apply List.map_congr_left
    intro j hj
    have le : j ≤ ds.length := Nat.le_of_lt_succ (List.mem_range.mp hj)
    rw [List.take_append_of_le_length le]
  rw [eq]
  exact sub.map _

def step (x y : ℕ) : Option ℕ := (sums x y (window x)).find? test

lemma sound (x y z : ℕ) (h : step x y = some z) :
    OMA.S_oeis_a337347.next x y = some z := by
  unfold OMA.S_oeis_a337347.next
  rw [correct]
  exact (extend x y (window_prefix x)).find?_eq_some h

def run : ℕ → Option (ℕ × ℕ)
  | 0 => some (1,1)
  | i+1 => (run i).bind fun p => (step p.1 p.2).map fun z => (p.2,z)

lemma run_sound (i : ℕ) (p : ℕ × ℕ) (h : run i = some p) : state i = some p := by
  induction i generalizing p with
  | zero => exact h
  | succ i ih =>
    rw [run] at h
    cases e : run i with
    | none => simp [e] at h
    | some q =>
      rw [state, ih q e]
      rw [e] at h
      cases a : step q.1 q.2 with
      | none => simp [a] at h
      | some z =>
        simp only [Option.bind_some, a] at h
        simp only [Option.bind_some, sound _ _ _ a]
        exact h

end CorrectionCheck

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a337347_R2.H1 := by
  unfold OMA.R_oeis_a337347_R2.H1
  apply CorrectionCheck.run_sound
  decide +kernel
