import OMAReductions.R_oeis_a376942_R1

-- Credit: @Gonhog-Creator
open OMA.S_oeis_a376942

/- Carry the numerator and denominator without reducing the fraction.
   Only the portion up to the first zero is needed. -/
private def rowPair (n k : ℕ) : ℕ × ℕ :=
  (List.range k).foldl (fun z i =>
    let v := (n+i)*z.1
    let a := (z.2+v-1)/v
    (v*a-z.2, z.2*((n+i)*a))) (1,1)

private theorem ceil_step (v q : ℕ) (hv : 0 < v) (hq : 0 < q) :
    let a := (q+v-1)/v
    0 < a ∧ q ≤ v*a ∧ ⌈(q : ℚ) / v⌉₊ = a := by
  intro a
  have h1 : v*a ≤ q+v-1 := Nat.mul_div_le _ _
  have h2 : q+v-1 < v*(a+1) := Nat.lt_mul_div_succ _ hv
  rw [Nat.mul_add, Nat.mul_one] at h2
  have ha : 0 < a := Nat.div_pos (by omega) hv
  refine ⟨ha, by omega, (Nat.ceil_eq_iff ha.ne').mpr ⟨?_, ?_⟩⟩
  · apply (lt_div_iff₀ (by positivity : (0 : ℚ) < v)).mpr
    rw [← Nat.cast_mul, Nat.cast_lt, Nat.mul_comm, Nat.mul_sub, Nat.mul_one]
    omega
  · apply (div_le_iff₀ (by positivity : (0 : ℚ) < v)).mpr
    rw [← Nat.cast_mul, Nat.cast_le, Nat.mul_comm]
    omega

private theorem accurate (n : ℕ) (hn : 1 ≤ n) (k : ℕ)
    (live : ∀ i ≤ k, rem n i ≠ 0) :
    0 < (rowPair n k).1 ∧ 0 < (rowPair n k).2 ∧
      rem n k = ((rowPair n k).1 : ℚ) / (rowPair n k).2 := by
  induction k with
  | zero => simp [rowPair, rem]
  | succ k ih =>
    obtain ⟨hp,hq,he⟩ := ih (fun i hi => live i (by omega))
    let p := (rowPair n k).1
    let q := (rowPair n k).2
    let m := n+k
    let v := m*p
    let a := (q+v-1)/v
    have hm : 0 < m := by unfold m; omega
    have hv : 0 < v := Nat.mul_pos hm hp
    obtain ⟨ha,hl,hc⟩ := ceil_step v q hv hq
    have hq' : 0 < q := hq
    have ha' : 0 < a := ha
    have step : rowPair n (k+1) = (v*a-q, q*(m*a)) := by
      unfold rowPair
      rw [List.range_succ, List.foldl_append]
      rfl
    have eq : rem n (k+1) = ((v*a-q : ℕ) : ℚ) / ((q*(m*a) : ℕ) : ℚ) := by
      rw [rem,he,← Nat.cast_add]
      change (p : ℚ) / q - 1 / ((m : ℚ) * (⌈1 / ((m : ℚ) * ((p : ℚ)/q))⌉₊ : ℚ)) = _
      have inv : 1 / ((m : ℚ) * ((p : ℚ)/q)) = (q : ℚ) / v := by
        rw [← mul_div_assoc, ← Nat.cast_mul]
        change 1 / ((v : ℚ) / q) = _
        rw [one_div, inv_div]
      rw [inv,hc,Nat.cast_sub hl]
      change (p : ℚ) / q - 1 / ((m : ℚ) * a) =
        (((m*p*a : ℕ) : ℚ) - q) / ((q*(m*a) : ℕ) : ℚ)
      simp only [Nat.cast_mul]
      field_simp
    rw [step]
    refine ⟨?_, Nat.mul_pos hq' (Nat.mul_pos hm ha'), eq⟩
    change 0 < v*a-q
    by_contra h
    apply live (k+1) le_rfl
    rw [eq, show v*a-q = 0 by omega, Nat.cast_zero, zero_div]

private def modPair (n r k : ℕ) : ℕ × (ℕ → ℕ) :=
  (List.range k).foldl (fun z i =>
    if z.1 = 0 then z else
    let v := (n+(r+i))*z.1
    let s := z.2 v
    let u := v*((s+v-1)/v)-s
    (u, fun c =>
      let q := z.2 (v*c)
      (q*((n+(r+i))*((q+v-1)/v)))%c)) ((rowPair n r).1,fun c => (rowPair n r).2%c)

/- The ceiling quotient at q = s+v*t is exactly t more than at s.
   Thus the new numerator needs only q modulo v, and the denominator
   modulo c needs only q modulo v*c. -/
private theorem split_ceil (s v t : ℕ) (hv : 0 < v) :
    (s+v*t+v-1)/v = (s+v-1)/v+t := by
  rw [show s+v*t+v-1 = s+v-1+v*t by omega, Nat.add_mul_div_left _ _ hv]

private theorem mod_num (q v : ℕ) (hv : 0 < v) :
    v*((q%v+v-1)/v)-q%v = v*((q+v-1)/v)-q := by
  generalize hs : q % v = s
  have h : q = s+v*(q/v) := by rw [← hs, Nat.mod_add_div]
  conv => rhs; rw [h, split_ceil _ _ _ hv, Nat.mul_add]
  omega

private theorem mod_den (q v m c : ℕ) (hv : 0 < v) :
    (q%(v*c)*(m*((q%(v*c)+v-1)/v)))%c = (q*(m*((q+v-1)/v)))%c := by
  generalize hs : q % (v*c) = s
  have h : q = s+v*(c*(q/(v*c))) := by rw [← hs, ← Nat.mul_assoc, Nat.mod_add_div]
  have changeQ : (q+v-1)/v = (s+v-1)/v+c*(q/(v*c)) := by
    conv => lhs; rw [h, split_ceil _ _ _ hv]
  rw [changeQ, Nat.mul_add m, Nat.mul_add q, ← Nat.mul_assoc m c,
    Nat.mul_comm m c, Nat.mul_assoc c, ← Nat.mul_assoc q c, Nat.mul_comm q c,
    Nat.mul_assoc c, Nat.add_mul_mod_self_left]
  rw [Nat.mul_mod s, Nat.mul_mod q, ← hs, Nat.mod_mul_left_mod]

private theorem faithful (n r k : ℕ) (hn : 1 ≤ n)
    (live : ∀ i ≤ r+k, rem n i ≠ 0) :
    (modPair n r k).1 = (rowPair n (r+k)).1 ∧
    ∀ c, (modPair n r k).2 c = (rowPair n (r+k)).2 % c := by
  induction k with
  | zero => exact ⟨rfl,fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨hp,hq⟩ := ih (fun i hi => live i (by omega))
    have pos := (accurate n hn (r+k) (fun i hi => live i (by omega))).1
    let v := (n+(r+k))*(rowPair n (r+k)).1
    have hv : 0 < v := Nat.mul_pos (by omega) pos
    rw [show r+(k+1) = (r+k)+1 by omega]
    simp only [modPair, rowPair, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at hp hq pos ⊢
    rw [hp, if_neg pos.ne']
    constructor
    · rw [hq]
      exact mod_num _ _ hv
    · intro c
      simp only [hq]
      exact mod_den _ _ _ _ hv

/- The switch at floor(1.7*n) is solely a computational choice. The
   preceding theorem permits any split of the observation interval. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem rows_1_10 (n : ℕ) (hn : 1 ≤ n) (hb : n ≤ 10) :
    (modPair n (17*n/10) (3*n-17*n/10)).1 = 0 := by
  interval_cases n <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem rows_11_20 (n : ℕ) (hn : 11 ≤ n) (hb : n ≤ 20) :
    (modPair n (17*n/10) (3*n-17*n/10)).1 = 0 := by
  interval_cases n <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem rows_21_30 (n : ℕ) (hn : 21 ≤ n) (hb : n ≤ 30) :
    (modPair n (17*n/10) (3*n-17*n/10)).1 = 0 := by
  interval_cases n <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem rows_31_40 (n : ℕ) (hn : 31 ≤ n) (hb : n ≤ 40) :
    (modPair n (17*n/10) (3*n-17*n/10)).1 = 0 := by
  interval_cases n <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem rows_41_50 (n : ℕ) (hn : 41 ≤ n) (hb : n ≤ 50) :
    (modPair n (17*n/10) (3*n-17*n/10)).1 = 0 := by
  interval_cases n <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem rows_51_60 (n : ℕ) (hn : 51 ≤ n) (hb : n ≤ 60) :
    (modPair n (17*n/10) (3*n-17*n/10)).1 = 0 := by
  interval_cases n <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem rows_61_70 (n : ℕ) (hn : 61 ≤ n) (hb : n ≤ 70) :
    (modPair n (17*n/10) (3*n-17*n/10)).1 = 0 := by
  interval_cases n <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem rows_71_80 (n : ℕ) (hn : 71 ≤ n) (hb : n ≤ 80) :
    (modPair n (17*n/10) (3*n-17*n/10)).1 = 0 := by
  interval_cases n <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem rows_81_90 (n : ℕ) (hn : 81 ≤ n) (hb : n ≤ 90) :
    (modPair n (17*n/10) (3*n-17*n/10)).1 = 0 := by
  interval_cases n <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem rows_91_100 (n : ℕ) (hn : 91 ≤ n) (hb : n ≤ 100) :
    (modPair n (17*n/10) (3*n-17*n/10)).1 = 0 := by
  interval_cases n <;> decide

theorem OMA.solution : OMA.R_oeis_a376942_R1.H1 := by
  intro n hn hb
  by_contra no
  let r := 17*n/10
  let k := 3*n-r
  have live : ∀ i ≤ r+k, rem n i ≠ 0 := by
    intro i hi e
    exact no ⟨i, by unfold k r at hi; omega, e⟩
  have eq := (faithful n r k hn live).1
  apply (accurate n hn (r+k) live).1.ne'
  rw [← eq]
  unfold k r
  by_cases h10 : n ≤ 10
  · exact rows_1_10 n (by omega) h10
  by_cases h20 : n ≤ 20
  · exact rows_11_20 n (by omega) h20
  by_cases h30 : n ≤ 30
  · exact rows_21_30 n (by omega) h30
  by_cases h40 : n ≤ 40
  · exact rows_31_40 n (by omega) h40
  by_cases h50 : n ≤ 50
  · exact rows_41_50 n (by omega) h50
  by_cases h60 : n ≤ 60
  · exact rows_51_60 n (by omega) h60
  by_cases h70 : n ≤ 70
  · exact rows_61_70 n (by omega) h70
  by_cases h80 : n ≤ 80
  · exact rows_71_80 n (by omega) h80
  by_cases h90 : n ≤ 90
  · exact rows_81_90 n (by omega) h90
  exact rows_91_100 n (by omega) hb
