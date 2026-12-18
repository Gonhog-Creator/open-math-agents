import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1

private lemma tangentBound (z : ℂ) (c : ℝ) (hc : 0 < c) :
    ‖z‖ ≤ (z.re^2 + z.im^2 + c^2)/(2*c) := by
  apply (le_div_iff₀ (by positivity : 0 < 2*c)).2
  have h : ‖z‖^2 = z.re^2 + z.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  nlinarith [sq_nonneg (‖z‖-c)]

-- The cleared gap on the unit square. Each term on the right is nonnegative.
set_option maxHeartbeats 4000000 in
private lemma rectangleGap (x y : ℝ) (hx : 0 ≤ x) (hx' : 0 ≤ 1-x)
    (hy : 0 ≤ y) (hy' : 0 ≤ 1-y) :
    0 ≤ (17979107397486900150272
      - 8040321390831206400000 * y
      + 22743058817389363200 * y^2
      + 16534889689797836800 * y^3
      - 1150517941232140800 * y^4
      - 163693683834278400 * y^5
      - 4904804922881425 * y^6
      - 18314939596800000000000 * x
      + 5840418627869736960000 * x * y
      - 4471420800000000000 * x * y^3
      + 1425883454069760000 * x * y^4
      + 21172321805244825600000 * x^2
      - 10545884793224154316800 * x^2 * y
      - 2087171874113445888000 * x^2 * y^2
      - 44450087532648652800 * x^2 * y^3
      - 1964324206011340800 * x^2 * y^4
      - 117715318149154200 * x^2 * y^5
      - 7787224837159649280000 * x^3
      + 17885683200000000000 * x^3 * y^2
      + 15209423510077440000 * x^3 * y^3
      + 363888941078229811200 * x^4
      + 6888582839486349312000 * x^4 * y
      - 318784126141760716800 * x^4 * y^2
      - 5238197882696908800 * x^4 * y^3
      - 1177153181491542000 * x^4 * y^4
      + 128776919040000000000 * x^5 * y
      + 45628270530232320000 * x^5 * y^2
      - 3005039149436973875200 * x^6
      - 711201400522378444800 * x^6 * y
      + 20952791530787635200 * x^6 * y^2
      - 6278150301288224000 * x^6 * y^3
      - 57234186240000000000 * x^7
      - 294532592955428044800 * x^8
      + 125716749184725811200 * x^8 * y
      - 18834450903864672000 * x^8 * y^2
      - 121675388080619520000 * x^9
      + 167622332246301081600 * x^10
      - 30135121446183475200 * x^10 * y
      - 20090080964122316800 * x^12) := by
  calc
    _ ≤ 1388730457897361007847 +
      6825492891547871884850 * (1-y) +
      18277987767120459375 * (1-y)^2 +
      1178272523749093596400 * (1-x) * (1-y) +
      8568333536525453201800 * (1-x)^2 +
      4465071050268903825 * y^2 * (1-y) +
      1319116429989300625 * y^3 * (1-y) +
      19680844310077440000 * (1-x) * y^3 +
      168598488757159825 * y^4 * (1-y) +
      4904804922881425 * y^5 * (1-y) +
      1394840182017293107200 * x * y * (1-y) +
      3267305922103350256400 * x * (1-x)^2 * y +
      1394840182017293107200 * x * (1-x)^2 * y^2 +
      15209423510077440000 * x * (1-x)^2 * y^3 +
      113571313888290000 * x * (1-x) * y^4 +
      1312312140181470000 * x * (1-x)^2 * y^4 +
      1849703307207110254200 * x^2 * (1-y) +
      6130899880140837652000 * x^2 * (1-x) +
      2161569641810343549800 * x^2 * (1-x) * (1-y) +
      2461815439561080942200 * x^2 * (1-x)^2 +
      14031240512493772800 * x^2 * y^2 * (1-y) +
      688477249408646553600 * x^2 * (1-x)^2 * y^2 +
      117715318149154200 * x^2 * y^4 * (1-y) +
      656156070090735000 * x^2 * (1-x)^2 * y^4 +
      5428875563913693806200 * x^3 * (1-x) * (1-y) +
      3330949065430842675200 * x^4 * (1-x) +
      968704612154454136200 * x^4 * y * (1-y) +
      445374392887969049600 * x^4 * (1-x) * y +
      45628270530232320000 * x^4 * (1-x) * y * (1-y) +
      7071507134279185800 * x^4 * y^2 * (1-y) +
      1833309251582277000 * x^4 * y^3 * (1-y) +
      3330949065430842675200 * x^5 * (1-x) +
      619779582458201369600 * x^5 * (1-x) * y +
      234488097929691724800 * x^6 * (1-x) +
      91421818064177075200 * x^6 * (1-x) * (1-y) +
      6278150301288224000 * x^6 * y^2 * (1-y) +
      14674641229499411200 * x^6 * (1-x) * y^2 +
      3864797205953715200 * x^7 * (1-x) +
      91421818064177075200 * x^7 * (1-x) * (1-y) +
      173389114483738009600 * x^7 * (1-x)^2 +
      14674641229499411200 * x^7 * (1-x) * y^2 +
      147532251282178764800 * x^8 * (1-x)^2 +
      4159809674365260800 * x^8 * y * (1-y) +
      30135121446183475200 * x^8 * (1-x) * y +
      30135121446183475200 * x^9 * (1-x) * y +
      20090080964122316800 * x^10 * (1-x) +
      20090080964122316800 * x^11 * (1-x) := by positivity
    _ = _ := by ring

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro t _ hlo hhi hlo' hhi'
  refine ⟨263/250, 0, 0, by norm_num, ?_, ?_⟩
  · norm_num [Finset.sum_range_succ]
  norm_num [Finset.sum_range_succ]
  -- Bound each norm by a quadratic at a positive rational contact value.
  have h1 := tangentBound (6 * (1 - t) - (1 - t ^ 6)) (81/10) (by norm_num)
  have h2 := tangentBound (6 * (1 - t ^ 2) - 2 * (1 - t ^ 6)) (16/5) (by norm_num)
  have h3 := tangentBound (6 * (1 - t ^ 3) - 3 * (1 - t ^ 6)) (33/10) (by norm_num)
  have h4 := tangentBound (6 * (1 - t ^ 4) - 4 * (1 - t ^ 6)) (21/10) (by norm_num)
  refine le_trans (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by norm_num))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by norm_num)))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) (by norm_num)))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num)) (by norm_num))) ?_
  -- Normalize the rectangle, then clear the common positive denominator.
  have hg := rectangleGap (-2*t.re) (16*t.im^2) (by linarith) (by linarith)
    (by positivity) (by nlinarith [show t.im ≤ 1/4 by linarith, show 0 ≤ t.im by linarith])
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 16349921280000000000000)
  convert hg using 1
  all_goals try rfl
  norm_num [show t^6 = t^5*t by ring, show t^5 = t^4*t by ring,
    show t^4 = t^3*t by ring, show t^3 = t^2*t by ring, show t^2 = t*t by ring,
    Complex.mul_re, Complex.mul_im]
  ring
