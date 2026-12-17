import OMAReductions.R_oeis_a362460_R2

-- Credit: @Gonhog-Creator

open OMA.S_oeis_a362460

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a362460_R2.H3 := by
  have h : ∀ i : Fin 512, a362460 (i.val+1) = 0 ∨ a362460 (i.val+1) = 1 := by
    decide +kernel
  intro n hn le
  obtain _ | i := n
  · omega
  exact h ⟨i, by omega⟩
