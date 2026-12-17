import OMAReductions.R_oeis_a271861_R2

-- Credit: @Gonhog-Creator

open Finset

theorem OMA.solution : OMA.R_oeis_a271861_R2.H3 := by
  intro f N U inj inside budget m hm low
  by_contra omitted
  have absent : m ∉ (range N).image f := by
    intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    exact omitted ⟨i,mem_range.mp hi,e⟩
  have sub : insert m ((range N).image f) ⊆ (range (U+1)).erase 0 := by
    intro x hx
    rcases mem_insert.mp hx with h | h
    · exact mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have := inside i (mem_range.mp hi)
    exact mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
  have mass := sum_le_sum_of_subset (f := fun x => (U-x)^2) sub
  rw [sum_insert absent, sum_image inj.injOn] at mass
  have big : U^2 < 2*(U-m)^2 := by
    have h := Nat.pow_le_pow_left (show 3*U ≤ 4*(U-m) by omega) 2
    have p : 0 < U := by omega
    nlinarith [Nat.pow_pos p (n := 2)]
  omega
