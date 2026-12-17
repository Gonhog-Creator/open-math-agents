import OMAReductions.R_arxiv_2309_16252_R3_H2_R1_H3_R1

-- Credit: @Gonhog-Creator

namespace OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H2_R1

open Subgroup Function
open scoped Pointwise

-- The maximal semisimple quotient, grouped by isomorphism class.
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], _root_.commutator G = ⊤ →
    ∃ (I : Type) (_ : Finite I) (S : I → Type) (_ : ∀ i, Group (S i))
      (_ : ∀ i, Finite (S i)) (_ : ∀ i, IsSimpleGroup (S i))
      (J : I → Type) (_ : ∀ i, Finite (J i)) (_ : ∀ i, Nonempty (J i))
      (p : G →* (∀ a : Σ i, J i, S a.1)),
      (∀ i, _root_.commutator (S i) = ⊤) ∧ (∀ i j, i ≠ j → ¬ Nonempty (S i ≃* S j)) ∧
      Surjective p ∧ ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T] (q : G →* T),
        Surjective q → p.ker ≤ q.ker

-- Relative width in conjugates of K, as suggested by Nikolov-Segal, Theorem 1.3.
def H2 : Prop :=
  ∀ d r : ℕ, 2 ≤ d → 2 ≤ r → ∃ b : ℕ,
    ∀ (G : Type) [Group G] [Finite G], _root_.commutator G = ⊤ →
    (∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) →
    ∀ (N : Subgroup G) [N.Normal],
    (∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T] (q : G →* T),
        Surjective q → N ≤ q.ker) →
    ∀ K : Subgroup G, K ⊔ N = ⊤ →
      (∃ v : Finset G, v.card ≤ r ∧ Subgroup.closure (v : Set G) = K) →
        (↑⁅N, (⊤ : Subgroup G)⁆ : Set G) ⊆
          {x : G | ∃ c : G, x ∈ K.map (MulAut.conj c).toMonoidHom} ^ b

lemma perfectStep {G : Type} [Group G] (hp : _root_.commutator G = ⊤)
    (N K : Subgroup G) [N.Normal] (hs : K ⊔ N = ⊤) :
    K ⊔ ⁅N, (⊤ : Subgroup G)⁆ = ⊤ := by
  let D := K ⊔ ⁅N, (⊤ : Subgroup G)⁆
  have hK : K ≤ D := le_sup_left
  have hd : ⁅N, (⊤ : Subgroup G)⁆ ≤ D := le_sup_right
  have dn : D.Normal := by
    apply normalizer_eq_top_iff.mp
    apply top_unique
    rw [← hs]
    exact sup_le (hK.trans le_normalizer) (le_normalizer_iff_commutator_le_right.mpr
      ((commutator_mono le_rfl le_top).trans hd))
  let q := QuotientGroup.mk' D
  have hk : D = q.ker := (QuotientGroup.ker_mk' D).symm
  have ht : N.map q = ⊤ := by
    have hz : K.map q = ⊥ := (Subgroup.map_eq_bot_iff _).mpr (hK.trans_eq hk)
    have e := map_top_of_surjective q (QuotientGroup.mk'_surjective D)
    rw [← hs, Subgroup.map_sup, hz, bot_sup_eq] at e
    exact e
  have eq : ⁅N, (⊤ : Subgroup G)⁆.map q = ⊥ := (Subgroup.map_eq_bot_iff _).mpr (hd.trans_eq hk)
  rw [map_commutator, ht] at eq
  have htop := map_top_of_surjective q (QuotientGroup.mk'_surjective D)
  rw [← htop, ← map_commutator, show ⁅(⊤ : Subgroup G), ⊤⁆ = ⊤ from hp] at eq
  exact top_unique (((Subgroup.map_eq_bot_iff _).mp eq).trans_eq hk.symm)

lemma collect {G : Type} [Group G] (K : Subgroup G) (b : ℕ) (x : G)
    (hx : x ∈ {z : G | ∃ c : G, z ∈ K.map (MulAut.conj c).toMonoidHom} ^ b) :
    ∃ t : Finset G, t.card ≤ b ∧ ∀ D : Subgroup G,
      (∀ c ∈ t, K.map (MulAut.conj c).toMonoidHom ≤ D) → x ∈ D := by
  classical
  induction b generalizing x with
  | zero =>
    rw [pow_zero, Set.mem_one] at hx
    exact ⟨∅, le_rfl, fun D _ => hx.symm ▸ D.one_mem⟩
  | succ b ih =>
    rw [pow_succ, Set.mem_mul] at hx
    obtain ⟨y,hy,z,⟨c,hc⟩,rfl⟩ := hx
    obtain ⟨t,ht,hu⟩ := ih y hy
    refine ⟨insert c t, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ht), fun D h => ?_⟩
    exact D.mul_mem (hu D fun i hi => h i (Finset.mem_insert_of_mem hi))
      (h c (Finset.mem_insert_self _ _) hc)

lemma pad {G : Type} [Group G] {m : ℕ} (t : Finset G) (ht : t.card ≤ m) :
    ∃ c : Fin m → G, ∀ x ∈ t, ∃ i, c i = x := by
  let e := t.equivFin
  let c (i : Fin m) := if h : i.val < t.card then (e.symm ⟨i.val,h⟩).val else 1
  refine ⟨c, fun x hx => ?_⟩
  let j := e ⟨x,hx⟩
  refine ⟨⟨j.val,lt_of_lt_of_le j.isLt ht⟩, ?_⟩
  change (if h : j.val < t.card then (e.symm ⟨j.val,h⟩).val else 1) = x
  rw [dif_pos j.isLt]
  change (e.symm (e ⟨x,hx⟩)).val = x
  rw [Equiv.symm_apply_apply]

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1.H2 := by
  classical
  intro structureQ width d r hd hr
  obtain ⟨b,hb⟩ := width d r hd hr
  refine ⟨d*b+1, ?_⟩
  intro G _ _ hp gs
  obtain ⟨I,fi,S,gr,fs,ss,J,fj,nj,p,hS,hdist,hs,hker⟩ := structureQ G hp
  refine ⟨I,fi,S,gr,fs,ss,J,fj,nj,p,hS,hdist,hs,?_⟩
  intro K hk hv
  have hsupp : K ⊔ p.ker = ⊤ := by rw [← comap_map_eq, hk, comap_top]
  have hw := hb G hp gs p.ker hker K hsupp hv
  obtain ⟨s,hd',hgen⟩ := gs
  have each (x : G) : ∃ t : Finset G, t.card ≤ b ∧ ∀ D : Subgroup G, K ≤ D →
      (∀ c ∈ t, K.map (MulAut.conj c).toMonoidHom ≤ D) → x ∈ D := by
    have hx : x ∈ K ⊔ ⁅p.ker, (⊤ : Subgroup G)⁆ := by
      rw [perfectStep hp p.ker K hsupp]; exact mem_top _
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup_of_normal_right.mp hx
    obtain ⟨t,ht,hu⟩ := collect K b z (hw hz)
    exact ⟨t,ht,fun D hK h => D.mul_mem (hK hy) (hu D h)⟩
  choose t ht hu using each
  have hsize : (insert (1 : G) (s.biUnion t)).card ≤ d*b+1 := by
    apply (Finset.card_insert_le _ _).trans
    exact Nat.succ_le_succ ((Finset.card_biUnion_le_card_mul s t b (fun x _ => ht x)).trans
      (Nat.mul_le_mul_right _ hd'))
  obtain ⟨c,hc⟩ := pad _ hsize
  refine ⟨c, ?_⟩
  let D := ⨆ i, K.map (MulAut.conj (c i)).toMonoidHom
  have incl (a : G) (ha : a ∈ insert (1 : G) (s.biUnion t)) :
      K.map (MulAut.conj a).toMonoidHom ≤ D := by
    obtain ⟨i,rfl⟩ := hc a ha
    exact le_iSup (fun j => K.map (MulAut.conj (c j)).toMonoidHom) i
  have hK : K ≤ D := by
    intro x hx
    exact incl 1 (Finset.mem_insert_self _ _) ⟨x,hx,by simp⟩
  apply top_unique
  rw [← hgen, Subgroup.closure_le]
  intro x hx
  exact hu x D hK fun a ha => incl a
    (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x,hx,ha⟩))

end OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H2_R1
