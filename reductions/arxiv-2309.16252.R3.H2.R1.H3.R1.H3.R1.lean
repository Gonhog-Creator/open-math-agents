import OMAReductions.R_arxiv_2309_16252_R3_H2_R1_H3_R1

-- Credit: @Gonhog-Creator

namespace OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H3_R1

open Function Subgroup

lemma glue {A E B : Type} [Group A] [Group E] [Group B]
    (q : E →* B) (f : A →* B)
    (N M : Subgroup E) [N.Normal] [M.Normal]
    (hi : N ⊓ M = ⊥) (hs : N ⊔ M = q.ker)
    (u : A →* E ⧸ N) (v : A →* E ⧸ M)
    (hu : ∀ a x, QuotientGroup.mk' N x = u a → q x = f a)
    (hv : ∀ a x, QuotientGroup.mk' M x = v a → q x = f a) :
    ∃ g : A →* E, q.comp g = f := by
  have he (a : A) : ∃ z : E, QuotientGroup.mk' N z = u a ∧
      QuotientGroup.mk' M z = v a := by
    obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective N (u a)
    obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective M (v a)
    have h : x⁻¹ * y ∈ N ⊔ M := by
      rw [hs, MonoidHom.mem_ker, map_mul, map_inv, hu a x hx, hv a y hy, inv_mul_cancel]
    obtain ⟨s,hs',t,ht,hst⟩ := mem_sup_of_normal_right.mp h
    have eq : x * s * t = y := by rw [mul_assoc, hst, mul_inv_cancel_left]
    have sn : QuotientGroup.mk' N s = 1 := (QuotientGroup.eq_one_iff s).mpr hs'
    have tm : QuotientGroup.mk' M t = 1 := (QuotientGroup.eq_one_iff t).mpr ht
    refine ⟨x*s, by rw [map_mul, sn, mul_one, hx], ?_⟩
    rw [← hy, ← eq, map_mul (QuotientGroup.mk' M) (x*s) t, tm, mul_one]
  choose g hN hM using he
  let p := (QuotientGroup.mk' N).prod (QuotientGroup.mk' M)
  have hinj : Injective p := by
    rw [← MonoidHom.ker_eq_bot_iff]
    change ((QuotientGroup.mk' N).prod (QuotientGroup.mk' M)).ker = ⊥
    rw [MonoidHom.ker_prod, QuotientGroup.ker_mk', QuotientGroup.ker_mk', hi]
  have hp (a : A) : p (g a) = (u.prod v) a := Prod.ext (hN a) (hM a)
  let w : A →* E :=
    { toFun := g
      map_one' := hinj (by rw [hp, map_one, map_one])
      map_mul' := fun a b => hinj (by rw [hp, map_mul, map_mul, hp, hp]) }
  exact ⟨w, MonoidHom.ext fun a => hu a (g a) (hN a)⟩

-- A single marking of the base works for all primes.
def H1 : Prop :=
  ∃ (A : Type) (_ : Group A), Group.FG A ∧ commutator A = ⊤ ∧
    ∀ (I : Type) [Finite I] (S : I → Type) [∀ i, Group (S i)]
      [∀ i, Finite (S i)] [∀ i, IsSimpleGroup (S i)],
      (∀ i, commutator (S i) = ⊤) → (∀ i j, i ≠ j → ¬ Nonempty (S i ≃* S j)) →
      (∃ s : Finset (∀ i, S i), s.card ≤ 2 ∧ Subgroup.closure (s : Set (∀ i, S i)) = ⊤) →
      ∃ f : A →* (∀ i, S i), Surjective f ∧
        ∀ (E : Type) [Group E] [Finite E] (q : E →* (∀ i, S i)),
          Surjective q → q.ker ≤ frattini E →
          (∃ p : ℕ, p.Prime ∧ IsPGroup p q.ker) → ∃ g : A →* E, q.comp g = f

-- Split a mixed kernel into complementary normal factors.
def H2 : Prop :=
  ∀ (E : Type) [Group E] [Finite E] (K : Subgroup E) [K.Normal],
    K ≤ frattini E → ¬ (∃ p : ℕ, p.Prime ∧ IsPGroup p K) →
    ∃ N M : Subgroup E, N.Normal ∧ M.Normal ∧ N ≠ ⊥ ∧ M ≠ ⊥ ∧ N ⊓ M = ⊥ ∧ N ⊔ M = K

lemma liftAll (splitK : H2) {A B : Type} [Group A] [Group B] (f : A →* B)
    (single : ∀ (E : Type) [Group E] [Finite E] (q : E →* B),
      Surjective q → q.ker ≤ frattini E →
      (∃ p : ℕ, p.Prime ∧ IsPGroup p q.ker) → ∃ g : A →* E, q.comp g = f)
    (n : ℕ) (E : Type) [Group E] [Finite E] (q : E →* B)
    (hn : Nat.card E = n) (hq : Surjective q) (hk : q.ker ≤ frattini E) :
    ∃ g : A →* E, q.comp g = f := by
  induction n using Nat.strong_induction_on generalizing E with
  | h n ih =>
    by_cases hp : ∃ p : ℕ, p.Prime ∧ IsPGroup p q.ker
    · exact single E q hq hk hp
    obtain ⟨N,M,hN,hM,nN,nM,hi,hs⟩ := splitK E q.ker hk hp
    have smaller (D : Subgroup E) [D.Normal] (nd : D ≠ ⊥) (hd : D ≤ q.ker) :
        ∃ u : A →* E ⧸ D, ∀ a x, QuotientGroup.mk' D x = u a → q x = f a := by
      let r := QuotientGroup.lift D q hd
      have hr : Surjective r := by
        intro b
        obtain ⟨x,hx⟩ := hq b
        exact ⟨QuotientGroup.mk' D x,hx⟩
      have hf : r.ker ≤ frattini (E ⧸ D) := by
        intro z hz
        obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective D z
        exact frattini_le_comap_frattini_of_surjective (QuotientGroup.mk'_surjective D) (hk hz)
      have lt : Nat.card (E ⧸ D) < n := by
        rw [← hn, ← D.index_eq_card, ← D.card_mul_index]
        exact lt_mul_of_one_lt_left (show 0 < D.index by rw [D.index_eq_card]; exact Nat.card_pos)
          ((D.one_lt_card_iff_ne_bot).mpr nd)
      obtain ⟨u,hu⟩ := ih _ lt _ r rfl hr hf
      refine ⟨u, fun a x hx => ?_⟩
      change r (QuotientGroup.mk' D x) = f a
      rw [hx]
      exact DFunLike.congr_fun hu a
    obtain ⟨u,hu⟩ := smaller N nN (hs ▸ le_sup_left : N ≤ q.ker)
    obtain ⟨v,hv⟩ := smaller M nM (hs ▸ le_sup_right : M ≤ q.ker)
    exact glue q f N M hi hs u v hu hv

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1.H3 := by
  classical
  rintro ⟨A,inst,hfg,ha,h⟩ splitK
  refine ⟨A,inst,hfg,ha,?_⟩
  rintro L _ _ _ ⟨s,hs,hgen⟩ ⟨I,fi,S,gs,fs,ss,perf,dist,q,hq,hk⟩
  have gen : Subgroup.closure (↑(s.image q) : Set (∀ i, S i)) = ⊤ := by
    rw [Finset.coe_image, ← MonoidHom.map_closure, hgen, map_top_of_surjective q hq]
  obtain ⟨f,hf,hp⟩ := h I S perf dist ⟨s.image q, Finset.card_image_le.trans hs,gen⟩
  obtain ⟨g,hg⟩ := liftAll splitK f hp _ L q rfl hq hk
  refine ⟨g, MonoidHom.range_eq_top.mp (frattini_nongenerating ?_)⟩
  have eq : g.range.map q = ⊤ := by
    rw [← MonoidHom.range_comp, hg, MonoidHom.range_eq_top]
    exact hf
  apply top_unique
  calc
    ⊤ = (g.range.map q).comap q := by rw [eq, comap_top]
    _ = g.range ⊔ q.ker := comap_map_eq q g.range
    _ ≤ g.range ⊔ frattini L := sup_le_sup_left hk _

end OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H3_R1
