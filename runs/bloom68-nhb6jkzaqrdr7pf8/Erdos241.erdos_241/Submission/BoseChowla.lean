import FormalConjecturesUtil

/-!
# Bose-Chowla Theorem for $r = 3$
-/

open Finset Polynomial IntermediateField

namespace Erdos241

variable {p : ℕ} [Fact p.Prime]

abbrev K (p : ℕ) [Fact p.Prime] := GaloisField p 3

lemma adjoin_generator_eq_top (g : (K p)ˣ) (hg : ∀ x : (K p)ˣ, x ∈ Subgroup.zpowers g) :
    (ZMod p)⟮(g : K p)⟯ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  by_cases hx : x = 0
  · subst hx; exact zero_mem _
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 x hx))
    have hk' : (g : K p) ^ k = x := by
      simpa [Units.ext_iff] using congrArg (Units.val : (K p)ˣ → K p) hk
    rw [← hk']
    exact zpow_mem (mem_adjoin_simple_self (ZMod p) (g : K p)) k

lemma natDegree_minpoly_generator (g : (K p)ˣ) (hg : ∀ x : (K p)ˣ, x ∈ Subgroup.zpowers g) :
    (minpoly (ZMod p) (g : K p)).natDegree = 3 := by
  have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ZMod p) (g : K p))
  rw [adjoin_generator_eq_top g hg, IntermediateField.finrank_top',
      GaloisField.finrank p (by norm_num : 3 ≠ 0)] at h1
  exact h1.symm

lemma eq_zero_of_aeval_generator_eq_zero (g : (K p)ˣ) (hg : ∀ x : (K p)ˣ, x ∈ Subgroup.zpowers g)
    {P : (ZMod p)[X]} (hP : aeval (g : K p) P = 0) (hdeg : P.natDegree < 3) : P = 0 := by
  by_contra hne
  have hdvd := minpoly.dvd (ZMod p) (g : K p) hP
  have hle := Polynomial.natDegree_le_of_dvd hdvd hne
  rw [natDegree_minpoly_generator g hg] at hle
  omega

lemma generator_sub_algebraMap_ne_zero (g : (K p)ˣ) (hg : ∀ x : (K p)ˣ, x ∈ Subgroup.zpowers g)
    (c : ZMod p) : (g : K p) - algebraMap (ZMod p) (K p) c ≠ 0 := by
  intro h
  have haeval : aeval (g : K p) (X - C c) = 0 := by
    simp [h]
  have hdeg : (X - C c : (ZMod p)[X]).natDegree < 3 := by
    rw [natDegree_X_sub_C]
    omega
  have hzero := eq_zero_of_aeval_generator_eq_zero g hg haeval hdeg
  exact X_sub_C_ne_zero c hzero

lemma orderOf_generator (g : (K p)ˣ) (hg : ∀ x : (K p)ˣ, x ∈ Subgroup.zpowers g) :
    orderOf g = p ^ 3 - 1 := by
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units,
      GaloisField.card p 3 (by norm_num)]

lemma exists_pow_mem_Icc (hp : p.Prime) (g : (K p)ˣ) (hg : ∀ x : (K p)ˣ, x ∈ Subgroup.zpowers g)
    (c : ZMod p) :
    ∃ k ∈ Icc 1 (p ^ 3 - 1), (g : K p) ^ k = (g : K p) - algebraMap (ZMod p) (K p) c := by
  let u : (K p)ˣ := Units.mk0 ((g : K p) - algebraMap (ZMod p) (K p) c)
    (generator_sub_algebraMap_ne_zero g hg c)
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
  set N := p ^ 3 - 1
  have hp2 : 2 ≤ p := hp.two_le
  have hN : 1 ≤ N := by
    have : 2 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp2 3
    omega
  have hord : orderOf g = N := orderOf_generator g hg
  set r := (z % (N : ℤ)).toNat
  have hmod_nonneg : 0 ≤ z % (N : ℤ) := Int.emod_nonneg z (by omega)
  have hmod_lt : z % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos z (by omega)
  have hr_eq : (r : ℤ) = z % (N : ℤ) := by
    omega
  have hr_lt : r < N := by
    omega
  have hgr : g ^ r = u := by
    rw [← zpow_natCast, hr_eq, ← hord, zpow_mod_orderOf, hz]
  have hgr_val : (g : K p) ^ r = (g : K p) - algebraMap (ZMod p) (K p) c := by
    simpa [u] using congrArg (Units.val : (K p)ˣ → K p) hgr
  by_cases hr0 : r = 0
  · refine ⟨N, mem_Icc.mpr ⟨hN, le_rfl⟩, ?_⟩
    have hgN : g ^ N = u := by
      rw [← hord, pow_orderOf_eq_one, ← pow_zero g, ← hr0, hgr]
    simpa [u] using congrArg (Units.val : (K p)ˣ → K p) hgN
  · exact ⟨r, mem_Icc.mpr ⟨by omega, by omega⟩, hgr_val⟩

lemma natDegree_multiset_prod_X_sub_C (s : Multiset (ZMod p)) :
    (s.map (fun c ↦ X - C c)).prod.natDegree = s.card := by
  rw [Polynomial.natDegree_multiset_prod]
  · simp
  · simp [X_sub_C_ne_zero]

lemma multiset_eq_of_prod_generator_sub_eq (g : (K p)ˣ) (hg : ∀ x : (K p)ˣ, x ∈ Subgroup.zpowers g)
    {s₁ s₂ : Multiset (ZMod p)} (hs₁ : s₁.card = 3) (hs₂ : s₂.card = 3)
    (hprod : (s₁.map (fun c ↦ (g : K p) - algebraMap (ZMod p) (K p) c)).prod =
             (s₂.map (fun c ↦ (g : K p) - algebraMap (ZMod p) (K p) c)).prod) :
    s₁ = s₂ := by
  set P₁ : (ZMod p)[X] := (s₁.map (fun c ↦ X - C c)).prod
  set P₂ : (ZMod p)[X] := (s₂.map (fun c ↦ X - C c)).prod
  have hM₁ : P₁.Monic := Polynomial.monic_multiset_prod_of_monic _ _ (fun c _ ↦ monic_X_sub_C c)
  have hM₂ : P₂.Monic := Polynomial.monic_multiset_prod_of_monic _ _ (fun c _ ↦ monic_X_sub_C c)
  have hd₁ : P₁.degree = (3 : ℕ) := by
    rw [degree_eq_natDegree hM₁.ne_zero, natDegree_multiset_prod_X_sub_C, hs₁]
  have hd₂ : P₂.degree = (3 : ℕ) := by
    rw [degree_eq_natDegree hM₂.ne_zero, natDegree_multiset_prod_X_sub_C, hs₂]
  have hdeg_sub : (P₁ - P₂).degree < (3 : ℕ) := by
    rw [← hd₁]
    exact Polynomial.degree_sub_lt_left (hd₁.trans hd₂.symm) hM₁.ne_zero
      (by rw [hM₁.leadingCoeff, hM₂.leadingCoeff])
  have hnat_sub : (P₁ - P₂).natDegree < 3 := by
    by_cases h0 : P₁ - P₂ = 0
    · simp [h0]
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hdeg_sub
  have haeval₁ : aeval (g : K p) P₁ =
      (s₁.map (fun c ↦ (g : K p) - algebraMap (ZMod p) (K p) c)).prod := by
    simp [P₁, map_multiset_prod]
  have haeval₂ : aeval (g : K p) P₂ =
      (s₂.map (fun c ↦ (g : K p) - algebraMap (ZMod p) (K p) c)).prod := by
    simp [P₂, map_multiset_prod]
  have haeval_sub : aeval (g : K p) (P₁ - P₂) = 0 := by
    rw [map_sub, haeval₁, haeval₂, hprod, sub_self]
  have hP_eq : P₁ = P₂ := sub_eq_zero.mp (eq_zero_of_aeval_generator_eq_zero g hg haeval_sub hnat_sub)
  have hroots := congrArg Polynomial.roots hP_eq
  simpa [P₁, P₂, Polynomial.roots_multiset_prod_X_sub_C] using hroots

lemma pow_multiset_sum {M : Type*} [CommMonoid M] (x : M) (m : Multiset ℕ) :
    x ^ m.sum = (m.map (fun k ↦ x ^ k)).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [pow_add, ih]

theorem exists_bose_chowla_B3 (p : ℕ) (hp : p.Prime) :
    ∃ A ∈ (Icc 1 (p ^ 3 - 1)).powerset,
      (∀ m₁ m₂ : Multiset ℕ,
        m₁.card = 3 → m₂.card = 3 →
        (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
        m₁.sum = m₂.sum → m₁ = m₂) ∧
      A.card = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (K p)ˣ)
  choose a ha_mem ha_pow using exists_pow_mem_Icc hp g hg
  have ha_inj : Function.Injective a := by
    intro c₁ c₂ hc
    have h1 : (g : K p) ^ (a c₁) = (g : K p) ^ (a c₂) := congrArg _ hc
    rw [ha_pow, ha_pow, sub_right_inj] at h1
    exact (algebraMap (ZMod p) (K p)).injective h1
  let A : Finset ℕ := Finset.univ.image a
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [mem_powerset]
    intro x hx
    rcases mem_image.mp hx with ⟨c, _, rfl⟩
    exact ha_mem c
  · intro m₁ m₂ hm₁ hm₂ hA₁ hA₂ hsum
    classical
    let inv_a (x : ℕ) : ZMod p := if h : ∃ c : ZMod p, a c = x then h.choose else 0
    have hinv : ∀ x ∈ A, a (inv_a x) = x := by
      intro x hx
      rcases mem_image.mp hx with ⟨c, _, rfl⟩
      have hex : ∃ c' : ZMod p, a c' = a c := ⟨c, rfl⟩
      simp only [inv_a, dif_pos hex]
      exact hex.choose_spec
    let s₁ : Multiset (ZMod p) := m₁.map inv_a
    let s₂ : Multiset (ZMod p) := m₂.map inv_a
    have hs₁_map : s₁.map a = m₁ := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id m₁]
      exact Multiset.map_congr rfl (fun x hx ↦ hinv x (hA₁ x hx))
    have hs₂_map : s₂.map a = m₂ := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id m₂]
      exact Multiset.map_congr rfl (fun x hx ↦ hinv x (hA₂ x hx))
    have hs₁_card : s₁.card = 3 := by simp [s₁, hm₁]
    have hs₂_card : s₂.card = 3 := by simp [s₂, hm₂]
    have hprod_eq :
        (s₁.map (fun c ↦ (g : K p) - algebraMap (ZMod p) (K p) c)).prod =
        (s₂.map (fun c ↦ (g : K p) - algebraMap (ZMod p) (K p) c)).prod := by
      have hpow : (g : K p) ^ m₁.sum = (g : K p) ^ m₂.sum := congrArg _ hsum
      rw [pow_multiset_sum, pow_multiset_sum, ← hs₁_map, ← hs₂_map] at hpow
      simpa only [Multiset.map_map, Function.comp_def, ha_pow] using hpow
    have hs_eq : s₁ = s₂ := multiset_eq_of_prod_generator_sub_eq g hg hs₁_card hs₂_card hprod_eq
    rw [← hs₁_map, ← hs₂_map, hs_eq]
  · rw [card_image_of_injective _ ha_inj, card_univ, ZMod.card]

end Erdos241
