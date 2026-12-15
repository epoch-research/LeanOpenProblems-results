import Submission.Spec

/-!
# Bose–Chowla $B_3$ Construction

We formalize the cubic case ($h = 3$) of the Bose–Chowla theorem: for every prime $p$,
there exists a subset $A \subseteq \{1, \dots, p^3 - 1\}$ of size $p$ whose $3$-fold sums
are all distinct up to permutation, giving `p ≤ Erdos241.f (p ^ 3 - 1) 3` and hence
`p ≤ Erdos241.f (p ^ 3) 3`.
-/

namespace Erdos241

open Finset Polynomial

/-- `Erdos241.f N r` is monotone in `N`. -/
theorem f_mono_left (r : ℕ) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) : f N₁ r ≤ f N₂ r := by
  open scoped Classical in
  unfold f
  apply Finset.sup_mono
  apply Finset.filter_subset_filter
  exact Finset.powerset_mono.mpr (Finset.Icc_subset_Icc_right h)

section FiniteFieldConstruction

private lemma multiset_prod_pow_eq_pow_sum {G : Type*} [CommMonoid G] {α : Type*}
    (g : G) (d : α → ℕ) (s : Multiset α) :
    (s.map (fun t ↦ g ^ d t)).prod = g ^ (s.map d).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, pow_add]

private lemma galoisField_gen_aeval_eq_zero {p : ℕ} [hp : Fact p.Prime]
    {g : (GaloisField p 3)ˣ}
    (hg : ∀ x : (GaloisField p 3)ˣ, x ∈ Subgroup.zpowers g)
    {Q : (ZMod p)[X]} (hdeg : Q.natDegree < 3)
    (heval : Polynomial.aeval (g : GaloisField p 3) Q = 0) :
    Q = 0 := by
  let K := GaloisField p 3
  have hadj : IntermediateField.adjoin (ZMod p) {(g : K)} = ⊤ := by
    rw [eq_top_iff]
    intro y _
    by_cases hy : y = 0
    · subst hy; exact zero_mem _
    · have hpow : Units.mk0 y hy ∈ Submonoid.powers g :=
        mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 y hy))
      rcases hpow with ⟨k, hk⟩
      have hyk : y = (g : K) ^ k := by
        have := congrArg Units.val hk
        simpa using this.symm
      rw [hyk]
      exact pow_mem (IntermediateField.mem_adjoin_simple_self (ZMod p) (g : K)) k
  have hfinrank : Module.finrank (ZMod p) K = 3 :=
    GaloisField.finrank p (by decide : (3 : ℕ) ≠ 0)
  have hmin_deg : (minpoly (ZMod p) (g : K)).natDegree = 3 := by
    have h1 := IntermediateField.adjoin.finrank
      (Algebra.IsIntegral.isIntegral (R := ZMod p) (g : K))
    rw [hadj, IntermediateField.finrank_top', hfinrank] at h1
    exact h1.symm
  by_contra hQ
  have hdvd : minpoly (ZMod p) (g : K) ∣ Q := minpoly.dvd (ZMod p) (g : K) heval
  have hle : (minpoly (ZMod p) (g : K)).natDegree ≤ Q.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hQ
  omega

/-- Bose–Chowla construction for $r = 3$: for every prime $p$,
`p ≤ Erdos241.f (p ^ 3 - 1) 3`. -/
theorem bose_chowla_three {p : ℕ} (hp : p.Prime) :
    p ≤ f (p ^ 3 - 1) 3 := by
  open scoped Classical in
  have : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p 3
  let M : ℕ := p ^ 3 - 1
  have hp2 : 2 ≤ p := hp.two_le
  have hM_pos : 0 < M := by
    have : 8 ≤ p ^ 3 := Nat.pow_le_pow_left hp2 3
    omega
  have hcardK : Nat.card K = p ^ 3 :=
    GaloisField.card p 3 (by decide : (3 : ℕ) ≠ 0)
  have hcardUnits : Nat.card Kˣ = M := by
    rw [Nat.card_units, hcardK]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = M := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcardUnits]
  have h_sub_ne_zero : ∀ t : ZMod p, (g : K) - algebraMap (ZMod p) K t ≠ 0 := by
    intro t hzero
    let Q : (ZMod p)[X] := X - C t
    have hQ_deg : Q.natDegree < 3 := by
      rw [Polynomial.natDegree_X_sub_C]
      omega
    have hQ_eval : Polynomial.aeval (g : K) Q = 0 := by
      simpa [Q] using hzero
    have hQ0 : Q = 0 := galoisField_gen_aeval_eq_zero hg hQ_deg hQ_eval
    exact (Polynomial.monic_X_sub_C t).ne_zero hQ0
  let u : ZMod p → Kˣ := fun t ↦ Units.mk0 ((g : K) - algebraMap (ZMod p) K t) (h_sub_ne_zero t)
  have hu_ne_one : ∀ t : ZMod p, u t ≠ 1 := by
    intro t h1
    have hval : (g : K) - algebraMap (ZMod p) K t = 1 := congrArg Units.val h1
    apply h_sub_ne_zero (t + 1)
    rw [map_add, map_one]
    linear_combination hval
  have hpow : ∀ x : Kˣ, ∃ k : ℕ, g ^ k = x := fun x ↦
    mem_powers_iff_mem_zpowers.mpr (hg x)
  let d : ZMod p → ℕ := fun t ↦ (hpow (u t)).choose % M
  have hd_pow : ∀ t : ZMod p, g ^ d t = u t := by
    intro t
    dsimp [d]
    rw [← hord, pow_mod_orderOf]
    exact (hpow (u t)).choose_spec
  have hd_mem : ∀ t : ZMod p, d t ∈ Icc 1 M := by
    intro t
    rw [Finset.mem_Icc]
    have hlt : d t < M := Nat.mod_lt _ hM_pos
    have hne0 : d t ≠ 0 := by
      intro h0
      apply hu_ne_one t
      rw [← hd_pow t, h0, pow_zero]
    omega
  have hd_inj : Function.Injective d := by
    intro t₁ t₂ h12
    have hu_eq : u t₁ = u t₂ := by rw [← hd_pow t₁, ← hd_pow t₂, h12]
    have hval : (g : K) - algebraMap (ZMod p) K t₁ = (g : K) - algebraMap (ZMod p) K t₂ :=
      congrArg Units.val hu_eq
    have halg : algebraMap (ZMod p) K t₁ = algebraMap (ZMod p) K t₂ := by
      linear_combination -hval
    exact (algebraMap (ZMod p) K).injective halg
  let A : Finset ℕ := Finset.univ.image d
  have hA_sub : A ⊆ Icc 1 M := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
    exact hd_mem t
  have hA_card : A.card = p := by
    rw [Finset.card_image_of_injective _ hd_inj, Finset.card_univ, ZMod.card]
  have hA_B3 : ∀ m₁ m₂ : Multiset ℕ,
      m₁.card = 3 → m₂.card = 3 →
      (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
      m₁.sum = m₂.sum → m₁ = m₂ := by
    intro m₁ m₂ hm₁ hm₂ hA₁ hA₂ hsum
    let inv_d : ℕ → ZMod p := Function.invFun d
    have h_left_inv : Function.LeftInverse inv_d d := Function.leftInverse_invFun hd_inj
    have h_right_inv : ∀ x ∈ A, d (inv_d x) = x := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
      exact congrArg d (h_left_inv t)
    let s₁ : Multiset (ZMod p) := m₁.map inv_d
    let s₂ : Multiset (ZMod p) := m₂.map inv_d
    have hs₁_map : s₁.map d = m₁ := by
      rw [Multiset.map_map]
      simpa using Multiset.map_congr rfl fun x hx ↦ h_right_inv x (hA₁ x hx)
    have hs₂_map : s₂.map d = m₂ := by
      rw [Multiset.map_map]
      simpa using Multiset.map_congr rfl fun x hx ↦ h_right_inv x (hA₂ x hx)
    suffices hs_eq : s₁ = s₂ by
      rw [← hs₁_map, ← hs₂_map, hs_eq]
    have hs₁_card : s₁.card = 3 := by simp [s₁, hm₁]
    have hs₂_card : s₂.card = 3 := by simp [s₂, hm₂]
    have hu_prod_eq : (s₁.map u).prod = (s₂.map u).prod := by
      have h1 : (s₁.map u).prod = g ^ m₁.sum := by
        have : s₁.map u = s₁.map (fun t ↦ g ^ d t) :=
          Multiset.map_congr rfl fun t _ ↦ (hd_pow t).symm
        rw [this, multiset_prod_pow_eq_pow_sum, hs₁_map]
      have h2 : (s₂.map u).prod = g ^ m₂.sum := by
        have : s₂.map u = s₂.map (fun t ↦ g ^ d t) :=
          Multiset.map_congr rfl fun t _ ↦ (hd_pow t).symm
        rw [this, multiset_prod_pow_eq_pow_sum, hs₂_map]
      rw [h1, h2, hsum]
    have hK_prod_eq :
        (s₁.map (fun t ↦ (g : K) - algebraMap (ZMod p) K t)).prod =
        (s₂.map (fun t ↦ (g : K) - algebraMap (ZMod p) K t)).prod := by
      have := congrArg (Units.coeHom K) hu_prod_eq
      simpa [map_multiset_prod, Multiset.map_map, Function.comp_def, u] using this
    let P : Multiset (ZMod p) → (ZMod p)[X] := fun s ↦ (s.map (fun t ↦ X - C t)).prod
    have hP_eval : ∀ s : Multiset (ZMod p),
        Polynomial.aeval (g : K) (P s) =
          (s.map (fun t ↦ (g : K) - algebraMap (ZMod p) K t)).prod := by
      intro s
      simp [P, map_multiset_prod, Multiset.map_map]
    have hdiff_eval : Polynomial.aeval (g : K) (P s₁ - P s₂) = 0 := by
      rw [map_sub, hP_eval s₁, hP_eval s₂, hK_prod_eq, sub_self]
    have hP₁_monic : (P s₁).Monic :=
      Polynomial.monic_multiset_prod_of_monic _ _ fun t _ ↦ Polynomial.monic_X_sub_C t
    have hP₂_monic : (P s₂).Monic :=
      Polynomial.monic_multiset_prod_of_monic _ _ fun t _ ↦ Polynomial.monic_X_sub_C t
    have hP₁_deg : (P s₁).natDegree = 3 := by
      rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, hs₁_card]
    have hP₂_deg : (P s₂).natDegree = 3 := by
      rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, hs₂_card]
    have hdiff_deg : (P s₁ - P s₂).natDegree ≤ 2 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      rw [Polynomial.coeff_sub]
      rcases eq_or_lt_of_le (show 3 ≤ n by omega) with rfl | hgt
      · have hc1 : (P s₁).coeff 3 = 1 := by
          rw [← hP₁_deg]; exact hP₁_monic.leadingCoeff
        have hc2 : (P s₂).coeff 3 = 1 := by
          rw [← hP₂_deg]; exact hP₂_monic.leadingCoeff
        rw [hc1, hc2, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP₁_deg ▸ hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hP₂_deg ▸ hgt), sub_self]
    have hdiff_zero : P s₁ - P s₂ = 0 :=
      galoisField_gen_aeval_eq_zero hg (by omega) hdiff_eval
    have hP_eq : P s₁ = P s₂ := sub_eq_zero.mp hdiff_zero
    have hroots := congrArg Polynomial.roots hP_eq
    simpa [P, Polynomial.roots_multiset_prod_X_sub_C] using hroots
  change p ≤ f M 3
  rw [← hA_card]
  unfold f
  apply Finset.le_sup (f := Finset.card)
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hA_sub, hA_B3⟩

/-- Corollary: for every prime $p$, `p ≤ Erdos241.f (p ^ 3) 3`. -/
theorem bose_chowla_three_cube {p : ℕ} (hp : p.Prime) :
    p ≤ f (p ^ 3) 3 :=
  (bose_chowla_three hp).trans (f_mono_left 3 (Nat.sub_le (p ^ 3) 1))

end FiniteFieldConstruction

end Erdos241
