import Submission.PrimePowers

/-!
# The Bose–Chowla construction

Take discrete logarithms of the affine line `θ - K` in a finite field extending `K`
by an element `θ` of degree `r`. Equality of sums of logs gives two monic polynomials
of degree `r` taking the same value at `θ`; their difference has smaller degree.
-/

open Finset Filter

namespace Erdos241

/-- Distinct sums of multisets of the prescribed cardinality, with repetitions allowed. -/
def UniqueSums (A : Finset ℕ) (r : ℕ) : Prop :=
  ∀ m₁ m₂ : Multiset ℕ,
    m₁.card = r → m₂.card = r →
    (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
    m₁.sum = m₂.sum → m₁ = m₂

namespace Bose
open Polynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

private lemma product_injective {r : ℕ} (hr : 1 < r) {θ : E}
    (hθ : (minpoly K θ).natDegree = r)
    {a b : Multiset K} (ha : a.card = r) (hb : b.card = r)
    (he : (a.map fun x ↦ θ - algebraMap K E x).prod =
          (b.map fun x ↦ θ - algebraMap K E x).prod) : a = b := by
  let P := fun s : Multiset K ↦ (s.map fun x ↦ X - C x).prod
  have hm (s : Multiset K) (hs : s.card = r) : (P s).IsMonicOfDegree r :=
    ⟨(natDegree_multiset_prod_X_sub_C_eq_card s).trans hs,
      monic_multiset_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C i⟩
  have hd : (P a - P b).natDegree < r :=
    IsMonicOfDegree.natDegree_sub_lt (by omega) (hm a ha) (hm b hb)
  have h : aeval θ (P a - P b) = 0 := by
    simp only [P, map_sub, map_multiset_prod, Multiset.map_map, Function.comp_def,
      aeval_X, aeval_C, sub_eq_zero]
    exact he
  have heq : P a = P b := by
    by_contra hne
    have hl := natDegree_le_of_dvd (minpoly.dvd K θ h) (sub_ne_zero.mpr hne)
    exact hd.not_ge (hθ ▸ hl)
  calc a = (P a).roots := (roots_multiset_prod_X_sub_C a).symm
       _ = (P b).roots := congrArg Polynomial.roots heq
       _ = b := roots_multiset_prod_X_sub_C b

omit [Field K] [Algebra K E] in
private lemma prod_pow (g : E) (e : K → ℕ) (s : Multiset K) :
    (s.map fun x ↦ g ^ e x).prod = g ^ (s.map e).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, pow_add]

private lemma unique_of_logs {r : ℕ} (hr : 1 < r) {θ : E}
    (hθ : (minpoly K θ).natDegree = r) (g : E) (e : K → ℕ)
    (he : ∀ x, g ^ e x = θ - algebraMap K E x) [Fintype K] :
    UniqueSums (univ.image e) r := by
  have lift (m : Multiset ℕ) (hm : ∀ x ∈ m, x ∈ univ.image e) :
      ∃ s : Multiset K, m = s.map e := by
    induction m using Multiset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | cons a m ih =>
      obtain ⟨x, _, hx⟩ := mem_image.mp (hm a (Multiset.mem_cons_self a m))
      obtain ⟨s, hs⟩ := ih fun b hb ↦ hm b (Multiset.mem_cons_of_mem hb)
      exact ⟨x ::ₘ s, by rw [Multiset.map_cons, hx, hs]⟩
  intro a b ha hb hma hmb h
  obtain ⟨s, rfl⟩ := lift a hma
  obtain ⟨t, rfl⟩ := lift b hmb
  simp only [Multiset.card_map] at ha hb
  apply congrArg (Multiset.map e)
  apply product_injective hr hθ ha hb
  simp_rw [← he, prod_pow, h]

private lemma logs [Finite E] {r : ℕ} (hr : 1 < r) {θ : E}
    (hθ : (minpoly K θ).natDegree = r) :
    ∃ (g : E) (e : K → ℕ), (∀ x, g ^ e x = θ - algebraMap K E x) ∧
      ∀ x, 1 ≤ e x ∧ e x ≤ Nat.card E - 1 := by
  have hθ' : ∀ x, θ ≠ algebraMap K E x := by
    intro x hx
    rw [hx, minpoly.eq_X_sub_C, natDegree_X_sub_C] at hθ
    exact hr.ne hθ
  obtain ⟨u, hu⟩ := IsCyclic.exists_monoid_generator (α := Eˣ)
  have hex (x : K) : ∃ n : ℕ, (u : E) ^ n = θ - algebraMap K E x ∧
      1 ≤ n ∧ n ≤ Nat.card E - 1 := by
    let v := Units.mk0 (θ - algebraMap K E x) (sub_ne_zero.mpr (hθ' x))
    obtain ⟨a, ha⟩ := (Submonoid.mem_powers_iff _ _).mp (hu v)
    let n := a % Nat.card Eˣ
    have hn : (u : E) ^ n = θ - algebraMap K E x := by
      rw [← Units.val_pow_eq_pow_val, pow_mod_natCard, ha]; rfl
    refine ⟨n, hn, ?_, ?_⟩
    · by_contra! h
      rw [show n = 0 from by omega, pow_zero] at hn
      apply hθ' (1 + x)
      rw [map_add, map_one]
      exact (eq_sub_iff_add_eq.mp hn).symm
    · rw [← Nat.card_units]
      exact (Nat.mod_lt a Nat.card_pos).le
  choose e he hle using hex
  exact ⟨u, e, he, hle⟩

private lemma construct (K E : Type*) [Field K] [Finite K] [Field E] [Finite E]
    [Algebra K E] [Module.Finite K E] {r : ℕ} (hr : 1 < r)
    (hdeg : Module.finrank K E = r) :
    ∃ A : Finset ℕ, UniqueSums A r ∧ #A = Nat.card K ∧ A ⊆ Icc 1 (Nat.card E - 1) := by
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element_of_finite_top K E
  have hn := ((Field.primitive_element_iff_minpoly_natDegree_eq K θ).mp hθ).trans hdeg
  obtain ⟨g, e, he, hb⟩ := logs hr hn
  have hinj : Function.Injective e := by
    intro x y hxy
    apply (algebraMap K E).injective
    exact sub_right_injective (b := θ) ((he x).symm.trans (by rw [hxy, he]))
  let := Fintype.ofFinite K
  refine ⟨univ.image e, unique_of_logs hr hn g e he, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_eq_nat_card]
  · intro a ha
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    exact mem_Icc.mpr (hb x)

/-- A `B_r` set of size `q` in `[1,q^r-1]` for every prime power `q` and every `r ≥ 2`. -/
theorem prime_power {r q : ℕ} (hr : 1 < r) (hq : IsPrimePow q) :
    ∃ A : Finset ℕ, UniqueSums A r ∧ #A = q ∧ A ⊆ Icc 1 (q^r-1) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hq
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero r := ⟨by omega⟩
  have h := construct (GaloisField p k) (FiniteField.Extension (GaloisField p k) p r)
    hr (FiniteField.finrank_extension _ p r)
  rwa [FiniteField.natCard_extension, GaloisField.card p k hk.ne'] at h

/-- Set version of the lower bound, without passing to the supremum. -/
theorem lower {r : ℕ} (hr : 1 < r) {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ N : ℕ in atTop, ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ UniqueSums A r ∧
      c * (N : ℝ) ^ (1 / (r : ℝ)) < (#A : ℝ) := by
  have hr' : (0 : ℝ) < r := by positivity
  have ht := (tendsto_rpow_atTop (one_div_pos.mpr hr')).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (LogPrimes.relative_interval hc hc')] with N h
  obtain ⟨q, hq, hq₁, hq₂⟩ := h
  obtain ⟨A, hu, ha, hs⟩ := prime_power hr hq
  have hpow : (q : ℝ)^r ≤ N := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg q) hq₂.le r).trans
    change ((N : ℝ) ^ (1 / (r : ℝ))) ^ r ≤ N
    rw [← Real.rpow_mul_natCast (by positivity), one_div_mul_cancel hr'.ne', Real.rpow_one]
  have hle : q^r ≤ N := by exact_mod_cast hpow
  exact ⟨A, hs.trans (Icc_subset_Icc le_rfl ((Nat.sub_le _ _).trans hle)), hu, ha.symm ▸ hq₁⟩

end Bose
end Erdos241
