import FormalConjecturesUtil

/-! # The Bose–Chowla lower construction -/

open Polynomial Finset

namespace Erdos241.Bose

private noncomputable def rootPoly {K : Type*} [Field K] (s : Multiset K) : K[X] :=
  (s.map fun x ↦ X - C x).prod

private theorem rootPoly_deg {K : Type*} [Field K] (s : Multiset K) :
    (rootPoly s).IsMonicOfDegree s.card :=
  ⟨natDegree_multiset_prod_X_sub_C_eq_card _, monic_multisetProd_X_sub_C _⟩

private theorem eq_of_eval {K L : Type*} [Field K] [Field L] [Algebra K L]
    {d : ℕ} (hd : d ≠ 0) {θ : L} (hθ : (minpoly K θ).natDegree = d)
    {s t : Multiset K} (hs : s.card = d) (ht : t.card = d)
    (hst : aeval θ (rootPoly s) = aeval θ (rootPoly t)) : s = t := by
  have hs' := rootPoly_deg s
  have ht' := rootPoly_deg t
  rw [hs] at hs'
  rw [ht] at ht'
  have hpoly : rootPoly s - rootPoly t = 0 := by
    by_contra h
    have hdiv : minpoly K θ ∣ rootPoly s - rootPoly t := by
      apply minpoly.dvd_iff.mpr
      rwa [map_sub, sub_eq_zero]
    have hle := natDegree_le_of_dvd hdiv h
    rw [hθ] at hle
    exact (not_lt_of_ge hle) (IsMonicOfDegree.natDegree_sub_lt hd hs' ht')
  have h := congrArg roots (sub_eq_zero.mp hpoly)
  simpa only [rootPoly, roots_multiset_prod_X_sub_C] using h

private theorem eval_rootPoly {K L : Type*} [Field K] [Field L] [Algebra K L]
    {θ g : L} (n : K → ℕ) (hg : ∀ x : K, g ^ n x = θ - algebraMap K L x) (s : Multiset K) :
    aeval θ (rootPoly s) = g ^ (s.map n).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [rootPoly]
  | cons a s ih =>
    simp only [rootPoly, Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, aeval_X, aeval_C,
      Multiset.sum_cons, pow_add] at *
    rw [← hg, ih]

private theorem exists_multiset_lift {K : Type*} (n : K → ℕ) (s : Multiset ℕ)
    (hs : ∀ x ∈ s, ∃ y : K, n y = x) : ∃ t : Multiset K, t.map n = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a s ih =>
    obtain ⟨b, rfl⟩ := hs a (Multiset.mem_cons_self ..)
    obtain ⟨t, rfl⟩ := ih (fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))
    exact ⟨b ::ₘ t, by simp⟩

/-- A Bose–Chowla set in an initial interval of length `q ^ d - 2`, where `q` is a prime power. -/
theorem exists_Bh (K : Type*) [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (d : ℕ) (hd : 2 ≤ d) : ∃ A ⊆ Icc 1 (Fintype.card K ^ d - 2), A.card = Fintype.card K ∧
      ∀ s t : Multiset ℕ, s.card = d → t.card = d →
      (∀ x ∈ s, x ∈ A) → (∀ x ∈ t, x ∈ A) → s.sum = t.sum → s = t := by
  classical
  have : NeZero d := ⟨by omega⟩
  let L := FiniteField.Extension K p d
  have hcard : Nat.card L = Fintype.card K ^ d := by
    rw [← Nat.card_eq_fintype_card, FiniteField.natCard_extension]
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element_of_finite_top K L
  have hdeg := (Field.primitive_element_iff_minpoly_natDegree_eq K θ).mp hθ
  change _ = Module.finrank K (FiniteField.Extension K p d) at hdeg
  rw [FiniteField.finrank_extension] at hdeg
  have hnθ (x : K) : θ ≠ algebraMap K L x := by
    intro heq
    rw [heq, minpoly.eq_X_sub_C, natDegree_X_sub_C] at hdeg
    omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Lˣ)
  have he (x : K) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ Fintype.card K ^ d - 2 ∧
      (g : L) ^ k = θ - algebraMap K L x := by
    let u : Lˣ := Units.mk0 (θ - algebraMap K L x) (sub_ne_zero.mpr (hnθ x))
    obtain ⟨k, hk, hku⟩ := mem_image.mp (mem_powers_iff_mem_range_orderOf.mp (hg u))
    have hku' : (g : L) ^ k = θ - algebraMap K L x := by
      simpa only [Units.val_pow_eq_pow_val, u, Units.val_mk0] using congrArg Units.val hku
    refine ⟨k, ?_, ?_, hku'⟩
    · have hk0 : k ≠ 0 := by
        intro h
        have he : θ = algebraMap K L (1 + x) := by
          rw [h, pow_zero] at hku'
          rw [map_add, map_one]; linear_combination -hku'
        exact hnθ _ he
      omega
    · rw [mem_range] at hk
      have hle := orderOf_le_card (x := g)
      rw [Nat.card_units, hcard] at hle
      omega
  choose n hnlo hnhi hneq using he
  have hnin : Function.Injective n := by
    intro x y hxy
    have hz := (hneq x).symm.trans ((congrArg (fun k : ℕ ↦ (g : L) ^ k) hxy).trans (hneq y))
    exact (algebraMap K L).injective (sub_right_inj.mp hz)
  refine ⟨univ.image n, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨x, -, rfl⟩ := mem_image.mp hk
    exact mem_Icc.mpr ⟨hnlo x, hnhi x⟩
  · rw [card_image_of_injective _ hnin, card_univ]
  · intro s t hs ht hs' ht' hst
    obtain ⟨s, rfl⟩ := exists_multiset_lift n s (by simpa using hs')
    obtain ⟨t, rfl⟩ := exists_multiset_lift n t (by simpa using ht')
    apply congrArg _ (eq_of_eval (θ := θ) (by omega) hdeg (by simpa using hs) (by simpa using ht) ?_)
    rw [eval_rootPoly n hneq, eval_rootPoly n hneq, hst]

private theorem eval_rootPoly_with_scale {K L : Type*} [Field K] [Field L] [Algebra K L]
    {θ g u : L} (n : K → ℕ) (hg : ∀ x, u * g ^ n x = θ - algebraMap K L x) (s : Multiset K) :
    aeval θ (rootPoly s) = u ^ s.card * g ^ (s.map n).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [rootPoly]
  | cons a s ih =>
    simp only [rootPoly, Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, aeval_X, aeval_C,
      Multiset.sum_cons, Multiset.card_cons, pow_add, pow_one] at *
    rw [← hg, ih]; ring

private def cutMap (M j : ℕ) : ℕ := if j = M+1 then 1 else j

private theorem pow_sum_cut {R : Type*} [Monoid R] {g : R} {M : ℕ} (hg : g ^ M = 1) (s : Multiset ℕ) :
    g ^ (s.map (cutMap M)).sum = g ^ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, pow_add, ih]
    by_cases h : a = M+1
    · simp [cutMap, h, pow_succ, hg]
    · simp [cutMap, h]

private theorem cutMap_exchange (M : ℕ) (s : Multiset ℕ) :
    (s.map (cutMap M)) + s.count (M+1) • {M+1} = s + s.count (M+1) • {1} := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases h : a = M+1
    · subst a
      rw [Multiset.map_cons, Multiset.count_cons_self, add_nsmul, add_nsmul, one_nsmul, one_nsmul,
        show cutMap M (M+1) = 1 by simp [cutMap]]
      simp only [← Multiset.singleton_add]
      calc
        _ = ({1} + {M+1}) + (s.map (cutMap M) + s.count (M+1) • {M+1}) := by ac_rfl
        _ = _ := by rw [ih]; ac_rfl
    · rw [Multiset.map_cons, Multiset.count_cons_of_ne (Ne.symm h), show cutMap M a = a by simp [cutMap, h]]
      simp only [← Multiset.singleton_add, add_assoc, ih]

private theorem cutMap_faithful {M : ℕ} (hM : 0 < M) {s t : Multiset ℕ}
    (h : s.map (cutMap M) = t.map (cutMap M)) (he : s.sum = t.sum) : s = t := by
  have eqs (u : Multiset ℕ) := congrArg Multiset.sum (cutMap_exchange M u)
  have e₁ := eqs s
  have e₂ := eqs t
  simp only [Multiset.sum_add, Multiset.sum_nsmul, Multiset.sum_singleton,
    nsmul_eq_mul, mul_one, mul_add] at e₁ e₂
  rw [h, he] at e₁
  simp only [Nat.cast_id, ← Nat.add_assoc] at e₁ e₂
  have hc : s.count (M+1) * M = t.count (M+1) * M :=
    Nat.add_left_cancel ((Nat.add_right_cancel e₁).trans (Nat.add_right_cancel e₂).symm)
  have hcount := Nat.eq_of_mul_eq_mul_right hM hc
  have ex := cutMap_exchange M s
  rw [h, hcount, cutMap_exchange M t] at ex
  exact (add_right_cancel ex).symm

/-- The `q`-point multiplicative line can use both integer endpoints of the
period at one of its labels. The resulting `q+1` integers still have unique
`d`-sums, although they no longer have that property modulo the period. -/
theorem exists_Bh_endpoint (K : Type*) [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (d : ℕ) (hd : 2 ≤ d) : ∃ A ⊆ Icc 1 (Fintype.card K ^ d), A.card = Fintype.card K+1 ∧
      ∀ s t : Multiset ℕ, s.card = d → t.card = d →
      (∀ x ∈ s, x ∈ A) → (∀ x ∈ t, x ∈ A) → s.sum = t.sum → s = t := by
  classical
  have : NeZero d := ⟨by omega⟩
  let L := FiniteField.Extension K p d
  let : Fintype L := Fintype.ofFinite _
  let M := Fintype.card K ^ d - 1
  have hcard : Nat.card L = Fintype.card K ^ d := by
    rw [← Nat.card_eq_fintype_card, FiniteField.natCard_extension]
  have hbig : 1 < Fintype.card K ^ d := one_lt_pow₀ Fintype.one_lt_card (by omega)
  have hM : 0 < M := by dsimp [M]; omega
  have hM' : M+1 = Fintype.card K ^ d := by dsimp [M]; omega
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element_of_finite_top K L
  have hdeg := (Field.primitive_element_iff_minpoly_natDegree_eq K θ).mp hθ
  change _ = Module.finrank K (FiniteField.Extension K p d) at hdeg
  rw [FiniteField.finrank_extension] at hdeg
  have hnθ (x : K) : θ ≠ algebraMap K L x := by
    intro heq
    rw [heq, minpoly.eq_X_sub_C, natDegree_X_sub_C] at hdeg
    omega
  have hθ₀ : θ ≠ 0 := by simpa using hnθ 0
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Lˣ)
  have hper : (g : L)^M = 1 := by
    rw [show M = Fintype.card L - 1 by rw [← Nat.card_eq_fintype_card, hcard]]
    exact FiniteField.pow_card_sub_one_eq_one _ g.ne_zero
  have he (x : K) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ M ∧ (x = 0 → k = 1) ∧
      (θ / (g : L)) * (g : L) ^ k = θ - algebraMap K L x := by
    by_cases h : x = 0
    · subst x; exact ⟨1, le_rfl, hM, fun _ ↦ rfl, by simp⟩
    let u : Lˣ := Units.mk0 ((θ - algebraMap K L x) / θ) (div_ne_zero (sub_ne_zero.mpr (hnθ x)) hθ₀)
    obtain ⟨k, hk, hku⟩ := mem_image.mp (mem_powers_iff_mem_range_orderOf.mp (hg u))
    have hku' : (g : L) ^ k = (θ - algebraMap K L x) / θ := by
      simpa only [Units.val_pow_eq_pow_val, u, Units.val_mk0] using congrArg Units.val hku
    refine ⟨k+1, by omega, ?_, fun hc ↦ (h hc).elim, ?_⟩
    · rw [mem_range] at hk
      have hle := orderOf_le_card (x := g)
      rw [Nat.card_units, hcard] at hle
      dsimp [M]; omega
    · rw [pow_succ, hku']
      calc
        _ = (θ / θ) * (((g : L) / g) * (θ - algebraMap K L x)) := by simp only [div_eq_mul_inv]; ring
        _ = _ := by simp [hθ₀]
  choose n hnlo hnhi hnzero hn using he
  have hn_inj : Function.Injective n := by
    intro x y hxy
    have hz : θ - algebraMap K L x = θ - algebraMap K L y := by rw [← hn x, ← hn y, hxy]
    exact (algebraMap K L).injective (sub_right_inj.mp hz)
  let B := univ.image n
  have hnot : M+1 ∉ B := by
    intro h
    obtain ⟨x, _, hx⟩ := mem_image.mp h
    have := hnhi x; omega
  refine ⟨insert (M+1) B, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | hb
    · rw [mem_Icc]; omega
    · obtain ⟨a, -, rfl⟩ := mem_image.mp hb
      exact mem_Icc.mpr ⟨hnlo _, (hnhi _).trans (by omega)⟩
  · simp only [card_insert_of_notMem hnot, B, card_image_of_injective _ hn_inj, card_univ]
  · intro s t hs ht hs' ht' heq
    apply cutMap_faithful hM _ heq
    have hlift (s : Multiset ℕ) (hs' : ∀ x ∈ s, x ∈ insert (M+1) B) :
        ∃ r : Multiset K, r.map n = s.map (cutMap M) := by
      apply exists_multiset_lift
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
      rcases mem_insert.mp (hs' x hx) with rfl | hxB
      · exact ⟨0, by simp [cutMap, hnzero 0 rfl]⟩
      · obtain ⟨a, -, rfl⟩ := mem_image.mp hxB
        have hne : n a ≠ M+1 := by have := hnhi a; omega
        exact ⟨a, by simp [cutMap, hne]⟩
    obtain ⟨s', es⟩ := hlift s hs'
    obtain ⟨t', et⟩ := hlift t ht'
    have hsc : s'.card = d := by simpa [hs] using congrArg Multiset.card es
    have htc : t'.card = d := by simpa [ht] using congrArg Multiset.card et
    have hroot := eq_of_eval (θ := θ) (by omega) hdeg hsc htc (show aeval θ (rootPoly s') = _ by
      rw [eval_rootPoly_with_scale n hn, eval_rootPoly_with_scale n hn, hsc, htc, es, et,
        pow_sum_cut hper, pow_sum_cut hper, heq])
    rw [← es, ← et, hroot]

end Erdos241.Bose
