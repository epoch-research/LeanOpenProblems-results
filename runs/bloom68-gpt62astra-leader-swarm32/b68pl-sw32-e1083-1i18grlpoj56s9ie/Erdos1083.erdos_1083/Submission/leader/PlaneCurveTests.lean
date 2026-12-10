import Submission.Chardin

/-!
# Complete-intersection equations from a planar curve cap

A finite planar set having at most `B * h` points on every degree-`h` curve
lies in a complete intersection of two equations of degrees `O(B + 1)`.
The argument uses only the filtered dimension of bivariate polynomials and
factorization; it works over any field.
-/

noncomputable section
open MvPolynomial Module Finset UniqueFactorizationMonoid
open scoped Classical
namespace Erdos1083.PlaneCurveTests

variable {k : Type*} [Field k]
private abbrev Plane (k : Type*) := Fin 2 → k
private abbrev Poly (k : Type*) [Field k] := MvPolynomial (Fin 2) k
private abbrev V (k : Type*) [Field k] (D : ℕ) := restrictTotalDegree (Fin 2) k D

private theorem twice_dim (D : ℕ) : 2 * finrank k (V k D) = (D+2)*(D+1) := by
  rw [Chardin.finrank_restrictTotalDegree, Fintype.card_fin, Nat.choose_symm_add.symm]
  have he := Nat.cast_choose_two (K := ℚ) (2+D)
  push_cast at he
  exact_mod_cast (show 2 * (((2+D).choose 2 : ℕ) : ℚ) = ((D:ℚ)+2)*(D+1) by linarith)

private def restriction (S : Finset (Plane k)) (D : ℕ) : V k D →ₗ[k] (S → k) :=
  LinearMap.pi fun x : S => (aeval (R := k) x.val).toLinearMap.domRestrict (V k D)

private theorem restriction_apply {S : Finset (Plane k)} {D : ℕ} (q : V k D) (x : S) :
    restriction S D q x = eval x.val q.val := rfl

private theorem some_vanisher (Y : Finset (Plane k)) (D : ℕ)
    (h : Y.card < finrank k (V k D)) :
    ∃ f : Poly k, f ≠ 0 ∧ f.totalDegree ≤ D ∧ ∀ z ∈ Y, eval z f = 0 := by
  let ev := restriction Y D
  have hK : ev.ker ≠ ⊥ := by
    intro he
    have hi := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
    rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at hi
    omega
  obtain ⟨q, hq, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  refine ⟨q.val, fun he => hq0 (Subtype.ext he), (mem_restrictTotalDegree ..).mp q.property,
    fun z hz => ?_⟩
  exact congrFun (show ev q = 0 from hq) ⟨z, hz⟩

private theorem small_vanisher (Y : Finset (Plane k)) (B : ℕ)
    (hc : ∀ f : Poly k, f ≠ 0 → (Y.filter fun z => eval z f = 0).card ≤ B*f.totalDegree) :
    ∃ f : Poly k, f ≠ 0 ∧ f.totalDegree ≤ 2*(B+1) ∧ ∀ z ∈ Y, eval z f = 0 := by
  let D := 2*(B+1)
  obtain ⟨T, hT, ht⟩ := Y.exists_subset_card_eq (min_le_left _ (B*D+1))
  have hd := twice_dim (k := k) D
  have ht' : T.card ≤ B*D+1 := ht ▸ min_le_right _ _
  obtain ⟨p, hp, hdeg, he⟩ := some_vanisher T D (by dsimp [D] at *; nlinarith)
  have hle : T.card ≤ (Y.filter fun z => eval z p = 0).card :=
    card_le_card fun z hz => mem_filter.mpr ⟨hT hz, he z hz⟩
  have hbd := hle.trans ((hc p hp).trans (Nat.mul_le_mul_left B hdeg))
  have hTY : T = Y := Finset.eq_of_subset_of_card_le hT (by omega)
  exact ⟨p, hp, hdeg, hTY ▸ he⟩

private def mulBy (p : Poly k) (t : ℕ) : V k t →ₗ[k] V k (p.totalDegree + t) :=
  (((LinearMap.mul k _ p).comp (V k t).subtype).codRestrict _ fun q =>
    (mem_restrictTotalDegree ..).mpr ((totalDegree_mul ..).trans
      (Nat.add_le_add_left ((mem_restrictTotalDegree ..).mp q.property) _)))

/-- There is room modulo the equation of a curve to vanish on `t*deg` sites
without vanishing identically on the curve. -/
theorem curve_test {p : Poly k} (hp : p ≠ 0) (hpos : 0 < p.totalDegree)
    (t : ℕ) (Y : Finset (Plane k)) (hY : Y.card ≤ t*p.totalDegree) :
    ∃ g : Poly k, ¬ p ∣ g ∧ g.totalDegree ≤ p.totalDegree+t ∧ ∀ z ∈ Y, eval z g = 0 := by
  classical
  let h := p.totalDegree
  let ev := restriction Y (h+t)
  have hdim := ev.finrank_range_add_finrank_ker
  have hr : finrank k ev.range ≤ Y.card := by
    convert ev.range.finrank_le (R := k) using 1
    simp
  have hm := (mulBy p t).finrank_range_le
  have hlt : ¬ ev.ker ≤ (mulBy p t).range := by
    intro he
    have hn := Submodule.finrank_mono he
    have h1 := twice_dim (k := k) (h+t)
    have h2 := twice_dim (k := k) t
    change finrank k ev.range + finrank k ev.ker = finrank k (V k (h+t)) at hdim
    change finrank k (mulBy p t).range ≤ finrank k (V k t) at hm
    change Y.card ≤ t*h at hY
    change 0 < h at hpos
    nlinarith
  obtain ⟨q, hq, hle⟩ := Set.not_subset.mp hlt
  refine ⟨q.val, ?_, (mem_restrictTotalDegree ..).mp q.property, fun z hz => ?_⟩
  · rintro ⟨r, hpr⟩
    apply hle
    have hrd : r.totalDegree ≤ t := by
      by_cases he : r = 0
      · simp [he]
      have hqD := (mem_restrictTotalDegree ..).mp q.property
      rw [hpr, totalDegree_mul_of_isDomain hp he] at hqD
      exact Nat.le_of_add_le_add_left hqD
    exact ⟨⟨r, (mem_restrictTotalDegree ..).mpr hrd⟩, Subtype.ext hpr.symm⟩
  · exact congrFun (show ev q = 0 from hq) ⟨z, hz⟩

private theorem positive_degree {p : Poly k} (hp : Irreducible p) : 0 < p.totalDegree := by
  by_contra! hn
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hn)
  have hr : p.coeff 0 ≠ 0 := fun hh => hp.ne_zero (he.trans (by simp [hh]))
  apply hp.not_isUnit
  exact he.symm ▸ hr.isUnit.map (C : k →+* Poly k)

/-- Two coprime equations of degrees at most `8(B+1)` through a finite planar
set whose intersection with each degree-`h` curve has at most `Bh` elements.
The coefficient field need not be infinite or algebraically closed. -/
theorem exists_complete_intersection (Y : Finset (Fin 2 → k)) (B : ℕ)
    (hc : ∀ p : MvPolynomial (Fin 2) k, p ≠ 0 →
      (Y.filter fun z => eval z p = 0).card ≤ B*p.totalDegree) :
    ∃ f g : MvPolynomial (Fin 2) k, f ≠ 0 ∧ g ≠ 0 ∧ f.totalDegree ≤ 8*(B+1) ∧
      g.totalDegree ≤ 8*(B+1) ∧ (∀ z ∈ Y, eval z f = 0 ∧ eval z g = 0) ∧
      (∀ p, Irreducible p → p ∣ f → ¬ p ∣ g) := by
  classical
  by_cases hEmpty : Y = ∅
  · exact ⟨1, 1, one_ne_zero, one_ne_zero, by simp, by simp, by simp [hEmpty],
      fun p hp hd => (hp.not_isUnit (isUnit_iff_dvd_one.mpr hd)).elim⟩
  obtain ⟨f, h0, hfD, hf⟩ := small_vanisher Y B hc
  let : StrongNormalizationMonoid (Poly k) := UniqueFactorizationMonoid.strongNormalizationMonoid
  let F := (normalizedFactors f).toFinset
  have hprime {p} (h : p ∈ F) : Prime p := prime_of_normalized_factor p (Multiset.mem_toFinset.mp h)
  have hfor (z) (hz : z ∈ Y) : ∃ p ∈ F, eval z p = 0 := by
    have hZ := ((prod_normalizedFactors h0).map (eval z)).eq_zero_iff.mpr (hf z hz)
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hZ
    obtain ⟨p, hp, he⟩ := hZ
    exact ⟨p, Multiset.mem_toFinset.mpr hp, he⟩
  let rem (p : Poly k) := (F.erase p).prod id
  have hdiv (p : Poly k) : rem p ∣ f := by
    apply (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)).trans
    change F.prod id ∣ f
    rw [← Finset.prod_val, Multiset.toFinset_val]
    exact (Multiset.prod_dvd_prod_of_le (Multiset.dedup_le _)).trans (prod_normalizedFactors h0).dvd
  have hrem {p} (hp : p ∈ F) : ¬ p ∣ rem p := by
    intro hd
    obtain ⟨q, hq, hq'⟩ := ((hprime hp).dvd_finsetProd_iff _).mp hd
    obtain ⟨hne, hq⟩ := mem_erase.mp hq
    exact hne <| (mem_normalizedFactors_eq_of_associated (Multiset.mem_toFinset.mp hp)
      (Multiset.mem_toFinset.mp hq) ((hprime hp).irreducible.associated_of_dvd
        (hprime hq).irreducible hq')).symm
  have hex (p : F) := curve_test (hprime p.property).ne_zero
    (positive_degree (hprime p.property).irreducible) B _ (hc p.val (hprime p.property).ne_zero)
  choose g hg hd he using hex
  let term (p : F) := rem p.val * g p
  let G := ∑ p, term p
  have hdeg {p : Poly k} (hp : p ∈ F) : p.totalDegree ≤ f.totalDegree :=
    totalDegree_le_of_dvd_of_isDomain (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hp)) h0
  have hGD : G.totalDegree ≤ 8*(B+1) := by
    apply (totalDegree_finsetSum ..).trans
    apply Finset.sup_le
    intro p _
    have h1 := totalDegree_le_of_dvd_of_isDomain (hdiv p.val) h0
    have h2 := (totalDegree_mul (rem p.val) (g p)).trans (Nat.add_le_add h1 (hd p))
    have h3 := hdeg p.property
    dsimp only [term]
    omega
  have hG (p : F) : ¬ p.val ∣ G := by
    have ht : p.val ∣ ∑ q ∈ (univ.erase p), term q := by
      apply Finset.dvd_sum
      intro q hq
      have hq' : p.val ≠ q.val := fun he => (mem_erase.mp hq).1 (Subtype.ext he.symm)
      have hpd : p.val ∣ rem q.val := dvd_prod_of_mem id (mem_erase.mpr ⟨hq', p.property⟩)
      exact dvd_mul_of_dvd_left hpd _
    rw [show G = term p + ∑ q ∈ (univ.erase p), term q from
      (univ.add_sum_erase term (mem_univ p)).symm, dvd_add_left ht]
    intro hd
    exact ((hprime p.property).dvd_mul.mp hd).elim (hrem p.property) (hg p)
  obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr hEmpty
  obtain ⟨p, hp, _⟩ := hfor z hz
  refine ⟨f, G, h0, fun h => hG ⟨p, hp⟩ (h ▸ dvd_zero p), by omega, hGD, fun y hy =>
    ⟨hf y hy, ?_⟩, ?_⟩
  · obtain ⟨p, hp, hp0⟩ := hfor y hy
    change eval y (∑ q, term q) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro q _
    change eval y (rem q.val * g q) = 0
    rw [map_mul]
    by_cases hqp : p = q.val
    · exact mul_eq_zero_of_right _ (he q y (mem_filter.mpr ⟨hy, hqp ▸ hp0⟩))
    · apply mul_eq_zero_of_left
      change eval y (∏ x ∈ F.erase q.val, x) = 0
      rw [map_prod]
      exact Finset.prod_eq_zero (mem_erase.mpr ⟨hqp, hp⟩) hp0
  · intro p hp hpf
    obtain ⟨q, hq, hass⟩ := exists_mem_normalizedFactors_of_dvd h0 hp hpf
    exact fun hd => hG ⟨q, Multiset.mem_toFinset.mpr hq⟩ (hass.dvd'.trans hd)

end Erdos1083.PlaneCurveTests
