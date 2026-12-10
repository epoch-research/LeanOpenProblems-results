import Submission.BezoutPlane104
import Submission.SignMax104

/-! # Quadratic finite-transversal bound for planar polynomial sign components -/

noncomputable section
open Set Filter MvPolynomial SignMax104
namespace Erdos104.SignCount

variable {σ K : Type*} [Field K]

/-- Off a divisor of `P`, a pencil `b + v P` hits a prescribed factor for at most one `v`. -/
theorem finite_bad_tilts (b : MvPolynomial σ K) {P p : MvPolynomial σ K} (hp : ¬p ∣ P) :
    {v : K | p ∣ b + C v * P}.Finite := by
  apply Set.Subsingleton.finite
  intro v hv w hw
  by_contra h
  apply hp
  have hu : IsUnit (C (v-w) : MvPolynomial σ K) :=
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)).map C
  have heq : C (v-w) * P = b + C v * P - (b + C w * P) := by rw [map_sub]; ring
  exact hu.dvd_mul_left.mp (heq ▸ dvd_sub hv hw)

/-- A divisor of `f` with the same zeros as `f` off `P`, coprime to a generic pencil member. -/
theorem exists_clean_divisor (b P f : MvPolynomial σ K) (hf : f ≠ 0) :
    ∃ q : MvPolynomial σ K, q ∣ f ∧ (∀ x, eval x P ≠ 0 → eval x f = 0 → eval x q = 0) ∧
      ∀ᶠ v : K in cofinite, IsRelPrime q (b + C v * P) := by
  classical
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hf rfl).elim
  | h₂ u hu => exact ⟨u, dvd_rfl, fun _ _ h => h, Eventually.of_forall fun _ => hu.isRelPrime_left⟩
  | h₃ a p ha hp ih =>
    obtain ⟨q, hq, hz, hg⟩ := ih ha
    by_cases hd : p ∣ P
    · refine ⟨q, dvd_mul_of_dvd_right hq _, fun x hP hx => hz x hP ?_, hg⟩
      have hn : eval x p ≠ 0 := by
        obtain ⟨c, hc⟩ := hd
        intro he
        apply hP
        simp [hc, he]
      exact (mul_eq_zero.mp (map_mul (eval x) p a ▸ hx)).resolve_left hn
    · refine ⟨p*q, mul_dvd_mul_left _ hq, ?_, ?_⟩
      · intro x hP hx
        rw [map_mul] at hx ⊢
        rcases mul_eq_zero.mp hx with h | h
        · simp [h]
        · simp [hz x hP h]
      · have hgood : ∀ᶠ v : K in cofinite, ¬ p ∣ b + C v * P :=
          (finite_bad_tilts b hd).compl_mem_cofinite
        filter_upwards [hgood, hg] with v hv hrel
        exact (hp.irreducible.isRelPrime_iff_not_dvd.mpr hv).mul_left hrel

/-- All finite planar critical sets off `P` have size at most `(totalDegree P)^2`, for
one generic tilt working simultaneously for all such finite sets. -/
theorem exists_tilt_bound (P : SignMax104.Poly) :
    ∃ u v : ℝ, ∀ t : Finset Point, (∀ x ∈ t, IsTiltedCritical P u v x) → t.card ≤ P.totalDegree^2 := by
  classical
  by_cases hP : P = 0
  · refine ⟨0, 0, fun t ht => ?_⟩
    have hem : t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
      (ht x hx).1 (by rw [hP, map_zero])
    simp [hem]
  have hex : ∀ i : Fin 2, ∀ᶠ u : ℝ in cofinite, pderiv i P + C u * P ≠ 0 := by
    intro i
    have h : ¬ (0 : SignMax104.Poly) ∣ P := by simpa using hP
    simpa only [zero_dvd_iff] using (show ∀ᶠ u : ℝ in cofinite,
      ¬ (0 : SignMax104.Poly) ∣ pderiv i P + C u * P from (finite_bad_tilts (pderiv i P) h).compl_mem_cofinite)
  obtain ⟨u, hu⟩ := (hex 0).exists
  obtain ⟨q, hq, hz, hrel⟩ := exists_clean_divisor (pderiv 1 P) P (pderiv 0 P + C u * P) hu
  obtain ⟨v, hv, hv'⟩ := (hrel.and (hex 1)).exists
  refine ⟨u, v, fun t ht => ?_⟩
  calc
    t.card ≤ q.totalDegree * (pderiv 1 P + C v * P).totalDegree :=
      BezoutPlane.card_le_totalDegree_mul _ (ne_zero_of_dvd_ne_zero hu hq) hv' hv
        fun x hx => ⟨hz x (ht x hx).1 (ht x hx).2.1, (ht x hx).2.2⟩
    _ ≤ P.totalDegree ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul ((totalDegree_le_of_dvd_of_isDomain hq hu).trans
        (totalDegree_tilted_le P 0 u)) (totalDegree_tilted_le P 1 v)

/-- A finite transversal of different connected components of the strict boxed region. -/
theorem strict_box_component_bound {ι : Type*} [Fintype ι] (H : ι → SignMax104.Poly) (R : ℝ)
    (W : Finset Point) (hw : ∀ x ∈ W, x ∈ strictRegion R H)
    (hd : ∀ x ∈ W, ∀ y ∈ W, y ∈ connectedComponentIn (strictRegion R H) x → x = y) :
    W.card ≤ (4 + ∑ i, (H i).totalDegree)^2 := by
  classical
  obtain ⟨u, v, huv⟩ := exists_tilt_bound (objective R H)
  choose Y hY hsign hcrit using fun w : W => exists_critical_sameComponent H R u v
    (hw w w.prop).1 (hw w w.prop).2
  have hinj : Function.Injective Y := by
    intro x y h
    apply Subtype.ext
    apply hd x.val x.property y.val y.property
    have hxc := hY x
    rw [h] at hxc
    rw [(connectedComponentIn_eq hxc).trans (connectedComponentIn_eq (hY y)).symm]
    exact mem_connectedComponentIn (hw y y.prop)
  let t := Finset.univ.image Y
  have ht : ∀ x ∈ t, IsTiltedCritical (objective R H) u v x := by
    rintro x hx
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
    exact hcrit w
  calc
    W.card = t.card := by simp [t, Finset.card_image_of_injective _ hinj]
    _ ≤ _ := (huv t ht).trans (Nat.pow_le_pow_left (totalDegree_objective_le R H) 2)

/-- A finite set of representatives of different components of the strict nonvanishing locus. -/
theorem strict_component_bound {ι : Type*} [Fintype ι] (H : ι → SignMax104.Poly)
    (W : Finset Point) (hw : ∀ x ∈ W, ∀ i, eval x (H i) ≠ 0)
    (hd : ∀ x ∈ W, ∀ y ∈ W, y ∈ connectedComponentIn {z : Point | ∀ i, eval z (H i) ≠ 0} x → x = y) :
    W.card ≤ (4 + ∑ i, (H i).totalDegree)^2 := by
  obtain ⟨R, _, hr⟩ := exists_boxRadius W
  exact strict_box_component_bound H R W (fun x hx => ⟨hr x hx, hw x hx⟩) fun x hx y hy hxy =>
    hd x hx y hy (connectedComponentIn_mono x (fun _ hz => hz.2) hxy)

end Erdos104.SignCount
