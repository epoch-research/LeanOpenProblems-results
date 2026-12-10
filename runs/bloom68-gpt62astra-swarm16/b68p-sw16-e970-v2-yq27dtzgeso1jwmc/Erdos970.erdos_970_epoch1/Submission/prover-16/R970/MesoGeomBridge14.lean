import Submission.R970.Geometry14
import Submission.R970.RadialFreeze4
import Submission.R970.GeomBudget14

/-!
# From switched digital columns to geometric matches

The first switch is taken at each modulus separately. The terminal second
switch uses the *bounded representative at `P`*, not a further evaluation of
that digit in a different residue ring. The resulting agreement is exactly the
integer congruence used by `Det14.Matches`.
-/

namespace Erdos970.MesoGeom14
open Finset DigitalCRT4
open scoped Classical
noncomputable section

/-- Canonical integer representative of the first switch. At positive moduli
this applies to the row prime and to the terminal prime with the same formula. -/
abbrev pre {v : ℕ} (rv : ZMod v) (label : (q : ℕ) → ZMod q) (q : ℕ) : ℤ :=
  ((switchDigit v rv.val (label q)).val : ℤ)

/-- Reversing the first switch for any choice of signed physical representative. -/
theorem phase_modEq_pre {v q : ℕ} [NeZero q] (rv : ZMod v) (label : (p : ℕ) → ZMod p)
    {a : ℤ} (ha : (a : ZMod q) = label q) (h : v.Coprime q) :
    a ≡ (rv.val : ℤ) + (v : ℤ) * pre rv label q [ZMOD (q : ℤ)] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  simpa only [pre, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, ha] using
    (switchDigit_spec h rv.val (label q)).symm

/-- The canonical terminal ordinate is in the geometry box: only the upper
bound on `P` must come from terminal interval geometry. -/
theorem inBox_pre {v P : ℕ} (rv : ZMod v) (label : (q : ℕ) → ZMod q)
    {Z : ℝ} (hP : 0 < P) (hZ : (P : ℝ) ≤ 2 * Z) :
    Line14.InBox Z ((P : ℤ), pre rv label P) := by
  let : NeZero P := ⟨hP.ne'⟩
  change 1 ≤ (P : ℤ) ∧ ((P : ℤ) : ℝ) ≤ 2 * Z ∧ 0 ≤ ((switchDigit v rv.val (label P)).val : ℤ) ∧
    ((switchDigit v rv.val (label P)).val : ℤ) ≤ (P : ℤ)
  exact ⟨by omega, by simpa using hZ, Int.natCast_nonneg _, Int.ofNat_le.mpr (ZMod.val_lt _).le⟩

/-- Equality with the actual twice-switched trial digit, for *any* signed
integer predictor, iff the congruence at the graph point. Coprimality of `P`
with the row is essential for cancellation; neither prime hypothesis is used. -/
theorem switched_eq_iff_modEq {v P r : ℕ} [NeZero r] (hPr : P.Coprime r)
    (rv : ZMod v) (label : (q : ℕ) → ZMod q) (z : ℤ) :
    (z : ZMod r) = switchedDigit v P rv.val (switchDigit v rv.val (label P)).val (label r) ↔
      pre rv label r ≡ pre rv label P + (P : ℤ) * z [ZMOD (r : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  simp only [pre, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  let t := (switchDigit v rv.val (label P)).val
  let b := switchDigit v rv.val (label r)
  change (z : ZMod r) = switchDigit P t b ↔ b = (t : ZMod r) + (P : ZMod r) * z
  constructor
  · rintro h
    rw [h, switchDigit_spec hPr]
  · intro h
    unfold switchDigit
    rw [h, add_sub_cancel_left, mul_comm (P : ZMod r), mul_assoc, ZMod.coe_mul_inv_eq_one P hPr,
      mul_one]

/-- A prediction on the finite dependent alphabet, as a total function for
geometry. Its arbitrary extension by zero outside `R` is never tested. -/
def liftPrediction (R : Finset ℕ) (f : (r : ↥R) → ZMod r.val) (r : ℕ) : ℤ :=
  if h : r ∈ R then ((f ⟨r,h⟩).val : ℤ) else 0

/-- The p4 `univ.filter` on the row subtype and the geometric `Matches` have
identical cardinalities, including when the filter is empty. -/
theorem card_Matches_eq_rows {v P : ℕ} (R : Finset ℕ) (rv : ZMod v)
    (label : (q : ℕ) → ZMod q) (f : (r : ↥R) → ZMod r.val)
    (hR : ∀ r ∈ R, 0 < r) (hPr : ∀ r ∈ R, P.Coprime r) :
    (Det14.Matches R (pre rv label) (liftPrediction R f) ((P : ℤ), pre rv label P)).card =
      (univ.filter fun r : ↥R ↦ f r =
        switchedDigit v P rv.val (switchDigit v rv.val (label P)).val (label r.val)).card := by
  classical
  let hit := univ.filter fun r : ↥R ↦ f r =
    switchedDigit v P rv.val (switchDigit v rv.val (label P)).val (label r.val)
  suffices h : Det14.Matches R (pre rv label) (liftPrediction R f) ((P : ℤ), pre rv label P) =
      hit.map (Function.Embedding.subtype (· ∈ R)) by rw [h, card_map]
  ext r
  rw [Det14.mem_Matches]
  by_cases hr : r ∈ R
  · let : NeZero r := ⟨(hR r hr).ne'⟩
    have hc : ((liftPrediction R f r : ℤ) : ZMod r) = f ⟨r,hr⟩ := by
      simp only [liftPrediction, dif_pos hr, Int.cast_natCast, ZMod.natCast_zmod_val]
    have h := switched_eq_iff_modEq (hPr r hr) rv label (liftPrediction R f r)
    rw [hc] at h
    rw [and_iff_right hr, ← h, mem_map]
    constructor
    · intro e; exact ⟨⟨r,hr⟩, mem_filter.mpr ⟨mem_univ _,e⟩, rfl⟩
    · rintro ⟨⟨b,hb⟩,he,rfl⟩; exact (mem_filter.mp he).2
  · simp only [hr, false_and, false_iff, mem_map, Function.Embedding.subtype_apply]
    rintro ⟨i,_,rfl⟩
    exact hr i.property

/-- Canonical rational fits need no independent denominator-unit hypothesis
when the product congruence is used. This is the `GraphBridge.Fits` test on
physical natural labels. -/
theorem fit_iff_product (B : ℚ) (p : ℕ) (z : ℤ) :
    Pair14.Fit B p z ↔ (B.den : ℤ) * z ≡ B.num [ZMOD (p : ℤ)] :=
  ⟨And.right, fun h ↦ ⟨SourceLift14.Fits.den_coprime h,h⟩⟩

/-- Literal residue-field evaluation, *retaining the unit condition*.
Rational casting into `ZMod p` alone would incorrectly allow denominator `0`. -/
theorem fit_iff_zmod {p : ℕ} [Fact p.Prime] (B : ℚ) (z : ℤ) :
    Pair14.Fit B p z ↔ B.den.Coprime p ∧ (z : ZMod p) = (B : ZMod p) := by
  refine ⟨fun h ↦ ⟨h.1, SourceLift14.eq_cast_of_fit h.2⟩, fun ⟨hd,h⟩ ↦ ⟨hd,?_⟩⟩
  have hn : (B.den : ZMod p) ≠ 0 := fun e ↦
    (Fact.out : p.Prime).coprime_iff_not_dvd.mp hd.symm ((ZMod.natCast_eq_zero_iff ..).mp e)
  rw [Rat.cast_def] at h
  apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
  simpa only [Int.cast_mul, Int.cast_natCast, mul_comm] using (eq_div_iff hn).mp h

/-- Signed or unreduced natural representatives may be used at a physical
site, without allocating a second rational dictionary. -/
theorem fit_congr {p : ℕ} {a b : ℤ} (h : (a : ZMod p) = (b : ZMod p)) (B : ℚ) :
    Pair14.Fit B p a ↔ Pair14.Fit B p b := by
  have hc := ((ZMod.intCast_eq_intCast_iff ..).mp h).mul_left (B.den : ℤ)
  exact ⟨fun ha ↦ ⟨ha.1,hc.symm.trans ha.2⟩, fun hb ↦ ⟨hb.1,hc.trans hb.2⟩⟩

theorem dictionary_congr {R : Finset ℕ} {a b : ℕ → ℤ}
    (h : ∀ p ∈ R, (a p : ZMod p) = (b p : ZMod p)) (H beta : ℝ) :
    Pair14.dictionary H R a beta = Pair14.dictionary H R b beta := by
  ext B
  have hs : Pair14.fitSet R a B = Pair14.fitSet R b B := by
    ext r
    simp only [Pair14.mem_fitSet]
    exact and_congr_right fun hr ↦ fit_congr (h r hr) B
  simp only [Pair14.mem_dictionary, hs]

/-- Coherence in the residue ring gives the signed congruence on the frozen row.
The physical representative can be supplied without any second choice of lift. -/
theorem prefix_congr {m v : ℕ} (rv : ZMod v) {rm : ℤ}
    (h : (rv.val : ZMod m) = (rm : ZMod m)) : (rv.val : ℤ) ≡ rm [ZMOD (m : ℤ)] := by
  exact (ZMod.intCast_eq_intCast_iff ..).mp (by simpa only [Int.cast_natCast] using h)

/-- The two coprimality requirements for switching a row follow from the
single CRT coprimality assumption used in `D.physicalMean`. -/
theorem row_coprime_of_radius {ι : Type*} [Fintype ι] (D : RadialFreeze4.PrimeBox ι) {v P : ℕ}
    (hG : ∀ (x : D.Vertex) (r : ↥D.R), (v * P).Coprime (D.radius x r)) (r : ↥D.R) :
    v.Coprime r.val ∧ P.Coprime r.val := by
  let x : D.Vertex := fun i ↦ ⟨(D.axis_ne i).choose, (D.axis_ne i).choose_spec⟩
  have h := (hG x r).coprime_dvd_right (show r.val ∣ D.radius x r from dvd_mul_right ..)
  exact ⟨h.coprime_dvd_left (dvd_mul_right ..),h.coprime_dvd_left (dvd_mul_left ..)⟩

section Physical
variable (T : Finset (ℕ → ℤ)) (I R : Finset ℕ) (phase : ℕ → ℤ)
    {m v : ℕ} [NeZero v] (rv : ZMod v) (label : (p : ℕ) → ZMod p) {rm : ℤ}
    {H Z U J rho beta : ℝ}
    (hpI : ∀ P ∈ I, P.Prime) (hpR : ∀ r ∈ R, r.Prime)
    (hbox : ∀ P ∈ I, (P : ℝ) ≤ 2 * Z) (hm : 0 < m) (hmv : m ∣ v)
    (hcon : (rv.val : ℤ) ≡ rm [ZMOD (m : ℤ)])
    (hv : ∀ q ∈ I ∪ R, v.Coprime q) (hphase : ∀ q ∈ I ∪ R, (phase q : ZMod q) = label q)
    (hdense : ∀ P ∈ I, ∃ θ ∈ T, rho * R.card ≤
      ((Det14.Matches R (pre rv label) θ ((P : ℤ), pre rv label P)).card : ℝ))

include hpI hpR hbox hm hmv hcon hv hphase hdense

/-- Direct physical caller of `Geom14.no_source_le` on the decoded template
image. The existential description may be chosen separately at each terminal;
`T.card` is paid just once. No box, congruence, or density premise is needed
at a terminal outside the biased subpopulation `I`. -/
theorem no_source_le (hH : 1 ≤ H) (hZ : 1 ≤ Z) (hU : 0 < U) (hrho : 0 < rho)
    (hR : R.Nonempty) (hgt : ∀ P ∈ I, U < P) (hJ : (v : ℝ) * Z / H ≤ J)
    (hJH : J ≤ H) (hUH : 5 * U ≤ H)
    (he₁ : beta * R.card + Real.log (8 * Z ^ 2) / Real.log 2 ≤ (rho ^ 2 / 2) * R.card)
    (he₂ : Real.log (8 * Z ^ 2) / Real.log 2 ≤ (rho ^ 3 / 2) * R.card) :
    ((I.filter (fun P ↦ ¬ ∃ B ∈ Pair14.dictionary (H ^ 3) R phase beta,
      Pair14.Fit B P (phase P) ∧ ((SourceLift14.row B m rm).den : ℝ) * (1 + |(B : ℝ)| / H) ≤
        (1 + J) * (5 * U))).card : ℝ) ≤ T.card * (2 * (max (1 + 2 * Z / U) (2 / rho ^ 2) + 3) / rho ^ 3) := by
  apply Geom14.no_source_le T I R phase (pre rv label) (pre rv label) id hH hZ hU hrho hR hpR hpI hgt
    (fun P hP ↦ inBox_pre rv label (hpI P hP).pos (hbox P hP)) hm hmv hcon
    (Int.natCast_nonneg _) (Int.ofNat_lt.mpr rv.val_lt) hJ hJH hUH _ _ hdense he₁ he₂
  · intro P hP
    let : NeZero P := ⟨(hpI P hP).ne_zero⟩
    exact phase_modEq_pre rv label (hphase P (mem_union_left _ hP)) (hv P (mem_union_left _ hP))
  · intro r hr
    let : NeZero r := ⟨(hpR r hr).ne_zero⟩
    exact phase_modEq_pre rv label (hphase r (mem_union_right _ hr)) (hv r (mem_union_right _ hr))

/-- Pay the joint cost of the decoded image and the mode count at the
`GeomBudget14` scales. `hpay` has the orientation supplied by
`Grid4.DescriptionBudget.image`, so the caller never sums over terminals. -/
theorem paid_no_source_le {C N : ℝ} (b : GeomBudget14.Budget H C N) (M : ℕ)
    (hZlo : H ^ (9/25 : ℝ) ≤ Z) (hZhi : Z ≤ H ^ (9/20 : ℝ))
    (hrlo : (Real.log H) ^ (-C) ≤ rho) (hrhi : rho ≤ 1) (hR : N ≤ (R.card : ℝ))
    (hlo : ∀ P ∈ I, Z ≤ (P : ℝ)) (hJ : (v : ℝ) * Z / H ≤ J) (hJhi : J ≤ (Real.log H)^C)
    (hpay : (M : ℝ) * T.card ≤ H ^ (3/250000 : ℝ)) :
    (M : ℝ) * (GeomBudget14.noSource H rho I R phase m rm).card ≤ Z * H ^ (-1/12500 : ℝ) := by
  apply b.no_source_le_of_product T I R phase (pre rv label) (pre rv label) id hZlo hZhi hrlo hrhi hR hpR hpI
    (fun P hP ↦ (b.cutoff_lt hZlo).trans_le (hlo P hP))
    (fun P hP ↦ inBox_pre rv label (hpI P hP).pos (hbox P hP)) hm hmv hcon
    (Int.natCast_nonneg _) (Int.ofNat_lt.mpr rv.val_lt) hJ hJhi _ _ hdense M (by simpa only [mul_comm (M : ℝ)] using hpay)
  · intro P hP
    let : NeZero P := ⟨(hpI P hP).ne_zero⟩
    exact phase_modEq_pre rv label (hphase P (mem_union_left _ hP)) (hv P (mem_union_left _ hP))
  · intro r hr
    let : NeZero r := ⟨(hpR r hr).ne_zero⟩
    exact phase_modEq_pre rv label (hphase r (mem_union_right _ hr)) (hv r (mem_union_right _ hr))

end Physical

end
end Erdos970.MesoGeom14
