import Submission.E773.AxisCaps15
import Submission.E773.TriangleFilter15

/-!
# Physical budgets for the one-heavy axis chart

The complementary periods and the product are those of `TrianglePeaks15.Chart`.
Half-factors below are literal *integer* quotients; in particular subtracting
squares is done in `ℤ`, before `natAbs`. No ordering of the slopes is required.
-/

namespace E773.AxisBudget15
open Finset TrianglePeaks15

/-- The natural gap used in slope selection is the absolute signed gap, in either order. -/
theorem dist_eq_natAbs (m n : ℕ) : m.dist n = ((m : ℤ) - n).natAbs := by
  rcases le_total m n with h | h
  · rw [Nat.dist_eq_sub_of_le h, Int.natAbs_natCast_sub_natCast_of_le h]
  · rw [Nat.dist_eq_sub_of_le_right h, Int.natAbs_natCast_sub_natCast_of_ge h]

/-- Change conventions (and the order of multiplication) without weakening separation. -/
theorem separation_iff_int {Y A m n : ℕ} :
    Y ≤ A * m.dist n ↔ (Y : ℤ) ≤ |(m : ℤ) - n| * A := by
  rw [dist_eq_natAbs, ← Int.natCast_natAbs, mul_comm _ (A : ℤ), ← Nat.cast_mul, Nat.cast_le]

theorem real_dist (m n : ℕ) : (m.dist n : ℝ) = |(m : ℝ) - n| := by
  simpa only [dist_eq_natAbs, Int.cast_natCast, Int.cast_abs, Int.cast_sub] using
    congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs ((m : ℤ) - n))

/-- Evenness is needed only if the absolute value is moved *outside* signed floor division. -/
theorem int_halves {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    (((m^2+n^2)/2 : ℕ) : ℤ) = ((m : ℤ)^2 + (n : ℤ)^2)/2 ∧
    ((((m : ℤ)^2 - (n : ℤ)^2).natAbs / 2 : ℕ) : ℤ) = |((m : ℤ)^2 - (n : ℤ)^2)/2| := by
  have hd : (2 : ℤ) ∣ (m : ℤ)^2 - (n : ℤ)^2 :=
    ((hm.natCast.pow).sub_odd (hn.natCast.pow)).two_dvd
  constructor
  · simp only [Int.natCast_ediv, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  · rw [← Int.natCast_natAbs, Int.natAbs_ediv_of_dvd hd]; rfl

private lemma dyadic {Y x : ℕ} (hx : x ∈ palette Y) : x ≤ Y ∧ Y ≤ 2*x :=
  ⟨(mem_Icc.mp (mem_filter.mp hx).1).2, (mem_filter.mp hx).2.2⟩

/-- The product estimate before separation. It also holds for dyadic endpoints
of mixed parity: off the diagonal `Y < m+n` absorbs the
one-unit rounding error in the last half. -/
private theorem dyadic_price {Y m n : ℕ} (hm : Y ≤ 2*m) (hn : Y ≤ 2*n) :
    Y^5 * m.dist n ≤ 64 * (m*n * ((m^2+n^2)/2) * (((m : ℤ)^2 - (n : ℤ)^2).natAbs/2)) := by
  have ha : Y^2 ≤ 4*(m*n) := by
    rw [sq]; exact (Nat.mul_le_mul hm hn).trans_eq (by ring)
  have hb : m*n ≤ (m^2+n^2)/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    exact_mod_cast (show (m : ℤ)*n*2 ≤ (m : ℤ)^2 + (n : ℤ)^2 by nlinarith [sq_nonneg ((m : ℤ)-n)])
  have hg : ((m : ℤ)^2 - (n : ℤ)^2).natAbs = (m+n) * m.dist n := by
    rw [sq_sub_sq, Int.natAbs_mul, ← Int.natCast_add, Int.natAbs_natCast, dist_eq_natAbs]
  have hc : Y * m.dist n ≤ 4 * (((m : ℤ)^2 - (n : ℤ)^2).natAbs/2) := by
    rw [hg]
    by_cases he : m = n
    · simp [he]
    · have hp : 0 < m.dist n := Nat.pos_of_ne_zero fun h => he (Nat.eq_of_dist_eq_zero h)
      have := Nat.mul_lt_mul_of_pos_right (show Y < m+n by omega) hp
      omega
  calc Y^5 * m.dist n = Y^2 * Y^2 * (Y * m.dist n) := by ring
       _ ≤ (4*(m*n)) * (4*((m^2+n^2)/2)) * (4*(((m : ℤ)^2 - (n : ℤ)^2).natAbs/2)) :=
         Nat.mul_le_mul (Nat.mul_le_mul ha (ha.trans (Nat.mul_le_mul_left _ hb))) hc
       _ = _ := by ring

/-- Product budget in `ℕ`, in the separation convention of a cost times a natural distance. -/
theorem product_nat {Y A m n : ℕ} (hm : m ∈ palette Y) (hn : n ∈ palette Y)
    (hsep : Y ≤ A * m.dist n) :
    Y^6 ≤ 64*A * (m*n * ((m^2+n^2)/2) * (((m : ℤ)^2 - (n : ℤ)^2).natAbs/2)) := by
  calc Y^6 = Y*Y^5 := by ring
       _ ≤ (A * m.dist n)*Y^5 := Nat.mul_le_mul_right _ hsep
       _ = A*(Y^5 * m.dist n) := by ring
       _ ≤ _ := (Nat.mul_le_mul_left A (dyadic_price (dyadic hm).2 (dyadic hn).2)).trans_eq (by ring)

/-- Signed integer version, including absolute value **after** floor division. -/
theorem product_int {Y A m n : ℕ} (hm : m ∈ palette Y) (hn : n ∈ palette Y)
    (hom : Odd m) (hon : Odd n) (hsep : (Y : ℤ) ≤ |(m : ℤ)-n| * A) :
    (Y : ℤ)^6 ≤ 64*(A : ℤ) * ((m : ℤ)*n * (((m : ℤ)^2 + (n : ℤ)^2)/2) *
      |((m : ℤ)^2 - (n : ℤ)^2)/2|) := by
  obtain ⟨hb, hc⟩ := int_halves hom hon
  rw [← hb, ← hc]
  exact_mod_cast product_nat hm hn (separation_iff_int.mpr hsep)

/-- A genuinely real separation cost is allowed. The cast is of the *natural
product*: this statement does not silently replace any floor by real division. -/
theorem product_real {Y m n : ℕ} {A : ℝ} (hm : m ∈ palette Y) (hn : n ∈ palette Y)
    (hA : 0 ≤ A) (hsep : (Y : ℝ) ≤ |(m : ℝ)-n| * A) :
    (Y : ℝ)^6 ≤ 64*A * ((m*n * ((m^2+n^2)/2) * (((m : ℤ)^2 - (n : ℤ)^2).natAbs/2) : ℕ) : ℝ) := by
  rw [← real_dist] at hsep
  have hh := dyadic_price (dyadic hm).2 (dyadic hn).2
  calc (Y : ℝ)^6 = Y^5 * (Y : ℝ) := by ring
       _ ≤ (Y : ℝ)^5 * ((m.dist n : ℝ)*A) := mul_le_mul_of_nonneg_left hsep (by positivity)
       _ = ((Y : ℝ)^5 * (m.dist n : ℝ)) * A := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_right (by exact_mod_cast hh : (Y : ℝ)^5 * m.dist n ≤
         64 * ((m*n * ((m^2+n^2)/2) * (((m : ℤ)^2 - (n : ℤ)^2).natAbs/2) : ℕ) : ℝ)) hA).trans_eq (by ring)

/-- The complementary periods for factored chart fields. No lower bound on
a gap or primality is used in this upper bound. -/
theorem q_le_rootN (F : Chart) {Y m n : ℕ} (hY : 2 ≤ Y) (hm : m ≤ Y) (hn : n ≤ Y)
    (ha : F.a = m*n) (hb : F.b = (m^2+n^2)/2) (hc : F.c = ((m : ℤ)^2 - (n : ℤ)^2).natAbs/2)
    (i : Fin 3) : F.q i ≤ rootN Y := by
  have hm2 := Nat.pow_le_pow_left hm 2
  have hn2 := Nat.pow_le_pow_left hn 2
  have h₀ : F.a ≤ Y^2 := by rw [ha, sq]; exact Nat.mul_le_mul hm hn
  have h₁ : F.b ≤ Y^2 := by rw [hb]; omega
  have h₂ : F.c ≤ Y^2 := by
    have h : ((m : ℤ)^2 - (n : ℤ)^2).natAbs ≤ Y^2 := by
      simpa only [Nat.cast_pow] using Int.natAbs_coe_sub_coe_le_of_le hm2 hn2
    rw [hc]; omega
  have hN : Y^2 * Y^2 ≤ rootN Y := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide : 2+2 ≤ 100)
  fin_cases i
  · exact (Nat.mul_le_mul h₁ h₂).trans hN
  · exact (Nat.mul_le_mul h₀ h₂).trans hN
  · exact (Nat.mul_le_mul h₀ h₁).trans hN

/-- The height and period inputs together; all three factor equalities are
`rfl` on the physical constructor. `flip` and the weights are irrelevant here. -/
theorem chart_geometry (F : Chart) {Y A m n : ℕ} (hY : 2 ≤ Y)
    (hm : m ∈ palette Y) (hn : n ∈ palette Y) (hsep : Y ≤ A * m.dist n)
    (ha : F.a = m*n) (hb : F.b = (m^2+n^2)/2) (hc : F.c = ((m : ℤ)^2 - (n : ℤ)^2).natAbs/2) :
    Y^6 ≤ 64*A * F.P ∧ ∀ i, F.q i ≤ rootN Y := by
  refine ⟨?_, q_le_rootN F hY (dyadic hm).1 (dyadic hn).1 ha hb hc⟩
  simpa only [Chart.P, ha, hb, hc] using product_nat hm hn hsep

/-- The same upper bound on the actual maximum period. -/
theorem max_q_le_rootN (F : Chart) {Y m n : ℕ} (hY : 2 ≤ Y) (hm : m ≤ Y) (hn : n ≤ Y)
    (ha : F.a = m*n) (hb : F.b = (m^2+n^2)/2) (hc : F.c = ((m : ℤ)^2 - (n : ℤ)^2).natAbs/2) :
    univ.sup F.q ≤ rootN Y :=
  Finset.sup_le fun i _ => q_le_rootN F hY hm hn ha hb hc i

/-- Normalized physical ℓ¹ mass. The denominator is the radius, not the box cardinality. -/
noncomputable abbrev massOne (Y : ℕ) (w : Wave) : ℝ :=
  (∑ z ∈ rootBox Y, ‖w z‖) / (rootN Y : ℝ)

theorem card_rootBox (Y : ℕ) : (rootBox Y).card = 2 * rootN Y := by
  have hz : (0 : ℤ) ∈ intBox (rootN Y) := by simp [intBox]
  rw [rootBox, card_erase_of_mem hz, intBox, Int.card_Icc]; omega

/-- The product-square formulation used in selecting rich labels is the same
energy as `Cap.derivEnergy`, with the same signed shift and a single factor `1/N`. -/
theorem derivEnergy_eq (Y : ℕ) (v : Wave) (t : ℤ) :
    Cap.derivEnergy Y v t = (∑ z ∈ rootBox Y, ‖v (z+t)‖^2 * ‖v z‖^2) / (rootN Y : ℝ) := by
  simp only [Cap.derivEnergy, massSq, Cap.delta, norm_mul, norm_star, mul_pow]

private theorem norm_part_le (p : Fin 2) (v : Wave) (z : ℤ) : ‖part p v z‖ ≤ ‖v z‖ := by
  unfold part; split <;> simp

/-- The mask can only remove energy, whether or not the tested wave is pointwise bounded. -/
theorem heavy_bounds {Y : ℕ} {f : Wave} {t : ℤ} {E : ℝ} (hf : Supported Y f)
    (hf₂ : massSq Y f ≤ 1) (hE : Cap.derivEnergy Y f t ≤ E) (p : Fin 2) :
    massSq Y (part p (Cap.delta t f)) ≤ E ∧ massOne Y (part p (Cap.delta t f)) ≤ 1 := by
  have hN := Nat.cast_nonneg (α := ℝ) (rootN Y)
  constructor
  · apply le_trans _ hE
    exact div_le_div_of_nonneg_right (sum_le_sum fun z _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_part_le p (Cap.delta t f) z) 2) hN
  · apply div_le_one_of_le₀ _ hN
    exact (sum_le_sum fun z _ => norm_part_le p (Cap.delta t f) z).trans (Cap.sum_norm_delta_le hf hf₂ t)

private theorem box_average_le_two (Y : ℕ) (v : ℤ → ℝ) (hv : ∀ z ∈ rootBox Y, v z ≤ 1) :
    (∑ z ∈ rootBox Y, v z) / (rootN Y : ℝ) ≤ 2 := by
  calc _ ≤ ((rootBox Y).card : ℝ) / (rootN Y : ℝ) := by
         apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
         simpa using sum_le_card_nsmul (rootBox Y) v 1 hv
       _ = 2 * ((rootN Y : ℝ) / rootN Y) := by rw [card_rootBox, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
       _ ≤ 2 := by simpa using mul_le_mul_of_nonneg_left (div_self_le_one (rootN Y : ℝ)) (by norm_num : (0:ℝ) ≤ 2)

/-- There is no support hypothesis on a bounded slot and no parity or sign
restriction on its shift. The factor two is the cardinality of the punctured box divided by `N`. -/
theorem bounded_bounds (Y : ℕ) {v : Wave} (hv : UnitBound v) (t : ℤ) (p : Fin 2) :
    massSq Y (part p (Cap.delta t v)) ≤ 2 ∧ massOne Y (part p (Cap.delta t v)) ≤ 2 := by
  have hn (z : ℤ) : ‖part p (Cap.delta t v) z‖ ≤ 1 := by
    apply (norm_part_le p _ z).trans
    simpa only [Cap.delta, norm_mul, norm_star, one_mul] using
      mul_le_mul (hv (z+t)) (hv z) (norm_nonneg _) zero_le_one
  refine ⟨box_average_le_two Y _ (fun z _ => ?_), box_average_le_two Y _ (fun z _ => hn z)⟩
  simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hn z) 2

/-- Physical input for `derivativeChart` and charts with the same weight field.
The gap and wave vectors are arbitrary; the identifying equation `hw` is
`fun _ _ => rfl` for `derivativeChart`. Index 0 alone pays a gap-energy cost. -/
theorem chart_weights (F : Chart) {Y : ℕ} {E : ℝ} (v : Fin 3 → Wave) (t : Fin 3 → ℤ)
    (hw : ∀ i p, F.w i p = part p (Cap.delta (t i) (v i)))
    (hf : Supported Y (v 0)) (hf₂ : massSq Y (v 0) ≤ 1)
    (hh : UnitBound (v 1)) (hk : UnitBound (v 2)) (hE : Cap.derivEnergy Y (v 0) (t 0) ≤ E) :
    (∀ i p, massSq Y (F.w i p) ≤ ![E, 2, 2] i) ∧
    (∀ i p, massOne Y (F.w i p) ≤ 2) ∧ ∀ p, massOne Y (F.w 0 p) ≤ 1 := by
  have h₀ (p) := heavy_bounds hf hf₂ hE p
  have h₁ (p) := bounded_bounds Y hh (t 1) p
  have h₂ (p) := bounded_bounds Y hk (t 2) p
  simp_rw [hw]
  refine ⟨?_, ?_, fun p => (h₀ p).2⟩ <;> intro i p <;> fin_cases i
  · exact (h₀ p).1
  · exact (h₁ p).1
  · exact (h₂ p).1
  · exact (h₀ p).2.trans one_le_two
  · exact (h₁ p).2
  · exact (h₂ p).2

/-- All four physical inputs to polynomial plane-peak extraction on an actual
axis, plus the sharper mass bound for the heavy slot. `A` (separation cost)
and `E` (energy cost) can be chosen independently. All four identifying
field equations are reflexive on the physical chart. -/
theorem physical_inputs (F : Chart) {Y A m n : ℕ} {E : ℝ} {d : ℤ} {f h k : Wave}
    (hY : 2 ≤ Y) (hm : m ∈ palette Y) (hn : n ∈ palette Y) (hsep : Y ≤ A * m.dist n)
    (hf : Supported Y f) (hf₂ : massSq Y f ≤ 1) (hh : UnitBound h) (hk : UnitBound k)
    (hE : Cap.derivEnergy Y f (2*(m : ℤ)*n*d) ≤ E)
    (ha : F.a = m*n) (hb : F.b = (m^2+n^2)/2) (hc : F.c = ((m : ℤ)^2 - (n : ℤ)^2).natAbs/2)
    (hw : ∀ i p, F.w i p = part p (Cap.delta
      (![2*(m : ℤ)*n*d, ((m : ℤ)^2+(n : ℤ)^2)*d, ((n : ℤ)^2-(m : ℤ)^2)*d] i) (![f,h,k] i))) :
    Y^6 ≤ 64*A * F.P ∧ (∀ i, F.q i ≤ rootN Y) ∧
    (∀ i p, massSq Y (F.w i p) ≤ ![E, 2, 2] i) ∧
    (∀ i p, massOne Y (F.w i p) ≤ 2) ∧ ∀ p, massOne Y (F.w 0 p) ≤ 1 := by
  obtain ⟨hp, hq⟩ := chart_geometry F hY hm hn hsep ha hb hc
  exact ⟨hp, hq, chart_weights F _ _ hw hf hf₂ hh hk hE⟩

end E773.AxisBudget15
