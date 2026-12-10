import Submission.E773.CombLift
import Submission.E773.CycleGaps

/-!
# Pairing a true increment with its residue Fourier tail

The pullback of `CombLift.tailTable` by integer reduction pairs with the
*original* modulated weights to exactly `N * meanSq tail`. The two factors
of an increment are kept separate so `CycleGaps.energy_fourth` applies.
Periods, orientations and offsets may all depend on the selected gap.
-/

noncomputable section
namespace E773.TailPairing

open Finset CombLift
open scoped BigOperators ComplexConjugate

section Pairing
variable {q : ℕ} [NeZero q]

/-- Mixed Parseval, linear in the first argument. The spatial pairing is a
probability mean and the coefficient pairing is an unnormalized sum. -/
theorem parseval_pair (T H : ZMod q → ℂ) :
    (∑ r, T r * conj (H r)) / (q : ℂ) = ∑ k, coeff T k * conj (coeff H k) := by
  have adj (B : ZMod q → ℂ) :
      (∑ r, T r * conj (ZMod.dft B r)) / (q : ℂ) = ∑ k, coeff T k * conj (B k) := by
    simp only [ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, ← AddChar.inv_apply_eq_conj,
      ← AddChar.map_neg_eq_inv, neg_neg, coeff_apply, div_eq_inv_mul, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun r _ => ?_
    rw [mul_comm k r]; ring
  simpa only [coeff, LinearEquiv.apply_symm_apply] using adj (coeff H)

/-- Orthogonal projection onto the strict subthreshold modes. In particular,
this is an equality in `ℂ`, not an inequality after taking real parts. -/
theorem tail_pairing (s : ℝ) (T : ZMod q → ℂ) :
    (∑ r, T r * conj (tailTable s T r)) / (q : ℂ) = (meanSq (tailTable s T) : ℂ) := by
  rw [parseval_pair, meanSq, ← parseval_coeff (tailTable s T)]
  push_cast
  apply sum_congr rfl; intro k _
  rw [coeff_tailTable, Pi.sub_apply, mask]
  split_ifs <;> simp [Complex.mul_conj']

/-- Regroup the actual integer sum into residue classes, with no interval or
injectivity condition. The constants follow from the `q/N` in `classTable`. -/
theorem classTable_pairing (N : ℕ) (hN : 0 < N) (X : Finset ℤ) (w : Wave) (H : ZMod q → ℂ) :
    (∑ z ∈ X, w z * conj (H (z : ZMod q))) =
      (N : ℂ) * ((∑ r, classTable N X w r * conj (H r)) / (q : ℂ)) := by
  have hr (r : ZMod q) : classTable N X w r * conj (H r) =
      (q : ℂ) / N * ∑ z ∈ X with ((z : ℤ) : ZMod q) = r, w z * conj (H (z : ZMod q)) := by
    rw [classTable, mul_assoc, sum_mul]
    apply congrArg ((q : ℂ) / N * ·)
    exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
  simp_rw [hr]
  rw [← mul_sum, sum_fiberwise]
  field_simp [NeZero.ne (q : ℂ), (Nat.cast_ne_zero.mpr hN.ne' : (N : ℂ) ≠ 0)]

/-- Exact physical pairing for any complex weights on any finite integer set. -/
theorem classTable_tail_pairing (N : ℕ) (hN : 0 < N) (X : Finset ℤ) (w : Wave) (s : ℝ) :
    let R := tailTable s (classTable N X w : ZMod q → ℂ)
    (∑ z ∈ X, w z * conj (R (z : ZMod q))) = (N : ℂ) * (meanSq R : ℂ) := by
  intro R
  rw [classTable_pairing N hN X w R, tail_pairing]

end Pairing

/-- The two waves need not coincide. Conjugation is on the untranslated wave. -/
def increment (u v : Wave) (h z : ℤ) : ℂ := u (z + h) * conj (v z)

/-- A genuine modulated class table including the cutoff `X` in the integer sum. -/
def rowTable (q N : ℕ) (X : Finset ℤ) (u v : Wave) (h : ℤ) (β : ℝ) : ZMod q → ℂ :=
  classTable N X (fun z => increment u v h z * e (β * (z : ℝ)))

/-- Passage to the interval in the Cartesian cut needs only that the base
wave vanish on the part of `intBox N` outside `X`; there is no constraint on a Fourier table there. -/
theorem row_pairing_on {q : ℕ} [NeZero q] (N : ℕ) (hN : 0 < N) (X : Finset ℤ)
    (hX : X ⊆ intBox N) (u v : Wave) (hvX : ∀ a ∈ intBox N, a ∉ X → v a = 0)
    (s : ℝ) (h : ℤ) (β : ℝ) :
    let R := tailTable s (rowTable q N X u v h β)
    (∑ a ∈ intBox N, u (a+h) * (conj (v a) * (e (β * (a : ℝ)) * conj (R (a : ZMod q))))) =
      (N : ℂ) * (meanSq R : ℂ) := by
  intro R
  let w := fun z => increment u v h z * e (β * (z : ℝ))
  calc _ = ∑ a ∈ X, u (a+h) * (conj (v a) * (e (β * (a : ℝ)) * conj (R (a : ZMod q)))) :=
           (sum_subset hX (fun a ha hx => by simp [hvX a ha hx])).symm
       _ = ∑ a ∈ X, w a * conj (R (a : ZMod q)) := by
           apply sum_congr rfl; intro a _; simp only [w, increment, mul_assoc]
       _ = _ := classTable_tail_pairing N hN X w s

/-- At `rootBox Y`, the erased point produces no error: `Supported Y v`
forces `v 0 = 0`. The other wave need not be supported for this row identity. -/
theorem row_pairing {q : ℕ} [NeZero q] (Y : ℕ) (hN : 0 < rootN Y) (u v : Wave)
    (hv : Supported Y v) (s : ℝ) (h : ℤ) (β : ℝ) :
    let R := tailTable s (rowTable q (rootN Y) (rootBox Y) u v h β)
    (∑ a ∈ intBox (rootN Y), u (a+h) * (conj (v a) * (e (β * (a : ℝ)) * conj (R (a : ZMod q))))) =
      (rootN Y : ℂ) * (meanSq R : ℂ) :=
  row_pairing_on _ hN _ (erase_subset ..) u v (fun a _ => hv a) s h β

/-- Four-cycle control with arbitrary finite supports inside the box. There is
no coprimality, size or common-period hypothesis on the chosen registers. -/
theorem energy_fourth_on (N : ℕ) (hN : 0 < N) (X : Finset ℤ) (hX : X ⊆ intBox N)
    (G : Finset ℤ) (q : ℤ → ℕ) [∀ h, NeZero (q h)] (u v : Wave) (β : ℤ → ℝ) (s : ℝ)
    (hs : ∀ b ∉ intBox N, u b = 0) (hvX : ∀ a ∈ intBox N, a ∉ X → v a = 0)
    (hu : ∀ b ∈ intBox N, ‖u b‖ ≤ 1) (hv : ∀ a ∈ intBox N, ‖v a‖ ≤ 1) :
    let R := fun h => tailTable s (rowTable (q h) N X u v h (β h))
    (∑ h ∈ G, meanSq (R h))^4 ≤ 81 * ∑ t ∈ CycleGaps.filled N G,
      ‖CycleGaps.complete N β (fun h a => R h (a : ZMod (q h))) t‖ := by
  intro R
  exact CycleGaps.energy_fourth N hN G u (fun a => conj (v a)) β
    (fun h a => R h (a : ZMod (q h))) hs hu (fun a ha => by simpa using hv a ha)
    (fun h => meanSq (R h)) (fun _ _ => by unfold meanSq; positivity)
    (fun h _ => row_pairing_on N hN X hX u v hvX s h (β h))

/-- The canonical two-wave energy bound for arbitrary gap-dependent real frequencies. -/
theorem energy_fourth (Y : ℕ) (hN : 0 < rootN Y) (G : Finset ℤ) (q : ℤ → ℕ)
    [∀ h, NeZero (q h)] (u v : Wave) (β : ℤ → ℝ) (s : ℝ)
    (hsu : Supported Y u) (hsv : Supported Y v) (hu : UnitBound u) (hv : UnitBound v) :
    let N := rootN Y
    let R := fun h => tailTable s (rowTable (q h) N (rootBox Y) u v h (β h))
    (∑ h ∈ G, meanSq (R h))^4 ≤ 81 * ∑ t ∈ CycleGaps.filled N G,
      ‖CycleGaps.complete N β (fun h a => R h (a : ZMod (q h))) t‖ :=
  energy_fourth_on _ hN _ (erase_subset ..) G q u v β s
    (fun b hb => hsu b (fun hg => hb (mem_of_mem_erase hg))) (fun a _ => hsv a)
    (fun b _ => hu b) (fun a _ => hv a)

/-- `phase` and `e` agree definitionally, so the signed offset table is the
very same modulated row (no negation of the spatial argument). -/
theorem offsetTable_eq_rowTable (q : ℕ) (flip : Bool) (N : ℕ) (X : Finset ℤ)
    (u v : Wave) (h : ℤ) (θ : ℝ) :
    offsetTable q flip N X (increment u v h) θ = rowTable q N X u v h (frequency q flip θ) := rfl

/-- At an oriented coefficient the carrier is `±(θ+j)/q`, with the very
same two original waves in the normalized integer sum. -/
theorem coeff_offset_increment {q : ℕ} [NeZero q] (Y : ℕ) (u v : Wave) (h : ℤ)
    (flip : Bool) (θ : ℝ) (j : ℕ) :
    coeff (offsetTable q flip (rootN Y) (rootBox Y) (increment u v h) θ) (orient q flip j) =
      mean Y (fun z => u (z+h) * conj (v z) * e (frequency q flip (θ+j) * (z : ℝ))) :=
  coeff_offset flip _ _ (increment u v h) θ j

/-- Row identity on the literal `offsetTable`, for either sign of the carrier. -/
theorem offset_row_pairing {q : ℕ} [NeZero q] (Y : ℕ) (hN : 0 < rootN Y) (u v : Wave)
    (hv : Supported Y v) (s : ℝ) (h : ℤ) (flip : Bool) (θ : ℝ) :
    let N := rootN Y
    let R := tailTable s (offsetTable q flip N (rootBox Y) (increment u v h) θ)
    (∑ a ∈ intBox N, u (a+h) * (conj (v a) *
      (e (frequency q flip θ * (a : ℝ)) * conj (R (a : ZMod q))))) = (N : ℂ) * (meanSq R : ℂ) :=
  row_pairing Y hN u v hv s h (frequency q flip θ)

/-- End-to-end bound on the actual f228 offset tables. Both the sign and the
real offset may be chosen anew for each selected representative. -/
theorem offset_energy_fourth (Y : ℕ) (hN : 0 < rootN Y) (G : Finset ℤ) (q : ℤ → ℕ)
    [∀ h, NeZero (q h)] (u v : Wave) (flip : ℤ → Bool) (θ : ℤ → ℝ) (s : ℝ)
    (hsu : Supported Y u) (hsv : Supported Y v) (hu : UnitBound u) (hv : UnitBound v) :
    let N := rootN Y
    let R := fun h => tailTable s (offsetTable (q h) (flip h) N (rootBox Y) (increment u v h) (θ h))
    let β := fun h => frequency (q h) (flip h) (θ h)
    (∑ h ∈ G, meanSq (R h))^4 ≤ 81 * ∑ t ∈ CycleGaps.filled N G,
      ‖CycleGaps.complete N β (fun h a => R h (a : ZMod (q h))) t‖ :=
  energy_fourth Y hN G q u v (fun h => frequency (q h) (flip h) (θ h)) s hsu hsv hu hv

section Caps
variable {q : ℕ} [NeZero q]

/-- Every surviving Fourier coefficient is strictly below the threshold;
a coefficient exactly on the threshold was removed from the tail. -/
theorem norm_coeff_tail_lt (T : ZMod q → ℂ) {s : ℝ} (hs : 0 < s) (k : ZMod q) :
    ‖coeff (tailTable s T) k‖ < s := by
  rw [coeff_tailTable, Pi.sub_apply, mask]
  split_ifs with hk
  · simpa using hs
  · simpa using lt_of_not_ge (mt mem_teeth.mpr hk)

/-- The spectral projection is a contraction in probability mean square. -/
theorem meanSq_tail_le (s : ℝ) (T : ZMod q → ℂ) : meanSq (tailTable s T) ≤ meanSq T := by
  simp only [meanSq, ← parseval_coeff, coeff_tailTable, Pi.sub_apply, mask]
  apply sum_le_sum; intro k _
  split_ifs <;> simp

/-- Bound the physical tail via the *retained* coefficients only: each has
norm at least `s`, so their total norm costs at most `meanSq T / s`. -/
theorem norm_tail_le (T : ZMod q → ℂ) {s : ℝ} (hs : 0 < s) (r : ZMod q) :
    ‖tailTable s T r‖ ≤ ‖T r‖ + meanSq T / s := by
  let B := mask (teeth s (coeff T)) (coeff T)
  have hB (k : ZMod q) : ‖B k‖ ≤ ‖coeff T k‖ ^ 2 / s := by
    unfold B mask
    split_ifs with hk
    · apply (le_div_iff₀ hs).2
      exact (mul_le_mul_of_nonneg_left (mem_teeth.mp hk) (norm_nonneg _)).trans_eq (sq _).symm
    · simp [div_nonneg (sq_nonneg _) hs.le]
  have hd : ‖ZMod.dft B r‖ ≤ meanSq T / s := calc
    _ ≤ ∑ k, ‖ZMod.stdAddChar (-(k*r)) * B k‖ := norm_sum_le ..
    _ = ∑ k, ‖B k‖ := by simp [ZMod.stdAddChar_apply, Circle.norm_coe]
    _ ≤ ∑ k, ‖coeff T k‖ ^ 2 / s := sum_le_sum fun k _ => hB k
    _ = _ := by rw [← sum_div, parseval_coeff]
  change ‖ZMod.dft (coeff T - B) r‖ ≤ _
  rw [map_sub, Pi.sub_apply, LinearEquiv.apply_symm_apply]
  exact (norm_sub_le _ _).trans (add_le_add_right hd _)

/-- If a whole class table is bounded pointwise by `M`, then its probability
mean square is at most `M²`, regardless of its modulus. -/
theorem meanSq_le_sq (T : ZMod q → ℂ) {M : ℝ} (hT : ∀ r, ‖T r‖ ≤ M) : meanSq T ≤ M^2 := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  apply (div_le_iff₀ hq).2
  calc _ ≤ ∑ _r : ZMod q, M^2 := sum_le_sum fun r _ => pow_le_pow_left₀ (norm_nonneg _) (hT r) 2
       _ = _ := by simp [ZMod.card, mul_comm]

omit [NeZero q] in
/-- Packing a residue fibre: the `q`-long intervals beginning at the points
of the fibre are disjoint and fit in `[-N,N+q-1]`. -/
private theorem card_fiber_mul {N : ℕ} {X : Finset ℤ} (hX : X ⊆ intBox N) (r : ZMod q) :
    (X.filter (fun z : ℤ => (z : ZMod q) = r)).card * q ≤ 2*N + q := by
  let F := X.filter (fun z : ℤ => (z : ZMod q) = r)
  let f (p : ℤ × ℕ) := p.1 + (p.2 : ℤ)
  have hb : Set.MapsTo f ((F ×ˢ range q : Finset _) : Set (ℤ × ℕ)) (Icc (-(N : ℤ)) (N+q-1) : Finset ℤ) := by
    rintro ⟨x,i⟩ h
    obtain ⟨hx,hi⟩ := mem_product.mp h
    have hbox := mem_Icc.mp (hX (mem_filter.mp hx).1)
    have hi' := mem_range.mp hi
    apply mem_Icc.mpr; dsimp [f]; omega
  have hi : Set.InjOn f ((F ×ˢ range q : Finset _) : Set (ℤ × ℕ)) := by
    rintro ⟨x,i⟩ hxi ⟨y,j⟩ hyj he
    obtain ⟨hx,hi⟩ := mem_product.mp hxi
    obtain ⟨hy,hj⟩ := mem_product.mp hyj
    have he' : x + (i : ℤ) = y + (j : ℤ) := he
    have hm := congrArg (fun z : ℤ => (z : ZMod q)) he'
    have hij : (i : ZMod q) = (j : ZMod q) := by
      simpa only [Int.cast_add, Int.cast_natCast, (mem_filter.mp hx).2, (mem_filter.mp hy).2,
        add_right_inj] using hm
    have hij' := congrArg ZMod.val hij
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hi), Nat.mod_eq_of_lt (mem_range.mp hj)] at hij'
    cases hij'; cases add_right_cancel he'; rfl
  have hc := card_le_card_of_injOn f hb hi
  simpa only [F, card_product, card_range, Int.card_Icc, sub_add_cancel, sub_neg_eq_add,
    ← Nat.cast_add, Int.toNat_natCast, two_mul, add_right_comm N q N] using hc

/-- On a box of radius `N`, the actual `q/N`-normalized residue table of a
unit-bounded input is pointwise at most three as soon as `q ≤ N`. -/
theorem norm_classTable_le_three {N : ℕ} {X : Finset ℤ} (hX : X ⊆ intBox N) (hq : q ≤ N)
    (w : Wave) (hw : ∀ z ∈ X, ‖w z‖ ≤ 1) (r : ZMod q) : ‖classTable N X w r‖ ≤ 3 := by
  let F := X.filter (fun z : ℤ => (z : ZMod q) = r)
  have hF : ‖∑ z ∈ F, w z‖ ≤ (F.card : ℝ) := calc
    _ ≤ ∑ z ∈ F, ‖w z‖ := norm_sum_le ..
    _ ≤ ∑ _z ∈ F, (1 : ℝ) := sum_le_sum fun z hz => hw z (mem_filter.mp hz).1
    _ = _ := by simp
  have hc : F.card * q ≤ 3 * N := (card_fiber_mul hX r).trans (by omega)
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr ((NeZero.pos q).trans_le hq)
  rw [classTable, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  calc _ ≤ (q : ℝ) / N * F.card := mul_le_mul_of_nonneg_left hF (by positivity)
       _ = (F.card * (q : ℝ)) / N := by ring
       _ ≤ 3 := (div_le_iff₀ hN).2 (by exact_mod_cast hc)

/-- Consequences of a pointwise bound on a physical table, for use after
reducing the support or before identifying its particular wave factors. -/
private theorem caps_of_three (T : ZMod q → ℂ) (hT : ∀ r, ‖T r‖ ≤ 3) {s : ℝ} (hs : 0 < s) :
    meanSq T ≤ 9 ∧ rms (tailTable s T) ≤ 3 ∧ ∀ r, ‖tailTable s T r‖ ≤ 3 + 9/s := by
  have hE : meanSq T ≤ 9 := by simpa only [show (3 : ℝ)^2 = 9 by norm_num] using meanSq_le_sq T hT
  refine ⟨hE, (Real.sqrt_le_left (by norm_num)).2 ?_, fun r => (norm_tail_le T hs r).trans ?_⟩
  · exact (meanSq_tail_le s T).trans (by norm_num; exact hE)
  · exact add_le_add (hT r) (div_le_div_of_nonneg_right hE hs.le)

/-- In particular these caps hold for an offset table of *any* bounded
weight on the box, not just one supplied as an increment. -/
theorem offset_caps_on {N : ℕ} {X : Finset ℤ} (hX : X ⊆ intBox N) (hq : q ≤ N)
    (w : Wave) (hw : ∀ z ∈ X, ‖w z‖ ≤ 1) (flip : Bool) (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    let T := offsetTable q flip N X w θ
    (∀ r, ‖T r‖ ≤ 3) ∧ meanSq T ≤ 9 ∧ rms (tailTable s T) ≤ 3 ∧
      ∀ r, ‖tailTable s T r‖ ≤ 3 + 9/s := by
  intro T
  have hT (r : ZMod q) : ‖T r‖ ≤ 3 := norm_classTable_le_three hX hq _
    (fun z hz => by simpa only [norm_mul, norm_phase, mul_one] using hw z hz) r
  exact ⟨hT, caps_of_three T hT hs⟩

/-- Bounds needed by the bad and intermediate overlap estimates. The RMS
bound does not pay for individual small coefficients. -/
theorem row_caps {N : ℕ} {X : Finset ℤ} (hX : X ⊆ intBox N) (hq : q ≤ N)
    (u v : Wave) (hu : UnitBound u) (hv : UnitBound v) (h : ℤ) (β : ℝ) {s : ℝ} (hs : 0 < s) :
    let T := rowTable q N X u v h β
    (∀ r, ‖T r‖ ≤ 3) ∧ meanSq T ≤ 9 ∧ rms (tailTable s T) ≤ 3 ∧
      ∀ r, ‖tailTable s T r‖ ≤ 3 + 9/s := by
  intro T
  have hT (r : ZMod q) : ‖T r‖ ≤ 3 := by
    apply norm_classTable_le_three hX hq
    intro z _
    simp only [increment, norm_mul, show e = phase from rfl, norm_phase, mul_one, RCLike.norm_conj]
    simpa only [mul_one] using mul_le_mul (hu (z+h)) (hv z) (norm_nonneg _) zero_le_one
  exact ⟨hT, caps_of_three T hT hs⟩

/-- Literal canonical offset bounds, componentwise for any selected `h` with
`q ≤ rootN Y`. No hypothesis on the sign or the offset. -/
theorem offset_caps (Y : ℕ) (hq : q ≤ rootN Y) (u v : Wave) (hu : UnitBound u) (hv : UnitBound v)
    (h : ℤ) (flip : Bool) (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    let T := offsetTable q flip (rootN Y) (rootBox Y) (increment u v h) θ
    (∀ r, ‖T r‖ ≤ 3) ∧ meanSq T ≤ 9 ∧ rms (tailTable s T) ≤ 3 ∧
      ∀ r, ‖tailTable s T r‖ ≤ 3 + 9/s :=
  row_caps (erase_subset ..) hq u v hu hv h (frequency q flip θ) hs

end Caps
end E773.TailPairing
