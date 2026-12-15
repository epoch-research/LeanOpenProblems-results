import Submission.CurveBase

/-! # The labelled union of parabolas

For each first coordinate `i` we take the graph of `x ↦ x²/uᵢ` and label
its points using `i` and the colour of `x/uᵢ`. For a fixed target we group
representations by the two first coordinates. On each exact antidiagonal
the sum `uᵢ + uⱼ` is fixed, so the resulting square-root counts can be
summed using `Balanced`, and label collisions are controlled by `RootBound`.
-/

namespace Erdos66
open Finset
noncomputable section

namespace Parabola

private abbrev Space (k p : ℕ) := ZMod k × ZMod p × ZMod p

variable {k p t s e h : ℕ}

private lemma param_nat (i : Fin k) :
    param p t i = ((t + 8 * i.val : ℕ) : ZMod p) := by
  simp [param, shift]

private lemma param_ne (ht : 0 < t) (hp : 2 * (t + 8 * k) + 2 < p) (i : Fin k) :
    param p t i ≠ 0 := by
  rw [param_nat, ← ZMod.val_pos, ZMod.val_cast_of_lt (by omega)]
  omega

private lemma param_add_ne (ht : 0 < t) (hp : 2 * (t + 8 * k) + 2 < p)
    (i j : Fin k) : param p t i + param p t j ≠ 0 := by
  rw [param_nat, param_nat, ← Nat.cast_add, ← ZMod.val_pos, ZMod.val_cast_of_lt (by omega)]
  omega

private def total (p t s : ℕ) : ZMod p := ((2 * t + 8 * s : ℕ) : ZMod p)

private lemma total_eq {ij : Fin k × Fin k} (hij : ij ∈ adPairs k s) :
    total p t s = param p t ij.1 + param p t ij.2 := by
  have hs := (mem_filter.mp hij).2
  rw [total, param_nat, param_nat, ← Nat.cast_add]
  congr 1
  omega

variable [NeZero k]

private def idx (x : ZMod k) : Fin k := ⟨x.val, x.val_lt⟩

private lemma idx_cast (i : Fin k) : idx (i.val : ZMod k) = i :=
  Fin.ext (ZMod.val_cast_of_lt i.isLt)

/-- The two first coordinates of a representation, as indices in `Fin k`. -/
private def indices (r x : ZMod k) : Fin k × Fin k := (idx x, idx (r - x))

private def diags (r : ZMod k) : Finset (Fin k × Fin k) :=
  adPairs k r.val ∪ adPairs k (r.val + k)

private lemma indices_mem (r x : ZMod k) : indices r x ∈ diags r := by
  have hadd : x + (r - x) = r := add_sub_cancel _ _
  simp only [diags, indices, idx, adPairs, mem_union, mem_filter, mem_univ, true_and]
  rcases lt_or_ge (x.val + (r - x).val) k with h | h
  · left
    exact (ZMod.val_add_of_lt h).symm.trans (congrArg ZMod.val hadd)
  · right
    simpa only [hadd] using ZMod.val_add_val_of_le h

private lemma indices_of_mem {r : ZMod k} {ij : Fin k × Fin k} (hij : ij ∈ diags r) :
    indices r (ij.1.val : ZMod k) = ij := by
  have hadd : (ij.1.val : ZMod k) + ij.2.val = r := by
    rw [← Nat.cast_add]
    simp [diags, adPairs] at hij
    rcases hij with h | h <;> simp [h]
  have hsub : r - (ij.1.val : ZMod k) = ij.2.val := by rw [← hadd, add_sub_cancel_left]
  simp [indices, hsub, idx_cast]

private lemma indices_injective (r : ZMod k) : Function.Injective (indices r) :=
  fun _ _ h ↦ ZMod.val_injective k (congrArg (fun ij : Fin k × Fin k ↦ ij.1.val) h)

private lemma card_diags (r : ZMod k) : #(diags r) = k := by
  have heq : diags r = univ.image (indices r) := by
    ext ij
    constructor
    · exact fun hij ↦ mem_image.mpr ⟨_, mem_univ _, indices_of_mem hij⟩
    · intro hij
      obtain ⟨x, _, rfl⟩ := mem_image.mp hij
      exact indices_mem r x
  rw [heq, card_image_of_injective _ (indices_injective r), card_univ, ZMod.card]

private lemma disjoint_diags (r : ZMod k) :
    Disjoint (adPairs k r.val) (adPairs k (r.val + k)) := by
  refine disjoint_left.mpr fun ij h₁ h₂ ↦ ?_
  have := NeZero.pos k
  simp [adPairs] at h₁ h₂
  omega

variable [Fact p.Prime]

private def point (t : ℕ) (i : ZMod k) (x : ZMod p) : Space k p :=
  (i, x, x ^ 2 / param p t (idx i))

private def points (k p t : ℕ) [NeZero k] [Fact p.Prime] : Finset (Space k p) :=
  univ.image fun w : ZMod k × ZMod p ↦ point t w.1 w.2

private lemma mem_points {w : Space k p} :
    w ∈ points k p t ↔ w.2.2 = w.2.1 ^ 2 / param p t (idx w.1) := by
  rcases w with ⟨i, x, y⟩
  simp [points, point, eq_comm]

private lemma card_points (k p t : ℕ) [NeZero k] [Fact p.Prime] :
    #(points k p t) = k * p := by
  have hinj : Function.Injective (fun w : ZMod k × ZMod p ↦ point t w.1 w.2) := by
    intro u v huv
    exact congrArg (fun w : Space k p ↦ (w.1, w.2.1)) huv
  rw [points, card_image_of_injective _ hinj, card_univ, Fintype.card_prod, ZMod.card, ZMod.card]

private def slope (t : ℕ) (w : Space k p) : ZMod p := w.2.1 / param p t (idx w.1)

private def label (t : ℕ) (c : ZMod p → ℕ) (w : Space k p) : ℕ :=
  Nat.pair w.1.val (c (slope t w))

private lemma label_eq {x y : Space k p} {c : ZMod p → ℕ} :
    label t c x = label t c y ↔ x.1 = y.1 ∧ c (slope t x) = c (slope t y) := by
  rw [label, label, Nat.pair_eq_pair, (ZMod.val_injective k).eq_iff]

private lemma card_labels (t : ℕ) (c : ZMod p → ℕ) :
    #((points k p t).image (label t c)) ≤ k * #(univ.image c) := by
  let T := (univ : Finset (ZMod k)) ×ˢ univ.image c
  calc
    _ ≤ #(T.image fun q ↦ Nat.pair q.1.val q.2) := by
      apply card_le_card
      refine image_subset_iff.mpr fun w _ ↦ mem_image.mpr ?_
      exact ⟨(w.1, c (slope t w)), mem_product.mpr
        ⟨mem_univ _, mem_image_of_mem c (mem_univ _)⟩, rfl⟩
    _ ≤ #T := card_image_le
    _ = _ := by rw [card_product, card_univ, ZMod.card]

/-- Completing the square in the sum of the two parabola heights. -/
private lemma square_iff {u v : ZMod p} (hu : u ≠ 0) (hv : v ≠ 0) (hd : u + v ≠ 0)
    (a b x : ZMod p) :
    x ^ 2 / u + (a - x) ^ 2 / v = b ↔
      (x / u - a / (u + v)) ^ 2 = v / u * (((u + v) * b - a ^ 2) / (u + v) ^ 2) := by
  have hid : v / (u * (u + v)) * (x ^ 2 / u + (a - x) ^ 2 / v - b) =
      (x / u - a / (u + v)) ^ 2 - v / u * (((u + v) * b - a ^ 2) / (u + v) ^ 2) := by
    field_simp
    ring
  calc
    _ ↔ v / (u * (u + v)) * (x ^ 2 / u + (a - x) ^ 2 / v - b) = 0 := by
      rw [mul_eq_zero, or_iff_right (div_ne_zero hv (mul_ne_zero hu hd)), sub_eq_zero]
    _ ↔ _ := by rw [hid, sub_eq_zero]

private def center (t s : ℕ) (z : Space k p) : ZMod p := z.2.1 / total p t s

private def delta (t s : ℕ) (z : Space k p) : ZMod p :=
  (total p t s * z.2.2 - z.2.1 ^ 2) / total p t s ^ 2

/-- Representations for which the two first coordinates are prescribed. -/
private def piece (t : ℕ) (z : Space k p) (ij : Fin k × Fin k) : Finset (Space k p) :=
  (reps (points k p t) z).filter fun w ↦ indices z.1 w.1 = ij

private lemma mem_piece (ht : 0 < t) (hp : 2 * (t + 8 * k) + 2 < p)
    {z w : Space k p} {ij : Fin k × Fin k} (hij : ij ∈ adPairs k s) :
    w ∈ piece t z ij ↔ w ∈ points k p t ∧ indices z.1 w.1 = ij ∧
      (slope t w - center t s z) ^ 2 = param p t ij.2 / param p t ij.1 * delta t s z := by
  rw [piece, mem_filter, mem_reps, and_assoc, @and_comm (z - w ∈ points k p t) _]
  refine and_congr_right fun hw ↦ and_congr_right fun hi ↦ ?_
  subst ij
  rw [mem_points, center, delta, total_eq hij]
  change z.2.2 - w.2.2 = (z.2.1 - w.2.1) ^ 2 / param p t (idx (z.1 - w.1)) ↔ _
  rw [mem_points.mp hw, sub_eq_iff_eq_add', eq_comm]
  exact square_iff (param_ne ht hp _) (param_ne ht hp _) (param_add_ne ht hp _ _) _ _ _

private lemma slope_inj (ht : 0 < t) (hp : 2 * (t + 8 * k) + 2 < p)
    {x y z : Space k p} {ij : Fin k × Fin k} (hx : x ∈ piece t z ij)
    (hy : y ∈ piece t z ij) (hxy : slope t x = slope t y) : x = y := by
  obtain ⟨hx, hix⟩ := mem_filter.mp hx
  obtain ⟨hy, hiy⟩ := mem_filter.mp hy
  have hi := indices_injective z.1 (hix.trans hiy.symm)
  rw [slope, slope, hi] at hxy
  have hx₂ := (div_left_inj' (param_ne ht hp _)).mp hxy
  refine Prod.ext hi (Prod.ext hx₂ ?_)
  rw [mem_points.mp (mem_reps.mp hx).1, mem_points.mp (mem_reps.mp hy).1, hi, hx₂]

/-- The offset of the first slope from the center bijects the piece with
square roots of a fixed field element. -/
private lemma card_piece (ht : 0 < t) (hp : 2 * (t + 8 * k) + 2 < p)
    (z : Space k p) {ij : Fin k × Fin k} (hi : ij ∈ diags z.1) (hij : ij ∈ adPairs k s) :
    (#(piece t z ij) : ℤ) =
      quadraticChar (ZMod p) (param p t ij.2 / param p t ij.1 * delta t s z) + 1 := by
  have hp' : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  rw [← quadraticChar_card_sqrts hp']
  congr 1
  refine card_bij (fun w _ ↦ slope t w - center t s z) ?_ ?_ ?_
  · intro w hw
    exact Set.mem_toFinset.mpr ((mem_piece ht hp hij).mp hw).2.2
  · intro x hx y hy heq
    exact slope_inj ht hp hx hy (sub_left_inj.mp heq)
  · intro v hv
    let i := (ij.1.val : ZMod k)
    let w := point t i ((v + center t s z) * param p t (idx i))
    have hsl : slope t w - center t s z = v := by
      dsimp only [slope, w, point]
      rw [mul_div_cancel_right₀ _ (param_ne ht hp _), add_sub_cancel_right]
    refine ⟨w, (mem_piece ht hp hij).mpr ⟨mem_points.mpr rfl, indices_of_mem hi, ?_⟩, hsl⟩
    rw [hsl]
    rw [Set.mem_toFinset] at hv
    exact hv

private lemma abs_char_le (a : ZMod p) : |quadraticChar (ZMod p) a| ≤ 1 := by
  rcases quadraticChar_isQuadratic (ZMod p) a with h | h | h <;> rw [h] <;> norm_num

private lemma char_ratio {u : ZMod p} (hu : u ≠ 0) (v : ZMod p) :
    quadraticChar (ZMod p) (v / u) = quadraticChar (ZMod p) u * quadraticChar (ZMod p) v := by
  calc
    _ = quadraticChar (ZMod p) (v / u * u ^ 2) := by
      rw [map_mul, quadraticChar_sq_one' hu, mul_one]
    _ = _ := by rw [sq, ← mul_assoc, div_mul_cancel₀ _ hu, map_mul, mul_comm]

/-- On an exact antidiagonal the error is the balanced sum of sign products
multiplied by the single character value at `delta t s z`. -/
private lemma diag_estimate (ht : 0 < t) (hp : 2 * (t + 8 * k) + 2 < p)
    {σ : Fin k → ℤ} (hs : ∀ i, legendreSym p (shift t i) = σ i) (he : Balanced σ e)
    (z : Space k p) (h : adPairs k s ⊆ diags z.1) :
    |((∑ ij ∈ adPairs k s, #(piece t z ij) : ℕ) : ℤ) - #(adPairs k s)| ≤ (e : ℤ) := by
  have hσ : ∀ i : Fin k, quadraticChar (ZMod p) (param p t i) = σ i := hs
  have hf (ij : Fin k × Fin k) (hij : ij ∈ adPairs k s) :
      (#(piece t z ij) : ℤ) = σ ij.1 * σ ij.2 * quadraticChar (ZMod p) (delta t s z) + 1 := by
    rw [card_piece ht hp z (h hij) hij, map_mul, char_ratio (param_ne ht hp _), hσ, hσ]
  rw [Nat.cast_sum, sum_congr rfl hf, sum_add_distrib, ← sum_mul, sum_const,
    nsmul_eq_mul, mul_one, add_sub_cancel_right, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_char_le _)).trans (he s)

private lemma rep_bounds (ht : 0 < t) (hp : 2 * (t + 8 * k) + 2 < p)
    {σ : Fin k → ℤ} (hs : ∀ i, legendreSym p (shift t i) = σ i) (he : Balanced σ e)
    (z : Space k p) :
    k ≤ #(reps (points k p t) z) + 2 * e ∧ #(reps (points k p t) z) ≤ k + 2 * e := by
  have hmap : Set.MapsTo (fun w : Space k p ↦ indices z.1 w.1)
      ↑(reps (points k p t) z) ↑(diags z.1) := fun w _ ↦ indices_mem z.1 w.1
  have hr : #(reps (points k p t) z) = ∑ ij ∈ diags z.1, #(piece t z ij) :=
    card_eq_sum_card_fiberwise hmap
  have hk := card_diags z.1
  rw [diags, sum_union (disjoint_diags z.1)] at hr
  rw [diags, card_union_of_disjoint (disjoint_diags z.1)] at hk
  have h₁ := abs_le.mp (diag_estimate ht hp hs he z (s := z.1.val) subset_union_left)
  have h₂ := abs_le.mp (diag_estimate ht hp hs he z (s := z.1.val + k) subset_union_right)
  omega

private lemma card_piece_le (ht : 0 < t) (hp : 2 * (t + 8 * k) + 2 < p)
    (z : Space k p) (ij : Fin k × Fin k) : #(piece t z ij) ≤ 2 := by
  rcases (piece t z ij).eq_empty_or_nonempty with h | ⟨w, hw⟩
  · simp [h]
  have hi : ij ∈ diags z.1 := (mem_filter.mp hw).2 ▸ indices_mem z.1 w.1
  have hij : ij ∈ adPairs k (ij.1.val + ij.2.val) := by simp [adPairs]
  suffices (#(piece t z ij) : ℤ) ≤ 1 + 1 by omega
  rw [card_piece ht hp z hi hij]
  exact add_le_add ((le_abs_self _).trans (abs_char_le _)) le_rfl

/-- Already the first label pins down the two first coordinates. -/
private lemma mult_bound (ht : 0 < t) (hp : 2 * (t + 8 * k) + 2 < p)
    (c : ZMod p → ℕ) (z : Space k p) (i j : ℕ) :
    #(fiber (points k p t) (label t c) z i j) ≤ 2 := by
  rcases (fiber (points k p t) (label t c) z i j).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  refine (card_le_card ?_).trans (card_piece_le ht hp z (indices z.1 x.1))
  intro y hy
  obtain ⟨hy, hyi, _⟩ := mem_fiber.mp hy
  have hi := (label_eq.mp (hyi.trans (mem_fiber.mp hx).2.1.symm)).1
  exact mem_filter.mpr ⟨hy, congrArg (indices z.1) hi⟩

/-- Exclude the zero-discriminant case, where there is no second root. -/
private def suspects (t s : ℕ) (c : ZMod p → ℕ) (z : Space k p) : Finset (Fin k × Fin k) :=
  if delta t s z = 0 then ∅ else rootBad t c (center t s z) (delta t s z) k s

omit [NeZero k] in
private lemma card_suspects {c : ZMod p → ℕ} (hc : RootBound k t c h)
    (z : Space k p) (s : ℕ) : #(suspects t s c z) ≤ h := by
  unfold suspects
  split
  · simp
  · exact hc _ _ ‹_› s

private lemma suspect_of_collision (ht : 0 < t) (hp : 2 * (t + 8 * k) + 2 < p)
    {c : ZMod p → ℕ} {z x y : Space k p} {ij : Fin k × Fin k} (hij : ij ∈ adPairs k s)
    (hx : x ∈ piece t z ij) (hy : y ∈ piece t z ij) (hne : y ≠ x)
    (heq : c (slope t y) = c (slope t x)) : ij ∈ suspects t s c z := by
  let v := slope t x - center t s z
  let w := slope t y - center t s z
  have hv : v ^ 2 = param p t ij.2 / param p t ij.1 * delta t s z :=
    ((mem_piece ht hp hij).mp hx).2.2
  have hw : w ^ 2 = param p t ij.2 / param p t ij.1 * delta t s z :=
    ((mem_piece ht hp hij).mp hy).2.2
  have hwv : w ≠ v := fun h ↦ hne (slope_inj ht hp hy hx (sub_left_inj.mp h))
  have hd : delta t s z ≠ 0 := by
    intro h
    rw [h, mul_zero, sq_eq_zero_iff] at hv hw
    exact hwv (hw.trans hv.symm)
  have hopp : w = -v := (sq_eq_sq_iff_eq_or_eq_neg.mp (hw.trans hv.symm)).resolve_left hwv
  rw [suspects, if_neg hd, rootBad]
  refine mem_filter.mpr ⟨hij, v, hv, ?_⟩
  rw [sub_eq_add_neg, ← hopp]
  simpa only [v, w, add_sub_cancel] using heq.symm

private lemma bad_indices (ht : 0 < t) (hp : 2 * (t + 8 * k) + 2 < p)
    {c : ZMod p → ℕ} {z x : Space k p} (hx : x ∈ bad (points k p t) (label t c) z) :
    indices z.1 x.1 ∈ suspects t z.1.val c z ∪ suspects t (z.1.val + k) c z := by
  obtain ⟨hx, y, hy, hne, heq, _⟩ := mem_bad.mp hx
  obtain ⟨hi, hc⟩ := label_eq.mp heq
  have hx' : x ∈ piece t z (indices z.1 x.1) := mem_filter.mpr ⟨hx, rfl⟩
  have hy' : y ∈ piece t z (indices z.1 x.1) := mem_filter.mpr ⟨hy, congrArg (indices z.1) hi⟩
  have h (s : ℕ) (had : indices z.1 x.1 ∈ adPairs k s) :=
    suspect_of_collision ht hp had hx' hy' hne hc
  exact mem_union.mpr ((mem_union.mp (indices_mem z.1 x.1)).imp (h _) (h _))

private lemma bad_bound (ht : 0 < t) (hp : 2 * (t + 8 * k) + 2 < p)
    {c : ZMod p → ℕ} (hc : RootBound k t c h) (z : Space k p) :
    #(bad (points k p t) (label t c) z) ≤ 4 * h := by
  let T := suspects t z.1.val c z ∪ suspects t (z.1.val + k) c z
  have hT : #T ≤ h + h := (card_union_le _ _).trans
    (Nat.add_le_add (card_suspects hc z _) (card_suspects hc z _))
  have hm : Set.MapsTo (fun w : Space k p ↦ indices z.1 w.1)
      ↑(bad (points k p t) (label t c) z) ↑T := fun _ hw ↦ bad_indices ht hp hw
  have hb : bad (points k p t) (label t c) z ⊆ reps (points k p t) z :=
    fun _ hw ↦ (mem_bad.mp hw).1
  rw [card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ ∑ _ij ∈ T, 2 := by
      refine sum_le_sum fun ij _ ↦ ?_
      exact (card_le_card (filter_subset_filter _ hb)).trans (card_piece_le ht hp z ij)
    _ ≤ 4 * h := by rw [sum_const, smul_eq_mul]; omega

end Parabola

open Parabola in
/-- The shifted parabolas give a regular labelled design in the product group. -/
theorem parabola_design {p k t e h : ℕ} [Fact p.Prime] [NeZero k]
    (ht : 0 < t) (hp : 2 * (t + 8 * k) + 2 < p) {σ : Fin k → ℤ}
    (hs : ∀ i, legendreSym p (shift t i) = σ i) (he : Balanced σ e)
    {c : ZMod p → ℕ} (hc : RootBound k t c h) :
    ∃ (S : Finset (ZMod k × ZMod p × ZMod p)) (l : ZMod k × ZMod p × ZMod p → ℕ),
      S.card = k * p ∧ (S.image l).card ≤ k * (Finset.univ.image c).card ∧
      Regular S l k (2 * e) (4 * h) := by
  refine ⟨points k p t, label t c, card_points k p t, card_labels t c, ?_⟩
  exact ⟨fun z ↦ (rep_bounds ht hp hs he z).1, fun z ↦ (rep_bounds ht hp hs he z).2,
    bad_bound ht hp hc, mult_bound ht hp c⟩

end
end Erdos66
