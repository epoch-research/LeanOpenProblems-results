import Submission.D.Base

/-!
# A uniform gap in the weight sum for additive labels

Write `w t` for the weight of a part divided by the total weight. Its cube
is bounded by the product of the three pair masses of `t`, computed with
independent labels from the respective vertex classes.

We apply AM–GM to **two** tags at once. If `i, j, k` are the signs of the
three coordinate differences, tilt the three pair masses for the two tags
by the cubes of `1 - d*i*j`, `1 + d*j*k`, `1 + d*k*i`, respectively.
On a full product of labels the odd terms cancel by symmetry. On distinct
additive tags the product of the three factors is at least `1 + d/2`.
Consequently, with `s = ∑ w` and `q = ∑ w²`, we get
`s² + (d/2) * (s² - q) ≤ 1 + 3*d²`. The hypothesis on missing vertices
bounds every `w t` away from one, so this costs a fixed amount in `s`.
-/

noncomputable section
namespace Erdos104.D

open Finset

namespace Young

lemma amgm {w p q r : ℝ} (hw : 0 ≤ w) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : w ^ 3 ≤ p * q * r) : 3 * w ≤ p + q + r := by
  let z := (↑(3 : ℕ) : ℝ)⁻¹
  have hz : 0 ≤ z := by unfold z; positivity
  have hroot : w ≤ p ^ z * q ^ z * r ^ z := by
    apply (pow_le_pow_iff_left₀ hw (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
    rw [mul_pow, mul_pow, Real.rpow_inv_natCast_pow hp (by decide),
      Real.rpow_inv_natCast_pow hq (by decide), Real.rpow_inv_natCast_pow hr (by decide)]
    exact h
  have hle := hroot.trans (Real.geom_mean_le_arith_mean3_weighted hz hz hz hp hq hr
    (by norm_num [z]))
  norm_num [z] at hle
  linarith

lemma tilted_amgm {w p q r a b c : ℝ} (hw : 0 ≤ w) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : w ^ 3 ≤ p * q * r) :
    3 * (w * (a * b * c)) ≤ p * a ^ 3 + q * b ^ 3 + r * c ^ 3 := by
  apply amgm (by positivity) (by positivity) (by positivity) (by positivity)
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (a * b * c) ^ 3)).trans_eq
    (by ring)

/-- The factor we seek to gain in the sum over two different tags. -/
def gain (d : ℝ) (t u : Tag) : ℝ := 1 + d / 2 - (if t = u then d / 2 else 0)

lemma sum_gain (T : Finset Tag) (w : Tag → ℝ) (d : ℝ) :
    ∑ v ∈ T ×ˢ T, w v.1 * w v.2 * gain d v.1 v.2 =
      (∑ t ∈ T, w t) ^ 2 * (1 + d / 2) - (∑ t ∈ T, w t ^ 2) * (d / 2) := by
  simp only [gain, mul_sub, mul_ite, mul_zero, sum_sub_distrib]
  congr 1
  · rw [← sum_mul, sum_product, sq, sum_mul_sum]
  · rw [sum_product, sum_mul]
    refine sum_congr rfl fun t ht => ?_
    simp [sum_ite_eq, ht, sq]

/-- If `s` is nearly one but every weight is at most `1 - 32*d`, the
contribution `s² - q` of distinct tags is too large. -/
lemma numeric_gap {s q d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 4)
    (hq : q ≤ s * (1 - 32 * d)) (hs : s ^ 2 * (1 + d / 2) - q * (d / 2) ≤ 1 + 3 * d ^ 2) :
    s ≤ 1 - d ^ 2 := by
  by_contra! h
  have hd2 : d ^ 2 ≤ d := by nlinarith
  have h1 : 1 / 2 ≤ s := by linarith
  have h2 : 30 * d ≤ s - (1 - 32 * d) := by linarith
  have h3 : 15 * d ≤ s ^ 2 - q := by
    linarith only [hq, mul_le_mul h1 h2 (by positivity) (by linarith)]
  linarith only [h, hs, sq_nonneg (s - 1), sq_pos_of_pos hd,
    mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ d / 2)]

lemma concentration {T : Finset Tag} {w : Tag → ℝ} {d : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1 / 4) (hw : ∀ t ∈ T, 0 ≤ w t)
    (hsmall : ∀ t ∈ T, w t ≤ 1 - 32 * d)
    (h : ∑ v ∈ T ×ˢ T, w v.1 * w v.2 * gain d v.1 v.2 ≤ 1 + 3 * d ^ 2) :
    ∑ t ∈ T, w t ≤ 1 - d ^ 2 := by
  rw [sum_gain] at h
  refine numeric_gap hd hd' ?_ h
  rw [sum_mul]
  exact sum_le_sum fun t ht => by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hsmall t ht) (hw t ht)

/-- The distribution of a single coordinate. -/
structure Law where
  supp : Finset ℝ
  mass : ℝ → ℝ
  nn (x : ℝ) : 0 ≤ mass x
  total : ∑ x ∈ supp, mass x = 1

abbrev Pair := ℝ × ℝ

def prodMass (A B : Law) (p : Pair) := A.mass p.1 * B.mass p.2

lemma prodMass_nn (A B : Law) (p : Pair) : 0 ≤ prodMass A B p :=
  mul_nonneg (A.nn _) (B.nn _)

lemma prodMass_total (A B : Law) : ∑ p ∈ A.supp ×ˢ B.supp, prodMass A B p = 1 := by
  unfold prodMass
  rw [sum_product, ← sum_mul_sum, A.total, B.total, one_mul]

lemma two_total (A B : Law) :
    ∑ v ∈ (A.supp ×ˢ B.supp) ×ˢ (A.supp ×ˢ B.supp),
      prodMass A B v.1 * prodMass A B v.2 = 1 := by
  rw [sum_product, ← sum_mul_sum, prodMass_total, one_mul]

/-- Tilt by a sign correlation of the two coordinates. -/
def tilt (d : ℝ) (p q : Pair) : ℝ :=
  1 + d * Real.sign (p.1 - q.1) * Real.sign (p.2 - q.2)

lemma abs_sign_le (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num

lemma abs_corr_le (d x y : ℝ) : |d * Real.sign x * Real.sign y| ≤ |d| := by
  rw [abs_mul, abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (abs_sign_le y)).trans
    (mul_le_of_le_one_right (abs_nonneg d) (abs_sign_le x))

lemma tilt_nn {d : ℝ} (hd : |d| ≤ 1) (p q : Pair) : 0 ≤ tilt d p q := by
  have h := (abs_le.mp ((abs_corr_le d (p.1 - q.1) (p.2 - q.2)).trans hd)).1
  unfold tilt
  linarith

lemma tilt_cubes (d : ℝ) (p q : Pair) :
    tilt d p q ^ 3 + tilt (-d) p q ^ 3 ≤ 2 * (1 + 3 * d ^ 2) := by
  unfold tilt
  linarith only [sq_le_sq.mpr (abs_corr_le d (p.1 - q.1) (p.2 - q.2))]

/-- Two independent draws of a pair, weighted by the cube of the tilt. -/
def test (A B : Law) (d : ℝ) (v : Pair × Pair) : ℝ :=
  prodMass A B v.1 * prodMass A B v.2 * tilt d v.1 v.2 ^ 3

lemma test_nn (A B : Law) {d : ℝ} (hd : |d| ≤ 1) (v : Pair × Pair) :
    0 ≤ test A B d v :=
  mul_nonneg (mul_nonneg (prodMass_nn _ _ _) (prodMass_nn _ _ _))
    (pow_nonneg (tilt_nn hd _ _) _)

def switch (v : Pair × Pair) : Pair × Pair := ((v.2.1, v.1.2), (v.1.1, v.2.2))

lemma switch_mem {S T : Finset ℝ} {v : Pair × Pair}
    (hv : v ∈ (S ×ˢ T) ×ˢ (S ×ˢ T)) : switch v ∈ (S ×ˢ T) ×ˢ (S ×ˢ T) := by
  simp only [switch, mem_product] at *
  exact ⟨⟨hv.2.1, hv.1.2⟩, hv.1.1, hv.2.2⟩

/-- Exchanging just the first coordinates preserves the product measure
and reverses the sign correlation, changing `d` to `-d`. -/
lemma test_symm (A B : Law) (d : ℝ) :
    ∑ v ∈ (A.supp ×ˢ B.supp) ×ˢ (A.supp ×ˢ B.supp), test A B d v =
    ∑ v ∈ (A.supp ×ˢ B.supp) ×ˢ (A.supp ×ˢ B.supp), test A B (-d) v := by
  refine sum_bij' (fun v _ => switch v) (fun v _ => switch v)
    (fun _ hv => switch_mem hv) (fun _ hv => switch_mem hv)
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro v _
  have ht : tilt (-d) (switch v).1 (switch v).2 = tilt d v.1 v.2 := by
    simp only [tilt, switch]
    rw [← neg_sub v.1.1 v.2.1, Real.sign_neg]
    ring
  unfold test
  rw [ht]
  simp only [switch, prodMass]
  ring

lemma test_sum (A B : Law) (d : ℝ) :
    ∑ v ∈ (A.supp ×ˢ B.supp) ×ˢ (A.supp ×ˢ B.supp), test A B d v ≤ 1 + 3 * d ^ 2 := by
  let S := (A.supp ×ˢ B.supp) ×ˢ (A.supp ×ˢ B.supp)
  have h : ∑ v ∈ S, (test A B d v + test A B (-d) v) ≤
      ∑ v ∈ S, prodMass A B v.1 * prodMass A B v.2 * (2 * (1 + 3 * d ^ 2)) := by
    refine sum_le_sum fun v _ => ?_
    unfold test
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (tilt_cubes d _ _)
      (mul_nonneg (prodMass_nn _ _ _) (prodMass_nn _ _ _))
  rw [sum_add_distrib, ← test_symm, ← sum_mul, two_total] at h
  linarith only [h]

/-- Any injective pair projection gives an upper bound by the full
product sum: all summands for missing pairs are nonnegative. -/
lemma test_restrict (A B : Law) {d : ℝ} (hd : |d| ≤ 1) {T : Finset Tag} (f : Tag → Pair)
    (hmem : ∀ t ∈ T, f t ∈ A.supp ×ˢ B.supp) (hinj : Set.InjOn f ↑T) :
    ∑ v ∈ T ×ˢ T, test A B d (f v.1, f v.2) ≤ 1 + 3 * d ^ 2 := by
  have hdbl : Set.InjOn (fun v : Tag × Tag => (f v.1, f v.2)) ↑(T ×ˢ T) := by
    rw [coe_product]
    exact hinj.prodMap hinj
  rw [← sum_image (f := test A B d) hdbl]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr ?_)
    (fun v _ _ => test_nn A B hd v)) (test_sum A B d)
  intro v hv
  exact mem_product.mpr ⟨hmem _ (mem_product.mp hv).1, hmem _ (mem_product.mp hv).2⟩

/-- For distinct tags the product of the tilts is either `1 + d`
(if a coordinate ties) or `(1 - d) * (1 + d)²`. -/
lemma sign_gain {d x y z : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 4)
    (h : x + y = z) (hne : x = 0 → y = 0 → False) :
    1 + d / 2 ≤ (1 + -d * Real.sign x * Real.sign y) *
      (1 + d * Real.sign y * Real.sign z) * (1 + d * Real.sign z * Real.sign x) := by
  have hlow : 1 + d / 2 ≤ (1 - d) * (1 + d) * (1 + d) := by
    have h2 : d ^ 2 ≤ d / 4 := by nlinarith
    have h3 : d ^ 3 ≤ d ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_right (show d ≤ 1 by linarith) (sq_nonneg d)]
    linarith only [h2, h3]
  -- Zero differences contribute only a single nontrivial factor.
  by_cases hx : x = 0
  · subst x
    rw [zero_add] at h
    subst z
    rcases Real.sign_apply_eq_of_ne_zero y (hne rfl) with hy | hy <;>
      rw [Real.sign_zero, hy] <;> linarith only [hd]
  by_cases hy : y = 0
  · subst y
    rw [add_zero] at h
    subst z
    rcases Real.sign_apply_eq_of_ne_zero x hx with hs | hs <;>
      rw [Real.sign_zero, hs] <;> linarith only [hd]
  rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy
  · rw [Real.sign_of_neg hx, Real.sign_of_neg hy, Real.sign_of_neg (show z < 0 by linarith)]
    linarith only [hlow]
  · rw [Real.sign_of_neg hx, Real.sign_of_pos hy]
    rcases Real.sign_apply_eq z with hz | hz | hz <;> rw [hz] <;> linarith only [hd, hlow]
  · rw [Real.sign_of_pos hx, Real.sign_of_neg hy]
    rcases Real.sign_apply_eq z with hz | hz | hz <;> rw [hz] <;> linarith only [hd, hlow]
  · rw [Real.sign_of_pos hx, Real.sign_of_pos hy, Real.sign_of_pos (show 0 < z by linarith)]
    linarith only [hlow]

def xy (t : Tag) : Pair := (t.1, t.2.1)
def yz (t : Tag) : Pair := (t.2.1, t.2.2)
def zx (t : Tag) : Pair := (t.2.2, t.1)

lemma pair_inj {T : Finset Tag} (h : ∀ t ∈ T, t.1 + t.2.1 = t.2.2) :
    Set.InjOn xy ↑T ∧ Set.InjOn yz ↑T ∧ Set.InjOn zx ↑T := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht u hu e
    obtain ⟨hx, hy⟩ := Prod.mk.inj e
    exact Prod.ext hx (Prod.ext hy (by linarith [h t ht, h u hu]))
  · intro t ht u hu e
    obtain ⟨hy, hz⟩ := Prod.mk.inj e
    exact Prod.ext (by linarith [h t ht, h u hu]) (Prod.ext hy hz)
  · intro t ht u hu e
    obtain ⟨hz, hx⟩ := Prod.mk.inj e
    exact Prod.ext hx (Prod.ext (by linarith [h t ht, h u hu]) hz)

lemma gain_le {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 4) {t u : Tag}
    (ht : t.1 + t.2.1 = t.2.2) (hu : u.1 + u.2.1 = u.2.2) :
    gain d t u ≤ tilt (-d) (xy t) (xy u) * tilt d (yz t) (yz u) * tilt d (zx t) (zx u) := by
  by_cases e : t = u
  · subst u
    simp [gain, tilt]
  rw [gain, if_neg e, sub_zero]
  refine sign_gain (x := t.1 - u.1) (y := t.2.1 - u.2.1) (z := t.2.2 - u.2.2)
    hd hd' (by linarith) ?_
  intro hx hy
  exact e (Prod.ext (sub_eq_zero.mp hx) (Prod.ext (sub_eq_zero.mp hy) (by linarith)))

lemma triple_test (A B C : Law) {w : Tag → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hcube : ∀ t, w t ^ 3 ≤ prodMass A B (xy t) * prodMass B C (yz t) * prodMass C A (zx t))
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 4) {t u : Tag}
    (ht : t.1 + t.2.1 = t.2.2) (hu : u.1 + u.2.1 = u.2.2) :
    3 * (w t * w u * gain d t u) ≤ test A B (-d) (xy t, xy u) +
      test B C d (yz t, yz u) + test C A d (zx t, zx u) := by
  have hd1 : |d| ≤ 1 := by rw [abs_of_pos hd]; linarith
  have hd2 : |-d| ≤ 1 := by rwa [abs_neg]
  have hwu := mul_nonneg (hw t) (hw u)
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (gain_le hd hd' ht hu) hwu) (by norm_num)) ?_
  unfold test
  refine tilted_amgm hwu (mul_nonneg (prodMass_nn _ _ _) (prodMass_nn _ _ _))
    (mul_nonneg (prodMass_nn _ _ _) (prodMass_nn _ _ _))
    (mul_nonneg (prodMass_nn _ _ _) (prodMass_nn _ _ _))
    (tilt_nn hd2 _ _) (tilt_nn hd1 _ _) (tilt_nn hd1 _ _) ?_
  rw [mul_pow]
  apply (mul_le_mul (hcube t) (hcube u) (pow_nonneg (hw u) _)
    (mul_nonneg (mul_nonneg (prodMass_nn _ _ _) (prodMass_nn _ _ _)) (prodMass_nn _ _ _))).trans_eq
  ring

/-- If the cube of each tag weight is controlled by the product of the three
pair masses, near equality in the weight sum forces a large individual tag. -/
lemma label_gap (A B C : Law) (T : Finset Tag) (w : Tag → ℝ) {d : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1 / 4) (hadd : ∀ t ∈ T, t.1 + t.2.1 = t.2.2)
    (hmem : ∀ t ∈ T, t.1 ∈ A.supp ∧ t.2.1 ∈ B.supp ∧ t.2.2 ∈ C.supp)
    (hw : ∀ t, 0 ≤ w t) (hsmall : ∀ t ∈ T, w t ≤ 1 - 32 * d)
    (hcube : ∀ t, w t ^ 3 ≤ prodMass A B (xy t) * prodMass B C (yz t) * prodMass C A (zx t)) :
    ∑ t ∈ T, w t ≤ 1 - d ^ 2 := by
  refine concentration hd hd' (fun t _ => hw t) hsmall ?_
  obtain ⟨ixy, iyz, izx⟩ := pair_inj hadd
  have hd1 : |d| ≤ 1 := by rw [abs_of_pos hd]; linarith
  have hd2 : |-d| ≤ 1 := by rwa [abs_neg]
  have hxy := test_restrict A B hd2 xy (fun t ht => mem_product.mpr
    ⟨(hmem t ht).1, (hmem t ht).2.1⟩) ixy
  have hyz := test_restrict B C hd1 yz (fun t ht => mem_product.mpr (hmem t ht).2) iyz
  have hzx := test_restrict C A hd1 zx (fun t ht => mem_product.mpr
    ⟨(hmem t ht).2.2, (hmem t ht).1⟩) izx
  have hsum : (∑ v ∈ T ×ˢ T, 3 * (w v.1 * w v.2 * gain d v.1 v.2)) ≤
      ∑ v ∈ T ×ˢ T, (test A B (-d) (xy v.1, xy v.2) + test B C d (yz v.1, yz v.2) +
        test C A d (zx v.1, zx v.2)) :=
    sum_le_sum fun _ hv => triple_test A B C hw hcube hd hd'
      (hadd _ (mem_product.mp hv).1) (hadd _ (mem_product.mp hv).2)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib] at hsum
  linarith only [hxy, hyz, hzx, hsum]

section Weights

variable {E F : System}

lemma wt_pos (h : E.Nonempty) : 0 < weight E := by
  have hx := card_pos.mpr (h.image fst)
  have hy := card_pos.mpr (h.image mid)
  have hz := card_pos.mpr (h.image lst)
  unfold weight gm
  positivity

lemma rel_nn (F E : System) : 0 ≤ weight F / weight E := by
  unfold weight gm
  positivity

/-- Fraction of a vertex class retained by a subsystem. -/
def frac (F E : System) (f : Edge → ℕ) : ℝ := (#(F.image f) : ℝ) / #(E.image f)

lemma frac_nn (F E : System) (f : Edge → ℕ) : 0 ≤ frac F E f := by
  unfold frac
  positivity

lemma frac_le (h : F ⊆ E) (f : Edge → ℕ) : frac F E f ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.mpr (card_le_card (image_subset_image h))) (Nat.cast_nonneg _)

lemma rel_cube (F E : System) : (weight F / weight E) ^ 3 =
    (frac F E fst * frac F E mid * frac F E lst) ^ 2 := by
  unfold weight frac
  rw [div_pow, cube (by positivity) (by positivity) (by positivity),
    cube (by positivity) (by positivity) (by positivity), ← div_pow,
    mul_div_mul_comm, mul_div_mul_comm]

lemma sq_prod_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx' : x ≤ 1) (hy' : y ≤ 1) (hz' : z ≤ 1) : (x * y * z) ^ 2 ≤ x := by
  have h : x * y * z ≤ x := (mul_le_of_le_one_right (mul_nonneg hx hy) hz').trans
    (mul_le_of_le_one_right hx hy')
  rw [sq]
  exact (mul_le_of_le_one_right (by positivity) (h.trans hx')).trans h

/-- Each retained fraction is at least `w³ ≥ 3*w - 2`, where
`w = weight F / weight E`. -/
lemma loss_le {f : Edge → ℕ} (hE : E.Nonempty) (hF : F ⊆ E)
    (hf : #(E.image f) ≤ N E) (h : (weight F / weight E) ^ 3 ≤ frac F E f) :
    (#(E.image f) : ℝ) - #(F.image f) ≤ 3 * (1 - weight F / weight E) * N E := by
  have hpos : (0 : ℝ) < #(E.image f) := Nat.cast_pos.mpr (card_pos.mpr (hE.image f))
  have ht : 3 * (weight F / weight E) - 2 ≤ frac F E f := by
    have hd := mul_nonneg (sq_nonneg (weight F / weight E - 1))
      (add_nonneg (rel_nn F E) (by norm_num : (0 : ℝ) ≤ 2))
    linarith only [hd, h]
  have hw : 0 ≤ 3 * (1 - weight F / weight E) := by linarith [frac_le hF f]
  exact le_trans (by linarith only [(le_div_iff₀ hpos).mp ht])
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hf) hw)

/-- Summing the three projection losses costs at most `9 * (1 - w) * N E`.
We choose `d ≤ η / (9 * 32)` for the concentration estimate. -/
lemma rel_small {η d : ℝ} (hd : 288 * d ≤ η) (hE : E.Nonempty) (hF : F ⊆ E)
    (hgap : ((size E : ℝ) - size F) ≥ η * N E) : weight F / weight E ≤ 1 - 32 * d := by
  have hb (f g k : Edge → ℕ) := sq_prod_le (frac_nn F E f) (frac_nn F E g) (frac_nn F E k)
    (frac_le hF f) (frac_le hF g) (frac_le hF k)
  have hx := loss_le (f := fst) hE hF (le_max_left _ _) (by rw [rel_cube]; exact hb fst mid lst)
  have hy := loss_le (f := mid) hE hF (le_max_of_le_right (le_max_left _ _)) (by
    rw [rel_cube, mul_comm (frac F E fst)]; exact hb mid fst lst)
  have hz := loss_le (f := lst) hE hF (le_max_of_le_right (le_max_right _ _)) (by
    rw [rel_cube, mul_comm _ (frac F E lst), ← mul_assoc]; exact hb lst fst mid)
  have hn : (0 : ℝ) < N E := Nat.cast_pos.mpr (lt_of_lt_of_le (card_pos.mpr (hE.image fst))
    (le_max_left _ _))
  simp only [size, Nat.cast_add] at hgap
  have hle : η ≤ 9 * (1 - weight F / weight E) :=
    le_of_mul_le_mul_right (by linarith only [hgap, hx, hy, hz]) hn
  linarith only [hd, hle]

/-- The law of the label of a uniformly chosen vertex of the given class. -/
def vertexLaw (hE : E.Nonempty) (f : Edge → ℕ) (a : ℕ → ℝ) : Law where
  supp := (E.image f).image a
  mass x := (#((E.image f).filter fun i => a i = x) : ℝ) / #(E.image f)
  nn _ := by positivity
  total := by
    rw [← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter,
      filter_true_of_mem (fun _ hi => mem_image_of_mem a hi), div_self]
    exact (Nat.cast_pos.mpr (card_pos.mpr (hE.image f))).ne'

lemma frac_le_mass (hE : E.Nonempty) (hF : F ⊆ E) (f : Edge → ℕ) (a : ℕ → ℝ)
    {x : ℝ} (hx : ∀ e ∈ F, a (f e) = x) : frac F E f ≤ (vertexLaw hE f a).mass x := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨e, he, rfl⟩ := mem_image.mp hi
  exact mem_filter.mpr ⟨mem_image_of_mem f (hF he), hx e he⟩

lemma mass_cycle (A B C : Law) (t : Tag) :
    prodMass A B (xy t) * prodMass B C (yz t) * prodMass C A (zx t) =
      (A.mass t.1 * B.mass t.2.1 * C.mass t.2.2) ^ 2 := by
  simp only [prodMass, xy, yz, zx]
  ring

/-- In each class the projections used by a tag need only be a subset
of the corresponding label fibre. -/
lemma part_cube (hE : E.Nonempty) (a b c : ℕ → ℝ) (t : Tag) :
    (weight (part E a b c t) / weight E) ^ 3 ≤
      prodMass (vertexLaw hE fst a) (vertexLaw hE mid b) (xy t) *
      prodMass (vertexLaw hE mid b) (vertexLaw hE lst c) (yz t) *
      prodMass (vertexLaw hE lst c) (vertexLaw hE fst a) (zx t) := by
  let F := part E a b c t
  have hs : F ⊆ E := filter_subset _ _
  have ht : ∀ e ∈ F, tag a b c e = t := fun _ he => (mem_filter.mp he).2
  have hx := frac_le_mass hE hs fst a (x := t.1) (fun e he => congrArg Prod.fst (ht e he))
  have hy := frac_le_mass hE hs mid b (x := t.2.1)
    (fun e he => congrArg (fun u : Tag => u.2.1) (ht e he))
  have hz := frac_le_mass hE hs lst c (x := t.2.2)
    (fun e he => congrArg (fun u : Tag => u.2.2) (ht e he))
  rw [rel_cube, mass_cycle]
  exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg (frac_nn _ _ _) (frac_nn _ _ _)) (frac_nn _ _ _))
    (mul_le_mul (mul_le_mul hx hy (frac_nn _ _ _) (Law.nn _ _)) hz (frac_nn _ _ _)
      (mul_nonneg (Law.nn _ _) (Law.nn _ _))) _

end Weights
end Young

open Young in
theorem weight_gap (η : ℝ) (he : 0 < η) : ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
  ∀ {E : System} {a b c : ℕ → ℝ}, labels a b c E →
    (∀ t ∈ E.image (tag a b c), ((size E : ℝ) - size (part E a b c t)) ≥ η * N E) →
    (∑ t ∈ E.image (tag a b c), weight (part E a b c t)) ≤ (1 - κ) * weight E := by
  let d := min (1 / 4 : ℝ) (η / 288)
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hd' : d ≤ 1 / 4 := min_le_left _ _
  have hdη : 288 * d ≤ η := by linarith [show d ≤ η / 288 from min_le_right _ _]
  have hk : d ^ 2 < 1 := by nlinarith
  refine ⟨d ^ 2, sq_pos_of_pos hd, hk, ?_⟩
  intro E a b c hl hgap
  rcases E.eq_empty_or_nonempty with hE | hE
  · rw [hE, image_empty, sum_empty]
    exact mul_nonneg (sub_nonneg.mpr hk.le) (by unfold weight gm; positivity)
  rw [← div_le_iff₀ (wt_pos hE), sum_div]
  refine label_gap (vertexLaw hE fst a) (vertexLaw hE mid b) (vertexLaw hE lst c)
    _ _ hd hd' ?_ ?_ (fun _ => rel_nn _ _) (fun t ht =>
      rel_small hdη hE (filter_subset _ _) (hgap t ht)) (part_cube hE a b c)
  · intro t ht
    obtain ⟨e, he, rfl⟩ := mem_image.mp ht
    exact hl e he
  · intro t ht
    obtain ⟨e, he, rfl⟩ := mem_image.mp ht
    exact ⟨mem_image_of_mem a (mem_image_of_mem fst he),
      mem_image_of_mem b (mem_image_of_mem mid he), mem_image_of_mem c (mem_image_of_mem lst he)⟩

end Erdos104.D
