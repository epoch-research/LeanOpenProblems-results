import Mathlib

/-!
# Finite lattice squares and transverse strips

The first coordinate of a site is time; `hits m b l` tests *vertical* error from
`y = b + m*t`. All finite windows are centered at actual (possibly negative)
integer sites. No rounding of the slopes or intercepts is needed.
-/

namespace Erdos101.StripLattice

def axis (z : ℤ) (r : ℕ) : Finset ℤ :=
  letI : Preorder ℤ := Int.instLinearOrder.toPreorder
  Finset.Icc (z - r) (z + r)

@[simp] theorem mem_axis {z t : ℤ} {r : ℕ} : t ∈ axis z r ↔ |t - z| ≤ (r : ℤ) := by
  simp only [axis, Finset.mem_Icc, abs_le]
  omega

@[simp] theorem card_axis (z : ℤ) (r : ℕ) : (axis z r).card = 2 * r + 1 := by
  rw [axis, Int.card_Icc]
  omega

def box (c : ℤ × ℤ) (r : ℕ) : Finset (ℤ × ℤ) := axis c.1 r ×ˢ axis c.2 r

@[simp] theorem mem_box {x c : ℤ × ℤ} {r : ℕ} :
    x ∈ box c r ↔ |x.1 - c.1| ≤ (r : ℤ) ∧ |x.2 - c.2| ≤ (r : ℤ) := by
  simp only [box, Finset.mem_product, mem_axis]

theorem mem_box_real {x c : ℤ × ℤ} {r : ℕ} :
    x ∈ box c r ↔ |(x.1 : ℝ) - c.1| ≤ r ∧ |(x.2 : ℝ) - c.2| ≤ r := by
  rw [mem_box]
  norm_cast

@[simp] theorem card_box (c : ℤ × ℤ) (r : ℕ) : (box c r).card = (2 * r + 1) ^ 2 := by
  simp [box, pow_two]

def hits (m b : ℝ) (l : ℕ) (x : ℤ × ℤ) : Prop := |b + m * x.1 - x.2| ≤ l

noncomputable instance (m b : ℝ) (l : ℕ) (x : ℤ × ℤ) : Decidable (hits m b l x) :=
  inferInstanceAs (Decidable (|b + m * x.1 - x.2| ≤ (l : ℝ)))

noncomputable def sites (c : ℤ × ℤ) (r : ℕ) (m b : ℝ) (l : ℕ) : Finset (ℤ × ℤ) :=
  (box c r).filter (hits m b l)

@[simp] theorem mem_sites {x c : ℤ × ℤ} {r l : ℕ} {m b : ℝ} :
    x ∈ sites c r m b l ↔ x ∈ box c r ∧ hits m b l x := Finset.mem_filter

noncomputable def commonSites (c : ℤ × ℤ) (r : ℕ) (m b m' b' : ℝ) (l : ℕ) :
    Finset (ℤ × ℤ) := sites c r m b l ∩ sites c r m' b' l

@[simp] theorem mem_commonSites {x c : ℤ × ℤ} {r l : ℕ} {m b m' b' : ℝ} :
    x ∈ commonSites c r m b m' b' l ↔ x ∈ box c r ∧ hits m b l x ∧ hits m' b' l x := by
  simp only [commonSites, Finset.mem_inter, mem_sites, and_assoc, and_left_comm, and_self_left]

theorem mem_axis_floor_of_abs_sub_le {v : ℝ} {y : ℤ} {l : ℕ} (h : |v - y| ≤ l) :
    y ∈ axis ⌊v⌋ l := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have hlo := Int.floor_mono (show v - l ≤ (y : ℝ) by linarith)
  have hhi := Int.floor_mono (show (y : ℝ) ≤ v + l by linarith)
  exact Finset.mem_Icc.mpr ⟨by simpa only [Int.floor_sub_natCast, Int.floor_intCast] using hlo,
    by simpa only [Int.floor_add_natCast, Int.floor_intCast] using hhi⟩

theorem card_fiber_le (s : Finset (ℤ × ℤ)) {m b : ℝ} {l : ℕ}
    (hs : ∀ x ∈ s, hits m b l x) (t : ℤ) :
    (s.filter (fun x => x.1 = t)).card ≤ 2 * l + 1 := by
  let row := ({t} : Finset ℤ) ×ˢ axis ⌊b + m * t⌋ l
  have hsub : s.filter (fun x => x.1 = t) ⊆ row := by
    intro x hx
    obtain ⟨hx, ht⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr ht, ?_⟩
    rw [← ht]
    exact mem_axis_floor_of_abs_sub_le (hs x hx)
  simpa [row] using Finset.card_le_card hsub

theorem card_sites_le (c : ℤ × ℤ) (r : ℕ) (m b : ℝ) (l : ℕ) :
    (sites c r m b l).card ≤ (2 * r + 1) * (2 * l + 1) := by
  have ht : ∀ x ∈ sites c r m b l, x.1 ∈ axis c.1 r :=
    fun _ hx => (Finset.mem_product.mp (mem_sites.mp hx).1).1
  have hf := Finset.card_le_mul_card_image_of_maps_to ht (2 * l + 1)
    (fun t _ => card_fiber_le _ (fun _ hx => (mem_sites.mp hx).2) t)
  simpa only [card_axis, mul_comm (2 * l + 1)] using hf

theorem card_sites_le_real (c : ℤ × ℤ) (r : ℕ) (m b : ℝ) (l : ℕ) :
    ((sites c r m b l).card : ℝ) ≤ (2 * (r : ℝ) + 1) * (2 * (l : ℝ) + 1) := by
  exact_mod_cast card_sites_le c r m b l

theorem card_sites_le_scaled (c : ℤ × ℤ) {r : ℕ} (m b : ℝ) {l : ℕ}
    (hr : 0 < r) (hl : 0 < l) : ((sites c r m b l).card : ℝ) ≤ 9 * r * l := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  calc
    _ ≤ (2 * (r : ℝ) + 1) * (2 * (l : ℝ) + 1) := card_sites_le_real c r m b l
    _ ≤ (3 * (r : ℝ)) * (3 * (l : ℝ)) := mul_le_mul (by linarith) (by linarith)
      (by positivity) (by positivity)
    _ = _ := by ring

/-! ## The exact crossing -/

theorem residual_le (m b t y u v : ℝ) :
    |b + m * t - y| ≤ |b + m * u - v| + |m| * |t - u| + |y - v| := by
  calc
    |b + m * t - y| = |(b + m * u - v + m * (t - u)) - (y - v)| := by congr 1; ring
    _ ≤ |b + m * u - v + m * (t - u)| + |y - v| := abs_sub _ _
    _ ≤ (|b + m * u - v| + |m * (t - u)|) + |y - v| := add_le_add_left (abs_add_le _ _) _
    _ = _ := by rw [abs_mul]

theorem root_residual_le {c : ℤ × ℤ} {r l : ℕ} {m b : ℝ}
    (h : (sites c r m b l).Nonempty) :
    |b + m * c.1 - c.2| ≤ l + (|m| + 1) * r := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨hx, hh⟩ := mem_sites.mp hx
  obtain ⟨ht, hy⟩ := mem_box_real.mp hx
  rw [abs_sub_comm] at ht hy
  calc
    _ ≤ |b + m * x.1 - x.2| + |m| * |(c.1 : ℝ) - x.1| + |(c.2 : ℝ) - x.2| :=
      residual_le m b c.1 c.2 x.1 x.2
    _ ≤ (l : ℝ) + |m| * r + r :=
      add_le_add (add_le_add hh (mul_le_mul_of_nonneg_left ht (abs_nonneg _))) hy
    _ = _ := by ring

noncomputable def crossingTime (m b m' b' : ℝ) : ℝ := (b' - b) / (m - m')

theorem crossing_eq {m b m' b' : ℝ} (hne : m ≠ m') :
    b + m * crossingTime m b m' b' = b' + m' * crossingTime m b m' b' := by
  have h : crossingTime m b m' b' * (m - m') = b' - b :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
  linear_combination h

theorem crossingTime_dist_le {m b m' b' δ : ℝ} (hδ : 0 < δ) (hsep : δ ≤ |m - m'|)
    (t y : ℝ) : |crossingTime m b m' b' - t| ≤ (|b + m * t - y| + |b' + m' * t - y|) / δ := by
  let T := crossingTime m b m' b'
  have hne := sub_ne_zero.mp (abs_pos.mp (hδ.trans_le hsep))
  have hd : (m - m') * (T - t) = (b' + m' * t - y) - (b + m * t - y) := by
    have hc : b + m * T = b' + m' * T := crossing_eq hne
    linear_combination hc
  apply (le_div_iff₀ hδ).mpr
  calc
    |T - t| * δ ≤ |T - t| * |m - m'| := mul_le_mul_of_nonneg_left hsep (abs_nonneg _)
    _ = |(m - m') * (T - t)| := by rw [abs_mul, mul_comm]
    _ = |(b' + m' * t - y) - (b + m * t - y)| := by rw [hd]
    _ ≤ |b' + m' * t - y| + |b + m * t - y| := abs_sub _ _
    _ = _ := add_comm _ _

theorem crossing_dist_of_sites {c : ℤ × ℤ} {r l : ℕ} {m b m' b' a δ k : ℝ}
    (hδ : 0 < δ) (hm : |m| + 1 ≤ a) (hm' : |m'| + 1 ≤ a) (hsep : δ ≤ |m - m'|)
    (hlr : (l : ℝ) ≤ k * r) (h₁ : (sites c r m b l).Nonempty) (h₂ : (sites c r m' b' l).Nonempty) :
    let t := crossingTime m b m' b'
    let q := k + a
    let d := 2 * q / δ
    |t - c.1| ≤ d * r ∧ |b + m * t - c.2| ≤ (q + a * d) * r := by
  let t := crossingTime m b m' b'
  let q := k + a
  let d := 2 * q / δ
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hroot {u v : ℝ} (hu : |u| + 1 ≤ a) (hs : (sites c r u v l).Nonempty) :
      |v + u * c.1 - c.2| ≤ q * r :=
    (root_residual_le hs).trans <| (add_le_add hlr (mul_le_mul_of_nonneg_right hu hr)).trans_eq
      (add_mul k a _).symm
  have he := hroot hm h₁
  have ht : |t - c.1| ≤ d * r := calc
    _ ≤ (|b + m * c.1 - c.2| + |b' + m' * c.1 - c.2|) / δ := crossingTime_dist_le hδ hsep _ _
    _ ≤ (q * r + q * r) / δ := div_le_div_of_nonneg_right (add_le_add he (hroot hm' h₂)) hδ.le
    _ = _ := by dsimp only [d]; ring
  refine ⟨ht, ?_⟩
  have hm₀ : |m| ≤ a := by linarith only [hm]
  have ha : 0 ≤ a := (abs_nonneg _).trans hm₀
  calc
    |b + m * t - c.2| ≤ |b + m * c.1 - c.2| + |m| * |t - c.1| := by
      simpa only [sub_self, abs_zero, add_zero] using residual_le m b t c.2 c.1 c.2
    _ ≤ q * r + a * (d * r) := add_le_add he <|
      (mul_le_mul_of_nonneg_right hm₀ (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left ht ha)
    _ = _ := by ring

/-! ## Fitting an integer square around a real point -/

theorem dist_le_of_mem_floor_box {t y : ℝ} {s : ℕ} {x : ℤ × ℤ} (hx : x ∈ box (⌊t⌋, ⌊y⌋) s) :
    |(x.1 : ℝ) - t| ≤ s + 1 ∧ |(x.2 : ℝ) - y| ≤ s + 1 := by
  have floor_err (u : ℝ) : |(⌊u⌋ : ℝ) - u| ≤ 1 :=
    (Int.abs_sub_lt_one_of_floor_eq_floor (Int.floor_intCast _)).le
  obtain ⟨ht, hy⟩ := mem_box_real.mp hx
  exact ⟨(abs_sub_le _ (⌊t⌋ : ℝ) _).trans (add_le_add ht (floor_err t)),
    (abs_sub_le _ (⌊y⌋ : ℝ) _).trans (add_le_add hy (floor_err y))⟩

theorem hits_of_mem_floor_box {m b t y : ℝ} {s l : ℕ} {x : ℤ × ℤ} (hline : b + m * t = y)
    (hbudget : (|m| + 1) * ((s : ℝ) + 1) ≤ l) (hx : x ∈ box (⌊t⌋, ⌊y⌋) s) : hits m b l x := by
  obtain ⟨ht, hy⟩ := dist_le_of_mem_floor_box hx
  calc
    |b + m * x.1 - x.2| ≤ |m| * |(x.1 : ℝ) - t| + |(x.2 : ℝ) - y| := by
      simpa only [hline, sub_self, abs_zero, zero_add] using residual_le m b x.1 x.2 t y
    _ ≤ |m| * (s + 1) + (s + 1) := add_le_add (mul_le_mul_of_nonneg_left ht (abs_nonneg _)) hy
    _ = (|m| + 1) * (s + 1) := by ring
    _ ≤ _ := hbudget

noncomputable def slopeFactor (M : ℝ) : ℕ := ⌈M⌉₊ + 1

theorem one_le_slopeFactor (M : ℝ) : 1 ≤ slopeFactor M := by unfold slopeFactor; omega

theorem slope_add_one_le {m M : ℝ} (hm : |m| ≤ M) : |m| + 1 ≤ (slopeFactor M : ℝ) := by
  simpa only [slopeFactor, Nat.cast_add, Nat.cast_one] using
    add_le_add_left (hm.trans (Nat.le_ceil M)) 1

noncomputable def minWidth (M : ℝ) : ℕ := 2 * slopeFactor M

theorem minWidth_pos (M : ℝ) : 0 < minWidth M := Nat.mul_pos (by decide) (one_le_slopeFactor M)

noncomputable def innerRadius (M : ℝ) (l : ℕ) : ℕ := l / minWidth M

theorem innerRadius_budget {M : ℝ} {l : ℕ} (hl : minWidth M ≤ l) :
    slopeFactor M * (innerRadius M l + 1) ≤ l := by
  have h : innerRadius M l * (2 * slopeFactor M) ≤ l := Nat.div_mul_le_self l (minWidth M)
  change 2 * slopeFactor M ≤ l at hl
  nlinarith only [h, hl]

theorem innerRadius_succ_le {M : ℝ} {l : ℕ} (hl : minWidth M ≤ l) : innerRadius M l + 1 ≤ l :=
  calc
    _ = 1 * (innerRadius M l + 1) := (one_mul _).symm
    _ ≤ slopeFactor M * (innerRadius M l + 1) := Nat.mul_le_mul_right _ (one_le_slopeFactor M)
    _ ≤ _ := innerRadius_budget hl

theorem width_sq_le_box_card (z : ℤ × ℤ) (M : ℝ) (l : ℕ) :
    l ^ 2 ≤ minWidth M ^ 2 * (box z (innerRadius M l)).card := by
  have h : l < minWidth M * (innerRadius M l + 1) := Nat.lt_mul_div_succ l (minWidth_pos M)
  rw [card_box, ← mul_pow]
  exact Nat.pow_le_pow_left (h.le.trans (Nat.mul_le_mul_left _ (by omega))) 2

noncomputable def crossingCenter (m b m' b' : ℝ) : ℤ × ℤ :=
  let t := crossingTime m b m' b'
  (⌊t⌋, ⌊b + m * t⌋)

theorem crossing_box_hits {m b m' b' M : ℝ} {l : ℕ} {x : ℤ × ℤ}
    (hne : m ≠ m') (hm : |m| ≤ M) (hm' : |m'| ≤ M) (hl : minWidth M ≤ l)
    (hx : x ∈ box (crossingCenter m b m' b') (innerRadius M l)) : hits m b l x ∧ hits m' b' l x := by
  let t := crossingTime m b m' b'
  change x ∈ box (⌊t⌋, ⌊b + m * t⌋) (innerRadius M l) at hx
  have hb : (slopeFactor M : ℝ) * ((innerRadius M l : ℝ) + 1) ≤ l := by
    exact_mod_cast innerRadius_budget hl
  have budget {u : ℝ} (hu : |u| ≤ M) : (|u| + 1) * ((innerRadius M l : ℝ) + 1) ≤ l :=
    (mul_le_mul_of_nonneg_right (slope_add_one_le hu) (by positivity)).trans hb
  exact ⟨hits_of_mem_floor_box rfl (budget hm) hx,
    hits_of_mem_floor_box (crossing_eq hne).symm (budget hm') hx⟩

/-! ## Uniform interlock in a finite enlarged window -/

noncomputable def radiusFactor (M δ K : ℝ) : ℝ :=
  let a : ℝ := slopeFactor M
  let q := |K| + a
  let d := 2 * q / δ
  |K| + max d (q + a * d)

noncomputable def interlockConst (M δ K : ℝ) : ℕ :=
  max (minWidth M ^ 2) ⌈radiusFactor M δ K⌉₊

theorem interlockConst_pos (M δ K : ℝ) : 0 < interlockConst M δ K :=
  (pow_pos (minWidth_pos M) 2).trans_le (le_max_left _ _)

theorem radiusFactor_le_const (M δ K : ℝ) : radiusFactor M δ K ≤ (interlockConst M δ K : ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))

section Interlock

variable {c : ℤ × ℤ} {r l : ℕ} {m b m' b' M δ K : ℝ}
variable (hδ : 0 < δ) (hm : |m| ≤ M) (hm' : |m'| ≤ M) (hsep : δ ≤ |m - m'|)
  (hl : minWidth M ≤ l) (hlr : (l : ℝ) ≤ K * r)
  (h₁ : (sites c r m b l).Nonempty) (h₂ : (sites c r m' b' l).Nonempty)
include hδ hm hm' hsep hl hlr h₁ h₂

theorem crossing_box_subset : box (crossingCenter m b m' b') (innerRadius M l) ⊆
    commonSites c (interlockConst M δ K * r) m b m' b' l := by
  let t := crossingTime m b m' b'
  let y := b + m * t
  let a : ℝ := slopeFactor M
  let q := |K| + a
  let d := 2 * q / δ
  have hlK : (l : ℝ) ≤ |K| * r :=
    hlr.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Nat.cast_nonneg _))
  obtain ⟨ht, hy⟩ := crossing_dist_of_sites hδ (slope_add_one_le hm) (slope_add_one_le hm')
    hsep hlK h₁ h₂
  have hs : (innerRadius M l : ℝ) + 1 ≤ l := by exact_mod_cast innerRadius_succ_le hl
  have fit {u z p f : ℝ} (hu : |u - p| ≤ (innerRadius M l : ℝ) + 1)
      (hp : |p - z| ≤ f * r) (hf : f ≤ max d (q + a * d)) :
      |u - z| ≤ ((interlockConst M δ K * r : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    calc
      |u - z| ≤ |u - p| + |p - z| := abs_sub_le _ _ _
      _ ≤ |K| * r + f * r := add_le_add (hu.trans (hs.trans hlK)) hp
      _ = (|K| + f) * r := (add_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((add_le_add_right hf |K|).trans (radiusFactor_le_const M δ K)) (Nat.cast_nonneg _)
  intro x hx
  have hh := crossing_box_hits (sub_ne_zero.mp (abs_pos.mp (hδ.trans_le hsep))) hm hm' hl hx
  obtain ⟨hxt, hxy⟩ := dist_le_of_mem_floor_box (show x ∈ box (⌊t⌋, ⌊y⌋) (innerRadius M l) from hx)
  exact mem_commonSites.mpr ⟨mem_box_real.mpr ⟨fit hxt ht (le_max_left _ _),
    fit hxy hy (le_max_right _ _)⟩, hh⟩

theorem commonSites_lower_bound_nat_sharp : l ^ 2 ≤ minWidth M ^ 2 *
    (commonSites c (interlockConst M δ K * r) m b m' b' l).card :=
  (width_sq_le_box_card _ M l).trans (Nat.mul_le_mul_left _ <|
    Finset.card_le_card (crossing_box_subset hδ hm hm' hsep hl hlr h₁ h₂))

theorem commonSites_lower_bound_nat : l ^ 2 ≤ interlockConst M δ K *
    (commonSites c (interlockConst M δ K * r) m b m' b' l).card :=
  (commonSites_lower_bound_nat_sharp hδ hm hm' hsep hl hlr h₁ h₂).trans
    (Nat.mul_le_mul_right _ (le_max_left _ _))

theorem commonSites_lower_bound : (l : ℝ) ^ 2 / (interlockConst M δ K : ℝ) ≤
    ((commonSites c (interlockConst M δ K * r) m b m' b' l).card : ℝ) := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr (interlockConst_pos M δ K) : (0 : ℝ) < _)).mpr
  rw [mul_comm _ (interlockConst M δ K : ℝ)]
  exact_mod_cast commonSites_lower_bound_nat hδ hm hm' hsep hl hlr h₁ h₂

end Interlock

end Erdos101.StripLattice
