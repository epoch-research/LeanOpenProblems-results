import Submission.Reduction

/-!
# An energy bound for the sum–product problem

The consecutive-ray argument of Solymosi (arXiv:0806.1040). The number of
rays supporting at least `k` points is at most `2 * |A+A|² / k²`. Summing
over `k` bounds the multiplicative energy by a harmonic sum.
-/

open Finset
open scoped Pointwise

namespace Erdos52
namespace Rays

def slope (x : ℤ × ℤ) : ℚ := (x.2 : ℚ) / x.1

def ray (A : Finset ℤ) (r : ℚ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter (fun x ↦ slope x = r)

variable {A : Finset ℤ} {r s : ℚ} {x y : ℤ × ℤ}

lemma mem_ray (h : x ∈ ray A r) : x.1 ∈ A ∧ x.2 ∈ A ∧ slope x = r :=
  and_assoc.mp <| (and_congr_left' mem_product).mp (mem_filter.mp h)

lemma ray_eq (h : x ∈ ray A r) (hA : ∀ a ∈ A, 0 < a) :
    (x.2 : ℚ) = r * x.1 := by
  obtain ⟨hx, _, hs⟩ := mem_ray h
  exact (div_eq_iff (by exact_mod_cast (hA _ hx).ne' : (x.1 : ℚ) ≠ 0)).mp hs

lemma ray_card_le (hA : ∀ a ∈ A, 0 < a) (r : ℚ) : (ray A r).card ≤ A.card := by
  refine card_le_card_of_injOn Prod.fst (fun _ hx ↦ (mem_ray hx).1) ?_
  intro x hx y hy h
  exact Prod.ext h (by exact_mod_cast
    (show (x.2 : ℚ) = y.2 by rw [ray_eq hx hA, ray_eq hy hA, h]))

lemma slope_add (hA : ∀ a ∈ A, 0 < a) (hrs : r < s)
    (hx : x ∈ ray A r) (hy : y ∈ ray A s) :
    r < slope (x + y) ∧ slope (x + y) < s := by
  have hx' : (0 : ℚ) < x.1 := by exact_mod_cast hA _ (mem_ray hx).1
  have hy' : (0 : ℚ) < y.1 := by exact_mod_cast hA _ (mem_ray hy).1
  simp only [slope, Prod.fst_add, Prod.snd_add, Int.cast_add,
    ray_eq hx hA, ray_eq hy hA, lt_div_iff₀ (add_pos hx' hy'),
    div_lt_iff₀ (add_pos hx' hy'), mul_add]
  exact ⟨add_lt_add_right (mul_lt_mul_of_pos_right hrs hy') _,
    add_lt_add_left (mul_lt_mul_of_pos_right hrs hx') _⟩

lemma add_inj (hA : ∀ a ∈ A, 0 < a) (hrs : r < s) :
    Set.InjOn (fun z : (ℤ × ℤ) × (ℤ × ℤ) ↦ z.1 + z.2) ↑(ray A r ×ˢ ray A s) := by
  rintro ⟨x,y⟩ h ⟨u,v⟩ h' he
  obtain ⟨hx, hy⟩ := mem_product.mp h
  obtain ⟨hu, hv⟩ := mem_product.mp h'
  change x + y = u + v at he
  have ex : (x.1 : ℚ) + y.1 = u.1 + v.1 := by exact_mod_cast congrArg Prod.fst he
  have ey : (x.2 : ℚ) + y.2 = u.2 + v.2 := by exact_mod_cast congrArg Prod.snd he
  rw [ray_eq hx hA, ray_eq hy hA, ray_eq hu hA, ray_eq hv hA] at ey
  have h₁ : (x.1 : ℚ) = u.1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hrs.ne)
    linear_combination ey - s * ex
  have h₂ : (y.1 : ℚ) = v.1 := by linarith
  have h₃ : (x.2 : ℚ) = u.2 := by rw [ray_eq hx hA, ray_eq hu hA, h₁]
  have h₄ : (y.2 : ℚ) = v.2 := by rw [ray_eq hy hA, ray_eq hv hA, h₂]
  exact Prod.ext (Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₃))
    (Prod.ext (by exact_mod_cast h₂) (by exact_mod_cast h₄))

/-- Insert the slopes in increasing order. Consecutive pairs produce disjoint
sets of sums in the square of the sumset. -/
lemma consecutive (hA : ∀ a ∈ A, 0 < a) (k : ℕ) (R : Finset ℚ)
    (hk : ∀ r ∈ R, k ≤ (ray A r).card) :
    ∃ T ⊆ (A + A) ×ˢ (A + A), R.card * k^2 ≤ T.card + k^2 ∧
      ∀ t ∈ T, ∃ r ∈ R, slope t ≤ r := by
  induction R using Finset.induction_on_max with
  | empty => exact ⟨∅, empty_subset _, by simp⟩
  | insert s R hlt ih =>
    by_cases h : R.Nonempty
    · have hk' : ∀ r ∈ R, k ≤ (ray A r).card := fun _ hr ↦ hk _ (mem_insert_of_mem hr)
      obtain ⟨T, hT, hc, hR⟩ := ih hk'
      let r := R.max' h
      have hr : r ∈ R := max'_mem R h
      have hrs := hlt r hr
      let P := (ray A r ×ˢ ray A s).image (fun z ↦ z.1 + z.2)
      have hP : P ⊆ (A + A) ×ˢ (A + A) := by
        intro p hp
        obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp hp
        obtain ⟨hx, hy⟩ := mem_product.mp hxy
        exact mem_product.mpr ⟨add_mem_add (mem_ray hx).1 (mem_ray hy).1,
          add_mem_add (mem_ray hx).2.1 (mem_ray hy).2.1⟩
      have hcard : k^2 ≤ P.card := by
        dsimp only [P]
        rw [card_image_of_injOn (add_inj hA hrs), card_product, sq]
        exact Nat.mul_le_mul (hk' _ hr) (hk _ (mem_insert_self ..))
      have hmid : ∀ p ∈ P, r < slope p ∧ slope p < s := by
        intro p hp
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
        exact slope_add hA hrs (mem_product.mp hz).1 (mem_product.mp hz).2
      have hd : Disjoint T P := by
        refine disjoint_left.mpr ?_
        intro t ht hp
        obtain ⟨q, hq, he⟩ := hR t ht
        exact (not_lt_of_ge (he.trans (le_max' R q hq))) (hmid t hp).1
      refine ⟨T ∪ P, union_subset hT hP, ?_, ?_⟩
      · rw [card_union_of_disjoint hd, card_insert_of_notMem (fun hs ↦ (hlt s hs).false),
          add_mul, one_mul]
        omega
      · intro t ht
        rcases mem_union.mp ht with ht | ht
        · obtain ⟨q, hq, he⟩ := hR t ht
          exact ⟨q, mem_insert_of_mem hq, he⟩
        · exact ⟨s, mem_insert_self .., (hmid t ht).2.le⟩
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅, empty_subset _, by simp⟩

lemma rich (hA : ∀ a ∈ A, 0 < a) (k : ℕ) (R : Finset ℚ)
    (hk : ∀ r ∈ R, k ≤ (ray A r).card) :
    R.card * k^2 ≤ 2 * (A + A).card^2 := by
  obtain ⟨T, hT, hc, _⟩ := consecutive hA k R hk
  rcases R.eq_empty_or_nonempty with h | ⟨r,hr⟩
  · simp [h]
  have h₁ := card_le_card hT
  rw [card_product, ← sq] at h₁
  have h₂ := Nat.pow_le_pow_left (((hk r hr).trans (ray_card_le hA r)).trans
    (show A.card ≤ (A+A).card by
      rcases A.eq_empty_or_nonempty with h | h
      · simp [h]
      · exact card_le_card_add_right h)) 2
  omega

lemma energy_le (hA : ∀ a ∈ A, 0 < a) :
    mulEnergy A A ≤ ∑ r ∈ (A ×ˢ A).image slope, (ray A r).card^2 := by
  let B := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
    (fun x ↦ slope x.1 = slope x.2)
  calc
    _ ≤ B.card := by
      unfold mulEnergy
      refine card_le_card_of_injOn (fun z ↦ (z.1, z.2.swap)) ?_ ?_
      · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ h
        obtain ⟨h₁,h₂⟩ := mem_filter.mp h
        obtain ⟨hab, hcd⟩ := mem_product.mp h₁
        obtain ⟨hc,hd⟩ := mem_product.mp hcd
        change a * c = b * d at h₂
        refine mem_filter.mpr ⟨mem_product.mpr ⟨hab, mem_product.mpr ⟨hd,hc⟩⟩, ?_⟩
        change (b : ℚ) / a = (c : ℚ) / d
        rw [div_eq_div_iff (by exact_mod_cast (hA a (mem_product.mp hab).1).ne')
          (by exact_mod_cast (hA d hd).ne')]
        exact_mod_cast h₂.symm.trans (mul_comm _ _)
      · intro x _ y _ he
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
        exact Prod.ext h₁ (Prod.swap_injective h₂)
    _ = _ := by
      have hm : Set.MapsTo (fun z : (ℤ × ℤ) × (ℤ × ℤ) ↦ slope z.1)
          (↑B) (↑((A ×ˢ A).image slope)) := fun _ hx ↦
        mem_image_of_mem _ (mem_product.mp (mem_filter.mp hx).1).1
      rw [card_eq_sum_card_fiberwise hm]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [sq, ← card_product]
      congr 1
      ext x
      simp only [B, ray, mem_filter, mem_product]
      grind

private lemma sq_le_sum (a n : ℕ) (ha : a ≤ n) :
    a^2 ≤ ∑ i ∈ range n, if i+1 ≤ a then 2 * (i+1) else 0 := by
  have h : a^2 ≤ ∑ i ∈ range a, (2 * (i+1)) := by
    clear ha
    induction a with
    | zero => simp
    | succ a ih => rw [sum_range_succ]; nlinarith
  rw [← sum_filter]
  exact h.trans (sum_le_sum_of_subset (fun i hi ↦
    mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hi).trans_le ha), mem_range.mp hi⟩))

private lemma bound_layers (hA : ∀ a ∈ A, 0 < a) (R : Finset ℚ) :
    (∑ r ∈ R, ((ray A r).card : ℝ)^2) ≤ 4 * (A + A).card^2 * harmonic A.card := by
  let R' (i : ℕ) := R.filter (fun r ↦ i + 1 ≤ (ray A r).card)
  have h : (∑ r ∈ R, (ray A r).card^2) ≤
      ∑ i ∈ range A.card, (R' i).card * (2 * (i + 1)) := by
    refine le_trans (sum_le_sum (fun r (_ : r ∈ R) ↦
      sq_le_sum _ _ (ray_card_le hA r))) ?_
    rw [sum_comm]
    refine le_of_eq (sum_congr rfl fun i _ ↦ ?_)
    rw [← sum_filter, sum_const, smul_eq_mul]
  change _ ≤ 4 * ((A + A).card : ℝ)^2 * (harmonic A.card : ℝ)
  have h' : (∑ r ∈ R, ((ray A r).card : ℝ)^2) ≤
      ∑ i ∈ range A.card, ((R' i).card : ℝ) * (2 * ((i:ℝ) + 1)) := by
    exact_mod_cast h
  apply h'.trans
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Finset.mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have hrich := rich hA (i+1) (R' i) (fun _ hr ↦ (mem_filter.mp hr).2)
  have hreal : ((R' i).card : ℝ) * ((i:ℝ)+1)^2 ≤ 2 * ((A+A).card:ℝ)^2 := by
    exact_mod_cast hrich
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  push_cast
  nlinarith

end Rays

/-- Solymosi's estimate for a finite set of positive integers. -/
theorem energy_bound {A : Finset ℤ} (hA : ∀ a ∈ A, 0 < a) :
    (mulEnergy A A : ℝ) ≤ 4 * (A + A).card^2 * (1 + Real.log A.card) := by
  have h := Rays.bound_layers hA ((A ×ˢ A).image Rays.slope)
  have he := Nat.cast_le (α := ℝ) |>.mpr (Rays.energy_le hA)
  push_cast at he
  exact he.trans (h.trans (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) (by positivity)))

/-- A bound retaining both of the growth quantities. -/
theorem sum_product_energy_bound {A : Finset ℤ} (hA : ∀ a ∈ A, 0 < a) :
    (A.card : ℝ)^4 ≤
      (A * A).card * (4 * (A + A).card^2 * (1 + Real.log A.card)) := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (le_card_mul_mul_mulEnergy A A)
  push_cast at h
  rw [show (4:ℕ) = 2+2 from rfl, pow_add]
  exact h.trans (mul_le_mul_of_nonneg_left (energy_bound hA) (by positivity))

/-- The exponent range obtained directly by using the energy bound. -/
theorem bound_of_two_thirds_lt {ε : ℝ} (hε : 2/3 < ε) (h₁ : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℤ,
      (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (2 - ε) := by
  let δ := 3 * ε - 2
  have hd : 0 < δ := by dsimp [δ]; linarith
  let D := 324 * (1 + δ⁻¹)
  have hD : 1 ≤ D := by dsimp [D]; linarith [inv_pos.mpr hd]
  have hpos : 0 < D := one_pos.trans_le hD
  have hpow : 0 < 2 - ε := by linarith
  refine ⟨D⁻¹, inv_pos.mpr hpos, fun A ↦ ?_⟩
  rw [ge_iff_le, ← Nat.cast_max, inv_mul_le_iff₀ hpos]
  change _ ≤ D * (growth A : ℝ)
  by_cases ha : A.card ≤ 1
  · have he : (A.card : ℝ) ^ (2 - ε) = A.card := by
      interval_cases A.card <;> simp [Real.zero_rpow hpow.ne']
    rw [he]
    exact (show (A.card : ℝ) ≤ growth A by exact_mod_cast card_le_growth A).trans
      (le_mul_of_one_le_left (by positivity) hD)
  have hp : 0 < (A.card : ℝ) := by exact_mod_cast (show 0 < A.card by omega)
  obtain ⟨B, hb, hba, hn, hbA⟩ := positive_part_bounds A
  have hn' : 1 ≤ (B.card : ℝ) := by exact_mod_cast (show 1 ≤ B.card by omega)
  have hctrl : (A.card : ℝ) ≤ 3 * B.card := by
    exact_mod_cast (show A.card ≤ 3 * B.card by omega)
  have hlog : 1 + Real.log B.card ≤ (1 + δ⁻¹) * (B.card : ℝ) ^ δ := by
    rw [add_mul, one_mul, ← div_eq_inv_mul]
    exact add_le_add (Real.one_le_rpow hn' hd.le) (Real.log_natCast_le_rpow_div _ hd)
  have hsum : ((B + B).card : ℝ) ≤ growth A := by
    exact_mod_cast (le_max_left _ _).trans hba
  have hprod : ((B * B).card : ℝ) ≤ growth A := by
    exact_mod_cast (le_max_right _ _).trans hba
  have hN : (A.card : ℝ)^4 ≤ (A.card : ℝ)^δ * (D * (growth A : ℝ))^3 := by
    calc
      _ ≤ (3 * B.card : ℝ)^4 := by gcongr
      _ = 81 * (B.card : ℝ)^4 := by ring
      _ ≤ 81 * ((B * B).card * (4 * ((B + B).card:ℝ)^2 *
          (1 + Real.log B.card))) := by gcongr; exact sum_product_energy_bound hb
      _ ≤ 81 * ((growth A : ℝ) * (4 * (growth A : ℝ)^2 *
          ((1 + δ⁻¹) * (B.card : ℝ)^δ))) := by
        have hl := Real.log_nonneg hn'
        gcongr
      _ = (B.card : ℝ)^δ * D * (growth A : ℝ)^3 := by dsimp [D]; ring
      _ ≤ (A.card : ℝ)^δ * D^3 * (growth A : ℝ)^3 := by
        have hcard : (B.card : ℝ) ≤ A.card := by exact_mod_cast hbA
        have hD3 : D ≤ D^3 := le_self_pow₀ hD (by decide)
        gcongr
      _ = _ := by ring
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp δ)
  rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp, show
    δ + (2 - ε) * (↑(3:ℕ) : ℝ) = (↑(4:ℕ) : ℝ) by dsimp [δ]; ring,
    Real.rpow_natCast]
  exact hN

end Erdos52
