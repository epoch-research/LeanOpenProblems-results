import Submission.Proof.KlooBox57Interval

/-! # Affine rectangle intersection by additive Fourier completion

`apPairCount` counts **index pairs**; `apPairCount_eq_card_inter` identifies this
with the cardinality of an intersection of finsets when each step is a unit and
each length is at most the modulus. The signed version accepts arbitrary integer
starts and steps; no choice of representatives or no-wrap condition is needed.
-/

namespace Erdos970.Research.Sheet57.Curtain

open Finset

noncomputable section

section AnyModulus

variable {q : ℕ}

/-- Number of index pairs whose image in the affine rectangle belongs to `S`. -/
def apPairCount (S : Finset (ZMod q × ZMod q)) (a d b e : ZMod q) (L M : ℕ) : ℕ :=
  ((range L ×ˢ range M).filter fun p ↦
    (a + d * (p.1 : ZMod q), b + e * (p.2 : ZMod q)) ∈ S).card

/-- The corresponding progression as a set of residues (without multiplicity). -/
def apSet (a d : ZMod q) (L : ℕ) : Finset (ZMod q) :=
  (range L).image fun i : ℕ ↦ a + d * (i : ZMod q)

private theorem delta_mul (x y : ZMod q) (z : ZMod q × ZMod q) :
    (if x = z.1 then (1 : ℂ) else 0) * (if y = z.2 then 1 else 0) =
      if (x, y) = z then 1 else 0 := by
  rcases z with ⟨s, t⟩
  by_cases h : x = s <;> by_cases h' : y = t <;> simp [h, h']

/-- Weighted intersection counts all preimages, even in the presence of collisions. -/
theorem sum_apWeight_eq (S : Finset (ZMod q × ZMod q)) (a d b e : ZMod q) (L M : ℕ) :
    ∑ z ∈ S, apWeight a d L z.1 * apWeight b e M z.2 = (apPairCount S a d b e L M : ℂ) := by
  classical
  let P (p : ℕ × ℕ) := (a + d * (p.1 : ZMod q), b + e * (p.2 : ZMod q))
  calc
    _ = ∑ z ∈ S, ∑ p ∈ range L ×ˢ range M, if P p = z then (1 : ℂ) else 0 := by
      apply sum_congr rfl
      intro z _
      rw [apWeight, apWeight, sum_mul_sum, sum_product]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ delta_mul _ _ z
    _ = ∑ p ∈ range L ×ˢ range M, if P p ∈ S then 1 else 0 := by
      rw [sum_comm]; simp only [sum_ite_eq]
    _ = _ := sum_boole ..

private theorem ap_injOn (a d : ZMod q) (L : ℕ) (hd : IsUnit d) (hL : L ≤ q) :
    Set.InjOn (fun i : ℕ ↦ a + d * (i : ZMod q)) ↑(range L) := by
  intro i hi j hj hij
  have h : (i : ZMod q) = (j : ZMod q) := hd.mul_left_cancel (add_left_cancel hij)
  simpa only [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hL),
    ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hL)] using congrArg ZMod.val h

/-- In the simple-interval regime, index pairs and distinct points of the intersection agree. -/
theorem apPairCount_eq_card_inter (S : Finset (ZMod q × ZMod q)) (a d b e : ZMod q) (L M : ℕ)
    (hd : IsUnit d) (he : IsUnit e) (hL : L ≤ q) (hM : M ≤ q) :
    apPairCount S a d b e L M = (S ∩ (apSet a d L ×ˢ apSet b e M)).card := by
  classical
  symm
  rw [apSet, apSet, ← prodMap_image_product, inter_comm, ← filter_mem_eq_inter, filter_image]
  apply card_image_of_injOn
  intro x hx y hy h
  have hx' := mem_product.mp (mem_filter.mp hx).1
  have hy' := mem_product.mp (mem_filter.mp hy).1
  exact Prod.ext (ap_injOn a d L hd hL hx'.1 hy'.1 (congrArg Prod.fst h))
    (ap_injOn b e M he hM hx'.2 hy'.2 (congrArg Prod.snd h))

variable [NeZero q]

/-- Fine version: no length restriction, and both exact interval prices are retained. -/
theorem apPairCount_le_price (S : Finset (ZMod q × ZMod q)) (a d b e : ZMod q) (L M : ℕ)
    {B : ℝ} (hB : 0 ≤ B) (hS : OffZeroBound S B) (hd : IsUnit d) (he : IsUnit e) :
    |(apPairCount S a d b e L M : ℝ) - (S.card : ℝ) * L * M / (q : ℝ) ^ 2| ≤
      B * (intervalPrice q L * intervalPrice q M) := by
  calc
    _ = ‖(apPairCount S a d b e L M : ℂ) - (S.card : ℂ) * ((L : ℂ) / q * ((M : ℂ) / q))‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      congr 1
      push_cast
      ring
    _ ≤ _ := by
      simpa only [sum_apWeight_eq, coeff_apWeight_zero, fourierL1_apWeight a d L hd,
        fourierL1_apWeight b e M he] using completion_le S (apWeight a d L) (apWeight b e M) hB hS

/-- Logarithmic completion, for arbitrary nonzero modulus and unit steps. -/
theorem apPairCount_le_log (S : Finset (ZMod q × ZMod q)) (a d b e : ZMod q) (L M : ℕ)
    {B : ℝ} (hB : 0 ≤ B) (hS : OffZeroBound S B) (hd : IsUnit d) (he : IsUnit e)
    (hL : L ≤ q) (hM : M ≤ q) :
    |(apPairCount S a d b e L M : ℝ) - (S.card : ℝ) * L * M / (q : ℝ) ^ 2| ≤
      B * (2 + Real.log q) ^ 2 := by
  apply (apPairCount_le_price S a d b e L M hB hS hd he).trans
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (intervalPrice_le_log q L hL)
    (intervalPrice_le_log q M hM) (intervalPrice_nonneg q M)
    ((intervalPrice_nonneg q L).trans (intervalPrice_le_log q L hL))) hB

/-- When the modulus is nontrivial the offzero hypothesis already implies `0 ≤ B`. -/
theorem OffZeroBound.nonneg [Nontrivial (ZMod q)] {S : Finset (ZMod q × ZMod q)} {B : ℝ}
    (hS : OffZeroBound S B) : 0 ≤ B :=
  (norm_nonneg _).trans (hS (1, 0) (fun h ↦ one_ne_zero (congrArg Prod.fst h)))

end AnyModulus

section Prime

variable {q : ℕ} [Fact q.Prime]

/-- Prime-field interface: the two steps need only be nonzero. -/
theorem apPairCount_le_log_prime (S : Finset (ZMod q × ZMod q)) (a d b e : ZMod q) (L M : ℕ)
    {B : ℝ} (hS : OffZeroBound S B) (hd : d ≠ 0) (he : e ≠ 0) (hL : L ≤ q) (hM : M ≤ q) :
    |(apPairCount S a d b e L M : ℝ) - (S.card : ℝ) * L * M / (q : ℝ) ^ 2| ≤
      B * (2 + Real.log q) ^ 2 :=
  apPairCount_le_log S a d b e L M hS.nonneg hS (isUnit_iff_ne_zero.mpr hd)
    (isUnit_iff_ne_zero.mpr he) hL hM

/-- Direct finset-intersection form of the prime-field bound. -/
theorem card_inter_apRect_le_log (S : Finset (ZMod q × ZMod q)) (a d b e : ZMod q) (L M : ℕ)
    {B : ℝ} (hS : OffZeroBound S B) (hd : d ≠ 0) (he : e ≠ 0) (hL : L ≤ q) (hM : M ≤ q) :
    |((S ∩ (apSet a d L ×ˢ apSet b e M)).card : ℝ) - (S.card : ℝ) * L * M / (q : ℝ) ^ 2| ≤
      B * (2 + Real.log q) ^ 2 := by
  rw [← apPairCount_eq_card_inter S a d b e L M (isUnit_iff_ne_zero.mpr hd)
    (isUnit_iff_ne_zero.mpr he) hL hM]
  exact apPairCount_le_log_prime S a d b e L M hS hd he hL hM

/-- Signed integer progressions, reduced mod `q` only after forming their integer entries. -/
theorem signed_ap_rectangle_le_log (S : Finset (ZMod q × ZMod q)) (a d b e : ℤ) (L M : ℕ)
    {B : ℝ} (hS : OffZeroBound S B) (hd : (d : ZMod q) ≠ 0) (he : (e : ZMod q) ≠ 0)
    (hL : L ≤ q) (hM : M ≤ q) :
    |(((range L ×ˢ range M).filter fun p ↦
        (((a + d * (p.1 : ℤ) : ℤ) : ZMod q), ((b + e * (p.2 : ℤ) : ℤ) : ZMod q)) ∈ S).card
        : ℝ) - (S.card : ℝ) * L * M / (q : ℝ) ^ 2| ≤ B * (2 + Real.log q) ^ 2 := by
  simpa only [apPairCount, Int.cast_add, Int.cast_mul, Int.cast_natCast] using
    apPairCount_le_log_prime S a d b e L M hS hd he hL hM

/-- Also accepts arbitrary signed half-open index intervals and affine coordinate maps. -/
theorem signed_Ico_affine_le_log (S : Finset (ZMod q × ZMod q)) (u u' v v' : ℤ)
    (a d b e : ZMod q) {B : ℝ} (hS : OffZeroBound S B) (hd : d ≠ 0) (he : e ≠ 0)
    (hu : (Ico u u').card ≤ q) (hv : (Ico v v').card ≤ q) :
    |(((Ico u u' ×ˢ Ico v v').filter fun p ↦
        (a + d * (p.1 : ZMod q), b + e * (p.2 : ZMod q)) ∈ S).card : ℝ) -
      (S.card : ℝ) * (Ico u u').card * (Ico v v').card / (q : ℝ) ^ 2| ≤ B * (2 + Real.log q) ^ 2 := by
  simp only [Int.card_Ico] at hu hv ⊢
  rw [Int.Ico_eq_finset_map, Int.Ico_eq_finset_map, ← prodMap_map_product, filter_map, card_map]
  change |(((range (u' - u).toNat ×ˢ range (v' - v).toNat).filter fun p ↦
      (a + d * ((u + (p.1 : ℤ) : ℤ) : ZMod q), b + e * ((v + (p.2 : ℤ) : ℤ) : ZMod q)) ∈ S).card
      : ℝ) - _| ≤ _
  simpa only [apPairCount, Int.cast_add, Int.cast_natCast, mul_add, add_assoc] using
    apPairCount_le_log_prime S (a + d * (u : ZMod q)) d (b + e * (v : ZMod q)) e
      (u' - u).toNat (v' - v).toNat hS hd he hu hv

/-- Self-contained completion statement with unbundled Fourier hypothesis and `C = 2`. -/
theorem affine_rectangle_completion (S : Finset (ZMod q × ZMod q)) (a d b e : ZMod q) (L M : ℕ)
    {B : ℝ} (hS : ∀ α β : ZMod q, (α, β) ≠ (0, 0) →
      ‖∑ z ∈ S, ZMod.stdAddChar (α * z.1 + β * z.2)‖ ≤ B)
    (hd : d ≠ 0) (he : e ≠ 0) (hL : L ≤ q) (hM : M ≤ q) :
    |(((range L ×ˢ range M).filter fun p ↦
        (a + d * (p.1 : ZMod q), b + e * (p.2 : ZMod q)) ∈ S).card : ℝ) -
      (S.card : ℝ) * L * M / (q : ℝ) ^ 2| ≤ B * (2 * (1 + Real.log q)) ^ 2 := by
  have H : OffZeroBound S B := fun ⟨α, β⟩ hp ↦ hS α β hp
  apply (apPairCount_le_log_prime S a d b e L M H hd he hL hM).trans
  have hl : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast NeZero.one_le (n := q))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith : 2 + Real.log q ≤ 2 * (1 + Real.log q)) _) H.nonneg

end Prime

end

end Erdos970.Research.Sheet57.Curtain
