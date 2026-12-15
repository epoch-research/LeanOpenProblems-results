import Mathlib

set_option autoImplicit false

/-!
# Multiplicative collisions in short intervals

These partial results bound product collisions for positive naturals in a short
interval.  The interval parameter `H` bounds the relevant natural distances.
-/

open scoped Pointwise

namespace ShortIntervalProduct

/-- A divisor of a product divides the product of its gcds with the factors. -/
theorem dvd_gcd_mul_gcd {a c d : ℕ} (h : a ∣ c * d) :
    a ∣ Nat.gcd a c * Nat.gcd a d := by
  have hg := gcd_mul_dvd_mul_gcd a c d
  simp only [gcd_eq_nat_gcd] at hg
  rw [Nat.gcd_eq_left h] at hg
  exact hg

/-- The gcd of two different naturals is bounded by their distance. -/
theorem gcd_le_dist {a c : ℕ} (hne : a ≠ c) : Nat.gcd a c ≤ Nat.dist a c := by
  have hpos : 0 < Nat.dist a c := by
    rcases le_total a c with h | h
    · rw [Nat.dist_eq_sub_of_le h]
      omega
    · rw [Nat.dist_eq_sub_of_le_right h]
      omega
  have hdvd : Nat.gcd a c ∣ Nat.dist a c := by
    rcases le_total a c with h | h
    · rw [Nat.dist_eq_sub_of_le h]
      exact Nat.dvd_sub (Nat.gcd_dvd_right a c) (Nat.gcd_dvd_left a c)
    · rw [Nat.dist_eq_sub_of_le_right h]
      exact Nat.dvd_sub (Nat.gcd_dvd_left a c) (Nat.gcd_dvd_right a c)
  exact Nat.le_of_dvd hpos hdvd

/-- A coordinate of a multiplicative collision is bounded by the product of its
    distances to the two opposite coordinates. -/
theorem first_le_dist_mul_dist {a b c d : ℕ}
    (ha : 0 < a) (hprod : a * b = c * d)
    (hac : a ≠ c) (had : a ≠ d) :
    a ≤ Nat.dist a c * Nat.dist a d := by
  have hdvd : a ∣ c * d := ⟨b, hprod.symm⟩
  have hgpos : 0 < Nat.gcd a c * Nat.gcd a d :=
    Nat.mul_pos (Nat.gcd_pos_of_pos_left c ha) (Nat.gcd_pos_of_pos_left d ha)
  calc
    a ≤ Nat.gcd a c * Nat.gcd a d := Nat.le_of_dvd hgpos (dvd_gcd_mul_gcd hdvd)
    _ ≤ Nat.dist a c * Nat.dist a d := Nat.mul_le_mul (gcd_le_dist hac) (gcd_le_dist had)

/-- Distinct unordered factor pairs with equal product have no cross-coordinate
    equality, provided that the first coordinate is positive. -/
theorem cross_ne_of_collision {a b c d : ℕ} (ha : 0 < a)
    (hprod : a * b = c * d)
    (hne : ({a, b} : Finset ℕ) ≠ {c, d}) : a ≠ c ∧ a ≠ d := by
  constructor
  · intro hac
    have hbd : b = d := by
      apply Nat.mul_left_cancel ha
      simpa [← hac] using hprod
    apply hne
    rw [hac, hbd]
  · intro had
    have hbc : b = c := by
      apply Nat.mul_left_cancel ha
      calc
        a * b = c * d := hprod
        _ = a * c := by rw [← had, Nat.mul_comm]
    apply hne
    rw [had, hbc, Finset.pair_comm]

/-- A first-coordinate version of the collision bound.  Only the two distances
    from that coordinate to the opposite pair are needed. -/
theorem first_le_sq_of_collision {a b c d H : ℕ}
    (ha : 0 < a) (hprod : a * b = c * d)
    (hne : ({a, b} : Finset ℕ) ≠ {c, d})
    (hac : Nat.dist a c ≤ H) (had : Nat.dist a d ≤ H) : a ≤ H ^ 2 := by
  obtain ⟨hacne, hadne⟩ := cross_ne_of_collision ha hprod hne
  calc
    a ≤ Nat.dist a c * Nat.dist a d := first_le_dist_mul_dist ha hprod hacne hadne
    _ ≤ H * H := Nat.mul_le_mul hac had
    _ = H ^ 2 := by rw [pow_two]

/-- If two unordered pairs of positive naturals have the same product and are
    different, and their four cross-distances are at most `H`, every coordinate
    is at most `H²`.  This is stronger than requiring all six pairwise distances
    at most `H`. -/
theorem collision_bound {a b c d H : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hprod : a * b = c * d)
    (hne : ({a, b} : Finset ℕ) ≠ {c, d})
    (hac : Nat.dist a c ≤ H) (had : Nat.dist a d ≤ H)
    (hbc : Nat.dist b c ≤ H) (hbd : Nat.dist b d ≤ H) :
    a ≤ H ^ 2 ∧ b ≤ H ^ 2 ∧ c ≤ H ^ 2 ∧ d ≤ H ^ 2 := by
  have hba : ({b, a} : Finset ℕ) ≠ {c, d} := by
    simpa [Finset.pair_comm] using hne
  have hc' : ({c, d} : Finset ℕ) ≠ {a, b} := Ne.symm hne
  have hd' : ({d, c} : Finset ℕ) ≠ {a, b} := by
    simpa [Finset.pair_comm] using hc'
  refine ⟨first_le_sq_of_collision ha hprod hne hac had, ?_, ?_, ?_⟩
  · apply first_le_sq_of_collision hb _ hba hbc hbd
    simpa [Nat.mul_comm] using hprod
  · apply first_le_sq_of_collision hc hprod.symm hc'
    · simpa [Nat.dist_comm] using hac
    · simpa [Nat.dist_comm] using hbc
  · have hprod' : d * c = a * b := by simpa [Nat.mul_comm] using hprod.symm
    exact first_le_sq_of_collision hd hprod' hd'
      (by simpa [Nat.dist_comm] using had) (by simpa [Nat.dist_comm] using hbd)

/-- A product with one factor strictly above `H²` determines its unordered
    factor pair whenever that factor is within `H` of both opposite factors.
    No other positivity or distance hypotheses are needed. -/
theorem unique_unordered_of_large_factor {a b c d H : ℕ}
    (hlarge : H ^ 2 < a) (hprod : a * b = c * d)
    (hac : Nat.dist a c ≤ H) (had : Nat.dist a d ≤ H) :
    ({a, b} : Finset ℕ) = {c, d} := by
  by_contra hne
  have ha : 0 < a := (Nat.zero_le (H ^ 2)).trans_lt hlarge
  have hsmall := first_le_sq_of_collision ha hprod hne hac had
  exact (not_le_of_gt hlarge) hsmall

/-- Above `H⁴`, a product of members of a short interval determines its
    unordered factor pair. -/
theorem unique_unordered_of_large_product {a b c d H : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hprod : a * b = c * d)
    (hac : Nat.dist a c ≤ H) (had : Nat.dist a d ≤ H)
    (hbc : Nat.dist b c ≤ H) (hbd : Nat.dist b d ≤ H)
    (hlarge : H ^ 4 < a * b) :
    ({a, b} : Finset ℕ) = {c, d} := by
  by_contra hne
  obtain ⟨ha', hb', _, _⟩ := collision_bound ha hb hc hd hprod hne hac had hbc hbd
  have hsmall : a * b ≤ H ^ 4 := by
    calc
      a * b ≤ H ^ 2 * H ^ 2 := Nat.mul_le_mul ha' hb'
      _ = H ^ 4 := by ring
  omega

/-- The ordered representations of `m` as a product of two members of `A`. -/
def productFiber (A : Finset ℕ) (m : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 * p.2 = m)

@[simp] theorem mem_productFiber {A : Finset ℕ} {m : ℕ} {p : ℕ × ℕ} :
    p ∈ productFiber A m ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 * p.2 = m := by
  simp [productFiber, and_assoc]

/-- The ordered product fiber is at most the number of positive divisors of
    the product.  This bound requires only that the product be nonzero. -/
theorem product_fiber_card_le_divisors (A : Finset ℕ) {m : ℕ} (hm : m ≠ 0) :
    (productFiber A m).card ≤ m.divisors.card := by
  have hsub : productFiber A m ⊆ m.divisorsAntidiagonal := by
    intro p hp
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_productFiber.mp hp).2.2, hm⟩
  calc
    _ ≤ m.divisorsAntidiagonal.card := Finset.card_le_card hsub
    _ = m.divisors.card := by rw [← Nat.map_div_right_divisors, Finset.card_map]

/-- With a positive first coordinate, equal products and equal unordered
    factor pairs imply equality of ordered pairs up to transposition. -/
theorem eq_or_swap_of_product_and_unordered_eq {p q : ℕ × ℕ}
    (hp : 0 < p.1) (hprod : p.1 * p.2 = q.1 * q.2)
    (hpair : ({p.1, p.2} : Finset ℕ) = {q.1, q.2}) :
    p = q ∨ p = q.swap := by
  have hp1 : p.1 = q.1 ∨ p.1 = q.2 := by
    have hmem : p.1 ∈ ({q.1, q.2} : Finset ℕ) := by rw [← hpair]; simp
    simpa using hmem
  rcases hp1 with h | h
  · left
    apply Prod.ext h
    apply Nat.mul_left_cancel hp
    calc
      p.1 * p.2 = q.1 * q.2 := hprod
      _ = p.1 * q.2 := by rw [h]
  · right
    apply Prod.ext h
    apply Nat.mul_left_cancel hp
    calc
      p.1 * p.2 = q.1 * q.2 := hprod
      _ = p.1 * q.1 := by rw [h, Nat.mul_comm]

/-- Every product above `H⁴` has at most two ordered representations by
    positive members of a finite set of diameter at most `H`. -/
theorem large_product_fiber_card_le_two {A : Finset ℕ} {H m : ℕ}
    (hpos : ∀ x ∈ A, 0 < x)
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, Nat.dist x y ≤ H)
    (hlarge : H ^ 4 < m) : (productFiber A m).card ≤ 2 := by
  classical
  by_cases hnonempty : (productFiber A m).Nonempty
  · obtain ⟨p, hp⟩ := hnonempty
    obtain ⟨hp1, hp2, hpm⟩ := mem_productFiber.mp hp
    have hsub : productFiber A m ⊆ {p, p.swap} := by
      intro q hq
      obtain ⟨hq1, hq2, hqm⟩ := mem_productFiber.mp hq
      have hprod : q.1 * q.2 = p.1 * p.2 := hqm.trans hpm.symm
      have hlarge' : H ^ 4 < q.1 * q.2 := by simpa [hqm] using hlarge
      have hpair : ({q.1, q.2} : Finset ℕ) = {p.1, p.2} :=
        unique_unordered_of_large_product
          (hpos q.1 hq1) (hpos q.2 hq2) (hpos p.1 hp1) (hpos p.2 hp2) hprod
          (hdiam q.1 hq1 p.1 hp1) (hdiam q.1 hq1 p.2 hp2)
          (hdiam q.2 hq2 p.1 hp1) (hdiam q.2 hq2 p.2 hp2) hlarge'
      have hqeq := eq_or_swap_of_product_and_unordered_eq (hpos q.1 hq1) hprod hpair
      simpa using hqeq
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have hempty : productFiber A m = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnonempty
    simp [hempty]

/-- The maximum divisor count below the collision threshold, with a floor of
    two to account for the two possible orientations of a unique pair. -/
def multiplicityBound (H : ℕ) : ℕ :=
  max 2 ((Finset.Iic (H ^ 4)).sup (fun m : ℕ => m.divisors.card))

/-- A single nonzero product fiber satisfies the uniform short-interval
    multiplicity bound. -/
theorem product_fiber_card_le_multiplicityBound {A : Finset ℕ} {H m : ℕ}
    (hpos : ∀ x ∈ A, 0 < x)
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, Nat.dist x y ≤ H)
    (hm : m ≠ 0) : (productFiber A m).card ≤ multiplicityBound H := by
  by_cases hsmall : m ≤ H ^ 4
  · calc
      (productFiber A m).card ≤ m.divisors.card := product_fiber_card_le_divisors A hm
      _ ≤ (Finset.Iic (H ^ 4)).sup (fun n : ℕ => n.divisors.card) :=
        Finset.le_sup (f := fun n : ℕ => n.divisors.card) (Finset.mem_Iic.mpr hsmall)
      _ ≤ multiplicityBound H := le_max_right _ _
  · have hlarge : H ^ 4 < m := Nat.lt_of_not_ge hsmall
    exact (large_product_fiber_card_le_two hpos hdiam hlarge).trans (le_max_left _ _)

/-- The same fiber bound also holds for zero, since positive factors have
    nonzero product. -/
theorem product_fiber_card_le_multiplicityBound_all {A : Finset ℕ} {H : ℕ} (m : ℕ)
    (hpos : ∀ x ∈ A, 0 < x)
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, Nat.dist x y ≤ H) :
    (productFiber A m).card ≤ multiplicityBound H := by
  by_cases hm : m = 0
  · have hempty : productFiber A m = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨p, hp⟩
      obtain ⟨hp1, hp2, hpm⟩ := mem_productFiber.mp hp
      have hprod_pos : 0 < p.1 * p.2 := Nat.mul_pos (hpos p.1 hp1) (hpos p.2 hp2)
      omega
    simp [hempty]
  · exact product_fiber_card_le_multiplicityBound hpos hdiam hm

/-- If a finite set of positive naturals has diameter at most `H`, then the
    square of its cardinality is bounded by the short-interval multiplicity
    bound times the cardinality of its pointwise product set. -/
theorem product_cardinality_bound (A : Finset ℕ) (H : ℕ)
    (hpos : ∀ x ∈ A, 0 < x)
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, Nat.dist x y ≤ H) :
    A.card ^ 2 ≤ multiplicityBound H * (A * A).card := by
  have hfib : ∀ m ∈ (A ×ˢ A).image (fun p : ℕ × ℕ => p.1 * p.2),
      ((A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 * p.2 = m)).card ≤
        multiplicityBound H := by
    intro m _
    exact product_fiber_card_le_multiplicityBound_all m hpos hdiam
  have h := Finset.card_le_mul_card_image
    (f := fun p : ℕ × ℕ => p.1 * p.2) (A ×ˢ A) (multiplicityBound H) hfib
  simpa only [Finset.card_product, ← pow_two, Finset.image_mul_product] using h

/-- The product-cardinality bound written with the divisor maximum expanded. -/
theorem product_cardinality_bound_explicit (A : Finset ℕ) (H : ℕ)
    (hpos : ∀ x ∈ A, 0 < x)
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, Nat.dist x y ≤ H) :
    A.card ^ 2 ≤
      max 2 ((Finset.Iic (H ^ 4)).sup (fun m : ℕ => m.divisors.card)) * (A * A).card :=
  product_cardinality_bound A H hpos hdiam

/-- Multiplication descends to unordered pairs. -/
def unorderedProduct : Sym2 ℕ → ℕ :=
  Sym2.lift ⟨fun a b : ℕ => a * b, Nat.mul_comm⟩

@[simp] theorem unorderedProduct_mk (a b : ℕ) :
    unorderedProduct s(a, b) = a * b := rfl

/-- The image of unordered multiplication is the usual pointwise product set. -/
theorem image_unorderedProduct (A : Finset ℕ) :
    A.sym2.image unorderedProduct = A * A := by
  rw [Finset.sym2_eq_image, Finset.image_image, Finset.mul_def]
  rfl

/-- If all elements lie strictly above `H²`, there are no nontrivial
    multiplicative collisions. -/
theorem unorderedProduct_injOn_of_far {A : Finset ℕ} {H : ℕ}
    (hfar : ∀ x ∈ A, H ^ 2 < x)
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, Nat.dist x y ≤ H) :
    Set.InjOn unorderedProduct A.sym2 := by
  intro u hu v hv huv
  induction u using Sym2.inductionOn with
  | hf a b =>
    induction v using Sym2.inductionOn with
    | hf c d =>
      obtain ⟨ha, hb⟩ := Finset.mk_mem_sym2_iff.mp hu
      obtain ⟨hc, hd⟩ := Finset.mk_mem_sym2_iff.mp hv
      have ha_pos : 0 < a := (Nat.zero_le (H ^ 2)).trans_lt (hfar a ha)
      have hprod : a * b = c * d := by simpa using huv
      have hpair : ({a, b} : Finset ℕ) = {c, d} :=
        unique_unordered_of_large_factor (hfar a ha) hprod
          (hdiam a ha c hc) (hdiam a ha d hd)
      have hordered := eq_or_swap_of_product_and_unordered_eq
        (p := (a, b)) (q := (c, d)) ha_pos hprod hpair
      exact Sym2.mk_eq_mk_iff.mpr hordered

/-- In an interval of diameter at most `H` strictly above `H²`, all unordered
    products are distinct, so the product set has its maximal cardinality. -/
theorem product_cardinality_eq_choose_of_far (A : Finset ℕ) (H : ℕ)
    (hfar : ∀ x ∈ A, H ^ 2 < x)
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, Nat.dist x y ≤ H) :
    (A * A).card = (A.card + 1).choose 2 := by
  calc
    (A * A).card = (A.sym2.image unorderedProduct).card :=
      congrArg Finset.card (image_unorderedProduct A).symm
    _ = A.sym2.card := Finset.card_image_of_injOn (unorderedProduct_injOn_of_far hfar hdiam)
    _ = (A.card + 1).choose 2 := Finset.card_sym2 A

/-- The preceding result without a binomial coefficient or division. -/
theorem two_mul_product_cardinality_eq_of_far (A : Finset ℕ) (H : ℕ)
    (hfar : ∀ x ∈ A, H ^ 2 < x)
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, Nat.dist x y ≤ H) :
    2 * (A * A).card = A.card * (A.card + 1) := by
  calc
    2 * (A * A).card = (A.card + 1).choose 2 * 2 := by
      rw [product_cardinality_eq_choose_of_far A H hfar hdiam]
      ring
    _ = (A.card + 1) * A.card := by
      simpa using (Nat.add_one_mul_choose_eq A.card 1).symm
    _ = A.card * (A.card + 1) := by ring

end ShortIntervalProduct
