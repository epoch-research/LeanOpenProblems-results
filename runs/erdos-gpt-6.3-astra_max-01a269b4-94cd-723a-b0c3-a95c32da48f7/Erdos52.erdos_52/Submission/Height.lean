import Submission.Reduction

/-!
# Rational height and the cardinality of a product set

A bound in terms of divisor counts, including the case where the
numerator of one factor cancels against the denominator of another.
-/

open Finset
open scoped Pointwise NNRat

namespace Erdos52
namespace Height

def cuts (x : ℚ≥0) : Finset ℚ≥0 :=
  (x.num.divisors ×ˢ x.den.divisors).image fun t ↦ (t.1 : ℚ≥0) / t.2

lemma mem_cuts {x : ℚ≥0} (hx : x ≠ 0) {a b : ℕ} (ha : a ∣ x.num) (hb : b ∣ x.den) :
    (a : ℚ≥0) / b ∈ cuts x :=
  mem_image.mpr ⟨(a,b), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha, NNRat.num_ne_zero.mpr hx⟩,
    Nat.mem_divisors.mpr ⟨hb, x.den_ne_zero⟩⟩, rfl⟩

lemma num_dvd (x y : ℚ≥0) : (x*y).num ∣ x.num * y.num :=
  ⟨_, NNRat.num_mul_num_eq_num_mul_gcd x y⟩

lemma den_dvd (x y : ℚ≥0) : (x*y).den ∣ x.den * y.den :=
  ⟨_, NNRat.den_mul_den_eq_den_mul_gcd x y⟩

/-- Remove the factors cancelled in the multiplication `x*y`. -/
lemma split {x y : ℚ≥0} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ z : ℚ≥0 × ℚ≥0, z.1 ∈ cuts x ∧ z.2 ∈ cuts y ∧
      z.1 * z.2 = x * y ∧ z.1 ∈ cuts (x*y) := by
  obtain ⟨a,b,ha,hb,hn⟩ := exists_dvd_and_dvd_of_dvd_mul (num_dvd x y)
  obtain ⟨c,d,hc,hd,he⟩ := exists_dvd_and_dvd_of_dvd_mul (den_dvd x y)
  refine ⟨((a:ℚ≥0)/c,(b:ℚ≥0)/d), mem_cuts hx ha hc, mem_cuts hy hb hd, ?_, ?_⟩
  · dsimp only
    rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, ← hn, ← he, NNRat.num_div_den]
  · exact mem_cuts (mul_ne_zero hx hy) (hn.symm ▸ dvd_mul_right a b) (he.symm ▸ dvd_mul_right c d)

def mass (A : Finset ℚ≥0) : ℕ := ∑ x ∈ A, (cuts x).card

/-- An energy-style inequality for fractions. -/
theorem card_four_le {A : Finset ℚ≥0} (hA : ∀ x ∈ A, x ≠ 0) :
    A.card ^ 4 ≤ mass (A * A) * mass A ^ 2 := by
  classical
  let B := A.biUnion cuts
  let F := (B ×ˢ B).filter fun z ↦ z.1 * z.2 ∈ A * A ∧ z.1 ∈ cuts (z.1 * z.2)
  have hF : F.card ≤ mass (A * A) := by
    have hp : Set.MapsTo (fun z : ℚ≥0 × ℚ≥0 ↦ z.1*z.2) (↑F) (↑(A*A)) :=
      fun _ hz ↦ (mem_filter.mp hz).2.1
    rw [card_eq_sum_card_fiberwise hp]
    refine sum_le_sum fun p hp' ↦ card_le_card_of_injOn Prod.fst ?_ ?_
    · intro z hz
      obtain ⟨hf,he⟩ := mem_filter.mp hz
      rw [← he]
      exact (mem_filter.mp hf).2.2
    · intro z hz w hw he
      have hn : p ≠ 0 := by
        obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hp'
        exact mul_ne_zero (hA x hx) (hA y hy)
      have h₁ : z.1 * z.2 = p := (mem_filter.mp hz).2
      have h₂ : w.1 * w.2 = p := (mem_filter.mp hw).2
      have hne : z.1 ≠ 0 := fun h ↦ hn (h₁.symm.trans (by rw [h, zero_mul]))
      exact Prod.ext he (mul_left_cancel₀ hne (h₁.trans (by rw [he, h₂])))
  let m (s : ℚ≥0) := (A.filter fun x ↦ s ∈ cuts x).card
  have hm : ∑ s ∈ B, m s = mass A := by
    unfold m mass
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr]
    exact fun s hs ↦ mem_biUnion.mpr ⟨x,hx,hs⟩
  have hsplit : ∀ p ∈ A ×ˢ A, ∃ z ∈ F,
      z.1 ∈ cuts p.1 ∧ z.2 ∈ cuts p.2 ∧ z.1 * z.2 = p.1 * p.2 := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    obtain ⟨z, hu, hv, he, hc⟩ := split (hA _ h₁) (hA _ h₂)
    refine ⟨z, mem_filter.mpr ⟨mem_product.mpr ⟨mem_biUnion.mpr ⟨_,h₁,hu⟩,
      mem_biUnion.mpr ⟨_,h₂,hv⟩⟩, ?_⟩, hu,hv,he⟩
    rw [he]
    exact ⟨mul_mem_mul h₁ h₂,hc⟩
  choose! f hf hf' using hsplit
  let G (z : ℚ≥0 × ℚ≥0) := (A ×ˢ A).filter fun p ↦ f p = z
  have hG {p z : ℚ≥0 × ℚ≥0} (hp : p ∈ G z) : p.1 ∈ A ∧ p.2 ∈ A ∧
      z.1 ∈ cuts p.1 ∧ z.2 ∈ cuts p.2 ∧ z.1*z.2 = p.1*p.2 := by
    obtain ⟨h,rfl⟩ := mem_filter.mp hp
    exact ⟨(mem_product.mp h).1, (mem_product.mp h).2, hf' p h⟩
  have h₁ (z) : (G z).card ≤ m z.1 := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      obtain ⟨h,_,h',_⟩ := hG hp
      exact mem_filter.mpr ⟨h,h'⟩
    · intro p hp q hq he
      have ep := (hG hp).2.2.2.2
      have eq := (hG hq).2.2.2.2
      exact Prod.ext he (mul_left_cancel₀ (hA _ (hG hp).1)
        (ep.symm.trans (by rw [he, eq])))
  have h₂ (z) : (G z).card ≤ m z.2 := by
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · intro p hp
      obtain ⟨_,h,_,h',_⟩ := hG hp
      exact mem_filter.mpr ⟨h,h'⟩
    · intro p hp q hq he
      have ep := (hG hp).2.2.2.2
      have eq := (hG hq).2.2.2.2
      exact Prod.ext (mul_right_cancel₀ (hA _ (hG hp).2.1)
        (ep.symm.trans (by rw [he, eq]))) he
  have hg : (A ×ˢ A).card = ∑ z ∈ F, (G z).card := card_eq_sum_card_fiberwise hf
  have hsq : (∑ z ∈ F, (G z).card ^ 2) ≤ mass A ^ 2 := by
    calc
      _ ≤ ∑ z ∈ F, m z.1 * m z.2 := sum_le_sum fun z _ ↦
        (sq _).le.trans (Nat.mul_le_mul (h₁ z) (h₂ z))
      _ ≤ ∑ z ∈ B ×ˢ B, m z.1 * m z.2 := sum_le_sum_of_subset (filter_subset _ _)
      _ = _ := by rw [sq, ← hm, sum_product, sum_mul_sum]
  calc
    A.card ^ 4 = (∑ z ∈ F, (G z).card) ^ 2 := by rw [← hg, card_product]; ring
    _ ≤ F.card * ∑ z ∈ F, (G z).card ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) F 1 (fun z ↦ (G z).card)
    _ ≤ _ := Nat.mul_le_mul hF hsq

/-- The elementary subpower divisor bound. -/
lemma divisors_bound {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n:ℝ)^δ := by
  let r : ℝ := 2 ^ δ
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hd
  let c := 1 + (r - 1)⁻¹
  have hc : 1 ≤ c := le_add_of_nonneg_right (inv_nonneg.mpr (sub_nonneg.mpr hr.le))
  have hc' : 0 < c := one_pos.trans_le hc
  obtain ⟨k,hk⟩ := exists_nat_gt ((2:ℝ)^δ⁻¹)
  have hloc (p a : ℕ) (hp : 2 ≤ p) :
      (a:ℝ) + 1 ≤ (if p < k then c else 1) * ((p:ℝ) ^ a) ^ δ := by
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm (a:ℝ),
      Real.rpow_mul_natCast (by positivity)]
    split_ifs with h
    · have hpow := one_add_mul_le_pow (a := r-1) (by linarith) a
      rw [add_sub_cancel] at hpow
      have h' : (r-1)⁻¹ * (1 + a * (r - 1)) = (r-1)⁻¹ + a := by
        have : r - 1 ≠ 0 := by linarith
        field_simp
      calc
        _ ≤ c * (1 + a * (r - 1)) := by
          have : 0 ≤ (r-1)⁻¹ := by positivity
          have : 0 ≤ a * (r-1) := by positivity
          dsimp only [c]
          rw [add_mul, h']
          linarith
        _ ≤ c * ((p:ℝ)^δ)^a := by
          apply mul_le_mul_of_nonneg_left _ hc'.le
          exact hpow.trans (pow_le_pow_left₀ (by positivity : 0 ≤ (2:ℝ)^δ)
            (Real.rpow_le_rpow (by norm_num) hp' hd.le) a)
    · rw [one_mul]
      have h₂ : (2 : ℝ) ≤ (p:ℝ)^δ := by
        have hpk : (k:ℝ) ≤ p := by exact_mod_cast not_lt.mp h
        have hh := Real.rpow_le_rpow (by positivity) (hk.le.trans hpk) hd.le
        rwa [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hd.ne', Real.rpow_one] at hh
      exact (show (a:ℝ) + 1 ≤ (2:ℝ)^a by exact_mod_cast (Nat.lt_two_pow_self (n:=a))).trans
        (pow_le_pow_left₀ (by norm_num) h₂ a)
  refine ⟨c^k, by positivity, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow hd.ne']
  have hcprod : (∏ p ∈ n.primeFactors, if p < k then c else 1) ≤ c^k := by
    rw [← prod_filter, prod_const]
    exact pow_le_pow_right₀ hc <| (card_le_card (t := range k)
      (fun p hp ↦ mem_range.mpr (mem_filter.mp hp).2)).trans_eq (card_range _)
  have hnprod : (∏ p ∈ n.primeFactors, ((p:ℝ) ^ n.factorization p) ^ δ) = (n:ℝ)^δ := by
    have hh : (n:ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ) ^ n.factorization p := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
    rw [Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity), ← hh]
  rw [Nat.card_divisors hn, Nat.cast_prod]
  push_cast
  refine le_trans (prod_le_prod (fun _ _ ↦ by positivity)
    (fun p hp ↦ hloc p (n.factorization p) (Nat.mem_primeFactors.mp hp).1.two_le)) ?_
  rw [prod_mul_distrib, hnprod]
  exact mul_le_mul_of_nonneg_right hcprod (by positivity)

/-- Height bound with a common bound on the numerator and denominator. -/
def bounded (B : Finset ℚ≥0) (H : ℕ) : Prop :=
  ∀ x ∈ B, x.num ≤ H ∧ x.den ≤ H

lemma mass_bound {B : Finset ℚ≥0} {H : ℕ} (h : bounded B H) {δ C : ℝ} (hd : 0 < δ)
    (hC : 0 < C) (hdv : ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n:ℝ)^δ) :
    (mass B : ℝ) ≤ B.card * (C * (H:ℝ)^δ)^2 := by
  have h' {n : ℕ} (hn : n ≤ H) : (n.divisors.card : ℝ) ≤ C * (H:ℝ)^δ :=
    (hdv n).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) hd.le) hC.le)
  rw [mass, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx ↦ ?_
  unfold cuts
  refine le_trans (Nat.cast_le.mpr card_image_le) ?_
  rw [card_product, Nat.cast_mul, sq]
  exact mul_le_mul (h' (h x hx).1) (h' (h x hx).2) (by positivity) (by positivity)

lemma bounded_mul {B : Finset ℚ≥0} {H : ℕ} (h : bounded B H) (hb : ∀ x ∈ B, x ≠ 0) :
    bounded (B*B) (H^2) := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  rw [sq]
  have hx' := Nat.pos_of_ne_zero (NNRat.num_ne_zero.mpr (hb _ hx))
  have hy' := Nat.pos_of_ne_zero (NNRat.num_ne_zero.mpr (hb _ hy))
  exact ⟨(Nat.le_of_dvd (Nat.mul_pos hx' hy') (num_dvd x y)).trans
    (Nat.mul_le_mul (h x hx).1 (h y hy).1),
    (Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (den_dvd x y)).trans
      (Nat.mul_le_mul (h x hx).2 (h y hy).2)⟩

/-- A product estimate with an arbitrarily small power of the height. -/
theorem card_sq_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Finset ℚ≥0) (H : ℕ),
      (∀ x ∈ B, x ≠ 0) → bounded B H →
      (B.card : ℝ)^2 ≤ C * (H:ℝ)^ε * (B * B).card := by
  let δ := ε / 8
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨c,hc,hdiv⟩ := divisors_bound hd
  refine ⟨c^6, by positivity, fun B H hb hH ↦ ?_⟩
  rcases B.eq_empty_or_nonempty with rfl | h
  · simp
  have hp : 0 < (B.card : ℝ) := by exact_mod_cast h.card_pos
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  have hn := Nat.cast_le (α := ℝ) |>.mpr (card_four_le hb)
  push_cast at hn
  calc
    _ = (B.card : ℝ)^4 := by ring
    _ ≤ (mass (B * B) : ℝ) * (mass B : ℝ)^2 := hn
    _ ≤ (B * B).card * (c * (↑(H^2) : ℝ)^δ)^2 *
        (B.card * (c * (H:ℝ)^δ)^2)^2 := by
      exact mul_le_mul (mass_bound (bounded_mul hH hb) hd hc hdiv)
        (pow_le_pow_left₀ (by positivity) (mass_bound hH hd hc hdiv) 2)
        (by positivity) (by positivity)
    _ = _ := by
      have h₁ : (↑(H^2) : ℝ)^δ = ((H:ℝ)^δ)^2 := by
        rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm (↑(2:ℕ) : ℝ),
          Real.rpow_mul_natCast (by positivity)]
      have h₂ : (H:ℝ)^ε = ((H:ℝ)^δ)^8 := by
        rw [← Real.rpow_mul_natCast (by positivity), show δ * (↑(8:ℕ):ℝ) = ε by
          dsimp [δ]; ring]
      rw [h₁, h₂]
      ring

theorem polynomial {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : Finset ℚ≥0,
      (∀ x ∈ B, x ≠ 0) → bounded B (B.card^k) →
      C * (B.card : ℝ)^(2 - ε) ≤ (B * B).card := by
  obtain ⟨D,hD,h⟩ := card_sq_le (show 0 < ε / k by positivity)
  refine ⟨D⁻¹, by positivity, fun B hb hB ↦ ?_⟩
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp [Real.zero_rpow (show (2:ℝ) - ε ≠ 0 by linarith)]
  have hp : 0 < (B.card : ℝ) := by exact_mod_cast hne.card_pos
  have hk' : (k:ℝ) ≠ 0 := by positivity
  have h' := h B (B.card^k) hb hB
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul hp.le, mul_div_cancel₀ ε hk'] at h'
  rw [inv_mul_le_iff₀ hD]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp ε)
  rw [← Real.rpow_add hp, add_sub_cancel, Real.rpow_two]
  exact h'.trans_eq (by ring)

/-- Nonnegative rational coordinates relative to a common scale. -/
def relative (b : ℚ≥0) (a : ℤ) : ℚ≥0 := a.toNat / b

lemma relative_card {A : Finset ℤ} (hA : ∀ a ∈ A, 0 < a) {b : ℚ≥0} (hb : b ≠ 0) :
    (A.image (relative b)).card = A.card := by
  apply card_image_of_injOn
  intro a ha c hc he
  have h : (a.toNat : ℚ≥0) = c.toNat := by
    apply mul_right_cancel₀ (inv_ne_zero hb)
    simpa only [relative, div_eq_mul_inv] using he
  have h' : a.toNat = c.toNat := by exact_mod_cast h
  have := hA a ha
  have := hA c hc
  omega

lemma relative_mul {A : Finset ℤ} (hA : ∀ a ∈ A, 0 < a) (b : ℚ≥0) :
    (A.image (relative b) * A.image (relative b)).card ≤ (A * A).card := by
  apply le_trans _ (card_image_le (s := A*A) (f := relative (b*b)))
  apply card_le_card
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
  refine mem_image.mpr ⟨a*c, mul_mem_mul ha hc, ?_⟩
  unfold relative
  rw [Int.toNat_mul (hA a ha).le (hA c hc).le, Nat.cast_mul, div_mul_div_comm]

end Height

/-- The near-quadratic conclusion on sets of positive integers whose ratios
with a fixed scale have polynomially bounded numerator and denominator. The
scale may vary with the set, and is not required to have small height. -/
theorem bound_of_relative_height {ε : ℝ} (hε : 0 < ε) (h₁ : ε < 1)
    {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℤ, (∀ a ∈ A, 0 < a) →
      (∃ b : ℚ≥0, b ≠ 0 ∧ Height.bounded (A.image (Height.relative b)) (A.card^k)) →
      C * (A.card : ℝ)^(2 - ε) ≤ (A * A).card := by
  obtain ⟨C,hC,h⟩ := Height.polynomial hε h₁ hk
  refine ⟨C,hC,fun A hA hB ↦ ?_⟩
  obtain ⟨b,hb,hB⟩ := hB
  have he := Height.relative_card hA hb
  have hb' : ∀ x ∈ A.image (Height.relative b), x ≠ 0 := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    have ha' : a.toNat ≠ 0 := by have := hA a ha; omega
    exact div_ne_zero (by exact_mod_cast ha') hb
  have hh := h _ hb' (by rw [he]; exact hB)
  rw [he] at hh
  exact hh.trans (Nat.cast_le.mpr (Height.relative_mul hA b))

end Erdos52
