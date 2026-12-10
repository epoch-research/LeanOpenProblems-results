import Mathlib

/-!
# Small-gcd packet rows with common labels

All counts are unweighted counts of **ordered** draws. Successful rows may be an
arbitrary subset; labels may be joint triples, not merely their horizontal coordinates.
-/

namespace Erdos773.PacketRows

open Finset

abbrev Row := ℕ × ℕ

/-- Positive ordered rows with the zero square differences removed. -/
def rows (M : ℕ) : Finset Row := (Icc 1 M).offDiag

/-- The absolute difference of squares, with neither orientation lost to truncation. -/
def rowMod (p : Row) : ℕ := Nat.dist (p.1^2) (p.2^2)

/-- `true` selects the absolute gap and `false` the sum. -/
def factor (b : Bool) (p : Row) : ℕ := if b then Nat.dist p.1 p.2 else p.1+p.2

theorem rowMod_eq_natAbs (p : Row) : rowMod p = ((p.1:ℤ)^2 - (p.2:ℤ)^2).natAbs := by
  rw [← Nat.cast_pow, ← Nat.cast_pow]
  unfold rowMod Nat.dist
  omega

theorem rowMod_factor (p : Row) : rowMod p = factor true p * factor false p := by
  dsimp [rowMod, factor]
  rcases le_total p.1 p.2 with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.dist_eq_sub_of_le (Nat.pow_le_pow_left h 2),
      Nat.pow_two_sub_pow_two]; ac_rfl
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.dist_eq_sub_of_le_right (Nat.pow_le_pow_left h 2),
      Nat.pow_two_sub_pow_two]; ac_rfl

theorem factor_mem {M : ℕ} {p : Row} (hp : p ∈ rows M) (b : Bool) :
    factor b p ∈ Icc 1 (if b then M else 2*M) := by
  obtain ⟨h₁,h₂,hne⟩ := mem_offDiag.mp hp
  obtain ⟨h₁l,h₁u⟩ := mem_Icc.mp h₁
  obtain ⟨h₂l,h₂u⟩ := mem_Icc.mp h₂
  cases b <;> simp only [factor, Bool.false_eq_true, ↓reduceIte, Nat.dist, mem_Icc] <;> omega

theorem rows_card_le (M : ℕ) : (rows M).card ≤ M^2 := by
  have h : rows M ⊆ Icc 1 M ×ˢ Icc 1 M := fun _ hp =>
    mem_product.mpr ⟨(mem_offDiag.mp hp).1, (mem_offDiag.mp hp).2.1⟩
  simpa [Nat.card_Icc, pow_two] using card_le_card h

/-- A fixed sum has at most `M` preimages; a fixed absolute gap has at most `2*M`. -/
theorem factor_fiber_le (M : ℕ) (b : Bool) (t : ℕ) :
    ((rows M).filter (fun p => factor b p = t)).card ≤ (if b then 2*M else M) := by
  cases b
  · change _ ≤ M
    apply le_trans (b := (Icc 1 M).card) ?_ (by simp [Nat.card_Icc])
    apply card_le_card_of_injOn Prod.fst
    · intro p hp; exact (mem_offDiag.mp (mem_filter.mp hp).1).1
    · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd (he : a = c)
      have h : a+b = c+d := (mem_filter.mp hab).2.trans (mem_filter.mp hcd).2.symm
      exact Prod.ext he (by omega)
  · let box := Icc 1 M ×ˢ (univ : Finset Bool)
    have hb : box.card = 2*M := by simp [box, Nat.card_Icc, mul_comm]
    change _ ≤ 2*M
    rw [← hb]
    apply card_le_card_of_injOn (fun p : Row => (p.1, decide (p.1 ≤ p.2)))
    · intro p hp; exact mem_product.mpr ⟨(mem_offDiag.mp (mem_filter.mp hp).1).1, mem_univ _⟩
    · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
      have h : Nat.dist a b = Nat.dist c d := (mem_filter.mp hab).2.trans (mem_filter.mp hcd).2.symm
      have hac : a = c := congrArg Prod.fst he
      have hord : decide (a ≤ b) = decide (c ≤ d) := congrArg Prod.snd he
      simp only [decide_eq_decide] at hord
      unfold Nat.dist at h
      exact Prod.ext hac (by omega)

private theorem count_multiples (H d : ℕ) : ((Icc 1 H).filter (d ∣ ·)).card = H/d := by
  rw [← Nat.card_multiples' H d]
  congr 1; ext n; simp only [mem_filter, mem_Icc, mem_range]; omega

/-- A bounded-multiplicity key in a positive interval satisfies the divisibility law
`d * count ≤ multiplicity * height`, including divisors larger than the interval. -/
theorem divisor_count_le {α : Type*} {A : Finset α} {f : α → ℕ} {L H : ℕ}
    (hr : ∀ a ∈ A, f a ∈ Icc 1 H) (hf : ∀ t ∈ Icc 1 H, (A.filter (f · = t)).card ≤ L)
    (d : ℕ) : (A.filter (d ∣ f ·)).card * d ≤ L * H := by
  have hm := card_le_mul_card_image_of_maps_to (s := A.filter (d ∣ f ·))
    (t := (Icc 1 H).filter (d ∣ ·)) (f := f)
    (fun a ha => mem_filter.mpr ⟨hr a (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩) L
    (fun t ht => (card_le_card (show ((A.filter (d ∣ f ·)).filter (f · = t)) ⊆
      A.filter (f · = t) from fun _ hx => mem_filter.mpr
        ⟨(mem_filter.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩)).trans
      (hf t (mem_filter.mp ht).1))
  rw [count_multiples] at hm
  exact (Nat.mul_le_mul_right d hm).trans (by rw [mul_assoc]; gcongr; exact Nat.div_mul_le_self ..)

theorem factor_divisor_count (M : ℕ) (b : Bool) (d : ℕ) :
    ((rows M).filter (d ∣ factor b ·)).card * d ≤ 2*M^2 := by
  have h := divisor_count_le (fun _ hp => factor_mem hp b) (fun t _ => factor_fiber_le M b t) d
  cases b <;> simpa [pow_two, mul_comm, mul_assoc, mul_left_comm] using h

/-- Ordered draws whose two keys have gcd strictly above the threshold. -/
def gcdBad {α β : Type*} (A : Finset α) (B : Finset β) (f : α → ℕ) (g : β → ℕ)
    (J : ℕ) : Finset (α × β) := (A ×ˢ B).filter fun p => J < Nat.gcd (f p.1) (g p.2)

/-- Finite divisor-tail bound. The two divisor laws are unnormalized and need not
come from the same set or the same key. Only the left key needs the stated range. -/
theorem gcd_tail {α β : Type*} {A : Finset α} {B : Finset β} {f : α → ℕ} {g : β → ℕ}
    {J H U V : ℕ} (hJ : 0 < J) (hr : ∀ a ∈ A, f a ∈ Icc 1 H)
    (hf : ∀ d ∈ Ioc J H, (A.filter (d ∣ f ·)).card * d ≤ U)
    (hg : ∀ d ∈ Ioc J H, (B.filter (d ∣ g ·)).card * d ≤ V) :
    (gcdBad A B f g J).card * J ≤ U * V := by
  classical
  let D := Ioc J H
  let P (d : ℕ) := (A.filter (d ∣ f ·)) ×ˢ (B.filter (d ∣ g ·))
  have hsub : gcdBad A B f g J ⊆ D.biUnion P := by
    intro p hp
    obtain ⟨hp,hbad⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨hpos,hcap⟩ := mem_Icc.mp (hr _ ha)
    exact mem_biUnion.mpr ⟨_, mem_Ioc.mpr ⟨hbad,(Nat.gcd_le_left _ hpos).trans hcap⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨ha,Nat.gcd_dvd_left ..⟩,
        mem_filter.mpr ⟨hb,Nat.gcd_dvd_right ..⟩⟩⟩
  have hcard := (card_le_card hsub).trans card_biUnion_le
  have hsum : (∑ d ∈ D, ((d:ℝ)^2)⁻¹) ≤ (J:ℝ)⁻¹ := by
    by_cases h : J ≤ H
    · exact (sum_Ioc_inv_sq_le_sub hJ.ne' h).trans (sub_le_self _ (by positivity))
    · simp [D, Ioc_eq_empty_of_le (le_of_not_ge h)]
  have h : ((gcdBad A B f g J).card:ℝ) ≤ ((U:ℝ)*V)/J := calc
    _ ≤ ∑ d ∈ D, ((P d).card:ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ d ∈ D, ((U:ℝ)*V)*((d:ℝ)^2)⁻¹ := by
      apply sum_le_sum; intro d hd
      have hd' : (0:ℝ) < d := by exact_mod_cast hJ.trans (mem_Ioc.mp hd).1
      have bound (n k : ℕ) (hh : n*d ≤ k) : (n:ℝ) ≤ (k:ℝ)/d :=
        (le_div_iff₀ hd').mpr (by exact_mod_cast hh)
      rw [show (P d).card = _ by exact card_product _ _, Nat.cast_mul]
      calc
        _ ≤ ((U:ℝ)/d) * ((V:ℝ)/d) := mul_le_mul (bound _ _ (hf d hd))
          (bound _ _ (hg d hd)) (Nat.cast_nonneg _) (by positivity)
        _ = _ := by ring
    _ = ((U:ℝ)*V)*(∑ d ∈ D, ((d:ℝ)^2)⁻¹) := (mul_sum ..).symm
    _ ≤ _ := by rw [div_eq_mul_inv]; gcongr
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  exact_mod_cast (le_div_iff₀ hJ').mp h

/-- The simpler one-coordinate tail (line 66). -/
theorem interval_gcd_tail (M J : ℕ) (hJ : 0 < J) :
    (gcdBad (Icc 1 M) (Icc 1 M) id id J).card * J ≤ M^2 := by
  have h (d : ℕ) : ((Icc 1 M).filter (d ∣ id ·)).card * d ≤ M := by
    change ((Icc 1 M).filter (d ∣ ·)).card * d ≤ M
    rw [count_multiples]; exact Nat.div_mul_le_self ..
  simpa [pow_two] using gcd_tail (f := id) (g := id) (H := M) hJ (fun _ hx => hx)
    (fun d _ => h d) (fun d _ => h d)

/-- The gcd of two products divides the product of all four cross-gcds;
there is no coprimality assumption on the two factors of either product. -/
theorem gcd_products_dvd (a b c d : ℕ) :
    (a*b).gcd (c*d) ∣ (a.gcd c * a.gcd d) * (b.gcd c * b.gcd d) := by
  exact (Nat.gcd_mul_left_dvd_mul_gcd ..).trans (mul_dvd_mul
    (Nat.gcd_mul_right_dvd_mul_gcd ..) (Nat.gcd_mul_right_dvd_mul_gcd ..))

private theorem exists_cross {M J : ℕ} {p q : Row} (hp : p ∈ rows M)
    (h : J^4 < Nat.gcd (rowMod p) (rowMod q)) :
    ∃ b c : Bool, J < Nat.gcd (factor b p) (factor c q) := by
  by_contra! hn
  have hpos (b c : Bool) : 0 < Nat.gcd (factor b p) (factor c q) :=
    Nat.gcd_pos_of_pos_left _ (mem_Icc.mp (factor_mem hp b)).1
  rw [rowMod_factor p, rowMod_factor q] at h
  have hd := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (hpos true true) (hpos true false))
    (Nat.mul_pos (hpos false true) (hpos false false))) (gcd_products_dvd ..)
  have hu := Nat.mul_le_mul (Nat.mul_le_mul (hn true true) (hn true false))
    (Nat.mul_le_mul (hn false true) (hn false false))
  exact (not_lt_of_ge (hd.trans (hu.trans_eq (by ring)))) h

/-- The generalized ordered quadruple tail (line 148), in division-free form:
`#{(p,q) : gcd(|p₁²-p₂²|,|q₁²-q₂²|)>J⁴} ≤ 16 M⁴/J` for positive `J`. -/
theorem row_gcd_tail (M J : ℕ) (hJ : 0 < J) :
    (gcdBad (rows M) (rows M) rowMod rowMod (J^4)).card * J ≤ 16*M^4 := by
  let G (bc : Bool × Bool) := gcdBad (rows M) (rows M) (factor bc.1) (factor bc.2) J
  have hG (bc : Bool × Bool) : (G bc).card * J ≤ 4*M^4 := by
    have ht := gcd_tail hJ (fun _ hp => factor_mem hp bc.1)
      (fun d _ => factor_divisor_count M bc.1 d) (fun d _ => factor_divisor_count M bc.2 d)
    exact ht.trans_eq (by ring)
  have hs : gcdBad (rows M) (rows M) rowMod rowMod (J^4) ⊆ univ.biUnion G := by
    intro p hp
    obtain ⟨hpair,h⟩ := mem_filter.mp hp
    obtain ⟨b,c,hbc⟩ := exists_cross (mem_product.mp hpair).1 h
    exact mem_biUnion.mpr ⟨(b,c), mem_univ _, mem_filter.mpr ⟨hpair,hbc⟩⟩
  calc
    _ ≤ (∑ i, (G i).card)*J := Nat.mul_le_mul_right J ((card_le_card hs).trans card_biUnion_le)
    _ = ∑ i, (G i).card*J := sum_mul ..
    _ ≤ ∑ _ : Bool × Bool, 4*M^4 := sum_le_sum fun i _ => hG i
    _ = _ := by simp; ring


section Overlap

variable {ι α : Type*} [DecidableEq α]

private theorem incidence_sum {A : Finset ι} {W : Finset α} {S : ι → Finset α}
    (hS : ∀ i ∈ A, S i ⊆ W) :
    (∑ i ∈ A, (S i).card) = ∑ x ∈ W, (A.filter (x ∈ S ·)).card := by
  calc
    _ = ∑ i ∈ A, ∑ x ∈ W, if x ∈ S i then 1 else 0 := by
      apply sum_congr rfl; intro i hi
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hS i hi)]
    _ = _ := by simp_rw [card_filter]; exact sum_comm

/-- Cauchy on the joint labels themselves. The input mass counts incidences, so
identical sets attached to different rows are NOT deduplicated. -/
theorem overlap_energy {A : Finset ι} {W : Finset α} {S : ι → Finset α}
    (hS : ∀ i ∈ A, S i ⊆ W) :
    (∑ i ∈ A, (S i).card)^2 ≤ W.card * ∑ p ∈ A ×ˢ A, (S p.1 ∩ S p.2).card := by
  classical
  have hT : ∀ p ∈ A ×ˢ A, S p.1 ∩ S p.2 ⊆ W := fun p hp =>
    inter_subset_left.trans (hS p.1 (mem_product.mp hp).1)
  rw [incidence_sum hS, incidence_sum hT]
  refine sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul_left _ (le_of_eq ?_))
  apply sum_congr rfl; intro x _
  rw [pow_two, ← card_product]
  congr 1; ext p; simp [and_assoc, and_left_comm]

/-- Remove any exceptional set `B` of ordered pairs, paying at most `X` common
labels per exceptional pair. The strict budget forces a retained pair above `Y`. -/
theorem select_overlap_of_budget {A : Finset ι} {W : Finset α} {S : ι → Finset α}
    {B : Finset (ι × ι)} {X : ℕ} {Y : ℝ} (hS : ∀ i ∈ A, S i ⊆ W) (hW : W.card ≤ X)
    (hY : 0 ≤ Y) (hbudget : (X:ℝ)*(B.card*X + (A.card:ℝ)^2*Y) <
      (∑ i ∈ A, ((S i).card:ℝ))^2) :
    ∃ i ∈ A, ∃ j ∈ A, (i,j) ∉ B ∧ Y < ((S i ∩ S j).card:ℝ) := by
  classical
  by_contra! hn
  let P := A ×ˢ A
  let w (p : ι × ι) := (S p.1 ∩ S p.2).card
  have he : (∑ i ∈ A, ((S i).card:ℝ))^2 ≤ X * ∑ p ∈ P, (w p:ℝ) := by
    exact_mod_cast (overlap_energy hS).trans (Nat.mul_le_mul_right _ hW)
  have hB : (P.filter (· ∈ B)).card ≤ B.card := card_le_card fun _ hp => (mem_filter.mp hp).2
  have hsum : (∑ p ∈ P, (w p:ℝ)) ≤ B.card*(X:ℝ) + (A.card:ℝ)^2*Y := calc
    _ ≤ ∑ p ∈ P, ((if p ∈ B then (X:ℝ) else 0) + Y) := by
      apply sum_le_sum; intro p hp
      obtain ⟨hi,hj⟩ := mem_product.mp hp
      by_cases hb : p ∈ B
      · simp only [if_pos hb]
        have hw : w p ≤ X := (card_le_card (inter_subset_left.trans (hS p.1 hi))).trans hW
        exact (show (w p:ℝ) ≤ X by exact_mod_cast hw).trans (le_add_of_nonneg_right hY)
      · simpa only [if_neg hb, zero_add] using hn p.1 hi p.2 hj hb
    _ = (P.filter (· ∈ B)).card*(X:ℝ) + (A.card:ℝ)^2*Y := by
      rw [sum_add_distrib, ← sum_filter]; simp [P, pow_two]
    _ ≤ _ := by gcongr
  exact (not_lt_of_ge (he.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg X)))) hbudget

/-- If the total successful incidence mass is at least `η*R*X`, and at most a
quarter of `η² R²` ordered pairs are forbidden, two successful rows outside `B`
share more than `η² X / 2` labels. `R,X` are upper bounds, not conditioning sizes. -/
theorem select_overlap {A : Finset ι} {W : Finset α} {S : ι → Finset α} {B : Finset (ι × ι)}
    {R X : ℕ} {η : ℝ} (hR : 0 < R) (hX : 0 < X) (hη : 0 < η) (hA : A.card ≤ R)
    (hS : ∀ i ∈ A, S i ⊆ W) (hW : W.card ≤ X)
    (hmass : η*R*X ≤ ∑ i ∈ A, ((S i).card:ℝ)) (hbad : (B.card:ℝ) ≤ (η*R)^2/4) :
    ∃ i ∈ A, ∃ j ∈ A, (i,j) ∉ B ∧ η^2*X/2 < ((S i ∩ S j).card:ℝ) := by
  apply select_overlap_of_budget hS hW (by positivity)
  calc
    _ ≤ (X:ℝ)*(((η*R)^2/4)*X + (R:ℝ)^2*(η^2*X/2)) := by gcongr
    _ < (η*R*X)^2 := by nlinarith only [show 0 < (η*R*X)^2 by positivity]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hmass 2

private theorem bad_budget {B J C R : ℕ} {η : ℝ} (hJ : 0 < J) (ht : B*J ≤ C*R^2)
    (hcut : 4*(C:ℝ) ≤ η^2*J) : (B:ℝ) ≤ (η*R)^2/4 := by
  have ht' : (B:ℝ)*J ≤ C*(R:ℝ)^2 := by exact_mod_cast ht
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < J by exact_mod_cast hJ)).mp
  nlinarith only [ht', mul_le_mul_of_nonneg_right hcut (sq_nonneg (R:ℝ))]

/-- A row-wise multiplier costs its product across the two rows, not its square
on each side. This divisibility statement itself requires no positivity. -/
theorem gcd_scaled_dvd (a b r s : ℕ) : (a*r).gcd (b*s) ∣ (a*b) * (r.gcd s) := by
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans ⟨b, by ring⟩)
    ((Nat.gcd_dvd_right ..).trans ⟨a, by ring⟩)

theorem gcd_scaled_le {a b r s J : ℕ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hg : r.gcd s ≤ J) : (a*r).gcd (b*s) ≤ a*b*J :=
  (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos ha hb) (Nat.gcd_pos_of_pos_left _ hr))
    (gcd_scaled_dvd ..)).trans (Nat.mul_le_mul_left _ hg)

/-- Line 66: successful single indices with a large common support and small gcd. -/
theorem select_single {M J X : ℕ} {η : ℝ} {A : Finset ℕ} {W : Finset α} {S : ℕ → Finset α}
    (hM : 0 < M) (hJ : 0 < J) (hX : 0 < X) (hη : 0 < η) (hcut : 4 ≤ η^2*J)
    (hA : A ⊆ Icc 1 M) (hS : ∀ i ∈ A, S i ⊆ W) (hW : W.card ≤ X)
    (hmass : η*M*X ≤ ∑ i ∈ A, ((S i).card:ℝ)) :
    ∃ i ∈ A, ∃ j ∈ A, i.gcd j ≤ J ∧ η^2*X/2 < ((S i ∩ S j).card:ℝ) := by
  have ht := interval_gcd_tail M J hJ
  have hbad := bad_budget (C := 1) hJ (by simpa using ht) (by simpa using hcut)
  obtain ⟨i,hi,j,hj,hn,hw⟩ := select_overlap hM hX hη
    (by simpa [Nat.card_Icc] using card_le_card hA) hS hW hmass hbad
  exact ⟨i,hi,j,hj,le_of_not_gt (fun h => hn (mem_filter.mpr ⟨mem_product.mpr ⟨hA hi,hA hj⟩,h⟩)),hw⟩

theorem gcd_twice_squares (i j : ℕ) : (2*i^2).gcd (2*j^2) = 2*(i.gcd j)^2 := by
  rw [Nat.gcd_mul_left, Nat.pow_gcd_pow]

/-- Line 148: `A` is the set of successful rows; no conditions on failed rows.
The mass is measured on the full `M²` scale. -/
theorem select_rows {M J X : ℕ} {η : ℝ} {A : Finset Row} {W : Finset α} {S : Row → Finset α}
    (hM : 0 < M) (hJ : 0 < J) (hX : 0 < X) (hη : 0 < η) (hcut : 64 ≤ η^2*J)
    (hA : A ⊆ rows M) (hS : ∀ i ∈ A, S i ⊆ W) (hW : W.card ≤ X)
    (hmass : η*(M:ℝ)^2*X ≤ ∑ i ∈ A, ((S i).card:ℝ)) :
    ∃ i ∈ A, ∃ j ∈ A, (rowMod i).gcd (rowMod j) ≤ J^4 ∧
      η^2*X/2 < ((S i ∩ S j).card:ℝ) := by
  have ht := row_gcd_tail M J hJ
  have hbad := bad_budget (R := M^2) (C := 16) (η := η) hJ (by simpa [← pow_mul] using ht)
    (by norm_num; exact hcut)
  obtain ⟨i,hi,j,hj,hn,hw⟩ := select_overlap (pow_pos hM 2) hX hη
    ((card_le_card hA).trans (rows_card_le M)) hS hW (by exact_mod_cast hmass) hbad
  exact ⟨i,hi,j,hj,le_of_not_gt (fun h => hn (mem_filter.mpr ⟨mem_product.mpr ⟨hA hi,hA hj⟩,h⟩)),hw⟩

omit [DecidableEq α] in
/-- Turn a density of successful rows and a per-success support density into the
unnormalized mass premise (`η = δ*σ`). -/
theorem mass_of_rich_rows {A : Finset ι} {S : ι → Finset α} {R X : ℕ} {δ σ : ℝ}
    (hσ : 0 ≤ σ) (hrows : δ*R ≤ A.card) (hrich : ∀ i ∈ A, σ*X ≤ (S i).card) :
    (δ*σ)*R*X ≤ ∑ i ∈ A, ((S i).card:ℝ) := calc
  _ = (δ*R)*(σ*X) := by ring
  _ ≤ (A.card:ℝ)*(σ*X) := mul_le_mul_of_nonneg_right hrows (by positivity)
  _ = ∑ _i ∈ A, σ*X := by simp
  _ ≤ _ := sum_le_sum hrich

/-- A version excluding the draw diagonal as well. It costs at most another
`M⁴/J` ordered draws when `J ≤ M²`; no lower bound on individual moduli is assumed. -/
theorem select_distinct_rows {M J X : ℕ} {η : ℝ} {A : Finset Row} {W : Finset α}
    {S : Row → Finset α} (hM : 0 < M) (hJ : 0 < J) (hJM : J ≤ M^2)
    (hX : 0 < X) (hη : 0 < η) (hcut : 68 ≤ η^2*J) (hA : A ⊆ rows M)
    (hS : ∀ i ∈ A, S i ⊆ W) (hW : W.card ≤ X)
    (hmass : η*(M:ℝ)^2*X ≤ ∑ i ∈ A, ((S i).card:ℝ)) :
    ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ (rowMod i).gcd (rowMod j) ≤ J^4 ∧
      η^2*X/2 < ((S i ∩ S j).card:ℝ) := by
  let B := gcdBad (rows M) (rows M) rowMod rowMod (J^4)
  have ha := (card_le_card hA).trans (rows_card_le M)
  have ht : (B ∪ A.diag).card * J ≤ 17*(M^2)^2 := calc
    _ ≤ (B.card+A.card)*J := Nat.mul_le_mul_right J (by simpa using card_union_le B A.diag)
    _ = B.card*J + A.card*J := add_mul ..
    _ ≤ 16*M^4 + M^2*M^2 := Nat.add_le_add (row_gcd_tail M J hJ) (Nat.mul_le_mul ha hJM)
    _ = _ := by ring
  have hbad := bad_budget (η := η) hJ ht (by norm_num; exact hcut)
  obtain ⟨i,hi,j,hj,hn,hw⟩ := select_overlap (pow_pos hM 2) hX hη ha hS hW
    (by exact_mod_cast hmass) hbad
  refine ⟨i,hi,j,hj,fun he => hn (mem_union_right B (mem_diag.mpr ⟨hi,he⟩)),?_,hw⟩
  exact le_of_not_gt fun h => hn (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hA hi,hA hj⟩,h⟩))

omit [DecidableEq α] in
/-- Projection counts the image of the common labels, never the intersection of
two projected sets. Only a fibre bound on the ambient joint host is used. -/
theorem card_le_lag_count {β : Type*} [DecidableEq β] {W T : Finset α} {lag : α → β} {F : ℕ}
    (hT : T ⊆ W) (hfib : ∀ h ∈ W.image lag, (W.filter (lag · = h)).card ≤ F) :
    T.card ≤ F*(T.image lag).card := by
  apply card_le_mul_card_image
  intro h hh
  exact (card_le_card (filter_subset_filter _ hT)).trans (hfib h (image_subset_image hT hh))

theorem rowMod_pos {M : ℕ} {p : Row} (hp : p ∈ rows M) : 0 < rowMod p := by
  rw [rowMod_factor]
  exact Nat.mul_pos (mem_Icc.mp (factor_mem hp true)).1 (mem_Icc.mp (factor_mem hp false)).1

/-- Ready-to-use joint-host conclusion: distinct successful rows, small gcd for
the actual scaled moduli, and many distinct lags of actual common labels. Take
`t i = Sᵢ*dᵢ` for the row-wise extra multiplier, or `t = 1` for the bare modulus. -/
theorem select_packet_lags {β : Type*} [DecidableEq β] {M J X F Q : ℕ} {η : ℝ}
    {A : Finset Row} {W : Finset α} {S : Row → Finset α} {lag : α → β} {t : Row → ℕ}
    (hM : 0 < M) (hJ : 0 < J) (hJM : J ≤ M^2) (hX : 0 < X) (hη : 0 < η)
    (hcut : 68 ≤ η^2*J) (hA : A ⊆ rows M) (hS : ∀ i ∈ A, S i ⊆ W) (hW : W.card ≤ X)
    (hmass : η*(M:ℝ)^2*X ≤ ∑ i ∈ A, ((S i).card:ℝ))
    (hfib : ∀ h ∈ W.image lag, (W.filter (lag · = h)).card ≤ F)
    (ht : ∀ i ∈ A, 0 < t i ∧ t i ≤ Q) :
    ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ (rowMod i).gcd (rowMod j) ≤ J^4 ∧
      (t i * rowMod i).gcd (t j * rowMod j) ≤ Q^2*J^4 ∧
      η^2*X/2 < ((S i ∩ S j).card:ℝ) ∧ η^2*X/2 < F*(((S i ∩ S j).image lag).card:ℝ) := by
  obtain ⟨i,hi,j,hj,hne,hg,hw⟩ := select_distinct_rows hM hJ hJM hX hη hcut hA hS hW hmass
  have hscale := gcd_scaled_le (ht i hi).1 (ht j hj).1 (rowMod_pos (hA hi)) hg
  have hq : t i*t j ≤ Q^2 := by rw [pow_two]; exact Nat.mul_le_mul (ht i hi).2 (ht j hj).2
  have hlag := card_le_lag_count (T := S i ∩ S j) (inter_subset_left.trans (hS i hi)) hfib
  exact ⟨i,hi,j,hj,hne,hg,hscale.trans (Nat.mul_le_mul_right _ hq),hw,hw.trans_le (by exact_mod_cast hlag)⟩

end Overlap

end Erdos773.PacketRows
