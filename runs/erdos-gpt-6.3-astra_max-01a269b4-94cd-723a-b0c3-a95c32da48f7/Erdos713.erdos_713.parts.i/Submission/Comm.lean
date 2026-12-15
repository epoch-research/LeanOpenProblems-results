import Submission.MixDef

/-!
# From wing disagreement to rounding

Resampling one of the middle letters shows that independent two-letter
products almost commute. To control squares of four-letter products, we
resample only their first pair of letters and cancel the common last pair.
-/

namespace EP713
open Finset
open scoped Classical BigOperators
noncomputable section

namespace CommCalc
open Equiv (Perm)

variable {X I : Type} [Fintype X]

lemma avg_prod {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 z, f z) = (𝔼 a, 𝔼 b, f (a,b)) := by
  simpa only [univ_product_univ] using expect_product univ univ f

lemma hd_symm (a b : Perm X) : hd a b = hd b a :=
  expect_congr rfl fun x _ => Round.err_symm (a x) (b x)

lemma hd_tri (a b c : Perm X) : hd a c ≤ hd a b + hd b c := by
  unfold hd
  rw [← expect_add_distrib]
  exact expect_le_expect fun x _ => Round.err_triangle (a x) (b x) (c x)

lemma hd_left (l a b : Perm X) : hd (l * a) (l * b) = hd a b := by
  simp only [hd, Perm.mul_apply, Equiv.apply_eq_iff_eq]

lemma hd_right (r a b : Perm X) : hd (a * r) (b * r) = hd a b := by
  unfold hd
  exact Fintype.expect_equiv r _ _ fun _ => rfl

lemma transform {a b c d : Perm X} (l r : Perm X)
    (ha : l * a * r = c) (hb : l * b * r = d) : hd a b = hd c d := by
  rw [← ha, ← hb, hd_right, hd_left]

/-- The error in interchanging two factors. -/
def swapCost (a b : Perm X) : ℝ := hd (a * b) (b * a)

/-- The cost of replacing the repeated letter in a wing. -/
def wing (a e t : Perm X) : ℝ := hd (a * t * a) (e * t * e)

/-- Changing the last letter of the middle word compares two conjugates
of `a * e⁻¹` to the same permutation. -/
lemma resample_last (a e t d f : Perm X) :
    swapCost (a * e⁻¹) (d⁻¹ * f) ≤ wing a e (t * d) + wing a e (t * f) := by
  have hw (b : Perm X) : wing a e (t * b) =
      hd (b * (a * e⁻¹) * b⁻¹) ((a * t)⁻¹ * (e * t)) := by
    apply transform (a * t)⁻¹ (e⁻¹ * b⁻¹) <;> group
  have hs : swapCost (a * e⁻¹) (d⁻¹ * f) =
      hd (d * (a * e⁻¹) * d⁻¹) (f * (a * e⁻¹) * f⁻¹) := by
    apply transform d f⁻¹ <;> group
  rw [hs, hw, hw, hd_symm (f * (a * e⁻¹) * f⁻¹)]
  exact hd_tri ..

def pair (H : I → Perm X) (z : I × I) : Perm X := H z.1 * H z.2

variable [Fintype I]

def commErr (H : I → Perm X) : ℝ := 𝔼 i, 𝔼 j, swapCost (H i) (H j)

/-- Expand the five independent indices in multiplication order. -/
lemma diff_expand (H : I → Perm X) : diff H =
    𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, 𝔼 e, wing (H a) (H e) (H b * H c * H d) := by
  let rev : Perm (Five I) :=
    { toFun := fun ⟨a,⟨b,c,d⟩,e⟩ => (a,(d,c,b),e)
      invFun := fun ⟨a,⟨b,c,d⟩,e⟩ => (a,(d,c,b),e)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    diff H = 𝔼 s : Five I, wing (H s.1) (H s.2.2)
        (H s.2.1.1 * H s.2.1.2.1 * H s.2.1.2.2) := by
      unfold diff
      exact Fintype.expect_equiv rev _ _ fun _ => rfl
    _ = _ := by simp only [Five, Three, avg_prod]

lemma diff_outer (H : I → Perm X) : diff H =
    𝔼 a, 𝔼 e, 𝔼 b, 𝔼 c, 𝔼 d, wing (H a) (H e) (H b * H c * H d) := by
  rw [diff_expand]
  refine expect_congr rfl fun a _ => ?_
  simpa only [avg_prod] using expect_comm (univ : Finset (I × I × I)) univ
    (fun t e => wing (H a) (H e) (H t.1 * H t.2.1 * H t.2.2))

variable [Nonempty I]

/-- The inverse symmetry turns the two independent ratios from resampling
into two independent products. -/
lemma pair_comm (H : I → Perm X) (hsym : ∃ e : Perm I, ∀ i, H (e i) = (H i)⁻¹) :
    commErr (pair H) ≤ 2 * diff H := by
  obtain ⟨σ,hσ⟩ := hsym
  calc
    commErr (pair H) = 𝔼 a, 𝔼 e, 𝔼 d, 𝔼 f,
        swapCost (H a * (H e)⁻¹) ((H d)⁻¹ * H f) := by
      simp only [commErr, avg_prod, pair]
      symm
      refine expect_congr rfl fun a _ => Fintype.expect_equiv σ _ _ fun e =>
        Fintype.expect_equiv σ _ _ fun d => ?_
      simp only [hσ]
    _ = 𝔼 a, 𝔼 e, 𝔼 _b : I, 𝔼 _c : I, 𝔼 d, 𝔼 f,
        swapCost (H a * (H e)⁻¹) ((H d)⁻¹ * H f) := by simp only [Fintype.expect_const]
    _ ≤ 𝔼 a, 𝔼 e, 𝔼 b, 𝔼 c, 𝔼 d, 𝔼 f,
        (wing (H a) (H e) (H b * H c * H d) + wing (H a) (H e) (H b * H c * H f)) :=
      expect_le_expect fun a _ => expect_le_expect fun e _ => expect_le_expect fun b _ =>
        expect_le_expect fun c _ => expect_le_expect fun d _ => expect_le_expect fun f _ =>
          resample_last (H a) (H e) (H b * H c) (H d) (H f)
    _ = 2 * diff H := by
      simp only [expect_add_distrib, Fintype.expect_const, diff_outer, two_mul]

lemma swapCost_symm (a b : Perm X) : swapCost a b = swapCost b a := hd_symm ..

lemma swapCost_mul (a b c : Perm X) :
    swapCost (a * b) c ≤ swapCost a c + swapCost b c := by
  calc
    hd (a * b * c) (c * (a * b)) ≤ hd (a * b * c) (a * c * b) +
        hd (a * c * b) (c * (a * b)) := hd_tri ..
    _ = _ := by
      rw [add_comm, ← mul_assoc c a b, hd_right, mul_assoc a b c, mul_assoc a c b, hd_left]
      rfl

lemma swapCost_mul' (a b c : Perm X) :
    swapCost a (b * c) ≤ swapCost a b + swapCost a c := by
  rw [swapCost_symm a (b * c), swapCost_symm a b, swapCost_symm a c]
  exact swapCost_mul ..

/-- It takes four interchanges to commute two products. -/
lemma comm_pair_le (K : I → Perm X) : commErr (pair K) ≤ 4 * commErr K := by
  calc
    commErr (pair K) ≤ 𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d,
        (swapCost (K a) (K c) + swapCost (K a) (K d) +
          (swapCost (K b) (K c) + swapCost (K b) (K d))) := by
      simp only [commErr, avg_prod, pair]
      exact expect_le_expect fun a _ => expect_le_expect fun b _ =>
        expect_le_expect fun c _ => expect_le_expect fun d _ =>
          (swapCost_mul (K a) (K b) (K c * K d)).trans
            (add_le_add (swapCost_mul' ..) (swapCost_mul' ..))
    _ = _ := by
      simp only [commErr, expect_add_distrib, Fintype.expect_const]
      ring

def sqGap (u w : Perm X) : ℝ := hd (u * u) (w * w)

lemma sq_swap (u v : Perm X) :
    hd ((u * v) * (u * v)) (u * u * (v * v)) = swapCost u v := by
  rw [hd_symm]
  apply transform u⁻¹ v⁻¹ <;> group

/-- Compare squares of two words by appending a common factor, and
interchanging the middle two factors once in each square. -/
lemma sq_cancel (u v w : Perm X) :
    sqGap u w ≤ swapCost u v + sqGap (u * v) (w * v) + swapCost w v := by
  calc
    sqGap u w = hd (u * u * (v * v)) (w * w * (v * v)) := (hd_right ..).symm
    _ ≤ hd (u * u * (v * v)) ((u * v) * (u * v)) + sqGap (u * v) (w * v) +
        hd ((w * v) * (w * v)) (w * w * (v * v)) :=
      (hd_tri _ ((w * v) * (w * v)) _).trans (add_le_add (hd_tri ..) le_rfl)
    _ = _ := by rw [hd_symm (u * u * (v * v)), sq_swap, sq_swap]

/-- Change `a` to `e` and then `b` to `f`. In the second step cancel
the shared initial `e` so that `b` and `f` become the repeated letters. -/
lemma sq_resample (a b c d e f : Perm X) :
    sqGap (a * b * (c * d)) (e * f * (c * d)) ≤
      wing a e (b * c * d) + wing b f (c * d * e) := by
  calc
    _ ≤ sqGap (a * b * (c * d)) (e * b * (c * d)) +
        sqGap (e * b * (c * d)) (e * f * (c * d)) := hd_tri ..
    _ = _ := by
      congr 1
      · apply transform 1 (b * c * d)⁻¹ <;> group
      · apply transform e⁻¹ (c * d)⁻¹ <;> group

/-- Mean distance between independent squares. -/
def sqOsc (K : I → Perm X) : ℝ := 𝔼 i, 𝔼 k, sqGap (K i) (K k)

/-- Resampling the first factor and keeping the second factor fixed. -/
def sharedGap (K : I → Perm X) : ℝ :=
  𝔼 i, 𝔼 j, 𝔼 k, sqGap (K i * K j) (K k * K j)

lemma sqOsc_le (K : I → Perm X) : sqOsc K ≤ commErr K + sharedGap K + commErr K := by
  calc
    sqOsc K = 𝔼 i, 𝔼 _j : I, 𝔼 k, sqGap (K i) (K k) := by
      simp only [sqOsc, Fintype.expect_const]
    _ ≤ 𝔼 i, 𝔼 j, 𝔼 k,
        (swapCost (K i) (K j) + sqGap (K i * K j) (K k * K j) + swapCost (K k) (K j)) :=
      expect_le_expect fun i _ => expect_le_expect fun j _ => expect_le_expect fun k _ =>
        sq_cancel (K i) (K j) (K k)
    _ = _ := by
      simp only [commErr, sharedGap, expect_add_distrib, Fintype.expect_const]
      congr 1
      rw [expect_comm]

lemma shared_pair (H : I → Perm X) : sharedGap (pair H) ≤ 2 * diff H := by
  calc
    sharedGap (pair H) ≤ 𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, 𝔼 e, 𝔼 f,
        (wing (H a) (H e) (H b * H c * H d) + wing (H b) (H f) (H c * H d * H e)) := by
      simp only [sharedGap, avg_prod, pair]
      exact expect_le_expect fun a _ => expect_le_expect fun b _ => expect_le_expect fun c _ =>
        expect_le_expect fun d _ => expect_le_expect fun e _ => expect_le_expect fun f _ =>
          sq_resample (H a) (H b) (H c) (H d) (H e) (H f)
    _ = _ := by simp only [diff_expand, two_mul, expect_add_distrib, Fintype.expect_const]

def invErr (K : I → Perm X) : ℝ := 𝔼 i, hd (K i * K i) 1

omit [Fintype X] [Fintype I] [Nonempty I] in
lemma pair_symm (H : I → Perm X) (hsym : ∃ e : Perm I, ∀ i, H (e i) = (H i)⁻¹) :
    ∃ e : Perm (I × I), ∀ i, pair H (e i) = (pair H i)⁻¹ := by
  obtain ⟨σ,hσ⟩ := hsym
  refine ⟨(Equiv.prodComm I I).trans (σ.prodCongr σ), ?_⟩
  rintro ⟨i,j⟩
  change H (σ j) * H (σ i) = (H i * H j)⁻¹
  rw [hσ, hσ, mul_inv_rev]

omit [Nonempty I] in
/-- Replace the second factor by its inverse in the comparison of squares. -/
lemma invErr_pair (K : I → Perm X) (hsym : ∃ e : Perm I, ∀ i, K (e i) = (K i)⁻¹) :
    invErr (pair K) ≤ commErr K + sqOsc K := by
  have inv_gap (u v : Perm X) : hd (u * u * (v * v)) 1 = sqGap u v⁻¹ := by
    apply transform 1 (v * v)⁻¹ <;> group
  obtain ⟨σ,hσ⟩ := hsym
  calc
    invErr (pair K) ≤ 𝔼 i, 𝔼 j, (swapCost (K i) (K j) + sqGap (K i) (K j)⁻¹) := by
      simp only [invErr, avg_prod, pair]
      refine expect_le_expect fun i _ => expect_le_expect fun j _ => ?_
      rw [← sq_swap, ← inv_gap]
      exact hd_tri ..
    _ = _ := by
      simp only [commErr, sqOsc, expect_add_distrib]
      congr 1
      refine expect_congr rfl fun i _ => Fintype.expect_equiv σ _ _ fun j => ?_
      rw [hσ]

lemma four_estimates (H : I → Perm X) (hsym : ∃ e : Perm I, ∀ i, H (e i) = (H i)⁻¹) :
    commErr (pair (pair H)) ≤ 8 * diff H ∧ invErr (pair (pair H)) ≤ 8 * diff H := by
  have hc := pair_comm H hsym
  constructor
  · linarith only [hc, comm_pair_le (pair H)]
  · linarith only [hc, shared_pair H, sqOsc_le (pair H), invErr_pair (pair H) (pair_symm H hsym)]

/-- Condition on the left factor and absorb it into the test function.
The uniform output average is unchanged. -/
lemma mix_pair {K : I → Perm X} {δ : ℝ} (hm : Mix K δ) : Mix (pair K) δ := by
  intro f h₀ h₁
  rw [avg_prod]
  refine expect_le univ_nonempty fun a _ => ?_
  have h := hm (fun x y => f x (K a y)) (fun _ _ => h₀ _ _) (fun _ _ => h₁ _ _)
  have he : (𝔼 x, 𝔼 y, f x (K a y)) = (𝔼 x, 𝔼 y, f x y) :=
    expect_congr rfl fun _ _ => Fintype.expect_equiv (K a) _ _ fun _ => rfl
  rw [he] at h
  exact h

/-- Test mixing on the complement of a worst set for each input point.
The mean of the maximal deficit plus the pointwise commutation error
is small, so there is a base point with both errors small. -/
lemma choose_base [Nonempty X] {K : I → Perm X} {δ : ℝ} (hm : Mix K δ)
    (ht : δ + commErr K ≤ 1/10^24) :
    ∃ o, Round.Mix K o ∧ (𝔼 i, Round.baseErr K (K i) o) ≤ 1/10^24 := by
  let p (s : Finset X) (y : X) : ℝ := if y ∈ s then 1 else 0
  let deficit (x : X) (s : Finset X) := (𝔼 y, p s y) - (𝔼 i, p s (K i x))
  have ex (x : X) : ∃ s : Finset X, ∀ t, deficit x t ≤ deficit x s := by
    obtain ⟨s, _, hs⟩ := exists_max_image univ (deficit x) univ_nonempty
    exact ⟨s, fun t => hs t (mem_univ _)⟩
  choose S hS using ex
  have hpos (x : X) : 0 ≤ deficit x (S x) := by
    simpa [deficit, p] using hS x ∅
  have hmix : (𝔼 x, deficit x (S x)) ≤ δ := by
    have h := hm (fun x y => 1 - p (S x) y)
      (by intro x y; unfold p; split <;> norm_num)
      (by intro x y; unfold p; split <;> norm_num)
    rw [expect_comm] at h
    simp only [expect_sub_distrib, Fintype.expect_const] at h
    unfold deficit
    rw [expect_sub_distrib]
    linarith only [h]
  let C (x : X) := 𝔼 i, Round.baseErr K (K i) x
  have hC : (𝔼 x, C x) = commErr K := by
    unfold C commErr
    rw [expect_comm]
    refine expect_congr rfl fun i _ => ?_
    unfold Round.baseErr
    rw [expect_comm]
    rfl
  have hsum : (𝔼 x, (deficit x (S x) + C x)) ≤ 1/10^24 := by
    rw [expect_add_distrib, hC]
    exact (add_le_add hmix le_rfl).trans ht
  obtain ⟨o, _, ho⟩ := exists_le_of_expect_le univ_nonempty hsum
  refine ⟨o, ?_, (le_add_of_nonneg_left (hpos o)).trans ho⟩
  intro s
  have hn : 0 ≤ C o := expect_nonneg fun i _ => Round.baseErr_nonneg _ _
  have h := (hS o s).trans ((le_add_of_nonneg_right hn).trans ho)
  have hp : (𝔼 y, p s y) = (s.card : ℝ) / Fintype.card X := by
    unfold p
    rw [Fintype.expect_eq_sum_div_card, sum_boole, filter_mem_eq_inter, univ_inter]
  unfold deficit at h
  rw [hp] at h
  exact sub_le_iff_le_add'.mp h

end CommCalc

variable {X I : Type} [Fintype X] [Nonempty X] [Fintype I] [Nonempty I]

open CommCalc in
theorem comm_round (H : I → Equiv.Perm X) (hm : Mix H (1/10^40))
    (hsym : ∃ e : Equiv.Perm I, ∀ i, H (e i) = (H i)⁻¹)
    (hdiff : diff H ≤ 1/10^40) :
    ∃ r : ℕ, 10 * 2^r ≥ 9 * Fintype.card X ∧ 10 * 2^r ≤ 11 * Fintype.card X := by
  obtain ⟨hc, hi⟩ := four_estimates H hsym
  have hs : 8 * diff H ≤ 8 * (1/10^40) := mul_le_mul_of_nonneg_left hdiff (by norm_num)
  obtain ⟨o, hmix, hbase⟩ := choose_base (mix_pair (mix_pair hm))
    ((add_le_add le_rfl (hc.trans hs)).trans (by norm_num))
  have small : 8 * diff H ≤ 1/10^24 := hs.trans (by norm_num)
  exact round_perm (pair (pair H)) o hmix hbase (hc.trans small) (hi.trans small)

end
end EP713
