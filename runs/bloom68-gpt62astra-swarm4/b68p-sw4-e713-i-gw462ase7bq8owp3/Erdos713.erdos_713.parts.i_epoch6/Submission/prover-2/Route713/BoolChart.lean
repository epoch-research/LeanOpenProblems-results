import Mathlib

/-! # Intercalate rigidity for partial Latin squares
The three sorts have been independently identified with the same finite nonempty type.
No extension to a complete Latin square is assumed. All means are uniform finite means.
This file concerns a *single chart*, not a forbidden-graph theorem.

Main API: `order_of_properCount` (ordered successful triples, normalized by m³),
`order_of_near_max` (true maximum m²(m−1)), `PartialLatin.order_of_unorderedCount`
(ordinary intercalates, true maximum m²(m−1)/4), and `PartialLatin.exact_of_properCount`.
For 0 ≤ η ≤ 10⁻⁹ the relative order error is at most 14 η^(1/3).

Proof outline. Normalize completed rows at one reference row. The quotient-involution
tests give commutation in mean Hamming distance. Couple the product index at anchor x
by conjugating the first row by the completed column bijection k_x. For each a choose
a good anchor; this produces a *permutation* p_a of row indices witnessing approximate
left multiplication. Mean-error witnesses compose and invert. With t³=η, retain indices
with translation error ≤t² and small involution/mismatch errors. For words of length ≤4
one uniform input test gives a nearby quotient of good rows. For two such quotients of
length two, a test input bounds the sum of both translation and both column-mismatch
errors; distance <1/2 forces the two matched labels at this input to agree. This gives
a sharp gap. A separated net of the quotients therefore has an exactly associative group
law, with more than three quarters of its elements self-inverse. Its order is a power
of two. All averaging, rounding, finite group theory and counting conventions are proved
here or imported from Mathlib; in particular this does not invoke exact small doubling.

-/
noncomputable section
open Finset Equiv Function
open scoped BigOperators Classical
namespace BoolChart713
section

abbrev av {X : Type*} [Fintype X] (f : X → ℝ) : ℝ := 𝔼 i, f i

def bit (p : Prop) : ℝ := if p then 1 else 0
@[simp] theorem bit_true : bit True = 1 := by simp [bit]
@[simp] theorem bit_false : bit False = 0 := by simp [bit]
lemma bit_nonneg (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> norm_num
lemma bit_le_one (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> norm_num
lemma bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases ht : p <;> simp_all [bit]
  split <;> norm_num
@[simp] lemma bit_not (p : Prop) : bit (¬ p) = 1 - bit p := by by_cases h : p <;> simp [bit, h]
lemma bit_err {p q : Prop} {r : ℝ} (hr : 0 ≤ r) (h : ¬ q → bit p ≤ r) :
    bit p ≤ bit q + r := by
  by_cases hq : q
  · simpa [bit, hq] using (bit_le_one p).trans (show 1 ≤ 1 + r by linarith)
  · simpa [bit, hq] using h hq

section Means
variable {X Y : Type*} [Fintype X] [Fintype Y]
lemma av_mono {f g : X → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g := expect_le_expect fun i _ => h i
lemma av_congr {f g : X → ℝ} (h : ∀ i, f i = g i) : av f = av g := congrArg av (funext h)
lemma av_nonneg {f : X → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ av f := expect_nonneg fun i _ => h i
@[simp] lemma av_const [Nonempty X] (r : ℝ) : av (fun _ : X => r) = r := Fintype.expect_const r
lemma av_add (f g : X → ℝ) : av (fun x => f x + g x) = av f + av g := expect_add_distrib ..
lemma av_sub (f g : X → ℝ) : av (fun x => f x - g x) = av f - av g := expect_sub_distrib ..
lemma av_smul (a : ℝ) (f : X → ℝ) : av (fun x => a * f x) = a * av f := (mul_expect ..).symm
lemma av_swap (f : X → Y → ℝ) : av (fun i => av (f i)) = av (fun j => av (fun i => f i j)) :=
  expect_comm ..
lemma av_perm (s : Perm X) (f : X → ℝ) : av (fun i => f (s i)) = av f :=
  Fintype.expect_equiv s _ _ (fun _ => rfl)
lemma pick_av [Nonempty X] (f : X → ℝ) : ∃ i, f i ≤ av f := by
  obtain ⟨i, _, hi⟩ := exists_le_of_expect_le (s := (univ : Finset X)) univ_nonempty (f := f) le_rfl
  exact ⟨i, hi⟩
lemma av_bit (p : X → Prop) : av (fun x => bit (p x)) = (#(univ.filter p) : ℝ) / Fintype.card X := by
  rw [av, expect_eq_sum_div_card]; simp [bit, sum_boole]
lemma markov {f : X → ℝ} {t : ℝ} (ht : 0 < t) (hf : ∀ x, 0 ≤ f x) :
    av (fun x => bit (t < f x)) ≤ av f / t := by
  rw [le_div_iff₀ ht, mul_comm, ← av_smul]
  apply av_mono; intro x; by_cases h : t < f x
  · simpa [bit,h] using h.le
  · simpa [bit,h] using hf x
end Means

variable {X : Type*} [Fintype X]

/-- Normalized Hamming distance of two column permutations. -/
def hd (u v : Perm X) := av fun x => bit (u x ≠ v x)
lemma hd_nonneg (u v : Perm X) : 0 ≤ hd u v := av_nonneg fun _ => bit_nonneg _
lemma hd_comm (u v : Perm X) : hd u v = hd v u := av_congr fun _ => by rw [ne_comm]
@[simp] lemma hd_self (u : Perm X) : hd u u = 0 := by simp [hd, av]
lemma hd_tri (u v w : Perm X) : hd u w ≤ hd u v + hd v w := by
  rw [hd, hd, hd, ← av_add]; apply av_mono; intro x
  apply bit_err (bit_nonneg _); intro h; rw [not_not.mp h]
@[simp] lemma hd_left (u v w : Perm X) : hd (u*v) (u*w) = hd v w := by simp [hd]
@[simp] lemma hd_right (u v w : Perm X) : hd (u*w) (v*w) = hd u v := by
  exact av_perm w (fun x => bit (u x ≠ v x))
lemma hd_prod (u v w z : Perm X) : hd (u*v) (w*z) ≤ hd u w + hd v z := by
  simpa using hd_tri (u*v) (w*v) (w*z)
lemma hd_toInv (u : Perm X) : hd u u⁻¹ = hd (u*u) 1 := by simpa using (hd_right u u⁻¹ u).symm
lemma hd_commutator_bound (u v : Perm X) :
    hd (v*u) (u*v) ≤ hd (v*v) 1 + hd ((v⁻¹*u)*(v⁻¹*u)) 1 + hd (u*u) 1 := by
  have h := hd_tri (v*u) (v⁻¹*u) (u*v)
  have k := hd_tri (v⁻¹*u) (v⁻¹*u)⁻¹ (u*v)
  rw [hd_right, hd_toInv] at h
  rw [hd_toInv, mul_inv_rev, inv_inv, hd_right, hd_comm u⁻¹ u, hd_toInv] at k
  linarith

/-- A partial Latin square: independent partial injections in every row and column. -/
structure PartialLatin (X : Type*) where
  cell : X → X → Option X
  row : ∀ {a x y z}, cell a x = some z → cell a y = some z → x = y
  col : ∀ {a b x z}, cell a x = some z → cell b x = some z → a = b

namespace PartialLatin
variable (L : PartialLatin X)
/-- Includes the trivial rectangle `a=b, y=x` at a filled cell. -/
def Rect (a b x : X) : Prop := ∃ y s t,
  L.cell a x = some s ∧ L.cell b y = some s ∧ L.cell b x = some t ∧ L.cell a y = some t
/-- Ordered proper intercalate with initial column `x`; for `a≠b`, `y≠x` follows by Latin-ness. -/
def Proper (a b x : X) : Prop := a ≠ b ∧ L.Rect a b x
/-- Weak failure fraction (diagonal triples are failures only at holes). -/
def defect : ℝ := av fun b => av fun a => av fun x => bit (¬ L.Rect a b x)

private lemma complete_injection (f : X → Option X)
    (h : ∀ {x y z}, f x = some z → f y = some z → x = y) :
    ∃ e : Perm X, ∀ x z, f x = some z → e x = z := by
  let D := {x // ∃ z, f x = some z}
  let out (x : D) := x.2.choose
  have ho (x : D) : f x.val = some (out x) := x.2.choose_spec
  obtain ⟨e, he⟩ := Perm.exists_extending_pair (fun x : D => x.val) out Subtype.val_injective
    (fun x y hxy => Subtype.ext (h (ho x) ((ho y).trans (congrArg some hxy.symm))))
  refine ⟨e, fun x z hx => ?_⟩
  let d : D := ⟨x, z, hx⟩
  exact (he d).trans (Option.some.inj ((ho d).symm.trans hx))

/-- Simultaneous rowwise and columnwise completions; these need not agree at any holes. -/
theorem completions : ∃ f k : X → Perm X, ∀ a x z, L.cell a x = some z → f a x = z ∧ k x a = z := by
  choose f hf using fun a => complete_injection (L.cell a) L.row
  choose k hk using fun x => complete_injection (fun a => L.cell a x) L.col
  exact ⟨f, k, fun a x z h => ⟨hf a x z h, hk x a z h⟩⟩
end PartialLatin

/-- The mismatch per row between arbitrary row and column completions. -/
def mismatch (g k : X → Perm X) (a : X) := av fun x => bit (g a x ≠ k x a)

/-- From intercalates to near-involutions and pairwise commutation in mean Hamming distance. -/
theorem normalizedRows [Nonempty X] (L : PartialLatin X) {η : ℝ} (hη : L.defect ≤ η) :
    ∃ g k : X → Perm X,
      av (mismatch g k) ≤ η ∧ av (fun a => hd (g a * g a) 1) ≤ η ∧
      av (fun a => av fun b => hd (g a * g b) (g b * g a)) ≤ 3 * η := by
  obtain ⟨f, l, hfl⟩ := L.completions
  let D (b a : X) := hd ((f b)⁻¹ * f a * ((f b)⁻¹ * f a)) 1
  have hD : av (fun b => av (D b)) ≤ η := by
    refine le_trans (av_mono fun b => av_mono fun a => av_mono fun x => ?_) hη
    apply bit_mono; contrapose; intro hr
    obtain ⟨y,s,t,h₁,h₂,h₃,h₄⟩ := hr
    have h₅ : (f b)⁻¹ (f a x) = y := by rw [(hfl _ _ _ h₁).1, ← (hfl _ _ _ h₂).1]; simp
    have h₆ : (f b)⁻¹ (f a y) = x := by rw [(hfl _ _ _ h₄).1, ← (hfl _ _ _ h₃).1]; simp
    simp [Perm.mul_apply, h₅, h₆]
  obtain ⟨r, hr⟩ := pick_av (fun b => av (D b))
  let g (a : X) := (f r)⁻¹ * f a
  let k (x : X) := (f r)⁻¹ * l x
  have hi : av (fun a => hd (g a * g a) 1) ≤ η := hr.trans hD
  refine ⟨g, k, ?_, hi, ?_⟩
  · have hh : av (mismatch g k) ≤ L.defect := by
      calc av (mismatch g k) = av (fun _ : X => av (mismatch g k)) := (av_const _).symm
        _ ≤ _ := av_mono fun b => av_mono fun a => av_mono fun x => bit_mono (by
          intro h ⟨y,s,t,h₁,_,_,_⟩
          exact h (by simp [g,k,(hfl _ _ _ h₁).1,(hfl _ _ _ h₁).2]))
    exact hh.trans hη
  · have hh (a b : X) : hd (g a * g b) (g b * g a) ≤ hd (g a * g a) 1 + D a b + hd (g b * g b) 1 := by
      simpa [g,D,mul_assoc] using hd_commutator_bound (g b) (g a)
    refine (av_mono fun a => av_mono fun b => hh a b).trans ?_
    simp only [av_add, av_const]; linarith
end

section
variable {X : Type*} [Fintype X] [Nonempty X]

/-- Averaging closure. `g` completes the rows, `k` completes the column evaluations. For each
row, the partner index on the right can be chosen as a *permutation* of the second row index.
No independence between the resulting index and all the other indices is postulated. -/
theorem translationWitness (g k : X → Perm X) {h d : ℝ}
    (hk : av (mismatch g k) ≤ h)
    (hg : av (fun a => av fun b => hd (g a * g b) (g b * g a)) ≤ d) :
    ∃ p : X → Perm X, av (fun a => av fun b => hd (g a * g b) (g (p a b))) ≤ 3*d+3*h := by
  let q (a x : X) : Perm X := (k x)⁻¹ * g a * k x
  have hq (a x b : X) : k x (q a x b) = g a (k x b) := by simp [q]
  let B (a x : X) := bit (g a x ≠ k x a)
  let C (a b x : X) := bit (g a (g b x) ≠ g b (g a x))
  have hb : av (fun x => av fun a => B a x) ≤ h := (av_swap (fun x a => B a x)).le.trans hk
  have hc : av (fun x => av fun a => av fun b => C a b x) ≤ d := by
    rw [av_swap (fun x a => av fun b => C a b x)]
    simp_rw [av_swap (fun (x b : X) => C _ b x)]; exact hg
  have point (a x b j : X) :
      bit ((g a * g b) (k x j) ≠ g (q a x b) (k x j)) ≤
      B j x + (C b j x + (C a j (g b x) + (B b x + (B (q a x b) x + C (q a x b) j x)))) := by
    dsimp only [B,C,Perm.mul_apply]
    apply bit_err (by repeat' first | apply add_nonneg | exact bit_nonneg _); intro hj
    apply bit_err (by repeat' first | apply add_nonneg | exact bit_nonneg _); intro hbj
    apply bit_err (by repeat' first | apply add_nonneg | exact bit_nonneg _); intro haj
    apply bit_err (by repeat' first | apply add_nonneg | exact bit_nonneg _); intro hb'
    apply bit_err (bit_nonneg _); intro hc'
    apply bit_mono; contrapose; intro hcj
    rw [← not_not.mp hj, not_not.mp hbj, not_not.mp haj, not_not.mp hb', ← hq, ← not_not.mp hc', hcj]
  have dlem (a x b : X) : hd (g a*g b) (g (q a x b)) ≤
      av (fun j => B j x + (C b j x + (C a j (g b x) + (B b x + (B (q a x b) x + C (q a x b) j x))))) := by
    exact ((av_perm (k x) (fun y => bit ((g a * g b) y ≠ g (q a x b) y))).symm.le).trans (av_mono (point a x b))
  have reB (a x : X) : av (fun b => B (q a x b) x) = av (fun b => B b x) := av_perm (q a x) (fun b => B b x)
  have reC (a x : X) : av (fun b => av fun j => C (q a x b) j x) = av (fun b => av fun j => C b j x) :=
    av_perm (q a x) (fun b => av fun j => C b j x)
  have rt (a : X) : av (fun x => av fun b => av fun j => C a j (g b x)) = av (fun j => av fun x => C a j x) := by
    rw [av_swap (fun x b => av fun j => C a j (g b x))]
    simp_rw [av_swap (fun x j => C a j (g _ x)), av_perm _ (C a _), av_const]
  let cost (a x : X) := av fun b => hd (g a*g b) (g (q a x b))
  choose x hx using fun a => pick_av (cost a)
  refine ⟨fun a => q a (x a), (av_mono hx).trans ?_⟩
  refine (av_mono fun a => av_mono fun y => av_mono fun b => dlem a y b).trans ?_
  simp only [av_add, av_const, reB, reC, rt]
  change (av fun a => av fun b => av fun x => C a b x) ≤ d at hg
  linarith only [hb,hc,hg]

/-- Approximate-group input derived solely from a high density of intercalates. -/
theorem translationData (L : PartialLatin X) {η : ℝ} (hη : L.defect ≤ η) :
    ∃ g k p : X → Perm X, av (mismatch g k) ≤ η ∧
      av (fun a => hd (g a * g a) 1) ≤ η ∧
      av (fun a => av fun b => hd (g a * g b) (g (p a b))) ≤ 12 * η := by
  obtain ⟨g,k,hk,hi,hc⟩ := normalizedRows L hη
  obtain ⟨p,hp⟩ := translationWitness g k hk hc
  exact ⟨g,k,p,hk,hi,by linarith⟩
end

section
variable {X : Type*} [Fintype X] [Nonempty X]

omit [Nonempty X] in
lemma zero_of_av_nonpos {f : X → ℝ} (hf : ∀ i, 0 ≤ f i) (h : av f ≤ 0) (i : X) : f i = 0 :=
  ((expect_eq_zero_iff_of_nonneg (s := univ) (fun j _ => hf j)).mp (le_antisymm h (av_nonneg hf))) i (mem_univ _)
omit [Nonempty X] in
lemma eq_of_hd_zero {u v : Perm X} (h : hd u v = 0) : u = v := by
  ext x; have hh := zero_of_av_nonpos (f := fun x => bit (u x ≠ v x)) (fun _ => bit_nonneg _) h.le x
  by_contra hn; simp [bit,hn] at hh

/-- At exact saturation (allowing filled diagonal triples) the normalized rows themselves
form the group; no abstract stability theorem or limiting argument is required. -/
theorem exact_group (L : PartialLatin X) (h : L.defect = 0) :
    ∃ H : Subgroup (Perm X), Nonempty (X ≃ H) ∧ (∀ u : H, u*u=1) := by
  obtain ⟨g,k,p,hk,hi,hp⟩ := translationData L h.le
  have hi' (a : X) : g a * g a = 1 := eq_of_hd_zero (zero_of_av_nonpos (fun _ => hd_nonneg _ _) hi a)
  have hp' (a b : X) : g a * g b = g (p a b) := by
    have hh := zero_of_av_nonpos (fun i => av_nonneg (fun j => hd_nonneg (g i * g j) (g (p i j))))
      (by simpa using hp) a
    exact eq_of_hd_zero (zero_of_av_nonpos (fun _ => hd_nonneg _ _) hh.le b)
  let x : X := Classical.arbitrary X
  have table (a : X) : g a x = k x a := by
    have hh := zero_of_av_nonpos (f := mismatch g k) (fun _ => av_nonneg (fun _ => bit_nonneg _)) hk a
    have hhh := zero_of_av_nonpos (f := fun x => bit (g a x ≠ k x a)) (fun _ => bit_nonneg _) hh.le x
    by_contra hn; simp [bit,hn] at hhh
  have hj : Injective g := fun a b hab => (k x).injective ((table a).symm.trans ((congrArg (· x) hab).trans (table b)))
  let H : Subgroup (Perm X) := {
    carrier := Set.range g
    one_mem' := ⟨p x x,(hp' x x).symm.trans (hi' x)⟩
    mul_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨p a b,(hp' a b).symm⟩
    inv_mem' := by rintro _ ⟨a,rfl⟩; exact ⟨a,(inv_eq_of_mul_eq_one_right (hi' a)).symm⟩ }
  refine ⟨H, ⟨Equiv.ofInjective g hj⟩, ?_⟩
  rintro ⟨_,a,rfl⟩; exact Subtype.ext (hi' a)

lemma pow_two_order {G : Type*} [Group G] [Fintype G] (h : ∀ a : G, a*a = 1) :
    ∃ r : ℕ, Fintype.card G = 2^r := by
  have hg : IsPGroup 2 G := fun a => ⟨1,by simpa [pow_two] using h a⟩
  simpa [Nat.card_eq_fintype_card] using hg.exists_card_eq

/-- Meaningful eta=0 version: all weak rectangles succeed. -/
theorem exact_order (L : PartialLatin X) (h : L.defect = 0) : ∃ r : ℕ, Fintype.card X = 2^r := by
  obtain ⟨H,⟨e⟩,hi⟩ := exact_group L h
  simpa [Fintype.card_congr e] using pow_two_order hi

namespace PartialLatin
variable (L : PartialLatin X)
/-- Actual count of successful ordered proper triples (four per unordered intercalate). -/
def properCount := #(univ.filter fun z : X × X × X => L.Proper z.2.1 z.1 z.2.2)
private def admissibleCount (X : Type*) [Fintype X] := #(univ.filter fun z : X × X × X => z.2.1 ≠ z.1)
omit [Nonempty X] in
private lemma admissibleCount_eq : admissibleCount X = Fintype.card X ^ 2 * (Fintype.card X - 1) := by
  rw [admissibleCount,card_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  change (∑ b : X, ∑ a : X, ∑ _ : X, if a ≠ b then (1:ℕ) else 0) = _
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_ite, mul_one, mul_zero]
  have h (b : X) : (∑ a : X, if a ≠ b then Fintype.card X else 0) = (Fintype.card X - 1) * Fintype.card X := by
    classical
    rw [← sum_filter]; simp [filter_ne', card_erase_of_mem]
  change (∑ b : X, ∑ a : X, if a ≠ b then Fintype.card X else 0) = _
  simp only [h, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]; ring

omit [Nonempty X] in
theorem properCount_le : L.properCount ≤ Fintype.card X ^ 2 * (Fintype.card X - 1) := by
  rw [← admissibleCount_eq (X := X)]; apply card_le_card
  exact monotone_filter_right _ fun _ _ hh => hh.1

/-- Exact maximum in the *proper* counting convention. Covers even the singleton case
with an empty cell, whose order is still a power of two. -/
theorem exact_of_properCount (h : Fintype.card X^2*(Fintype.card X-1) ≤ L.properCount) :
    ∃ r : ℕ, Fintype.card X = 2^r := by
  rcases subsingleton_or_nontrivial X with hs|hn
  · exact ⟨0, (Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary X, fun _ => hs.elim _ _⟩).trans (pow_zero 2).symm⟩
  have heq : (univ.filter fun z : X × X × X => L.Proper z.2.1 z.1 z.2.2) =
      univ.filter (fun z : X × X × X => z.2.1 ≠ z.1) :=
    eq_of_subset_of_card_le (monotone_filter_right _ (fun _ _ hh => hh.1)) ((admissibleCount_eq (X := X)).le.trans h)
  have hr (a b x : X) (hab : a ≠ b) : L.Rect a b x := by
    have hh : (b,a,x) ∈ univ.filter fun z : X × X × X => L.Proper z.2.1 z.1 z.2.2 := by rw [heq]; simpa
    exact (mem_filter.mp hh).2.2
  have hall (a b x : X) : L.Rect a b x := by
    rcases eq_or_ne a b with rfl|hab
    · obtain ⟨c,hc⟩ := exists_ne a
      obtain ⟨_,s,_,hs,_,_,_⟩ := hr a c x hc.symm
      exact ⟨x,s,s,hs,hs,hs,hs⟩
    · exact hr a b x hab
  exact exact_order L (by simp [defect, hall])
end PartialLatin
end

section

/-- If over three quarters of a finite group square to the identity, all elements do. -/
theorem all_involutive_of_bad_lt_quarter {G : Type*} [Group G] [Fintype G]
    (hp : av (fun x : G => bit (x*x ≠ 1)) < 1 / 4) : ∀ x : G, x*x=1 := by
  let B (x : G) := bit (x*x ≠ 1)
  have four (p q r s : Perm G) : ∃ x : G,
      p x * p x = 1 ∧ q x * q x = 1 ∧ r x * r x = 1 ∧ s x * s x = 1 := by
    obtain ⟨x,hx⟩ := pick_av (fun x => B (p x) + B (q x) + B (r x) + B (s x))
    simp only [av_add,av_perm _ B] at hx
    change av B < 1 / 4 at hp
    have hlt : B (p x)+B (q x)+B (r x)+B (s x) < 1 := by linarith
    have z (u : G) (hu : B u < 1) : u*u=1 := by by_contra h; simp [B,bit,h] at hu
    have nn (u : G) : 0 ≤ B u := bit_nonneg _
    exact ⟨x, z _ (by linarith [nn (q x), nn (r x), nn (s x)]),
      z _ (by linarith [nn (p x), nn (r x), nn (s x)]),
      z _ (by linarith [nn (p x), nn (q x), nn (s x)]),
      z _ (by linarith [nn (p x), nn (q x), nn (r x)])⟩
  have comm (i u : G) (hi : i*i=1) (hu : u*u=1) (h : i*u*(i*u)=1) : i*u=u*i := by
    simpa [inv_eq_of_mul_eq_one_right hi, inv_eq_of_mul_eq_one_right hu] using (inv_eq_of_mul_eq_one_right h).symm
  have central (i : G) (hi : i*i=1) (a : G) : i*a=a*i := by
    obtain ⟨x,hx,hix,hxa,hixa⟩ := four 1 (Equiv.mulLeft i) (Equiv.mulRight a) (Equiv.mulLeft i * Equiv.mulRight a)
    have hix' := comm i x hi hx hix
    have hixa' := comm i (x*a) hi hxa hixa
    apply mul_left_cancel (a := x); calc
      x*(i*a) = (i*x)*a := by rw [← mul_assoc,hix']
      _ = x*a*i := (mul_assoc ..).trans hixa'
      _ = x*(a*i) := mul_assoc ..
  intro a
  obtain ⟨x,hx,hxa,-,-⟩ := four 1 (Equiv.mulRight a) 1 1
  change x*x=1 at hx; change x*a*(x*a)=1 at hxa
  calc a*a = (x*x)*(a*a) := by rw [hx,one_mul]
       _ = x*((x*a)*a) := by simp [mul_assoc]
       _ = x*((a*x)*a) := by rw [central x hx a]
       _ = x*a*(x*a) := by simp [mul_assoc]
       _ = 1 := hxa

variable {X : Type*} [Fintype X]
lemma hd_path (u v w z : Perm X) : hd u z ≤ hd u v + hd v w + hd w z :=
  (hd_tri u w z).trans (add_le_add (hd_tri u v w) le_rfl)

/-- Finite rigid rounding: a separated Hamming net with a sufficiently accurate multiplication
and inversion table becomes an actual group. A large family of near-involutions then determines
its order. All errors here are normalized Hamming errors, not exact product-set cardinalities. -/
theorem roundedPower (Q : Finset (Perm X)) {t : ℝ} (_ht : 0 ≤ t) (ht' : t ≤ 1/1000)
    (hone : 1 ∈ Q) (hsep : ∀ a b : Q, hd a.val b.val < 1/2 → a = b)
    (hm : ∀ a b : Q, ∃ z : Q, hd z.val (a.val * b.val) ≤ 2*t)
    (hi : ∀ a : Q, ∃ z : Q, hd z.val a.val⁻¹ ≤ 2*t)
    (hp : av (fun a : Q => bit (5*t < hd (a.val*a.val) 1)) < 1/4) :
    ∃ r : ℕ, Q.card = 2^r := by
  choose m hm' using hm; choose i hi' using hi
  let _ : Mul Q := ⟨m⟩; let _ : Inv Q := ⟨i⟩; let _ : One Q := ⟨⟨1,hone⟩⟩
  have a_assoc (a b c : Q) : a*b*c = a*(b*c) := by
    apply hsep
    let w : Perm X := a.val*b.val*c.val
    have h₁ : hd (a*b*c).val w ≤ 4*t := by
      have h := hd_tri (m (m a b) c).val ((m a b).val*c.val) w
      dsimp [w] at h; rw [hd_right] at h
      change hd (m (m a b) c).val (a.val*b.val*c.val) ≤ 4*t
      linarith only [h,hm' (m a b) c,hm' a b]
    have h₂ : hd (a*(b*c)).val w ≤ 4*t := by
      have h := hd_tri (m a (m b c)).val (a.val*(m b c).val) w
      dsimp [w] at h; rw [mul_assoc,hd_left] at h
      change hd (m a (m b c)).val (a.val*b.val*c.val) ≤ 4*t
      rw [mul_assoc]
      linarith only [h,hm' a (m b c),hm' b c]
    exact (hd_tri _ w _).trans_lt (by rw [hd_comm w]; linarith only [h₁,h₂,ht'])
  have a_one (a : Q) : 1*a = a := by
    apply hsep; have h := hm' (1:Q) a
    change hd (m 1 a).val (1*a.val) ≤ 2*t at h; rw [one_mul] at h
    exact h.trans_lt (by linarith)
  have a_inv (a : Q) : a⁻¹*a=1 := by
    apply hsep; have h := hd_tri (m (i a) a).val ((i a).val*a.val) (a.val⁻¹*a.val)
    rw [hd_right,inv_mul_cancel] at h
    change hd (m (i a) a).val 1 < 1 / 2
    linarith only [h,hm' (i a) a,hi' a,ht']
  let _ : Group Q := Group.ofLeftAxioms a_assoc a_one a_inv
  have hbad : av (fun a : Q => bit (a*a ≠ 1)) < 1/4 := by
    refine lt_of_le_of_lt (av_mono fun a => bit_mono ?_) hp
    contrapose; intro h; apply hsep
    change hd (m a a).val 1 < 1/2
    linarith only [hd_tri (m a a).val (a.val*a.val) 1,hm' a a,h,ht']
  simpa using pow_two_order (all_involutive_of_bad_lt_quarter hbad)
end

section
variable {X : Type*} [Fintype X] [Nonempty X]

omit [Nonempty X] in
lemma av_div (f : X → ℝ) (t : ℝ) : av (fun x => f x/t) = av f / t := (expect_div ..).symm

def cost (g : X → Perm X) (w p : Perm X) := av fun b => hd (w*g b) (g (p b))
/-- There is an actual permutation of row indices witnessing the indicated mean error. -/
def Align (g : X → Perm X) (w : Perm X) (e : ℝ) := ∃ p : Perm X, cost g w p ≤ e

omit [Nonempty X] in
lemma Align.mono {g : X → Perm X} {w : Perm X} {e f : ℝ} (h : Align g w e) (hef : e ≤ f) :
    Align g w f := h.imp fun _ hp => hp.trans hef
omit [Nonempty X] in
lemma Align.mul {g : X → Perm X} {u v : Perm X} {e f : ℝ} (h : Align g u e) (k : Align g v f) :
    Align g (u*v) (e+f) := by
  obtain ⟨p,hp⟩ := h; obtain ⟨q,hq⟩ := k
  use p*q
  have step (b : X) : hd (u*v*g b) (g ((p*q) b)) ≤ hd (v*g b) (g (q b)) + hd (u*g (q b)) (g (p (q b))) := by
    simpa [mul_assoc] using hd_tri (u*(v*g b)) (u*g (q b)) (g (p (q b)))
  refine (av_mono step).trans ?_
  rw [av_add,av_perm q (fun j => hd (u*g j) (g (p j)))]
  exact (add_le_add hq hp).trans_eq (add_comm ..)
omit [Nonempty X] in
lemma Align.inv {g : X → Perm X} {w : Perm X} {e : ℝ} (h : Align g w e) : Align g w⁻¹ e := by
  obtain ⟨p,hp⟩ := h
  use p⁻¹
  calc cost g w⁻¹ p⁻¹ = av (fun j => hd (w⁻¹*g (p j)) (g (p⁻¹ (p j)))) := (av_perm p _).symm
       _ = cost g w p := av_congr fun j => by
          rw [← hd_left w,hd_comm]; simp
       _ ≤ _ := hp

/-- Distinct row labels are separated, up to the sum of their mismatch fractions. -/
lemma row_sep (g k : X → Perm X) {a b : X} (h : a ≠ b) :
    1 ≤ hd (g a) (g b) + mismatch g k a + mismatch g k b := by
  rw [hd,mismatch,mismatch,← av_add,← av_add,← av_const (X := X) 1]
  apply av_mono; intro x
  by_cases ha : g a x = k x a
  · by_cases hb : g b x = k x b
    · simp [bit,ha,hb,h]
    · simp only [ha,ne_eq,not_true_eq_false,bit_false,add_zero,show bit (g b x ≠ k x b)=1 by simp [bit,hb]]
      linarith only [bit_nonneg (k x a ≠ g b x)]
  · have hh : bit (g a x ≠ k x a)=1 := by simp [bit,ha]
    linarith only [hh,bit_nonneg (g a x ≠ g b x), bit_nonneg (g b x ≠ k x b)]

omit [Nonempty X] in
/-- Good letters: all but at most `14t` of the row labels, with individual `t²`-alignment. -/
lemma goodLetters (g k p : X → Perm X) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/1000)
    (hh : av (mismatch g k) ≤ t^3) (hi : av (fun a => hd (g a*g a) 1) ≤ t^3)
    (hc : av (fun a => cost g (g a) (p a)) ≤ 12*t^3) :
    ∃ U : Finset X, av (fun a => bit (a ∉ U)) ≤ 14*t ∧
      ∀ a ∈ U, mismatch g k a ≤ t ∧ hd (g a*g a) 1 ≤ t ∧ Align g (g a) (t^2) := by
  let F (a : X) := mismatch g k a + hd (g a*g a) 1 + cost g (g a) (p a) / t
  let U := univ.filter fun a => F a ≤ t
  have nn (a : X) : 0 ≤ mismatch g k a := av_nonneg fun _ => bit_nonneg _
  have cn (a : X) : 0 ≤ cost g (g a) (p a) := av_nonneg fun _ => hd_nonneg _ _
  have hn (a : X) : 0 ≤ F a := add_nonneg (add_nonneg (nn _) (hd_nonneg _ _)) (div_nonneg (cn _) ht.le)
  refine ⟨U, ?_, fun a ha => ?_⟩
  · simp only [U, mem_filter, mem_univ, true_and, not_le]
    refine (markov ht hn).trans ?_
    rw [div_le_iff₀ ht]
    dsimp only [F]; rw [av_add,av_add,av_div]
    have he : (av fun a => cost g (g a) (p a)) / t ≤ 12*t^2 := by
      rw [div_le_iff₀ ht]; exact hc.trans_eq (by ring)
    nlinarith only [he,hh,hi, mul_nonneg (sq_nonneg t) (show 0 ≤ 1-t by linarith)]
  · have hh' := (mem_filter.mp ha).2; dsimp only [F] at hh'
    have hd' := hd_nonneg (g a*g a) (1 : Perm X)
    have d' := div_nonneg (cn a) ht.le
    refine ⟨by linarith [nn a],by linarith [nn a],p a,?_⟩
    have hdiv : cost g (g a) (p a)/t ≤ t := by linarith [nn a]
    simpa [pow_two] using (div_le_iff₀ ht).mp hdiv

/-- A word of mean error at most `4t²` is within `t` of the quotient of two good letters.
Use a single uniform test row; both endpoints lie in U and the test error is small. -/
lemma reduceWord (g : X → Perm X) (U : Finset X) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/1000)
    (hU : av (fun a => bit (a ∉ U)) ≤ 14*t) {w : Perm X} (hw : Align g w (4*t^2)) :
    ∃ a ∈ U, ∃ b ∈ U, hd w (g a*(g b)⁻¹) ≤ t := by
  obtain ⟨p,hp⟩ := hw
  let B (b : X) := bit (b ∉ U)
  let E (b : X) := hd (w*g b) (g (p b))
  obtain ⟨b,hb⟩ := pick_av (fun b => B b + B (p b) + E b/t)
  simp only [av_add,av_perm p B,av_div] at hb
  have he : av E / t ≤ 4*t := by rw [div_le_iff₀ ht]; simpa [E,cost,pow_two,mul_assoc] using hp
  change av B ≤ 14*t at hU
  have hsmall : B b+B (p b)+E b/t < 1 := by linarith
  have hn := div_nonneg (hd_nonneg (w*g b) (g (p b))) ht.le
  change 0 ≤ E b / t at hn
  have nnB (a : X) : 0 ≤ B a := bit_nonneg _
  have hb₁ : b ∈ U := by
    by_contra h; have hh : B b = 1 := by simp [B,bit,h]
    linarith only [hh,hsmall,hn,nnB (p b)]
  have hb₂ : p b ∈ U := by
    by_contra h; have hh : B (p b) = 1 := by simp [B,bit,h]
    linarith only [hh,hsmall,hn,nnB b]
  have hh : E b / t < 1 := by simpa [B,bit,hb₁,hb₂] using hsmall
  refine ⟨p b,hb₂,b,hb₁,?_⟩
  rw [← hd_right w _ (g b)]; simpa [mul_assoc,E] using ((div_lt_iff₀ ht).mp hh).le

/-- The gap: two short quotients closer than 1/2 are already within `t`.  The two
row-index permutations send a uniform test label to uniform labels, so mismatch costs
can be averaged *without conditioning on the permutations agreeing*. -/
lemma clusterGap (g k : X → Perm X) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/1000)
    (hk : av (mismatch g k) ≤ t^3) {w s : Perm X} (hw : Align g w (2*t^2)) (hs : Align g s (2*t^2))
    (hws : hd w s < 1/2) : hd w s ≤ t := by
  obtain ⟨p,hp⟩ := hw; obtain ⟨q,hq⟩ := hs
  obtain ⟨b,hb⟩ := pick_av (fun b => hd (w*g b) (g (p b)) + hd (s*g b) (g (q b)) + mismatch g k (p b) + mismatch g k (q b))
  simp only [av_add,av_perm _ (mismatch g k)] at hb
  change (av fun b => hd (w*g b) (g (p b))) ≤ _ at hp
  change (av fun b => hd (s*g b) (g (q b))) ≤ _ at hq
  have hsq : t^2 ≤ t / 1000 := by nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht')]
  have hcu : t^3 ≤ t^2/1000 := by nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht')]
  have hval : hd (w*g b) (g (p b)) + hd (s*g b) (g (q b)) + mismatch g k (p b) + mismatch g k (q b) ≤ t := by
    linarith only [hb,hp,hq,hk,hsq,hcu,ht]
  have nn (a : X) : 0 ≤ mismatch g k a := av_nonneg fun _ => bit_nonneg _
  by_cases he : p b = q b
  · have h := hd_tri (w*g b) (g (p b)) (s*g b)
    rw [hd_right,hd_comm (g (p b)) (s*g b),he] at h; rw [he] at hval
    linarith [nn (q b)]
  · have h := hd_path (g (p b)) (w*g b) (s*g b) (g (q b))
    rw [hd_right,hd_comm (g (p b)) (w*g b)] at h
    linarith only [row_sep g k he,h,hval,hws,ht']
end

section
variable {X : Type*} [Fintype X]

/-- A finite half-separated net containing the identity in a set of permutations. -/
lemma separatedNet (S : Finset (Perm X)) (h1 : 1 ∈ S) : ∃ Q ⊆ S, 1 ∈ Q ∧
    (∀ a ∈ Q, ∀ b ∈ Q, hd a b < 1/2 → a=b) ∧ ∀ s ∈ S, ∃ q ∈ Q, hd s q < 1/2 := by
  let P (B : Finset (Perm X)) := 1 ∈ B ∧ ∀ a ∈ B, ∀ b ∈ B, hd a b < 1/2 → a=b
  let T := S.powerset.filter P
  have hsing : ({1} : Finset (Perm X)) ∈ T := by simp [T,P,h1]
  obtain ⟨Q,hQ,hmax⟩ := T.exists_max_image card ⟨_,hsing⟩
  obtain ⟨hQS,hQ1,hsep⟩ := (mem_filter.mp hQ : Q ∈ S.powerset ∧ P Q)
  refine ⟨Q,mem_powerset.mp hQS,hQ1,hsep,?_⟩
  intro s hs; by_contra! hn
  have hnQ : s ∉ Q := by intro h; have hh := hn s h; norm_num at hh
  have hQQ : insert s Q ∈ T := by
    apply mem_filter.mpr; refine ⟨mem_powerset.mpr (insert_subset hs (mem_powerset.mp hQS)),mem_insert_of_mem hQ1,?_⟩
    intro a ha b hb hnear
    by_cases has : a = s
    · subst a; rcases mem_insert.mp hb with hh|hh
      · exact hh.symm
      · exact False.elim ((hn b hh).not_gt hnear)
    · have haQ := (mem_insert.mp ha).resolve_left has
      rcases mem_insert.mp hb with hh|hh
      · rw [hh,hd_comm] at hnear; exact False.elim ((hn a haQ).not_gt hnear)
      · exact hsep a haQ b hh hnear
  have h := hmax _ hQQ; simp [card_insert_of_notMem hnQ] at h

/-- Upper size bound for a half-separated collection whose elements have good translation
witnesses: project a large fraction of the collection injectively at one test row. -/
lemma netSize {X : Type*} [Fintype X] [Nonempty X] (g : X → Perm X) (Q : Finset (Perm X))
    [Nonempty Q] {t : ℝ} (ht : 0<t) (ht' : t ≤ 1/1000)
    (hsep : ∀ a b : Q, hd a.val b.val < 1/2 → a=b)
    (align : ∀ q : Q, ∃ p : Perm X, av (fun b => hd (q.val*g b) (g (p b))) ≤ 2*t^2) :
    (1-2*t) * (Q.card : ℝ) ≤ Fintype.card X := by
  choose p hp using align
  let E (b : X) (q : Q) := hd (q.val*g b) (g (p q b))
  have bound (q : Q) : av (fun b => bit (t < E b q)) ≤ 2*t := by
    refine (markov ht (fun _ => hd_nonneg _ _)).trans ?_
    rw [div_le_iff₀ ht]; simpa [mul_assoc,pow_two,E] using hp q
  obtain ⟨b,hb⟩ := pick_av (fun b => av fun q => bit (t < E b q))
  rw [av_swap (fun b q => bit (t < E b q))] at hb
  have hprob : av (fun q => bit (t < E b q)) ≤ 2*t := hb.trans (by simpa using av_mono bound)
  let V := univ.filter fun q : Q => E b q ≤ t
  have hinj : Set.InjOn (fun q : Q => p q b) V := by
    intro q hq r hr hqr
    change p q b = p r b at hqr
    have h := hd_tri (q.val*g b) (g (p q b)) (r.val*g b)
    rw [hd_right,hd_comm (g (p q b)) (r.val*g b),hqr] at h
    have hq' := (mem_filter.mp hq).2; have hr' := (mem_filter.mp hr).2
    change hd (q.val*g b) (g (p q b)) ≤ t at hq'; change hd (r.val*g b) (g (p r b)) ≤ t at hr'; rw [hqr] at hq'
    exact hsep _ _ (by linarith)
  have hc : V.card ≤ Fintype.card X := (card_image_of_injOn hinj).symm.trans_le (card_le_univ _)
  have he : av (fun q => bit (t < E b q)) = 1 - (V.card : ℝ) / Q.card := by
    simp_rw [← not_le (a := E b _) (b := t),bit_not,av_sub,av_const,av_bit,Fintype.card_coe]; rfl
  rw [he] at hprob
  have hn : (0:ℝ) < Q.card := by exact_mod_cast (show 0 < Q.card by simpa using Fintype.card_pos (α := Q))
  exact ((le_div_iff₀ hn).mp (by linarith : 1-2*t ≤ V.card / (Q.card:ℝ))).trans (by exact_mod_cast hc)
end

section
variable {X : Type*} [Fintype X] [Nonempty X]

lemma av_notMem (U : Finset X) : av (fun a => bit (a ∉ U)) = 1 - (U.card : ℝ) / Fintype.card X := by
  simp [bit_not,av_sub,av_bit]

/-- The metric approximate-group rounding theorem specialized to the translation model.
`Align` is in mean normalized Hamming distance: no exact small-doubling assumption is used. -/
theorem order_of_translation (g k : X → Perm X) (U : Finset X) {t : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1/1000) (hk : av (mismatch g k) ≤ t^3)
    (hU : av (fun a => bit (a ∉ U)) ≤ 14*t)
    (good : ∀ a ∈ U, mismatch g k a ≤ t ∧ hd (g a*g a) 1 ≤ t ∧ Align g (g a) (t^2)) :
    ∃ r : ℕ, |(2:ℝ)^r / Fintype.card X - 1| ≤ 14*t := by
  have hm : (0:ℝ)<Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hu : (1-14*t)*(Fintype.card X:ℝ) ≤ U.card := by
    rw [av_notMem] at hU; apply (le_div_iff₀ hm).mp; linarith
  obtain ⟨a₀,ha₀⟩ : U.Nonempty := by
    apply card_pos.mp; have : (0:ℝ)<U.card := (mul_pos (by linarith : 0 < 1-14*t) hm).trans_le hu
    exact_mod_cast this
  let S := univ.filter (fun w : Perm X => ∃ a ∈ U, ∃ b ∈ U, w=g a*(g b)⁻¹)
  have memS (w : Perm X) : w ∈ S ↔ ∃ a ∈ U, ∃ b ∈ U, w=g a*(g b)⁻¹ := by simp [S]
  have sone : 1 ∈ S := (memS _).mpr ⟨a₀,ha₀,a₀,ha₀,by simp⟩
  have aligned (s : Perm X) (hs : s ∈ S) : Align g s (2*t^2) := by
    obtain ⟨a,ha,b,hb,rfl⟩ := (memS _).mp hs
    exact ((good a ha).2.2.mul (good b hb).2.2.inv).mono (by ring_nf; rfl)
  obtain ⟨Q,hQS,hQ1,sep,cover⟩ := separatedNet S sone
  have : Nonempty Q := ⟨⟨1,hQ1⟩⟩
  have SEP (a b : Q) (h : hd a.val b.val < 1/2) : a=b := Subtype.ext (sep _ a.2 _ b.2 h)
  have round (w : Perm X) (hw : Align g w (4*t^2)) : ∃ z : Q, hd w z.val ≤ 2*t := by
    obtain ⟨a,ha,b,hb,he⟩ := reduceWord g U ht ht' hU hw
    have hs := (memS (g a*(g b)⁻¹)).mpr ⟨a,ha,b,hb,rfl⟩
    obtain ⟨z,hz,hz'⟩ := cover _ hs
    have gap := clusterGap g k ht ht' hk (aligned _ hs) (aligned _ (hQS hz)) hz'
    exact ⟨⟨z,hz⟩, (hd_tri _ _ _).trans (by linarith only [he,gap])⟩
  have mulQ (a b : Q) : ∃ z : Q, hd z.val (a.val*b.val) ≤ 2*t := by
    obtain ⟨z,hz⟩ := round (a.val*b.val) (((aligned _ (hQS a.2)).mul (aligned _ (hQS b.2))).mono (by linarith))
    exact ⟨z,(hd_comm ..).le.trans hz⟩
  have invQ (a : Q) : ∃ z : Q, hd z.val a.val⁻¹ ≤ 2*t := by
    obtain ⟨z,hz⟩ := round a.val⁻¹ ((aligned _ (hQS a.2)).inv.mono (by nlinarith [sq_nonneg t]))
    exact ⟨z,(hd_comm ..).le.trans hz⟩
  have fex (a : U) : ∃ z : Q, hd (g a) z.val ≤ 2*t :=
    round _ ((good a a.2).2.2.mono (by nlinarith [sq_nonneg t]))
  choose f hf using fex
  have inj : Injective f := by
    intro a b hab
    by_contra hn
    have hn' : a.val ≠ b.val := fun h => hn (Subtype.ext h)
    have h := hd_tri (g a) (f a).val (g b)
    rw [hd_comm (f a).val (g b),hab] at h
    have ha := hf a; rw [hab] at ha
    linarith only [row_sep g k hn',h,ha,hf b,(good a a.2).1,(good b b.2).1,ht']
  have hsquare (a : U) : hd ((f a).val*(f a).val) 1 ≤ 5*t := by
    have h := hd_prod (f a).val (f a).val (g a) (g a)
    rw [hd_comm (f a).val (g a)] at h
    linarith only [h,hf a,(good a a.2).2.1,hd_tri ((f a).val*(f a).val) (g a*g a) 1]
  let I := univ.filter (fun z : Q => hd (z.val*z.val) 1 ≤ 5*t)
  have hUI : U.card ≤ I.card := by
    have h : Fintype.card U ≤ Fintype.card I := Fintype.card_le_of_injective
      (fun a : U => (⟨f a,mem_filter.mpr ⟨mem_univ _,hsquare a⟩⟩ : I)) (fun _ _ hh => inj (congrArg Subtype.val hh))
    simpa using h
  have hUQ : U.card ≤ Q.card := by simpa using Fintype.card_le_of_injective f inj
  have hsize := netSize g Q ht ht' SEP (fun q => aligned _ (hQS q.2))
  have hQpos : (0:ℝ)<Q.card := by exact_mod_cast (show 0<Q.card from card_pos.mpr ⟨1,hQ1⟩)
  have hm' := mul_le_mul_of_nonneg_right ht' hm.le
  have hq' := mul_le_mul_of_nonneg_right ht' hQpos.le
  have hthreshold : (3/4:ℝ)*Q.card < U.card := by nlinarith only [hsize,hu,hm',hq',hm]
  have hbad : av (fun z : Q => bit (5*t < hd (z.val*z.val) 1)) < 1/4 := by
    have he : av (fun z : Q => bit (5*t < hd (z.val*z.val) 1)) = 1-(I.card:ℝ)/Q.card := by
      simp_rw [← not_le (a := hd _ 1) (b := 5*t),bit_not,av_sub,av_const,av_bit,Fintype.card_coe]; rfl
    rw [he]; have hUI' : (U.card:ℝ) ≤ I.card := by exact_mod_cast hUI
    have := (lt_div_iff₀ hQpos).mpr (hthreshold.trans_le hUI'); linarith
  obtain ⟨r,hr⟩ := roundedPower Q ht.le ht' hQ1 SEP mulQ invQ hbad
  have hQ2 : (Q.card:ℝ) ≤ 2*(Fintype.card X:ℝ) := by nlinarith only [hsize,hq',hm,hQpos]
  have hUQ' : (U.card:ℝ) ≤ Q.card := by exact_mod_cast hUQ
  have hr' : (2:ℝ)^r = Q.card := by exact_mod_cast hr.symm
  use r; rw [hr',div_sub_one hm.ne',abs_div,abs_of_pos hm,div_le_iff₀ hm,abs_sub_le_iff]
  constructor
  · nlinarith only [hsize,mul_nonneg ht.le (sub_nonneg.mpr hQ2),mul_nonneg ht.le hm.le]
  · linarith only [hu,hUQ']

/-- Core robust lemma in cube parametrization; works for partial, not necessarily full, squares. -/
theorem order_of_defect_cube (L : PartialLatin X) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/1000)
    (h : L.defect ≤ t^3) : ∃ r : ℕ, |(2:ℝ)^r/Fintype.card X-1| ≤ 14*t := by
  rcases ht.eq_or_lt with rfl|ht
  · have hnn : 0 ≤ L.defect := av_nonneg fun _ => av_nonneg fun _ => av_nonneg fun _ => bit_nonneg _
    obtain ⟨r,hr⟩ := exact_order L (le_antisymm (by simpa using h) hnn)
    exact ⟨r,by simp [hr]⟩
  · obtain ⟨g,k,p,hk,hi,hp⟩ := translationData L h
    obtain ⟨U,hU,hG⟩ := goodLetters g k p ht ht' hk hi hp
    exact order_of_translation g k U ht ht' hk hU hG
end

section
variable {X : Type*} [Fintype X] [Nonempty X]

lemma av_prod {X Y : Type*} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    av f = av (fun x => av fun y => f (x,y)) := by simpa [av] using expect_product univ univ f

/-- Converts the genuine proper-intercalate count to the weak defect used in the permutation proof. -/
theorem PartialLatin.defect_le_of_properCount (L : PartialLatin X) {η : ℝ}
    (h : (1-η)*(Fintype.card X:ℝ)^3 ≤ L.properCount) : L.defect ≤ η := by
  let P (z : X × X × X) := L.Proper z.2.1 z.1 z.2.2
  have ham : (av fun z => bit (P z)) = (L.properCount:ℝ)/(Fintype.card X:ℝ)^3 := by
    rw [av_bit, Fintype.card_prod, Fintype.card_prod]
    simp only [Nat.cast_mul]; rw [show (Fintype.card X:ℝ)^3 = (Fintype.card X:ℝ)*((Fintype.card X:ℝ)*(Fintype.card X:ℝ)) by ring]; rfl
  have hn : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have prob : 1-η ≤ av (fun z => bit (P z)) := ham.ge.trans' ((le_div_iff₀ (pow_pos hn 3)).mpr h)
  calc L.defect ≤ av (fun b => av fun a => av fun x => bit (¬ P (b,a,x))) :=
         av_mono fun _ => av_mono fun _ => av_mono fun _ => bit_mono fun hn hp => hn hp.2
       _ = av (fun z => bit (¬ P z)) := by rw [av_prod (fun z => bit (¬P z))]; apply av_congr; intro b; exact (av_prod (fun z : X × X => bit (¬ P (b,z)))).symm
       _ = 1 - av (fun z => bit (P z)) := by simp only [bit_not,av_sub,av_const]
       _ ≤ η := by linarith
end

section
variable {X : Type*} [Fintype X] [Nonempty X]

/-- Raw count version, with the error scale explicitly parametrized by its cube root. -/
theorem order_of_properCount_cube (L : PartialLatin X) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/1000)
    (h : (1-t^3)*(Fintype.card X:ℝ)^3 ≤ L.properCount) :
    ∃ r : ℕ, |(2:ℝ)^r / Fintype.card X - 1| ≤ 14*t :=
  order_of_defect_cube L ht ht' (L.defect_le_of_properCount h)

/-- Error in the order of a chart in terms of its weak intercalate defect. -/
theorem order_of_defect (L : PartialLatin X) {η : ℝ} (hη : 0 ≤ η) (hsmall : η ≤ (1/1000:ℝ)^3)
    (h : L.defect ≤ η) : ∃ r : ℕ, |(2:ℝ)^r/Fintype.card X-1| ≤ 14*η^(1/3 : ℝ) := by
  let t := η ^ (1/3:ℝ)
  have ht : 0 ≤ t := Real.rpow_nonneg hη _
  have hc : t^3 = η := by
    dsimp [t]; rw [← Real.rpow_natCast,← Real.rpow_mul hη]; norm_num
  have hle : t ≤ (1/1000:ℝ) := by
    by_contra! hz; have := pow_lt_pow_left₀ hz (by norm_num : (0:ℝ) ≤ 1/1000) (by norm_num : 3 ≠ 0)
    rw [hc] at this; exact (not_lt_of_ge hsmall) this
  exact order_of_defect_cube L ht hle (h.trans_eq hc.symm)

/-- **Intercalate rigidity** for a nonempty finite partial Latin square. Here `properCount`
counts ordered `(row,row',column)` successes. For the conventional count of unordered
intercalates multiply by four before applying this theorem. -/
theorem order_of_properCount (L : PartialLatin X) {η : ℝ} (hη : 0 ≤ η) (hsmall : η ≤ (1/1000:ℝ)^3)
    (h : (1-η)*(Fintype.card X:ℝ)^3 ≤ L.properCount) :
    ∃ r : ℕ, |(2:ℝ)^r/Fintype.card X-1| ≤ 14*η^(1/3:ℝ) :=
  order_of_defect L hη hsmall (L.defect_le_of_properCount h)
end

section
variable {X : Type*} [Fintype X] [Nonempty X]

omit [Nonempty X] in
private lemma rotateMean (f : X → X → X → ℝ) :
    (av fun b => av fun a => av fun x => f a b x) = av fun a => av fun x => av fun b => f a b x := by
  rw [av_swap (fun b a => av fun x => f a b x)]
  exact av_congr fun a => av_swap (fun b x => f a b x)
omit [Nonempty X] in
private lemma av_rmul (f : X → ℝ) (t : ℝ) : av (fun x => f x*t) = av f * t := (expect_mul ..).symm

/-- A sharp normalizing denominator is `m²(m−1)`, not `m³`: after conditioning on
unequal rows, a hole fails for *every* other row, so its filled diagonal does not cost
any additional error in passing to the weak defect. -/
lemma PartialLatin.defect_le_at_true_max [Nontrivial X] (L : PartialLatin X) {η : ℝ}
    (h : (1-η)*(Fintype.card X:ℝ)^2*((Fintype.card X:ℝ)-1) ≤ L.properCount) : L.defect ≤ η := by
  let m : ℝ := Fintype.card X
  have hm : 1 < m := by dsimp [m]; exact_mod_cast Fintype.one_lt_card (α := X)
  have hm0 : 0 < m := by linarith
  let D (a x : X) := bit (L.Rect a a x)
  let P (a b x : X) := bit (L.Proper a b x)
  let F := av fun a => av (D a)
  let A := av fun a => av fun x => av fun b => P a b x
  have hEq (a : X) : (av fun b : X => bit (a=b)) = 1/m := by rw [av_bit]; simp [m,filter_eq]
  have hNe (a : X) : (av fun b : X => bit (a≠b)) = 1-1/m := by
    change (av fun b : X => bit (¬a=b)) = _; simp only [bit_not,av_sub,av_const,hEq]
  have point (a b x : X) : P a b x ≤ D a x * bit (a ≠ b) := by
    by_cases hp : L.Proper a b x
    · have hp0 := hp; obtain ⟨hn,y,s,t,hs,_,_,_⟩ := hp
      have hr : L.Rect a a x := ⟨x,s,s,hs,hs,hs,hs⟩
      simp [P,D,bit,hp0,hn,hr]
    · simpa [P,D,hp,bit] using mul_nonneg (bit_nonneg (L.Rect a a x)) (bit_nonneg (a≠b))
  have det (a b x : X) : bit (¬ L.Rect a b x) = 1-(P a b x + D a x * bit (a=b)) := by
    by_cases hab : a=b <;> by_cases hR : L.Rect a b x <;> simp_all [P,D,PartialLatin.Proper,bit]
  have hAF : A ≤ F*(1-1/m) := by
    refine (av_mono fun a => av_mono fun x => av_mono fun b => point a b x).trans_eq ?_
    simp only [av_smul,hNe,av_rmul,F]
  have hd : L.defect = 1-(A + F*(1/m)) := by
    unfold PartialLatin.defect; rw [rotateMean (fun a b x => bit (¬ L.Rect a b x))]
    simp only [det,av_sub,av_const,av_add,av_smul,hEq,av_rmul,A,F]
  have hA : A = L.properCount / m^3 := by
    let W (z : X × X × X) := L.Proper z.2.1 z.1 z.2.2
    have hw : (av fun z => bit (W z)) = A := by
      rw [av_prod (fun z => bit (W z))]; simp_rw [av_prod (fun z : X × X => bit (W (_,z)))]; exact rotateMean P
    rw [← hw,av_bit,Fintype.card_prod,Fintype.card_prod]; simp only [Nat.cast_mul]
    change _ / (m*(m*m)) = _; rw [show m*(m*m) = m^3 by ring]; rfl
  have hA' : (1-η)*(1-1/m) ≤ A := by
    rw [hA,le_div_iff₀ (pow_pos hm0 _)]
    calc (1-η)*(1-1/m)*m^3 = (1-η)*m^2*(m-1) := by field_simp
         _ ≤ _ := h
  have hF : 1-η ≤ F := (le_of_mul_le_mul_right (hA'.trans hAF) (by rw [sub_pos,div_lt_one hm0]; exact hm))
  rw [hd]
  have hn := mul_le_mul_of_nonneg_right hF (one_div_nonneg.mpr hm0.le)
  linarith only [hA',hn]

/-- Stronger true-maximum convention. At η=0 this says exactly what saturation means
for proper intercalates; for m=1 no filled cell is needed. -/
theorem order_of_near_max (L : PartialLatin X) {η : ℝ} (hη : 0 ≤ η) (hsmall : η ≤ (1/1000:ℝ)^3)
    (h : (1-η)*(Fintype.card X:ℝ)^2*((Fintype.card X:ℝ)-1) ≤ L.properCount) :
    ∃ r : ℕ, |(2:ℝ)^r/Fintype.card X-1| ≤ 14*η^(1/3:ℝ) := by
  rcases subsingleton_or_nontrivial X with hs|hn
  · have hone : Fintype.card X = 1 := Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary X, fun _ => hs.elim _ _⟩
    refine ⟨0,?_⟩; simp [hone,Real.rpow_nonneg hη]
  · exact order_of_defect L hη hsmall (L.defect_le_at_true_max h)
end

section
variable {X : Type*} [Fintype X]
namespace PartialLatin
variable (L : PartialLatin X)
/-- All four cells are filled with the specified opposite-pair agreement. -/
def Opp (a b x y : X) := ∃ s t, L.cell a x=some s ∧ L.cell b y=some s ∧ L.cell b x=some t ∧ L.cell a y=some t
omit [Fintype X] in
lemma Opp.rows {a b x y : X} (h : L.Opp a b x y) : L.Opp b a x y := by
  obtain ⟨s,t,h₁,h₂,h₃,h₄⟩ := h; exact ⟨t,s,h₃,h₄,h₁,h₂⟩
omit [Fintype X] in
lemma Opp.cols {a b x y : X} (h : L.Opp a b x y) : L.Opp a b y x := by
  obtain ⟨s,t,h₁,h₂,h₃,h₄⟩ := h; exact ⟨t,s,h₄,h₃,h₂,h₁⟩
omit [Fintype X] in
lemma Opp.unique {a b x y z : X} (h : L.Opp a b x y) (h' : L.Opp a b x z) : y=z := by
  obtain ⟨s,_,h₁,h₂,_,_⟩ := h; obtain ⟨s',_,h₃,h₄,_,_⟩ := h'
  exact L.row h₂ (h₄.trans (h₃.symm.trans h₁))
omit [Fintype X] in
lemma Opp.ne {a b x y : X} (h : L.Opp a b x y) (hab : a ≠ b) : x ≠ y := by
  rintro rfl; obtain ⟨s,_,h₁,h₂,_,_⟩ := h; exact hab (L.col h₁ h₂)

private def neSum [DecidableEq X] (f : X → X → ℕ) := ∑ a,∑ b, if a≠b then f a b else 0
private def ltSum [LinearOrder X] (f : X → X → ℕ) := ∑ a,∑ b, if a<b then f a b else 0

private lemma neSum_double [LinearOrder X] (f : X → X → ℕ) (hf : ∀ a b, f a b = f b a) :
    neSum f = 2 * ltSum f := by
  have split (a b : X) : (if a≠b then f a b else 0) = (if a<b then f a b else 0) + (if b<a then f b a else 0) := by
    rcases lt_trichotomy a b with h|rfl|h
    · simp [h,h.ne,h.asymm]
    · simp
    · simp [h,h.ne',h.asymm,hf a b]
  unfold neSum; simp only [split,sum_add_distrib]; rw [sum_comm (s := univ) (t := univ) (f := fun a b => if b<a then f b a else 0)]
  exact (two_mul (ltSum f)).symm
private lemma ltSum_smul [LinearOrder X] (k : ℕ) (f : X → X → ℕ) : ltSum (fun a b => k*f a b) = k*ltSum f := by
  simp [ltSum,mul_sum,mul_ite]

/-- The usual number of unordered 2-by-2 intercalates.  For counting only, choose any
linear order on the labels, and count rows and columns in ascending order. -/
def unorderedCount [LinearOrder X] := ltSum fun a b => ltSum fun x y => if L.Opp a b x y then 1 else 0

/-- The precise four-orientations normalization. -/
theorem properCount_eq_four [LinearOrder X] : L.properCount = 4 * L.unorderedCount := by
  let J (a b x y : X) : ℕ := if L.Opp a b x y then 1 else 0
  have rows (a b x y : X) : J a b x y = J b a x y := by
    dsimp [J]; rw [show L.Opp a b x y ↔ L.Opp b a x y from ⟨Opp.rows L,Opp.rows L⟩]
  have cols (a b x y : X) : J a b x y = J a b y x := by
    dsimp [J]; rw [show L.Opp a b x y ↔ L.Opp a b y x from ⟨Opp.cols L,Opp.cols L⟩]
  have fiber (a b x : X) (hab : a≠b) : (if L.Proper a b x then (1:ℕ) else 0) = ∑ y, if x≠y then J a b x y else 0 := by
    by_cases h : L.Proper a b x
    · obtain ⟨y,hy⟩ : ∃ y, L.Opp a b x y := h.2
      rw [if_pos h,sum_eq_single y]
      · simp [Opp.ne L hy hab,J,hy]
      · intro z _ hz; have hn : ¬L.Opp a b x z := fun hz' => hz (Opp.unique L hz' hy)
        simp [J,hn]
      · simp
    · have hn (y : X) : ¬L.Opp a b x y := fun hy => h ⟨hab,y,hy⟩
      simp [h,J,hn]
  have hrow (a b : X) : (∑ x, if L.Proper a b x then 1 else 0) = if a≠b then neSum (J a b) else 0 := by
    by_cases hab : a≠b
    · rw [if_pos hab]; exact sum_congr rfl fun x _ => fiber a b x hab
    · simp [hab,Proper]
  have hcol (a b : X) : neSum (J a b) = 2*ltSum (J a b) := neSum_double _ (cols a b)
  have sym (a b : X) : neSum (J a b) = neSum (J b a) := congrArg neSum (funext fun x => funext (rows a b x))
  calc L.properCount = neSum (fun a b => neSum (J a b)) := by
          rw [properCount,card_filter,Fintype.sum_prod_type]; simp only [Fintype.sum_prod_type]
          change (∑ b : X,∑ a : X,∑ x : X, if L.Proper a b x then 1 else 0) = _
          simp_rw [hrow]; unfold neSum; exact sum_comm
       _ = 2 * ltSum (fun a b => neSum (J a b)) := neSum_double _ sym
       _ = 4 * L.unorderedCount := by simp_rw [hcol,ltSum_smul]; change 2*(2*L.unorderedCount) = _; omega

/-- Directly in the standard (unordered intercalate) convention, relative to the true maximum. -/
theorem order_of_unorderedCount [Nonempty X] [LinearOrder X] {η : ℝ} (hη : 0 ≤ η) (hsmall : η ≤ (1/1000:ℝ)^3)
    (h : (1-η)*(Fintype.card X:ℝ)^2*((Fintype.card X:ℝ)-1)/4 ≤ L.unorderedCount) :
    ∃ r : ℕ, |(2:ℝ)^r/Fintype.card X-1| ≤ 14*η^(1/3:ℝ) := by
  apply order_of_near_max L hη hsmall; rw [L.properCount_eq_four,Nat.cast_mul,Nat.cast_ofNat]
  linarith
end PartialLatin
end
end BoolChart713
