import Submission.LatinStability713Rounding
import Submission.LatinStability713Involutions

/-! # Correction of almost regular rows to an elementary abelian group

The same permutation acts on indices and on columns. This lets us compose
partial injections without making any extra choices: the intended image of
row `b` under a word `w` is row `w b`. Only words of length at most four
are needed for the quotient construction.
-/
noncomputable section
namespace LatinStability713
open Equiv Function
open scoped Classical
variable {U : Type*} [Fintype U]

/-- The approximate action is defined at this row, within tolerance `t`. -/
def Moves (L : U → Perm U) (I : U → Prop) (g : Perm U) (t : ℝ) (b : U) : Prop :=
  I b ∧ I (g b) ∧ hd (g * L b) (L (g b)) ≤ t

def exc (L : U → Perm U) (I : U → Prop) (g : Perm U) (t : ℝ) : ℝ :=
  prob fun b ↦ ¬Moves L I g t b

section Moves
variable (L : U → Perm U) (I : U → Prop)

theorem exc_inv (g : Perm U) (t : ℝ) : exc L I g⁻¹ t = exc L I g t := by
  unfold exc; rw [← prob_equiv g (fun b ↦ ¬Moves L I g⁻¹ t b)]
  apply prob_congr; intro b
  simp only [Moves, show g⁻¹ (g b) = b from g.symm_apply_apply b, hd_inv_left g, hd_comm (L (g b))]
  tauto

theorem exc_mul (f g : Perm U) (s t : ℝ) :
    exc L I (f*g) (s+t) ≤ exc L I g t + exc L I f s := by
  unfold exc
  rw [← prob_equiv g (fun b ↦ ¬Moves L I f s b)]
  refine (prob_mono ?_).trans (prob_or _ _)
  intro b; contrapose!
  rintro ⟨⟨h₁,h₂,h₃⟩,⟨_,h₄,h₅⟩⟩
  refine ⟨h₁, h₄, ?_⟩
  change hd (f*g*L b) (L (f (g b))) ≤ s+t
  rw [mul_assoc]; apply (hd_triangle _ (f * L (g b)) _).trans
  rw [hd_left]; linarith only [h₃,h₅]

theorem compare_moves {f g : Perm U} {b : U} {s t : ℝ}
    (hf : Moves L I f s b) (hg : Moves L I g t b) :
    hd f g ≤ s + hd (L (f b)) (L (g b)) + t ∧
    hd (L (f b)) (L (g b)) ≤ s + hd f g + t := by
  have h₁ := hf.2.2
  have h₂ := hg.2.2
  rw [← hd_right (L b) f g]
  constructor <;> linarith only [h₁, h₂, hd_comm (L (f b)) (f*L b), hd_comm (L (g b)) (g*L b),
    hd_three (f*L b) (L (f b)) (L (g b)) (g*L b), hd_three (L (f b)) (f*L b) (g*L b) (L (g b))]
end Moves

/-- A fixed metric tolerance suffices. Only the probability `ρ` of exceptional
indices needs to tend to zero. -/
structure GoodRows (U : Type*) [Fintype U] (ρ : ℝ) where
  row : U → Perm U
  good : U → Prop
  discard : prob (fun a ↦ ¬good a) ≤ ρ
  sep : ∀ a b, good a → good b → a ≠ b → 9/10 ≤ hd (row a) (row b)
  square : ∀ a, good a → hd (row a * row a) 1 ≤ 1/100
  act : ∀ a, good a → exc row good (row a) (1/1000) ≤ ρ

namespace GoodRows
variable {ρ : ℝ} (S : GoodRows U ρ)

abbrev Index := {a // S.good a}
abbrev Pair := S.Index × S.Index

def delta (d : S.Pair) : Perm U := S.row d.1 * (S.row d.2)⁻¹

theorem exc_delta (d : S.Pair) : exc S.row S.good (S.delta d) (2/1000) ≤ 2*ρ := by
  have h := exc_mul S.row S.good (S.row d.1) (S.row d.2)⁻¹ (1/1000) (1/1000)
  rw [exc_inv] at h
  norm_num1 at h ⊢
  change exc S.row S.good (S.row d.1 * (S.row d.2)⁻¹) _ ≤ _
  linarith only [h, S.act d.1 d.1.2, S.act d.2 d.2.2]

theorem near_delta [Nonempty U] {g : Perm U} {t : ℝ} (h : exc S.row S.good g t < 1) :
    ∃ d, hd g (S.delta d) ≤ t := by
  obtain ⟨b, hb⟩ := exists_not_of_prob_lt_one h
  obtain ⟨hb, hb', hm⟩ := not_not.mp hb
  exact ⟨(⟨g b, hb'⟩, ⟨b,hb⟩), (hd_div_right g (S.row (g b)) (S.row b)) ▸ hm⟩

variable [Nonempty U] (hr : ρ ≤ 1/100)

include hr in
/-- The metric dichotomy on the atlas of differences of good rows. -/
theorem delta_dichotomy (d e : S.Pair) : hd (S.delta d) (S.delta e) ≤ 4/1000 ∨
    9/10 - 4/1000 ≤ hd (S.delta d) (S.delta e) := by
  let f := S.delta d
  let g := S.delta e
  let P := Moves S.row S.good
  have hb : prob (fun b ↦ ¬P f (2/1000) b ∨ ¬P g (2/1000) b) < 1 := by
    apply (prob_or _ _).trans_lt
    change exc _ _ (S.delta d) _ + exc _ _ (S.delta e) _ < 1
    linarith only [S.exc_delta d, S.exc_delta e, hr]
  obtain ⟨b, h⟩ := exists_not_of_prob_lt_one hb
  push Not at h
  have ⟨c₁, c₂⟩ := compare_moves _ _ h.1 h.2
  change hd f g ≤ _ ∨ _ ≤ hd f g
  by_cases he : f b = g b
  · left; rw [he, hd_self] at c₁; linarith only [c₁]
  · right
    linarith only [c₂, S.sep _ _ h.1.2.1 h.2.2.1 he]

include hr in
theorem delta_gap (d e : S.Pair) (h : hd (S.delta d) (S.delta e) < 1/2) :
    hd (S.delta d) (S.delta e) ≤ 1/100 := by
  rcases S.delta_dichotomy hr d e with h' | h' <;> linarith only [h,h']

/-- The finite difference atlas, with exact inversion and approximate products. -/
def atlas : Atlas U S.Pair where
  val := S.delta
  gap := S.delta_gap hr
  cover d e := by
    have h := exc_mul S.row S.good (S.delta d) (S.delta e) (2/1000) (2/1000)
    obtain ⟨z,hz⟩ := S.near_delta (h.trans_lt (by linarith only [S.exc_delta d, S.exc_delta e, hr]))
    rw [hd_comm] at hz
    exact ⟨z,hz.trans (by norm_num)⟩
  unit := by
    obtain ⟨a, ha⟩ := exists_not_of_prob_lt_one (S.discard.trans_lt (by linarith))
    exact ⟨(⟨a,not_not.mp ha⟩,⟨a,not_not.mp ha⟩), by simp [delta]⟩
  invert d := ⟨(d.2, d.1), by simp [delta]⟩

/-- Every good row has a nearby class in the corrected group. -/
theorem row_class (a : S.Index) : ∃ x : (S.atlas hr).Class,
    hd ((S.atlas hr).perm x) (S.row a) ≤ 1/50 := by
  let A := S.atlas hr
  obtain ⟨d,hd⟩ := S.near_delta ((S.act a a.2).trans_lt (by linarith))
  refine ⟨A.project d, (hd_triangle _ (A.val d) _).trans ?_⟩
  have hn : LatinStability713.hd (S.row a) (A.val d) ≤ 1/1000 := hd
  linarith only [hn, hd_comm (S.row a) (A.val d), A.project_close d]

private theorem prob_mul_card {V : Type*} [Fintype V] [Nonempty V] (p : V → Prop) [Fintype {v // p v}] :
    prob p * Fintype.card V = Fintype.card {v // p v} := by
  rw [prob_eq_card, Fintype.card_subtype, div_mul_cancel₀ _ (by positivity)]

/-- Double counting the domains of the class representatives gives the upper
bound. Distinct classes cannot send the same good `b` to the same `c`. -/
theorem corrected_upper : (1-2*ρ) * Nat.card (S.atlas hr).Class ≤ Fintype.card U := by
  classical
  let A := S.atlas hr
  let : Fintype A.Class := Fintype.ofFinite _
  let P (x : A.Class) (b : U) := Moves S.row S.good (A.perm x) (2/1000) b
  have h₁ (x : A.Class) : prob (fun b ↦ ¬P x b) ≤ 2*ρ := S.exc_delta x.out
  have h₂ : avg (fun b ↦ prob (fun x ↦ ¬P x b)) ≤ 2*ρ := by
    unfold prob at h₁ ⊢
    rw [avg_swap (fun b x ↦ bit (¬P x b))]
    simpa using (avg_mono h₁)
  obtain ⟨b,hb⟩ := exists_le_avg (fun b ↦ prob (fun x ↦ ¬P x b))
  have low : 1-2*ρ ≤ prob (fun x ↦ P x b) := by
    have hh := hb.trans h₂; rw [prob_not] at hh; linarith
  let ev (z : {x // P x b}) := A.perm z.val b
  have iev : Injective ev := by
    intro x y hxy
    apply Subtype.ext; apply A.class_ext
    have h := (compare_moves _ _ x.2 y.2).1
    change A.perm x.val b = A.perm y.val b at hxy
    rw [hxy, hd_self] at h; linarith
  change (1-2*ρ) * (Nat.card A.Class : ℝ) ≤ _
  rw [Nat.card_eq_fintype_card]
  calc
    _ ≤ prob (fun x ↦ P x b) * Fintype.card A.Class := by gcongr
    _ = _ := prob_mul_card _
    _ ≤ _ := by exact_mod_cast Fintype.card_le_of_injective ev iev

/-- Both the lower cardinality bound and a supply of distinct involutions. -/
theorem corrected_lower : (1-ρ) * Fintype.card U ≤
    Nat.card {x : (S.atlas hr).Class // x*x = 1} := by
  classical
  let A := S.atlas hr
  let : Fintype A.Class := Fintype.ofFinite _
  choose C hc using S.row_class hr
  let f (a : S.Index) : {x : A.Class // x*x = 1} :=
    ⟨C a, A.square_one_of_near (hc a) (S.square a a.2)⟩
  have hf : Injective f := by
    intro a b he
    have he' : C a = C b := congrArg Subtype.val he
    by_contra! hn
    have hsep := S.sep a b a.2 b.2 (fun e ↦ hn (Subtype.ext e))
    have h₁ := hc a
    rw [he'] at h₁
    linarith only [hsep, h₁, hc b, hd_triangle (S.row a) (A.perm (C b)) (S.row b), hd_comm (S.row a) (A.perm (C b))]
  have hb := S.discard
  rw [prob_not] at hb
  change (1-ρ) * Fintype.card U ≤ (Nat.card {x : A.Class // x*x=1} : ℝ)
  rw [Nat.card_eq_fintype_card]
  calc
    _ ≤ prob S.good * Fintype.card U := by gcongr; linarith
    _ = _ := prob_mul_card _
    _ ≤ _ := by exact_mod_cast Fintype.card_le_of_injective f hf

/-- The actual quotient group, not just its order, has exponent dividing two. -/
theorem corrected_elementary : (∀ x : (S.atlas hr).Class, x*x=1) ∧
    (∀ x y : (S.atlas hr).Class, x*y=y*x) := by
  classical
  let H := (S.atlas hr).Class
  let : Fintype H := Fintype.ofFinite _
  have hl : (1-ρ)*(Fintype.card U : ℝ) ≤ Nat.card {x : H // x*x=1} := S.corrected_lower hr
  have hu : (1-2*ρ)*(Nat.card H : ℝ) ≤ Fintype.card U := S.corrected_upper hr
  rw [Nat.card_eq_fintype_card] at hl hu
  have hm : (99/100 : ℝ) * Fintype.card U ≤ Fintype.card {x : H // x*x=1} := by
    apply le_trans _ hl; gcongr; linarith
  have hn : (98/100 : ℝ) * Fintype.card H ≤ Fintype.card U := by
    apply le_trans _ hu; gcongr; linarith
  apply square_one_of_three_quarters (G := H)
  have hpos : 0 < (Fintype.card H : ℝ) := by positivity
  rw [show (fun x : H ↦ x*x ≠ 1) = (fun x ↦ ¬(x*x=1)) from rfl, prob_not]
  have hfrac : (3/4 : ℝ) < prob (fun x : H ↦ x*x=1) := by
    apply lt_of_mul_lt_mul_right (a := (Fintype.card H : ℝ)) _ (by positivity)
    rw [prob_mul_card]
    apply lt_of_lt_of_le _ hm
    linarith only [hn, hpos]
  linarith

include S hr in
/-- Quantitative order bounds after group correction. -/
theorem order_bounds : ∃ k : ℕ,
    (1-ρ)*(Fintype.card U : ℝ) ≤ (2:ℝ)^k ∧ (1-2*ρ)*(2:ℝ)^k ≤ Fintype.card U := by
  classical
  let H := (S.atlas hr).Class
  let : Fintype H := Fintype.ofFinite _
  obtain ⟨k, hk⟩ := card_pow_two_of_square_one (S.corrected_elementary hr).1
  have hk' : (Nat.card H : ℝ) = (2:ℝ)^k := by exact_mod_cast hk
  refine ⟨k, ?_, ?_⟩
  · rw [← hk']; apply (S.corrected_lower hr).trans
    change (Nat.card {x : H // x*x=1} : ℝ) ≤ Nat.card H
    simp only [Nat.card_eq_fintype_card, Nat.cast_le]; exact Fintype.card_subtype_le _
  · rw [← hk']; exact S.corrected_upper hr

end GoodRows
end LatinStability713
#print axioms LatinStability713.GoodRows.delta_dichotomy
#print axioms LatinStability713.GoodRows.corrected_elementary
#print axioms LatinStability713.GoodRows.order_bounds
