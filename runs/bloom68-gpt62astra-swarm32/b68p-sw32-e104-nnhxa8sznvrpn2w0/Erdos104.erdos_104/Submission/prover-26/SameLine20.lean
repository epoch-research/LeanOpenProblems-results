import Submission.LineInc20
import Submission.VerticalLine20

/-! # Two abscissae on the same line, unrestricted third point

The density estimate counts even all algebraic triples. Split the row second
moment by whether the two hubs have the same abscissa. For each first hub,
dropping its own reach constraint leaves the globally vertical-pencil bound.
-/

noncomputable section
namespace Erdos104.SameLine20
open Finset Filter LineWord20 LineInc20

abbrev Triple := ℝ × ℝ × ℂ

open Classical in
def triples (A B : Finset ℝ) (C : Finset ℂ) : Finset Triple :=
  (A ×ˢ (B ×ˢ C)).filter fun p => Rel p.2.2 p.1 p.2.1

@[simp] lemma mem_triples {A B : Finset ℝ} {C : Finset ℂ} {p : Triple} : p ∈ triples A B C ↔
    p.1 ∈ A ∧ p.2.1 ∈ B ∧ p.2.2 ∈ C ∧ Rel p.2.2 p.1 p.2.1 := by simp [triples,and_assoc]

private def Reach (B : Finset ℝ) (a : ℝ) (c : ℂ) : Prop := ∃ b ∈ B, Rel c a b
open Classical in
private def row (B : Finset ℝ) (C : Finset ℂ) (a : ℝ) := C.filter (Reach B a)
private def Shared (B : Finset ℝ) (a : ℝ) (w : Word) := Reach B a w.1 ∧ Reach B a w.2
open Classical in
private def common (A B : Finset ℝ) (w : Word) := A.filter fun x => Shared B x w

private lemma sq_same_first {a x b : ℝ} {c : ℂ} (hc : c.im ≠ 0)
    (h₁ : Rel c a b) (h₂ : Rel c x b) : (a-c.re)^2 = (x-c.re)^2 := by
  have hz : 0 < (b-c.re)^2+c.im^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hc)
  exact add_right_cancel (mul_right_cancel₀ hz.ne' (h₁.trans h₂.symm))
private lemma sq_same_second {a b y : ℝ} {c : ℂ} (hc : c.im ≠ 0)
    (h₁ : Rel c a b) (h₂ : Rel c a y) : (b-c.re)^2 = (y-c.re)^2 := by
  have hz : 0 < (a-c.re)^2+c.im^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hc)
  exact add_right_cancel (mul_left_cancel₀ hz.ne' (h₁.trans h₂.symm))

private lemma count_rows (A B : Finset ℝ) (C : Finset ℂ) (hC : ∀ c∈C, c.im ≠ 0) :
    (triples A B C).card ≤ 2 * ∑ a ∈ A, (row B C a).card := by
  classical
  let T := (A ×ˢ C).filter fun p => Reach B p.1 p.2
  have ht : T.card = ∑ a ∈ A, (row B C a).card := by simp only [T,row,card_filter,sum_product]
  rw [← ht]
  apply card_le_mul_card_image_of_maps_to (f:=fun p : Triple => (p.1,p.2.2)) ?_ 2 ?_
  · intro p hp
    obtain ⟨ha,hb,hc,hr⟩ := mem_triples.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,hc⟩,p.2.1,hb,hr⟩
  · rintro ⟨a,c⟩ hmem
    obtain ⟨hm,b,_,hb⟩ := mem_filter.mp hmem
    have hn := hC c (mem_product.mp hm).2
    apply (Finset.card_le_card (t := {(a,b,c),(a,2*c.re-b,c)}) ?_).trans card_le_two
    intro p hp
    obtain ⟨hp,eq⟩ := mem_filter.mp hp
    obtain ⟨_,_,_,hr⟩ := mem_triples.mp hp
    rcases p with ⟨a',b',c'⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq_same_second hn hr hb) with e|e
    · exact mem_insert.mpr (.inl (by congr 2; linarith))
    · exact mem_insert.mpr (.inr (mem_singleton.mpr (by congr 2; linarith)))

private lemma row_energy (A B : Finset ℝ) (C : Finset ℂ) :
    ∑ a∈A, (row B C a).card ^ 2 = ∑ w ∈ C ×ˢ C, (common A B w).card := by
  classical
  have hh (a : ℝ) : (C ×ˢ C).bipartiteAbove (Shared B) a = (row B C a) ×ˢ (row B C a) := by
    ext; simp [row,Shared,and_left_comm,and_assoc]
  have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=A) (t:=C×ˢC) (Shared B)
  simpa [hh,card_product,sq,common,bipartiteBelow,-Finset.mem_bipartiteAbove] using e

private lemma common_le (A B : Finset ℝ) (w : Word) (hr : Regular w) :
    (common A B w).card ≤ (queries (B.orderEmbOfFin rfl) w).card := by
  classical
  let X := B.orderEmbOfFin rfl
  have find (b : ℝ) (hb : b ∈ B) : ∃ i, X i = b := (B.range_orderEmbOfFin rfl).ge hb
  apply card_le_card_of_forall_subsingleton (fun a (z : Fin B.card × Fin B.card) =>
    Rel w.1 a (X z.1) ∧ Rel w.2 a (X z.2))
  · intro a ha
    obtain ⟨⟨b,hb,h⟩,b',hb',h'⟩ := (mem_filter.mp ha).2
    obtain ⟨i,rfl⟩ := find b hb; obtain ⟨j,rfl⟩ := find b' hb'
    exact ⟨(i,j),qmem.mpr (eval_H_of_rel h h'),h,h'⟩
  · intro z _ a ha b hb
    have h₁ := sq_same_first hr.1 ha.2.1 hb.2.1
    have h₂ := sq_same_first hr.2.1 ha.2.2 hb.2.2
    by_contra hab
    apply mul_ne_zero (sub_ne_zero.mpr hr.2.2) (sub_ne_zero.mpr hab)
    linear_combination (h₂ - h₁)/2

open Classical in
private lemma vertical_count (A B : Finset ℝ) (C : Finset ℂ) (u : ℝ) :
    ∑ d ∈ C.filter (fun d => d.re = u), (A.filter (fun a => Reach B a d)).card ≤
      (VerticalLine20.signedTriples u A B ((C.filter fun d => d.re = u).image Complex.im)).card := by
  let U := C.filter fun d => d.re = u
  let S := (U ×ˢ A).filter fun p => Reach B p.2 p.1
  have he : S.card = ∑ d ∈ U, (A.filter (fun a => Reach B a d)).card := by
    simp only [S,card_filter,sum_product]
  change _ ≤ (VerticalLine20.signedTriples u A B (U.image Complex.im)).card
  rw [← he]
  apply card_le_card_of_forall_subsingleton (fun p : ℂ × ℝ => fun q : ℝ × ℝ × ℝ =>
    p.1.re=u ∧ q.1 = p.2 ∧ q.2.2 = p.1.im)
  · rintro ⟨d,a⟩ hp
    obtain ⟨hm,b,hb,h⟩ := mem_filter.mp hp
    obtain ⟨hd,ha⟩ := mem_product.mp hm
    have hu := (mem_filter.mp hd).2
    refine ⟨(a,b,d.im),mem_filter.mpr ⟨mem_product.mpr ⟨ha, mem_product.mpr ⟨hb,mem_image_of_mem _ hd⟩⟩,?_⟩,
      hu,rfl,rfl⟩
    simpa only [← hu,VerticalLine20.Rel,LineWord20.Rel] using h
  · rintro q _ ⟨d,a⟩ h₁ ⟨c,b⟩ h₂
    exact Prod.ext (Complex.ext (h₁.2.1.trans h₂.2.1.symm) (h₁.2.2.2.symm.trans h₂.2.2.2))
      (h₁.2.2.1.symm.trans h₂.2.2.1)


private def eqWords (C : Finset ℂ) := (C ×ˢ C).filter fun p => p.1.re = p.2.re

private lemma split_words (C : Finset ℂ) : eqWords C ∪ offWords C = C ×ˢ C :=
  filter_union_filter_not_eq _ _

private lemma eq_word_count {n D : ℕ} (A B : Finset ℝ) (C : Finset ℂ)
    (hVert : ∀ u, D*(VerticalLine20.signedTriples u A B
      ((C.filter fun d => d.re = u).image Complex.im)).card ≤ n^2) :
    D * ∑ w ∈ eqWords C, (common A B w).card ≤ C.card * n^2 := by
  classical
  have he : ∑ w ∈ eqWords C, (common A B w).card =
      ∑ c ∈ C, ∑ d ∈ C.filter (fun d => d.re = c.re), (common A B (c,d)).card := by
    simp only [eqWords,sum_filter,sum_product,eq_comm]
  rw [he,mul_sum]
  apply C.sum_le_card_nsmul
  intro c _
  have hv := vertical_count A B C c.re
  have hr : ∑ d ∈ C.filter (fun d => d.re = c.re), (common A B (c,d)).card ≤
      ∑ d ∈ C.filter (fun d => d.re = c.re), (A.filter fun a => Reach B a d).card :=
    sum_le_sum fun _ _ => Finset.card_le_card (fun a ha => mem_filter.mpr
      ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.2⟩)
  exact (Nat.mul_le_mul_left D (hr.trans hv)).trans (hVert c.re)

/-- Uniform estimate for *all* scalar triples arising from two points on the
same horizontal line and boundedly close, noncollinear third hubs. -/
theorem triples_littleO (K : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ (A B : Finset ℝ) (C : Finset ℂ),
    A.card ≤ n → B.card ≤ n → C.card ≤ n → (∀ c ∈ C, 0 < c.im^2 ∧ c.im^2 < 4) →
    K * (triples A B C).card ≤ n^2 := by
  classical
  let D := 8*(K+1)^2
  have hD : 0 < D := by dsimp [D]; positivity
  filter_upwards [off_sum_eventually D hD,VerticalLine20.signedTriples_littleO D] with n hn hcol
  intro A B C hA hB hC hpos
  have hne (c) (hc : c ∈ C) : c.im ≠ 0 := by
    intro he; have h := (hpos _ hc).1; simp [he] at h
  have hv := eq_word_count A B C (n:=n) (D:=D) (fun u => hcol u A B _ hA hB
    (card_image_le.trans ((card_filter_le ..).trans hC)) (fun v hv => by
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hv
      exact hpos _ (mem_filter.mp hc).1))
  have hoff : D * ∑ w ∈ offWords C, (common A B w).card ≤ n^3 := by
    apply (Nat.mul_le_mul_left D (Finset.sum_le_sum fun w hw => ?_)).trans
      (hn (B.orderEmbOfFin rfl) C hB hC hne)
    obtain ⟨hh,hab⟩ := mem_filter.mp hw; obtain ⟨hc,hd⟩ := mem_product.mp hh
    exact common_le A B w ⟨hne _ hc,hne _ hd,hab⟩
  have her : D * ∑ a ∈ A, (row B C a).card^2 ≤ 2*n^3 := by
    rw [row_energy,←split_words C, sum_union (by exact disjoint_filter_filter_not ..),Nat.mul_add]
    have hdiag := hv.trans (Nat.mul_le_mul_right (n^2) hC)
    nlinarith only [hdiag,hoff]
  let M := (triples A B C).card
  let E := ∑ a ∈ A, (row B C a).card^2
  have hM : M^2 ≤ 4*n*E := by
    calc _ ≤ (2 * ∑ a ∈ A, (row B C a).card)^2 := Nat.pow_le_pow_left (count_rows A B C hne) _
         _ = 4*(∑ a ∈ A, (row B C a).card)^2 := by ring
         _ ≤ 4*(A.card*E) := Nat.mul_le_mul_left _ sq_sum_le_card_mul_sum_sq
         _ ≤ _ := by rw [←Nat.mul_assoc]; gcongr
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (Nat.zero_le _)
  calc (K*(triples A B C).card)^2 ≤ (K+1)^2*M^2 := by rw [mul_pow]; gcongr; omega
       _ ≤ _ := Nat.mul_le_mul_left _ hM
       _ = n*((4*(K+1)^2)*E) := by ring
       _ ≤ n * n^3 := by
         apply Nat.mul_le_mul_left
         change (8*(K+1)^2)*E ≤ 2*n^3 at her
         nlinarith only [her]
       _ = (n^2)^2 := by ring

end Erdos104.SameLine20
