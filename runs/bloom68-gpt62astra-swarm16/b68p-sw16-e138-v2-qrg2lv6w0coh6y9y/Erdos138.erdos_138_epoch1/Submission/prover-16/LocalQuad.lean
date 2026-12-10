import Submission.QLocalConc

/-! # Quadratic row keys and the median-length sparse local row condition -/

open scoped Classical BigOperators
open Finset

namespace Erdos138.LocalQuad

/-- Quadratic in constant, linear, quadratic coefficient order. -/
def eval {R : Type*} [CommRing R] (A B E x : R) : R := A + B*x + E*x^2

private theorem eval_ne_factor {R : Type*} [CommRing R] [IsDomain R]
    {A B E x y : R} (hne : x ≠ y) (h : eval A B E x = eval A B E y) : B + E*(x+y) = 0 := by
  apply (mul_eq_zero.mp (show (x-y) * (B+E*(x+y)) = 0 from ?_)).resolve_left (sub_ne_zero.mpr hne)
  dsimp [eval] at h
  linear_combination h

/-- No value of a quadratic with nonzero leading coefficient occurs three times on
an injectively parameterized set; valid over any integral domain. -/
theorem fiber_card_le_two {ι R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    (S : Finset ι) (param : ι → R) (hp : Set.InjOn param (S : Set ι)) (A B E y : R)
    (hne : E ≠ 0) : (S.filter (fun t => eval A B E (param t) = y)).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := Finset.two_lt_card.mp h
  rw [mem_filter] at ha hb hc
  have hx := eval_ne_factor (A := A) (fun e => hab (hp ha.1 hb.1 e)) (ha.2.trans hb.2.symm)
  have hy := eval_ne_factor (A := A) (fun e => hac (hp ha.1 hc.1 e)) (ha.2.trans hc.2.symm)
  exact hbc <| hp hb.1 hc.1 <| sub_eq_zero.mp ((mul_eq_zero.mp (show E * (param b - param c) = 0 from by linear_combination hx - hy)).resolve_left hne)

/-- The set of quadratic values has at least half the cardinality of the parameter set. -/
theorem half_image {ι R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    (S : Finset ι) (param : ι → R) (hp : Set.InjOn param (S : Set ι)) (A B E : R)
    (hne : E ≠ 0) : S.card ≤ 2 * (S.image (fun t => eval A B E (param t))).card := by
  let g := fun t => eval A B E (param t)
  have hsum := card_eq_sum_card_fiberwise (f := g) (s := S) (t := S.image g) (fun x hx => mem_image_of_mem g hx)
  rw [hsum]
  calc
    _ ≤ ∑ _z ∈ S.image g, 2 := sum_le_sum fun z _ => fiber_card_le_two S param hp A B E z hne
    _ = _ := by simp [g, mul_comm]

theorem zmod_nat_injOn {n ell : ℕ} (hle : n ≤ ell) :
    Set.InjOn (fun t : ℕ => (t : ZMod ell)) (range n : Set ℕ) := by
  intro x hx y hy h
  have hx' : x < ell := (mem_range.mp hx).trans_le hle
  have hy' : y < ell := (mem_range.mp hy).trans_le hle
  simpa only [ZMod.val_natCast_of_lt hx', ZMod.val_natCast_of_lt hy'] using congrArg ZMod.val h

/-- Color bit of a uniform local lookup table (zero is the rare bit). -/
def hit {I : Type*} {L : ℕ} (b : I → Fin L) (i : I) : Bool := decide ((b i).val = 0)

/-- A single medium table has a positive proportion of both colors on every
nonconstant quadratic template of length between `n0` and `k`. -/
def GoodH (ell n0 k L : ℕ) (h : ZMod ell → Fin L) : Prop :=
  ∀ (n : ℕ), n0 ≤ n → n ≤ k → ∀ A B E : ZMod ell, E ≠ 0 → ∀ bit : Bool,
    (n : ℝ) / (8 * L) ≤ ((range n).filter (fun (t : ℕ) => hit h (eval A B E (t : ZMod ell)) = bit)).card

private theorem prob_one {ell n L : ℕ} [Fact ell.Prime] (hn : n ≤ ell) (hL : 2 ≤ L)
    (A B E : ZMod ell) (hE : E ≠ 0) (b : Bool) :
    QLocal.prob (fun h : ZMod ell → Fin L =>
      (((range n).filter (fun (t : ℕ) => hit h (eval A B E (t : ZMod ell)) = b)).card : ℝ) < (n : ℝ)/(8*L))
      ≤ Real.exp (-(n : ℝ)/(8*L)) := by
  let g (t : ℕ) := eval A B E (t : ZMod ell)
  let s := (range n).image g
  have hn' : n ≤ 2*s.card := by
    simpa only [card_range] using half_image (range n) _ (zmod_nat_injOn hn) A B E hE
  have hs : (n : ℝ)/(8*L) ≤ (s.card : ℝ)/(4*L) := by
    have hl' : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have hz : (n : ℝ) ≤ 2*(s.card : ℝ) := by exact_mod_cast hn'
    field_simp; linarith
  let P (i : ZMod ell) (a : Fin L) := (decide (a.val = 0)) = b
  have hP (i) (_ : i ∈ s) : ∃ a, P i a := by
    cases b
    · exact ⟨⟨1,by omega⟩, by simp [P]⟩
    · exact ⟨⟨0,by omega⟩, by simp [P]⟩
  apply (QLocal.prob_mono _).trans ((QLocal.prob_lower_tail (L := L) (by omega) s P hP).trans (Real.exp_le_exp.mpr _))
  · intro h ht
    apply lt_of_le_of_lt _ (lt_of_lt_of_le ht hs)
    exact_mod_cast show (s.filter fun i => P i (h i)).card ≤ ((range n).filter fun t => hit h (g t) = b).card from by
      apply le_trans _ (card_image_le (f := g))
      apply card_le_card
      intro i hi
      obtain ⟨hiS,hiB⟩ := mem_filter.mp hi
      obtain ⟨t,htn,rfl⟩ := mem_image.mp hiS
      exact mem_image.mpr ⟨t,mem_filter.mpr ⟨htn,hiB⟩,rfl⟩
  · linarith only [hs, show -(s.card : ℝ)/(4*L) = -((s.card : ℝ)/(4*L)) by ring,
                       show -(n : ℝ)/(8*L) = -((n : ℝ)/(8*L)) by ring]

/-- Counting bound required for a single row. -/
theorem prob_not_GoodH {ell n0 k L : ℕ} [Fact ell.Prime] (hk : k ≤ ell) (hL : 2 ≤ L) :
    QLocal.prob (fun h : ZMod ell → Fin L => ¬ GoodH ell n0 k L h) ≤
      (2 * (k+1:ℕ) * (ell:ℝ)^3) * Real.exp (-(n0 : ℝ)/(8*L)) := by
  let I := Fin (k+1) × ZMod ell × ZMod ell × ZMod ell × Bool
  let P (i : I) (h : ZMod ell → Fin L) :=
    let n := i.1.val; let A := i.2.1; let B := i.2.2.1; let E := i.2.2.2.1; let b := i.2.2.2.2
    n0 ≤ n ∧ E ≠ 0 ∧ (((range n).filter (fun (t : ℕ) => hit h (eval A B E (t : ZMod ell)) = b)).card : ℝ) < (n : ℝ)/(8*L)
  apply (QLocal.prob_mono (Q := fun h => ∃ i ∈ (univ : Finset I), P i h) ?_).trans
      ((QLocal.prob_bounded_exists univ P).trans ?_)
  · intro h hh
    unfold GoodH at hh
    push Not at hh
    obtain ⟨n, hn, hnk, A, B, E, hE, b, hb⟩ := hh
    exact ⟨(⟨n,by omega⟩,A,B,E,b),mem_univ _, hn, hE, hb⟩
  · set u := Real.exp (-(n0 : ℝ)/(8*L))
    calc
      _ ≤ ∑ _i : I, u := by
        apply sum_le_sum
        rintro ⟨i,A,B,E,b⟩ _
        by_cases he : E = 0
        · suffices hf : ∀ h, ¬P (i,A,B,E,b) h by
            simp [QLocal.prob, hf, u, Real.exp_nonneg]
          exact fun h hh => hh.2.1 he
        by_cases hi : n0 ≤ i.val
        · apply (QLocal.prob_mono (fun h hh => hh.2.2)).trans
              ((prob_one (by omega : i.val ≤ ell) hL A B E he b).trans _)
          apply Real.exp_le_exp.mpr
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact neg_le_neg (by exact_mod_cast hi)
        · suffices hf : ∀ h, ¬P (i,A,B,E,b) h by
            simp [QLocal.prob, hf, u, Real.exp_nonneg]
          exact fun h hh => hi hh.1
      _ = _ := by simp [I, ZMod.card, nsmul_eq_mul]; ring_nf; simp

end Erdos138.LocalQuad
