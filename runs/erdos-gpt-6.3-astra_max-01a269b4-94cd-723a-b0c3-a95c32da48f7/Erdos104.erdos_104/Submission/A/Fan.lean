import Submission.A.Case
import Submission.A.Compare
import Submission.A.Bracket
import Submission.A.Scale

noncomputable section
namespace Erdos104.A
open Erdos104 D Cu

namespace FanAux

private lemma widen {K L x y : ℝ} (hk : 1 ≤ K) (hl : K ≤ L) (h : cmp K x y) : cmp L x y := by
  have hx := pos_of_mul_pos_right (h.1.trans_le h.2.2) (zero_le_one.trans hk)
  exact ⟨h.1, h.2.1.trans (mul_le_mul_of_nonneg_right hl h.1.le),
    h.2.2.trans (mul_le_mul_of_nonneg_right hl hx.le)⟩

/-- The square case gives a first-coordinate label for the middle scale itself. -/
private lemma sqrt_cmp {R m t : ℝ} (hr : 1 ≤ R) (ht : 0 < t) (h : cmp R m (t*t)) :
    cmp R (Real.sqrt m) t := by
  have hr0 := zero_le_one.trans hr
  have hm := pos_of_mul_pos_right (h.1.trans_le h.2.2) hr0
  have hr2 : R ≤ R^2 := by rw [pow_two]; exact le_mul_of_one_le_left hr0 hr
  refine ⟨ht, ?_, ?_⟩
  · apply le_of_sq_le_sq _ (mul_nonneg hr0 ht.le)
    rw [Real.sq_sqrt hm.le, mul_pow, pow_two t]
    exact h.2.1.trans (mul_le_mul_of_nonneg_right hr2 h.1.le)
  · apply le_of_sq_le_sq _ (mul_nonneg hr0 (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt hm.le, pow_two t]
    exact h.2.2.trans (mul_le_mul_of_nonneg_right hr2 hm.le)

/-- Fix the finite choice of labels on a dense subsystem before applying `scale`. -/
private lemma colored {ι : Type} [Finite ι] [Nonempty ι] {K R : ℝ} (hk : 1 ≤ K) (hr : 1 ≤ R)
    (h : Dense (fun d E => ∃ (v : ℕ → ℝ) (u w : ι → ℕ → ℝ), ∀ e ∈ E,
      cmp K (d.g e) (v (mid e)) ∧
      ∃ s : ι, cmp R (u s (fst e)) (v (mid e) * w s (lst e)))) : Banded := by
  let J := max K R
  let P (d : Draw) (E : System) := ∃ u v w : ℕ → ℝ, ∀ e ∈ E,
    0 < w (lst e) ∧ cmp J (d.g e) (v (mid e)) ∧ cmp J (u (fst e)) (v (mid e) * w (lst e))
  suffices hp : Dense P from scale hp J (hk.trans (le_max_left K R)) (fun _ _ _ _ h => h)
  refine (h.pass (R := fun _ : ι => P) ?_).choose_spec
  rintro d E _ _ ⟨v, u, w, hv⟩
  choose! q hq using fun e he => (hv e he).2
  refine ⟨q, ?_⟩
  intro s F hs _ hc
  refine ⟨u s, v, w s, ?_⟩
  intro e he
  have ht := (hv e (hs he)).1
  have hu := hq e (hs he)
  rw [hc e he] at hu
  exact ⟨pos_of_mul_pos_right hu.1 ht.1.le, widen hk (le_max_left K R) ht,
    widen hr (le_max_right K R) hu⟩

end FanAux

open FanAux in
theorem fan_band (K : ℝ) (hk : 1 ≤ K) : ∃ R : ℝ, 1 ≤ R ∧ (Dense (Fan K R) → Banded) := by
  obtain ⟨R, hr, compare⟩ := fan_param K hk
  refine ⟨R, hr, ?_⟩
  intro h
  apply colored (ι := Bool × Option Bool) hk hr
  apply (bracket h R hr).imp
  rintro d E _ _ ⟨E₀, i, j, hgood, ⟨rev, o, q, v, tip⟩, hs, hb⟩
  -- The first sign chooses a common reference. No second sign means the square case.
  let ref (s : Bool) := foot (d.a i) (d.c j) s
  let u (s : Bool × Option Bool) (x : ℕ) : ℝ :=
    let m := miss (d.a x) (ref s.1)
    match s.2 with
    | none => Real.sqrt m
    | some _ => m
  let w (s : Bool × Option Bool) (z : ℕ) : ℝ :=
    match s.2 with
    | none => 1
    | some t => len (foot (d.a i) (d.c z) t - ref s.1)
  refine ⟨v, u, w, ?_⟩
  intro e he
  have ht := tip e (hs he)
  refine ⟨ht.wide, ?_⟩
  obtain ⟨f, hf, g, hg, hfm, hgm, hfi, hgj, hne, hsep⟩ := hb e he
  have hdist : 0 < len (d.p e - d.p f) := by
    refine lt_of_le_of_ne (len_nn _) (fun hz => hne (hgood.ip (hs he) hf ?_))
    exact sub_eq_zero.mp (len_eq_zero.mp hz.symm)
  have tf := tip f hf
  have tg := tip g hg
  rw [Draw.y, hfm, Draw.x, hfi] at tf
  rw [Draw.y, hgm, Draw.z, hgj] at tg
  obtain ⟨s, hcmp⟩ := compare ht tf tg hdist hsep
  rcases hcmp with hm | ⟨t, hm⟩
  · refine ⟨(s, none), ?_⟩
    simpa only [w, mul_one] using sqrt_cmp hr ht.wide.1 hm
  · exact ⟨(s, some t), hm⟩

end Erdos104.A
