import Submission.NonFano.Ready

/-! # Exact conditional law of a three-leaf test

At a nonisolated center of degree `d`, a test on the red, first blue and
second blue has probability `#triples / d³`, with replacement. Multiplying
by the center weight and summing gives an unweighted sum of `#triples / d`
divided by `Z`. Isolated vertices need no choice of a default neighbor.
-/

namespace NonFano.StarTest
open Finset

private def firstThree : Fin 3 ↪ Option (Fin 4) where
  toFun := ![none, some 0, some 1]
  inj' := by decide

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

open scoped Classical in
/-- Ordered triples of neighbors passing any supplied test. -/
noncomputable def testedTriples (P : V → V → V → Prop) (w : V) : Finset (V × V × V) :=
  ((G.neighborFinset w) ×ˢ ((G.neighborFinset w) ×ˢ (G.neighborFinset w))).filter
    (fun t => P t.1 t.2.1 t.2.2)

private theorem triple_atom (w : V) (hw : 0 < G.degree w) (t : V × V × V) :
    mass (fun f : Option (Fin 4) → V => ∏ p, leafWt G w (f p))
      (fun f => (f none, f (some 0), f (some 1)) = t) =
    leafWt G w t.1 * leafWt G w t.2.1 * leafWt G w t.2.2 := by
  let v : Fin 3 → V := ![t.1,t.2.1,t.2.2]
  have he : (fun f : Option (Fin 4) → V => (f none, f (some 0), f (some 1)) = t) =
      fun f => ∀ j, f (firstThree j) = v j := by
    funext f; apply propext
    constructor
    · rintro rfl j; fin_cases j <;> rfl
    · intro h; exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))
  rw [he, mass_pi_embed (fun _ => leafWt G w) (fun _ => sum_leafWt G w hw) firstThree (fun j x => x = v j)]
  simp [Fin.prod_univ_three, mass, sum_filter, v]

/-- Disintegration at a specified positive-degree center. -/
theorem three_leaf_slice (P : V → V → V → Prop) (w : V) (hw : 0 < G.degree w) :
    mass (fun f : Option (Fin 4) → V => ∏ p, leafWt G w (f p))
      (fun f => P (f none) (f (some 0)) (f (some 1))) =
    ((testedTriples G P w).card : ℝ) / (G.degree w : ℝ)^3 := by
  classical
  rw [show mass _ (fun f : Option (Fin 4) → V => P (f none) (f (some 0)) (f (some 1))) = _ from
    mass_map (fun f : Option (Fin 4) → V => ∏ p, leafWt G w (f p)) (fun f => (f none,f (some 0),f (some 1)))
      (fun t => P t.1 t.2.1 t.2.2)]
  simp_rw [triple_atom G w hw]
  let U := univ.filter (fun t : V × V × V => P t.1 t.2.1 t.2.2)
  let A (t : V × V × V) := G.Adj w t.1 ∧ G.Adj w t.2.1 ∧ G.Adj w t.2.2
  have hf : U.filter A = testedTriples G P w := by
    ext; simp [A, U, testedTriples]; tauto
  calc
    _ = ∑ t ∈ U, if A t then ((G.degree w : ℝ)^3)⁻¹ else 0 := by
      apply sum_congr rfl; intro t _
      by_cases hx : G.Adj w t.1 <;> by_cases hy : G.Adj w t.2.1 <;> by_cases hz : G.Adj w t.2.2 <;>
        simp [leafWt, A, hx, hy, hz, pow_succ, mul_assoc]
    _ = _ := by rw [← sum_filter, hf]; simp [div_eq_mul_inv]

/-- Multiply the conditional law by the degree-square bias. The harmless
`max 1` convention is convenient for counting at zero-degree vertices. -/
theorem probStar_three_eq (P : V → V → V → Prop) :
    probStar G (fun s : Star 4 V => P s.red (s.blue 0) (s.blue 1)) =
      (∑ w, ((testedTriples G P w).card : ℝ) / max 1 (G.degree w : ℝ)) / Z G := by
  rw [show probStar G (fun s : Star 4 V => P s.red (s.blue 0) (s.blue 1)) = _ from
    probStar_slice G (fun _ (f : Option (Fin 4) → V) => P (f none) (f (some 0)) (f (some 1))), sum_div]
  apply sum_congr rfl; intro w _; by_cases hw : 0 < G.degree w
  · have hd : (1 : ℝ) ≤ G.degree w := by exact_mod_cast hw
    rw [three_leaf_slice G P w hw, max_eq_right hd, rootWt]
    have hn : (G.degree w : ℝ) ≠ 0 := (zero_lt_one.trans_le hd).ne'
    by_cases hz : Z G = 0
    · simp [hz]
    · field_simp
  · have hd := Nat.eq_zero_of_not_pos hw
    have hn : G.neighborFinset w = ∅ := card_eq_zero.mp (by simpa using hd)
    simp [rootWt, hd, testedTriples, hn]

end NonFano.StarTest
