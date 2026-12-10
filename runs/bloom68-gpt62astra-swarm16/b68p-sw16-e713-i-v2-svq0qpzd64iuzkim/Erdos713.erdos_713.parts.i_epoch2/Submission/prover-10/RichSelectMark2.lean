import Submission.RichSelect2
import Submission.RichGreedy14

/-! # From weighted leader selection to a marked copy

The sampled unary dart carries an actual page palette. The test on an ordered
pair of heads is a *local oracle*: after seeing the entire forbidden set, it
must be possible to place one incidence avoiding that set. Selection therefore
produces exactly the separation and oracle inputs to the greedy placement lemma.
Only the logical endpoints are polarized; the host graph is arbitrary.
-/

open scoped Classical
open Finset SimpleGraph Erdos713.Mark

namespace E713.RichSelect

variable {U I D P V : Type*} {G : SimpleGraph V} {m d : ℕ}

/-- A single incidence, with prescribed heads `A` on `false` and `B` on `true`,
whose four palette footprints avoid `T`. -/
abbrev LiftPair (G : SimpleGraph V) (m : ℕ) (A B : V) (T : Finset V) : Prop :=
  ∃ Q : IncPalette G m (Bool.rec (motive := fun _ => V) A B), Disjoint Q.foot T

/-- `T` is chosen *before* the avoiding incidence, and may contain either head. -/
def Good (G : SimpleGraph V) (m K : ℕ) (A B : V) : Prop :=
  ∀ T : Finset V, T.card ≤ K → LiftPair G m A B T

/-- Use a `Bool`-indexed head map directly, in either direction, with no casts of palettes. -/
theorem liftPair_iff (heads : Bool → V) (T : Finset V) :
    LiftPair G m (heads false) (heads true) T ↔
      ∃ Q : IncPalette G m heads, Disjoint Q.foot T := by
  have h : Bool.rec (motive := fun _ => V) (heads false) (heads true) = heads := by
    funext s; cases s <;> rfl
  rw [LiftPair, h]

/-- Direct two-arm constructor for an oracle supplier. No separation is needed
between the two palettes on the *same* arm. -/
theorem liftPair_of_arms {A B a b : V} {T : Finset V} (x y : Bool → V)
    (L : ∀ z, PagePalette G m a (x z)) (R : ∀ z, PagePalette G m b (y z))
    (hA : ∀ z, G.Adj A (x z)) (hB : ∀ z, G.Adj B (y z)) (hab : G.Adj a b)
    (hx : x false ≠ x true) (hy : y false ≠ y true)
    (cross : ∀ z z', Disjoint (L z).foot (R z').foot)
    (avoidL : ∀ z, Disjoint (L z).foot T) (avoidR : ∀ z, Disjoint (R z).foot T) :
    LiftPair G m A B T := by
  let Q : IncPalette G m (Bool.rec (motive := fun _ => V) A B) :=
    { anchor := Bool.rec a b
      witness := Bool.rec x y
      pal := fun | false => L | true => R
      link := fun | false => hA | true => hB
      matching := hab
      sib := fun | false => hx | true => hy
      cross := cross }
  refine ⟨Q, (disjoint_biUnion_left _ _ _).2 ?_⟩
  rintro ⟨s, z⟩ _
  cases s with
  | false => exact avoidL z
  | true => exact avoidR z

/-- The forbidden-set budget used by `Erdos713.Mark.of_incidence_oracles`. -/
abbrev oracleBudget (U I : Type*) [Fintype U] [Fintype I] (m : ℕ) : ℕ :=
  (Fintype.card U + 4 * Fintype.card I) * (2 * m + 2)

/-- Read the classical head marginal using the caller's equality test. -/
theorem row_eq_sum_ite [Fintype D] [DecidableEq V] (w : D → ℝ) (head : D → V) (A : V) :
    row w head A = ∑ e, if head e = A then w e else 0 := by
  refine sum_congr rfl fun e _ => ?_
  by_cases h : head e = A <;> simp [h]

/-- The selector's classical penalty agrees with a raw sum using *any*
decidability instance for the pair test (in particular, finset disjointness). -/
theorem pairEval_penalty_eq_sum [Fintype D] (x y : D → ℝ) (ok : D → D → Prop) [DecidableRel ok] :
    pairEval x y (fun a b => penalty (ok a b)) =
      ∑ a, ∑ b, x a * y b * (if ok a b then 0 else 1) := by
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h : ok a b <;> simp [penalty, h]

variable [Fintype U] [Fintype I] [Fintype D] [Fintype P] [Fintype V] [DecidableEq V]

/-- A per-pivot collision bound on actual unary footprints and an unnormalized
bad-head-pair mass bound suffice for an ordinary marked copy. Normalization
and collision bounds are needed only at positive pivot mass. -/
theorem mark_of_leader_bounds (side : U → Bool) (ends : I → Bool → U)
    (hside : ∀ i s, side (ends i s) = s) (hm : 2 * d + 3 ≤ m)
    (M : P → Bool → ℝ) (hM : ∀ p s, 0 ≤ M p s)
    (σ : P → Bool → V → ℝ) (w : P → Bool → D → ℝ)
    (hn : ∀ p s e, 0 ≤ w p s e)
    (hw : ∀ p, 0 < pivotMass M p → ∀ s, ∑ e, w p s e = 1)
    (head tip : D → V) (palette : ∀ e, PagePalette G m (head e) (tip e))
    (hrow : ∀ p s A, M p s * (∑ e, if head e = A then w p s e else 0) = σ p s A)
    {ρ β : ℝ} (hρ : 0 ≤ ρ)
    (hu : ∀ p, 0 < pivotMass M p → ∀ s t, (∑ a, ∑ b,
      w p s a * w p t b * (if Disjoint (palette a).foot (palette b).foot then 0 else 1)) ≤ ρ)
    (hi : (∑ A, ∑ B, if Good G m (oracleBudget U I m) A B then 0 else pairMass σ A B) ≤ β)
    (hb : (Fintype.card U : ℝ)^2 * (ρ * (∑ p, pivotMass M p)) +
      (Fintype.card I : ℝ) * β < ∑ p, pivotMass M p) : H ends d ⊑ G := by
  obtain ⟨_, f, _, _, hsep, hgood⟩ := choose_leaders side ends hside M hM σ w hn hw head
    (fun p s A => by rw [row_eq_sum_ite]; exact hrow p s A) (fun e => (palette e).foot)
    (Good G m (oracleBudget U I m)) hρ (fun p hp s t => by
      rw [pairEval_penalty_eq_sum]; exact hu p hp s t) hi hb
  refine of_incidence_oracles ends hm (fun u => head (f u)) (fun u => tip (f u))
    (fun u => palette (f u)) hsep ?_
  intro i T hT
  exact (liftPair_iff (fun s => head (f (ends i s))) T).1 (hgood i T hT)

end E713.RichSelect
