import Submission.CommonNeighborProbability

/-!
# Quantitative and eventual target-only P2 pruning

The power estimate is primary. The real-root form and a uniform cutoff choice
are consequences, not additional analytic or extremal hypotheses. Cutoffs are
chosen before the host type, its order, or any density coefficient.
-/

noncomputable section
open scoped Classical

namespace Erdos571.CommonNeighbor
open Finset SimpleGraph TreeCut

namespace LeafCore
variable {A B R : Type*} {m : ℕ}
variable [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
variable (P : LeafCore A B R m)

/-- The stated `1/s`-power form, in one prescribed orientation. -/
theorem P2Tail_le_rpow {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : V → Bool) (hside : ProperColor G side)
    (c : Bool) (t L : ℕ) (hL : P.threshold t < L) {d K : ℝ}
    (hd : (Fintype.card A : ℝ) ≤ d) (hK : 1 ≤ K)
    (hmin : ∀ v, d ≤ (G.degree v : ℝ)) (hmax : ∀ v, (G.degree v : ℝ) ≤ K*d)
    (hfree : P.OrientedFree G side t c) :
    P2Tail G side c L ≤ P.pruningBound t d K L ^ (1 / (Fintype.card A : ℝ)) := by
  have hp := P.P2Tail_pow_le G side hside c t L hL hd hK hmin hmax hfree
  have ht : 0 ≤ P2Tail G side c L := P2Tail_nonneg G side c L
  have hb : 0 ≤ P.pruningBound t d K L := (pow_nonneg ht _).trans hp
  have hs : Fintype.card A ≠ 0 := ne_of_gt Fintype.card_pos
  apply (pow_le_pow_iff_left₀ ht (Real.rpow_nonneg hb _) hs).mp
  simpa only [one_div, Real.rpow_inv_natCast_pow hb hs] using hp

/-- Actual unoriented freeness yields the exact displayed bound for each of
the two prescribed P2 orientations, with the same numerical constants. -/
theorem P2Tail_le_rpow_of_free {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : V → Bool) (hside : ProperColor G side)
    (t L : ℕ) (hL : P.threshold t < L) {d K : ℝ}
    (hd : (Fintype.card A : ℝ) ≤ d) (hK : 1 ≤ K)
    (hmin : ∀ v, d ≤ (G.degree v : ℝ)) (hmax : ∀ v, (G.degree v : ℝ) ≤ K*d)
    (hfree : (RootedGraph.power P.target (Fin t)).Free G) (c : Bool) :
    P2Tail G side c L ≤ P.pruningBound t d K L ^ (1 / (Fintype.card A : ℝ)) :=
  P.P2Tail_le_rpow G side hside c t L hL hd hK hmin hmax
    (P.orientedFree_of_free G side t c hfree)

omit [Nonempty B] in
/-- Choose a fixed heavy threshold and then a fixed degree cutoff. This is a
purely numerical statement, universal in all later choices of the host degree. -/
theorem pruning_cutoffs (t : ℕ) {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) :
    ∃ L D : ℕ, P.threshold t < L ∧ Fintype.card A ≤ D ∧
      ∀ d : ℝ, (D : ℝ) ≤ d → P.pruningBound t d K L < ε ^ Fintype.card A := by
  let q : ℝ := ε ^ Fintype.card A / 2
  have hq : 0 < q := by dsimp [q]; positivity
  let C : ℝ := (Fintype.card A : ℝ) * (P.threshold t - 1 : ℕ) * K
  let b : ℝ := Nat.choose (Fintype.card A) 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  obtain ⟨L, hL⟩ := exists_nat_gt ((P.threshold t : ℝ) + C/q)
  have hLreal : (P.threshold t : ℝ) < L :=
    (le_add_of_nonneg_right (div_nonneg hC hq.le)).trans_lt hL
  have hLnat : P.threshold t < L := by exact_mod_cast hLreal
  have hgap : 0 < (L : ℝ) - P.threshold t := sub_pos.mpr hLreal
  have htail : C / ((L : ℝ) - P.threshold t) < q := by
    apply (div_lt_iff₀ hgap).mpr
    have hh : C/q < (L : ℝ) - P.threshold t := by linarith
    have hh' := (div_lt_iff₀ hq).mp hh
    nlinarith
  obtain ⟨D, hD⟩ := exists_nat_gt ((Fintype.card A : ℝ) + b/q)
  have hDreal : (Fintype.card A : ℝ) ≤ D :=
    ((le_add_of_nonneg_right (div_nonneg hb hq.le)).trans_lt hD).le
  have hDnat : Fintype.card A ≤ D := by exact_mod_cast hDreal
  refine ⟨L, D, hLnat, hDnat, ?_⟩
  intro d hd
  have hdpos : 0 < d := lt_of_lt_of_le
    (by exact_mod_cast (Fintype.card_pos (α := A))) (hDreal.trans hd)
  have hcollision : b/d < q := by
    apply (div_lt_iff₀ hdpos).mpr
    have hs : 0 ≤ (Fintype.card A : ℝ) := Nat.cast_nonneg _
    have hh : b/q < d := by linarith
    have hh' := (div_lt_iff₀ hq).mp hh
    nlinarith
  change b/d + C/((L : ℝ) - P.threshold t) < ε ^ Fintype.card A
  dsimp [q] at htail hcollision
  linarith

universe u

/-- Uniform eventual pruning in every finite actual host, simultaneously for
both individually prescribed orientations. `L` and `D` precede the host type,
its size, and all later density choices in the quantifier order. -/
theorem eventual_P2_pruning (t : ℕ) {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) :
    ∃ L D : ℕ, P.threshold t < L ∧ Fintype.card A ≤ D ∧
      ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (side : V → Bool), ProperColor G side →
        ∀ d : ℝ, (D : ℝ) ≤ d →
          (∀ v, d ≤ (G.degree v : ℝ)) → (∀ v, (G.degree v : ℝ) ≤ K*d) →
          (RootedGraph.power P.target (Fin t)).Free G →
          ∀ c : Bool, P2Tail G side c L < ε := by
  obtain ⟨L, D, hL, hD, hbound⟩ := P.pruning_cutoffs t hK hε
  refine ⟨L, D, hL, hD, ?_⟩
  intro V _ _ G _ side hside d hd hmin hmax hfree c
  have hs : (Fintype.card A : ℝ) ≤ d := (by exact_mod_cast hD : (Fintype.card A : ℝ) ≤ D).trans hd
  have hp := (P.P2Tail_pow_le_of_free G side hside t L hL hs hK hmin hmax hfree c).trans_lt
    (hbound d hd)
  by_contra he
  have hpow := pow_le_pow_left₀ hε.le (le_of_not_gt he) (Fintype.card A)
  exact (not_lt_of_ge hpow) hp

end LeafCore
end Erdos571.CommonNeighbor
