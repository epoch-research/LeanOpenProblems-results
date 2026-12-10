import Submission.lower_Relation
import Submission.lower_Template
import Submission.lower_Guarded
import Submission.lower_Grid

/-!
# Extremal lower bound for a large clean power of a finite rooted graph

We use a sampled polynomial graph over the finite extensions of a fixed prime
field. The vertices are `b`-vectors and the edge test has `a` outputs, yielding
the desired number of edges. To rule out a large power, write polynomial nodes
for all `s*b` edges of `s` clean copies. Their vertex coordinates have only
`r*b + s*a*b` free parameters. Recovering `s*a*b` channel coefficients by
interpolation therefore forces a nontrivial relation between the coefficients
and the `s` values of a coordinate of an internal vertex. Guarding against
specializations that kill this relation, we cannot have a large set of distinct
internal labels: every injection of `s` labels would give a zero of the relation.
-/

namespace Erdos571

open Asymptotics Filter SimpleGraph LowerTemplate LowerChannels MvPolynomial

/-- For any rooted simple graph with `r` roots, `a` internal vertices and `b` edges
all touching some internal vertex, every sufficiently high clean power has
extremal number `Ω(n^(2-a/b))`. In particular this half of the exponent bound
does not require balancedness, acyclicity or bipartiteness of the template. -/
theorem clean_power_lower {r a b : ℕ} (T : Template r a b) (ha : 0 < a) (hab : a < b) :
    ∃ B : ℕ, ∀ h > B, (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) - (a : ℝ) / b)) =O[atTop]
      (fun n : ℕ ↦ (extremalNumber n (T.power h) : ℝ)) := by
  classical
  let s := r*b+2
  let m := s*b
  let d := b+2*b
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max (4*d) (m^2*d) + 1)
  let : Fact p.Prime := ⟨hprime⟩
  let F := ZMod p
  have hs₁ : m^2*d < Fintype.card F := by simpa only [F,ZMod.card] using
    ((le_max_right _ _ : m^2*d ≤ max (4*d) (m^2*d)).trans_lt (Nat.lt_of_succ_le hp))
  have hs₂ : 4*d < p := (le_max_left _ _).trans_lt (Nat.lt_of_succ_le hp)
  have hm : 2 ≤ m := le_trans (by omega : 2 ≤ s) (Nat.le_mul_of_pos_right s (ha.trans hab))
  have hmore : Fintype.card (Vars r a b s) + 1 < a*m+s := by
    rw [card_vars, Nat.add_mul]
    have he : s*a*b = a*m := by dsimp [m]; ring
    rw [he]; dsimp [s]; omega
  let w : Fin a := ⟨0,ha⟩
  let obs (j : Fin b) (i : Fin s) : MvPolynomial (Vars r a b s) F := X (.inr (i,w), j)
  choose P hnP hP using fun j : Fin b ↦
    LowerRelation.exists_universal_relation F (T.edgeNodes s F) (obs j) hs₁ hmore
  let Δ := ∏ j : Fin b, LowerGrid.guard (P j)
  have hΔ : Δ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ LowerGrid.guard_ne_zero (hnP j)
  refine ⟨∏ j, ((P j).totalDegree + (s-1)), fun h hlarge ↦ ?_⟩
  apply LowerGuarded.isBigO_of_guard ha hab hm hs₂ Δ hΔ (T.power h)
  intro K _ _ _ c hc hf
  obtain ⟨f⟩ := hf
  have hg (j : Fin b) : aeval c (LowerGrid.guard (P j)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mp _ j (Finset.mem_univ j)
    simpa only [Δ,map_prod] using hc
  apply hlarge.not_ge
  apply LowerGrid.copies_le_of_vanishing_relations (fun i : Fin h ↦ f (.inr (i,w)))
    (internalLabels_injective f w) c P hg
  intro j e
  simpa only [obs, aeval_X, label_inr] using
    hP j K (label f e) c (aeval_edgeNodes_injective F f e) (aeval_edgeNodes_mem F f e)

end Erdos571
