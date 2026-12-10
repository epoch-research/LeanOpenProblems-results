import Submission.CFSuffices
import Submission.UpperAnalytic
import Submission.Regularization
import Submission.Lower.Power

/-!
# Realization by powers of a fixed pattern

The induction constructs one pattern whose upper bound holds for every positive
power.  The lower bound then chooses the power used for the final forbidden graph.
-/

namespace Erdos571

open SimpleGraph Filter Lower
open scoped Classical Asymptotics

/-- The data retained by the induction. -/
structure FamilyWitness (β : ℚ) where
  r : ℕ
  a : ℕ
  b : ℕ
  P : Pattern r a b
  color : Fin r ⊕ Fin a → Bool
  ha : 0 < a
  hr : 0 < r
  hab : a ≤ b
  degreeExponent : β = 1 - (a : ℚ) / b
  properColor : ∀ e, color (P.src e) ≠ color (P.dst e)
  bothColors : ∀ q : Bool, ∃ u : Fin a, color (.inr u) = q
  connected : ∀ t : ℕ, 0 < t → (P.power t).Connected
  upper : ∀ t : ℕ, 0 < t → EdgeBound (P.power t) (β : ℝ)

private lemma power_bipartite {a b r : ℕ} (P : Pattern r a b) (color : Fin r ⊕ Fin a → Bool)
    (h : ∀ e, color (P.src e) ≠ color (P.dst e)) (t : ℕ) : (P.power t).IsBipartite := by
  let c : Fin r ⊕ Fin t × Fin a → Bool := Sum.elim (fun v => color (.inl v)) (fun v => color (.inr v.2))
  have he (j : Fin t) (v : Fin r ⊕ Fin a) : c (node j v) = color v := by cases v <;> rfl
  refine ⟨Coloring.mk (fun v => finTwoEquiv.symm (c v)) ?_⟩
  rintro v w ⟨j,e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · simpa only [ne_eq, Equiv.apply_eq_iff_eq, he] using h e
  · simpa only [ne_eq, Equiv.apply_eq_iff_eq, he] using (h e).symm

/-- Extract a single finite bipartite graph on a `Fin q` from the inductive data. -/
theorem FamilyWitness.realizes {β : ℚ} (W : FamilyWitness β) : HasExponent571 (1 + β) := by
  classical
  obtain ⟨t, ht, lower⟩ := W.P.exists_power_lower W.ha W.hab
  let T := W.P.power t
  let e := Fintype.equivFin (Fin W.r ⊕ Fin t × Fin W.a)
  let G := T.map e.toEmbedding
  let iso : T ≃g G := Iso.map e T
  refine ⟨_, G, (colorable_congr iso).mp (power_bipartite W.P W.color W.properColor t), ?_⟩
  have he (n : ℕ) : extremalNumber n T = extremalNumber n G := extremalNumber_congr_right iso
  have expon : ((1+β:ℚ):ℝ) = 2 - (W.a : ℝ) / W.b := by
    conv_lhs => rw [W.degreeExponent]
    push_cast; ring
  constructor
  · simpa only [Rat.cast_add, Rat.cast_one, ← he] using (W.upper t ht).bigO
  · simpa only [expon, ← he] using lower

theorem transfer_with_reg {V X : Type*} {F : SimpleGraph V} {H : SimpleGraph X}
    {β : ℝ} {k : ℕ} (hβ : 0 ≤ β) (hb : β < 1) (hk : 0 < k)
    (old : EdgeBound F β) (alt : RegAlternative F H k) :
    EdgeBound H (1 / ((k : ℝ) + 1 - β)) := by
  apply edgeBound_transfer hβ hb hk old alt
  have h : 1 < (k : ℝ) + 1 - β := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  exact Regularization.regularize _ (one_div_pos.mpr (by linarith)) ((div_lt_one (by linarith)).2 h)

/-- Arithmetic of the edge count in the construction: replace `b` edges by paths of
length `k`, then add one anchor edge for each old interior vertex. -/
theorem extension_exponent {a b k : ℕ} (hk : 0 < k) (hb : 0 < b) :
    1 / ((k:ℚ) + 1 - (1 - (a:ℚ)/b)) = 1 - ((a + (k-1)*b : ℕ) : ℚ) / (k*b+a : ℕ) := by
  have hb' : (0:ℚ) < b := by exact_mod_cast hb
  have hk' : (0:ℚ) < k := by exact_mod_cast hk
  have hk1 : 1 ≤ k := hk
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk1]
  push_cast
  have hden : (0:ℚ) < (k : ℚ) * b + a := by positivity
  have hden' : (0:ℚ) < (b : ℚ) * k + a := by positivity
  field_simp [ne_of_gt hden, ne_of_gt hden']
  ring_nf
  field_simp
  ring

end Erdos571
