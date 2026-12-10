import Submission.Transfer
import Submission.Lower

/-!
# Realization by one graph

Use the inverse recursion on the reduced fraction `a/b = 2-α`.  Its family
of graph patterns has the upper bound at every fixed multiplicity. The field
construction determines one multiplicity giving the matching lower bound.
-/

namespace Erdos571
open SimpleGraph Filter Asymptotics

/-- Forget the indexing and orientation of the edges of a pattern. -/
def Pat.graph (F : Pat) : SimpleGraph F.V where
  Adj v w := ∃ i : F.E, (F.l i = v ∧ F.r i = w) ∨ (F.l i = w ∧ F.r i = v)
  symm := ⟨fun _ _ ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
  loopless := ⟨by
    rintro v ⟨i, hi⟩
    have h : F.l i = F.r i := hi.elim (fun h => h.1.trans h.2.symm) (fun h => h.1.trans h.2.symm)
    have := congrArg F.side h
    simp [F.side_l, F.side_r] at this⟩

theorem Pat.graph_bipartite (F : Pat) : F.graph.IsBipartite := by
  let c : F.graph.Coloring Bool := Coloring.mk F.side (by
    rintro v w ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [F.side_l, F.side_r])
  simpa only [Fintype.card_bool] using c.colorable

theorem Pat.graph_contains_iff (F : Pat) {X : Type} (G : SimpleGraph X) : F.graph ⊑ G ↔ F.In G := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f.toHom, f.injective, fun e => f.toHom.map_adj ⟨e, Or.inl ⟨rfl,rfl⟩⟩⟩
  · rintro ⟨f,hf,he⟩
    refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
    rintro v w ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact he e
    · exact (he e).symm

/-- The threshold form of the pattern upper bound implies the usual big-O bound. -/
theorem Pat.upper_graph {F : Pat} {x : ℝ} (h : F.Upper x) :
    IsBigO atTop (fun n : ℕ => (extremalNumber n F.graph : ℝ)) (fun n : ℕ => (n : ℝ)^(1+x)) := by
  classical
  obtain ⟨C,hC,h⟩ := h
  apply IsBigO.of_bound C <| Eventually.of_forall fun n => ?_
  rw [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  rw [← Fintype.card_fin n, extremalNumber_le_iff_of_nonneg F.graph (by positivity)]
  intro G inst hfree
  apply le_of_not_gt
  exact fun hg => hfree ((F.graph_contains_iff G).2 (h (Fin n) G (by convert! hg using 1; congr; exact Subsingleton.elim _ _)))

/-- Choose the multiplicity *before* considering the host order. -/
theorem realizes_fraction (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hcop : a.Coprime b) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧ IsTheta atTop
      (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => (n : ℝ)^(2-(a : ℝ)/b)) := by
  classical
  let D := familyFor hub_transfer a b ha hab hcop
  obtain ⟨t,ht,hlo⟩ := groups_lower D.r a b ha hab
  let F := D.H t
  have lower := hlo F.V F.graph (fun _ G hg => D.groups t ht ((F.graph_contains_iff G).1 hg))
  have upper := Pat.upper_graph (D.upper t ht)
  rw [show (1 : ℝ)+(1-(a : ℝ)/b) = 2-(a : ℝ)/b by ring] at upper
  let e := Fintype.equivFin F.V
  let iso := Iso.map e F.graph
  refine ⟨_, F.graph.map e, Colorable.of_hom iso.symm.toHom F.graph_bipartite, ?_⟩
  have he (n : ℕ) := extremalNumber_congr_right (n := n) iso
  simp_rw [← he]
  exact ⟨upper, lower⟩

/-- The reduced numerator and denominator of `2 - α`, including `α = 1`. -/
theorem exponent_counts (α : ℚ) (h₁ : 1 ≤ α) (h₂ : α < 2) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ a.Coprime b ∧ (α : ℝ) = 2-(a : ℝ)/b := by
  let x : ℚ := 2-α
  have hx : 0 < x := sub_pos.mpr h₂
  have hnum := Rat.num_pos.mpr hx
  have habs : (x.num.natAbs : ℚ) = (x.num : ℚ) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun i : ℤ => (i : ℚ)) (Int.natAbs_of_nonneg hnum.le)
  have hfrac : (x.num.natAbs : ℚ) / x.den = x := habs ▸ x.num_div_den
  have hb : (0 : ℚ) < x.den := by exact_mod_cast x.pos
  refine ⟨_, _, Int.natAbs_pos.mpr hnum.ne', ?_, x.reduced, ?_⟩
  · exact_mod_cast (div_le_one hb).mp (hfrac.trans_le (by dsimp [x]; linarith))
  · have he : (x.num.natAbs : ℝ) / (x.den : ℝ) = 2-(α : ℝ) := by
      have hxq : (x.num.natAbs : ℚ) / x.den = 2 - α := hfrac
      simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_sub, Rat.cast_ofNat] using
        congrArg (fun z : ℚ => (z : ℝ)) hxq
    linarith only [he]

end Erdos571
