import Submission.PowerData
import Submission.PolynomialLower

/-! Polynomial lower bound for the extremal number of a single high rooted power. -/

open Filter SimpleGraph Asymptotics Fintype

namespace Erdos571.Lower
noncomputable section

lemma rooted_lower {R U : Type} [Fintype R] [Fintype U] [Nonempty U]
    (H : SimpleGraph (R ⊕ U)) (hR : ∀ x y, ¬H.Adj (.inl x) (.inl y))
    {a b : ℕ} (hab : a ≤ b) (hb : 0 < b) (hs : card U * b ≤ a * Nat.card H.edgeSet) :
    ∃ p : ℕ, (fun n : ℕ => (n : ℝ) ^ (2-(a:ℝ)/b)) =O[atTop]
      (fun n : ℕ => (extremalNumber n (power H (Prefix p)) : ℝ)) := by
  classical
  let A := Fin a
  let C := Fin (b-a)
  let t := card (R × Cds A C) + 2
  let E := ↥H.edgeSet
  let L := Fin t × E
  letI : Fintype E := Fintype.ofFinite _
  letI : Uncountable Branch := uncountable_branch
  have hobs (c : A × (L → Option (Pts A C)) → UK) (hc : AlgebraicIndependent F2 c) :
      (power H Branch).Free (graphOf (wordEval c)) := by
    rintro ⟨g⟩
    obtain ⟨J, hJ, root, val, pt, hv,hp,hcd,he⟩ := extract_power_data hR g
    apply PolynomialLower.generic_obstruction c hc _ _ root val hv pt hp
    · intro j e d
      exact IntermediateField.subset_adjoin _ _ (hcd j e d)
    · intro j e i
      exact IntermediateField.subset_adjoin _ _ (he j e i)
    · rw [Nat.card_eq_fintype_card] at hs
      simpa only [A,C,Cds, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.add_sub_of_le hab] using hs
    · dsimp only [t]; omega
  obtain ⟨p, he⟩ := dense_powers H hobs
  simp only [A,C,Fintype.card_fin, Nat.add_sub_of_le hab] at he
  have hbh : 0 < (b : ℝ) := by exact_mod_cast hb
  have heq : 2 - (a:ℝ)/b = ((b:ℝ)+(b-a:ℕ))/b := by rw [Nat.cast_sub hab]; field_simp; ring
  refine ⟨p, heq ▸ interpolate_powers _ hb he⟩

lemma power_bipartite {R U : Type} {H : SimpleGraph (R ⊕ U)}
    (h : H.IsBipartite) (J : Type) : (power H J).IsBipartite := by
  rcases h with ⟨c⟩
  let untag : PowerV R U J → R ⊕ U := Sum.map id Prod.snd
  have ht (j : J) (x : R ⊕ U) : untag (tag j x) = x := by cases x <;> rfl
  refine ⟨⟨c ∘ untag, ?_⟩⟩
  intro v w hv
  obtain ⟨j,x,y,ha, rfl,rfl⟩ := (power_adj_iff _ _).mp hv
  simpa only [Function.comp_apply, ht] using c.map_adj ha

lemma power_mono {R U J J' : Type} {H : SimpleGraph (R ⊕ U)} (f : J ↪ J') :
    power H J ⊑ power H J' := by
  let q : PowerV R U J → PowerV R U J' := Sum.map id (Prod.map f.toFun id)
  have hq (j : J) (x : R ⊕ U) : q (tag j x) = tag (f j) x := by cases x <;> rfl
  refine ⟨⟨⟨q, ?_⟩, ?_⟩⟩
  · intro v w hv
    obtain ⟨j,x,y,ha, rfl,rfl⟩ := (power_adj_iff _ _).mp hv
    simpa only [hq] using tag_adj ha (f j)
  · exact Sum.map_injective.mpr ⟨Function.injective_id, fun _ _ h => Prod.ext (f.injective (congrArg Prod.fst h))
      (congrArg (fun p : J' × U => p.2) h)⟩

end
end Erdos571.Lower
