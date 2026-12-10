import Submission.DeepStandard
import Submission.LiftWords11

/-! RawMass10. -/

namespace Erdos101.RawMass10
open TauCeti AlgebraicGeometry DeepBall DeepStandard ShortSwitch CurvePlace9 LevelSample Finset Matrix
open scoped Classical BigOperators WithZero
variable {k F J B A : Type*} [Field k] [Field F] [Algebra k F]
    [Fintype J] [Nonempty J]

lemma close (hF : IsFunctionField k F) (q : B → J → F) (hq : ∀ i, q i ≠ 0)
    (hw : ∀ i j, i ≠ j → HeightContact9.wedge (q i) (q j) ≠ 0) (P : Finset (Place k F)) :
    CloseRows P q (fun i ↦ -content hF (q i)) (fun p ↦ cost q p.valuation) := by
  intro p _ i j hp
  have hn : i ≠ j := by intro e; simp [e,cost] at hp
  obtain ⟨s,_,hs⟩ := matching_scalar p (q i) (q j) (hq j)
  refine ⟨s,fun t ↦ ?_⟩
  simpa only [WeilDivisor.coeff_neg,coeff_content,int_cost_eq_depth q p hn (hw _ _ hn)] using hs t

variable [Fintype B] [Nonempty B] [Fintype A]
noncomputable def mask (p : Place k F) (q : B → J → F) (G : (Matrix J J F)ˣ) (j : J) : Finset B :=
  univ.filter (fun b ↦ p.valuation ((G.val *ᵥ q b) j) = vht p (G.val *ᵥ q b))

omit [Nonempty B] in
lemma levels (p : Place k F) (q : B → J → F) (hq : ∀ i, q i≠0)
    (hw : ∀ i j, i≠j → HeightContact9.wedge (q i) (q j)≠0) (l : ℕ) (hl : 0<l) (i : B) :
    ∃ G : (Matrix J J F)ˣ, ∃ j, cl (fun r : Place k F ↦ cost q r.valuation) p l i = mask p q G j := by
  obtain ⟨G,j,h⟩ := level_mask q hq hw p l hl i
  refine ⟨G,j,?_⟩
  ext z; simp only [cl,mask,mem_filter,mem_univ,true_and]; exact h z

theorem uniform_raw (hF : IsFunctionField k F) (L U H : ℕ) (q : B → J → F)
    (hq : ∀ i, q i ≠ 0) (hw : ∀ i j, i ≠ j → HeightContact9.wedge (q i) (q j) ≠ 0)
    (hH : ∀ i, height hF (q i) ≤ H)
    (T : Matrix (Fin 3) J F) (x y sc : B → F) (hsc : ∀ i, sc i ≠ 0)
    (mapX : ∀ i j, (T *ᵥ q i) j = sc i * (![x i,y i,1] : Fin 3 → F) j)
    (b u v : A → B) (g : A → Fˣ) (h : A → F) (rel : ∀ e,q (u e) = (g e:F) • q (v e) + h e • q (b e))
    (hn : gate L U ≤ Fintype.card B) (sep₁ : ∀ e, b e≠u e) (sep₂ : ∀ e, b e≠v e)
    (re₁ : ∀ i j, #(univ.filter (fun e ↦ b e=i ∧ u e=j)) ≤ U)
    (re₂ : ∀ i j, #(univ.filter (fun e ↦ b e=i ∧ v e=j)) ≤ U)
    (rare : ∀ (p : Place k F) (G : (Matrix J J F)ˣ) j,
      gate L U * (Levels.mixed b u v (mask p q G j)).card ≤ (Fintype.card B)^2)
    (curve : ∀ f : MvPolynomial (Fin 2) F, f ≠ 0 → f.totalDegree ≤ 2*deg L U →
      gate L U * #(univ.filter (fun i ↦ MvPolynomial.eval ![x i,y i] f = 0)) ≤ Fintype.card B) :
    L * (∑ e,(divCost hF (fun i ↦ content hF (q i)) (u e) (g e) (v e)).toNat) ≤ H*(Fintype.card B)^2 := by
  classical
  let c (p : Place k F) := cost q p.valuation
  let M (i : B) := content hF (q i)
  obtain ⟨P,hP⟩ := catalog_dist hF (univ : Finset A) q hq hw M (content_coeff hF q) u v b
    (fun e _ ↦ (sep₁ e).symm) (fun e _ ↦ (sep₂ e).symm) g h (fun e _ ↦ rel e)
  have hsum (e) : (divCost hF M (u e) (g e) (v e)).toNat =
      ∑ p ∈ P,p.degree*Nat.dist (c p (b e) (u e)) (c p (b e) (v e)) := by
    rw [hP e (mem_univ _)]; exact Int.toNat_natCast _
  change L*(∑ e,(divCost hF M (u e) (g e) (v e)).toNat) ≤ _
  simp_rw [hsum]
  apply uniform_lift hF L U P q (fun i ↦ -M i) H _ (fun i ↦ coord_mem_rr hF (q i)) T x y sc hsc mapX _
    c (close hF q hq hw P) _ _ b u v hn sep₁ sep₂ re₁ re₂ _ curve
  · intro i; simpa only [M,map_neg,height] using hH i
  · intro i j hij
    obtain ⟨⟨s,t⟩,h⟩ := Function.ne_iff.mp (hw j i (Ne.symm hij)); exact ⟨s,t,h⟩
  · intro p l _ i j hj
    exact recenter q hq hw p.1.valuation l i j (mem_filter.mp hj).2
  · intro p _ i; simp [c,cost]
  · intro p _ l i hl
    obtain ⟨G,j,he⟩ := levels p q hq hw l hl i
    change gate L U * (Levels.mixed b u v (cl (fun r : Place k F ↦ cost q r.valuation) p l i)).card ≤ _
    rw [he]; exact rare p G j

end Erdos101.RawMass10
