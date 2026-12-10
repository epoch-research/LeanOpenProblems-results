import Submission.HeavyRoundExcess713

/-! # Ordered first excess under taking a subgraph and under padding with isolates -/
namespace HeavyTag713.Resize
open Finset SimpleGraph Route713 Rounding
open scoped Classical
variable {C W : Type*} [Fintype C] [Fintype W]

/-- Every old common neighbor still counts, distinctly, in the ambient graph. -/
theorem cn_le_of_copy {R : SimpleGraph C} {S : SimpleGraph W} (f : Copy R S) (x y : C) :
    cn R x y ≤ cn S (f x) (f y) := by
  rw [cn_eq_ncard,cn_eq_ncard]
  exact Set.ncard_le_ncard_of_injOn f
    (fun w hw => ⟨f.toHom.map_rel' hw.1,f.toHom.map_rel' hw.2⟩) f.injective.injOn

private theorem sum_le_of_embedding (e : C ↪ W) (a : C → ℕ) (b : W → ℕ)
    (h : ∀ x, a x ≤ b (e x)) : ∑ x, a x ≤ ∑ y, b y := calc
  _ ≤ ∑ x : C, b (e x) := sum_le_sum fun x _ => h x
  _ = ∑ y ∈ univ.map e, b y := (sum_map _ _ _).symm
  _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

private noncomputable def charge (R : SimpleGraph C) (x y : C) : ℕ :=
  if x ≠ y then cn R x y - 1 else 0

/-- Ordered off-diagonal excess is monotone for *copies*, even when the
vertex types differ and the inclusion is not induced. -/
theorem offExcess_le_of_copy {R : SimpleGraph C} {S : SimpleGraph W} (f : Copy R S) :
    offExcess R ≤ offExcess S := by
  change (∑ i, ∑ j, charge R i j) ≤ ∑ i, ∑ j, charge S i j
  apply sum_le_of_embedding f.toEmbedding
  intro i
  apply sum_le_of_embedding f.toEmbedding
  intro j
  change charge R i j ≤ charge S (f i) (f j)
  by_cases h : i ≠ j
  · have h' : f i ≠ f j := fun eq => h (f.injective eq)
    simpa only [charge,if_pos h,if_pos h'] using Nat.sub_le_sub_right (cn_le_of_copy f i j) 1
  · obtain rfl := not_not.mp h; simp [charge]

/-- Pushing a graph forward along an injection only adds isolates. Its old
pairs have exactly the same common neighbors, up to that injection. -/
theorem cn_map (f : C ↪ W) (R : SimpleGraph C) (i j : C) :
    cn (R.map f) (f i) (f j) = cn R i j := by
  simp only [cn_eq_ncard,commonNeighbors_eq,neighborSet_map,← Set.image_inter f.injective,
    Set.ncard_image_of_injective _ f.injective]

/-- There are no new off-diagonal charges, including pairs with just one new label. -/
theorem offExcess_map (f : C ↪ W) (R : SimpleGraph C) : offExcess (R.map f) = offExcess R := by
  have zero (i j : W) (out : i ∉ Set.range f ∨ j ∉ Set.range f) : charge (R.map f) i j = 0 := by
    have emp : (R.map f).commonNeighbors i j = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      rcases out with hi|hj
      · obtain ⟨a,_,_,ha,_⟩ := (map_adj f R _ _).mp hz.1
        exact hi ⟨a,ha⟩
      · obtain ⟨b,_,_,hb,_⟩ := (map_adj f R _ _).mp hz.2
        exact hj ⟨b,hb⟩
    simp [charge,cn_eq_ncard,emp]
  symm
  change (∑ i, ∑ j, charge R i j) = ∑ i, ∑ j, charge (R.map f) i j
  apply Fintype.sum_of_injective f f.injective
  · intro i hi; exact sum_eq_zero fun j _ => zero i j (.inl hi)
  intro i
  apply Fintype.sum_of_injective f f.injective
  · intro j hj; exact zero _ j (.inr hj)
  intro j; simp [charge,cn_map]

omit [Fintype C] [Fintype W] in
/-- A copy of a tester without isolated vertices must live entirely in the
old labels. Pull it back along the padding injection. -/
theorem free_map_of_no_isolates {A : Type*} {B : SimpleGraph A} {R : SimpleGraph C}
    (f : C ↪ W) (used : ∀ v, ∃ w, B.Adj v w) (h : B.Free R) : B.Free (R.map f) := by
  rintro ⟨g⟩
  have preim (v : A) : ∃ a, f a = g v := by
    obtain ⟨w,hw⟩ := used v
    obtain ⟨a,_,_,ha,_⟩ := (map_adj f R _ _).mp (g.toHom.map_rel' hw)
    exact ⟨a,ha⟩
  choose a ha using preim
  let lift : B →g R := ⟨a,fun {v w} e => map_adj_apply.mp (by
    rw [ha v,ha w]; exact g.toHom.map_rel' e)⟩
  apply h
  refine ⟨lift.toCopy ?_⟩
  intro v w hw
  exact g.injective ((ha v).symm.trans ((congrArg f hw).trans (ha w)))

/-- The literal seven points and eight lines are all incident to an edge. -/
theorem nonFano_no_isolates : ∀ v, ∃ w, NonFano.B.Adj v w := by decide

/-- Exact padding certificate, with no order- or density-loss term. -/
theorem exists_padding {n : ℕ} (R : SimpleGraph C) (hn : Fintype.card C ≤ n)
    (hf : NonFano.B.Free R) : ∃ J : SimpleGraph (Fin n), NonFano.B.Free J ∧
      J.edgeFinset.card = R.edgeFinset.card ∧ offExcess J = offExcess R := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (β := Fin n) (by simpa only [Fintype.card_fin] using hn)
  refine ⟨R.map f, free_map_of_no_isolates f nonFano_no_isolates hf,?_,offExcess_map f R⟩
  simpa only [edgeFinset_card,← Nat.card_eq_fintype_card] using card_edgeFinset_map f R

end HeavyTag713.Resize
