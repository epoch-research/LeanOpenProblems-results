import Submission.Small

/-! Countable closure under independent one-point extensions. -/
namespace EP713.Tower
open Finset
open scoped Classical
noncomputable section

variable (T : Tower)

private def skolem {n : ℕ} (a b : Fin n → T.Point) (x : T.Point) (B : Finset T.Point) :
    T.Point :=
  if h : T.Twin a b then (T.extend h x B).choose else x

/-- Adjoin one witness for each request with parameters in `S`. -/
private def skolemStep (S : Set T.Point) : Set T.Point :=
  S ∪ Set.range (fun p : Σ n : ℕ, (Fin n → S) × (Fin n → S) × S × Finset S =>
    let ⟨_, a, b, x, B⟩ := p
    T.skolem (Subtype.val ∘ a) (Subtype.val ∘ b) x (B.map (Function.Embedding.subtype _)))

private lemma countable_skolemStep {S : Set T.Point} (hs : S.Countable) :
    (T.skolemStep S).Countable := by
  have := hs.to_subtype
  exact hs.union (Set.countable_range _)

private lemma extend_skolemStep (S : Set T.Point) {n : ℕ} {a b : Fin n → T.Point}
    (h : T.Twin a b) (x : T.Point) (B : Finset T.Point)
    (hs : (↑(insert x (pts a ∪ (pts b ∪ B))) : Set T.Point) ⊆ S) :
    ∃ y ∈ T.skolemStep S, T.Twin (vect x a) (vect y b) ∧
      T.rank (insert y B) ≥ T.rank B + T.sd x a := by
  simp only [coe_insert, coe_union, Set.insert_subset_iff, Set.union_subset_iff] at hs
  obtain ⟨hx, ha, hb, hB⟩ := hs
  let a' : Fin n → S := fun i => ⟨a i, ha (mem_pts.mpr ⟨i, rfl⟩)⟩
  let b' : Fin n → S := fun i => ⟨b i, hb (mem_pts.mpr ⟨i, rfl⟩)⟩
  refine ⟨(T.extend h x B).choose, ?_, (T.extend h x B).choose_spec⟩
  refine Or.inr ⟨⟨n, a', b', ⟨x, hx⟩, B.subtype (· ∈ S)⟩, ?_⟩
  change T.skolem a b x ((B.subtype (· ∈ S)).map (Function.Embedding.subtype _)) = _
  rw [subtype_map_of_mem (fun _ hz => hB hz), skolem, dif_pos h]

private def skolemStage (U : Finset T.Point) : ℕ → Set T.Point
  | 0 => U
  | i + 1 => T.skolemStep (skolemStage U i)

private lemma countable_skolemStage (U : Finset T.Point) (i : ℕ) :
    (T.skolemStage U i).Countable := by
  induction i with
  | zero => exact U.countable_toSet
  | succ i ih => exact T.countable_skolemStep ih

private lemma skolemStage_mono (U : Finset T.Point) : Monotone (T.skolemStage U) :=
  monotone_nat_of_le_succ fun _ => Set.subset_union_left

private lemma val_vect {S : Set T.Point} {n : ℕ} (x : S) (a : Fin n → S) :
    Subtype.val ∘ vect x a = vect x.val (Subtype.val ∘ a) := by
  funext i
  cases i using Fin.cases <;> rfl

/-- Every finite set lies in a countable set rich in independent extensions. -/
theorem rich_set (T : Tower) (U : Finset T.Point) :
    ∃ S : Set T.Point, (↑U : Set T.Point) ⊆ S ∧ S.Countable ∧ T.Rich S := by
  let A := T.skolemStage U
  let S := ⋃ i, A i
  refine ⟨S, Set.subset_iUnion A 0, Set.countable_iUnion (T.countable_skolemStage U), ?_⟩
  intro n a b hab x B
  -- The finitely many parameters of this request all lie in one stage.
  have hdir : Directed (· ⊆ ·) A := (T.skolemStage_mono U).directed_le
  have hsub : (↑((insert x (pts a ∪ (pts b ∪ B))).image Subtype.val) : Set T.Point) ⊆ S := by
    intro z hz
    obtain ⟨w, _, rfl⟩ := mem_image.mp hz
    exact w.property
  obtain ⟨i, hi⟩ := hdir.exists_mem_subset_of_finset_subset_biUnion hsub
  rw [image_insert, image_union, image_union, pts, pts, image_image, image_image] at hi
  change T.Twin (Subtype.val ∘ a) (Subtype.val ∘ b) at hab
  obtain ⟨y, hy, ht, hr⟩ := T.extend_skolemStep (A i) hab x (B.image Subtype.val) hi
  let y' : S := ⟨y, Set.mem_iUnion.mpr ⟨i + 1, hy⟩⟩
  refine ⟨y', ?_, ?_⟩
  · rw [Related, T.val_vect, T.val_vect]
    exact ht
  · rw [T.subrank_insert_pts, subrank, subrank, image_insert]
    exact le_sub_iff_add_le'.mpr hr

end
end EP713.Tower
