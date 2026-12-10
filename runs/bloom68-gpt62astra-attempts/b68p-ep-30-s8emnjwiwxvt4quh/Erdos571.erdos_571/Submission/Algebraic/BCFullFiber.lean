import Submission.Algebraic.BCLower

/-! # Uniform bound for the entire fiber of anchored embeddings -/
namespace BC
open SimpleGraph Finset Fintype
noncomputable section
open Classical

/-- Projections may have repeated values. -/
theorem tagged_image_bound {b D : ℕ} {K I : Type} [DecidableEq K] [Fintype I]
    (f : I → Host b K) (hc : ∀ k, (univ.image (fun i ↦ coord (f i) k)).card ≤ D) :
    (univ.image f).card ≤ 2*D^b := by
  let B := univ.image f
  have h (k) : (univ.image (fun i : B ↦ coord i.val k)).card ≤ D := by
    apply le_trans (card_le_card ?_) (hc k)
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    obtain ⟨i,_,hi⟩ := mem_image.mp j.property
    exact mem_image.mpr ⟨i,mem_univ _,by rw [hi]⟩
  simpa using tagged_count (fun i : B ↦ i.val) Subtype.val_injective h

/-- A bound on each scalar mark gives a bound on the number of distinct
*entire labelled placements*, not just the size of a disjoint subfamily. -/
theorem placement_count {r a b D : ℕ} {K I : Type} [DecidableEq K] [Fintype I]
    (f : I → Vertex r a ↪ Host b K) (hf : Function.Injective f) (root : Fin r → Host b K)
    (hsame : ∀ i k, f i (.inl k) = root k)
    (hc : ∀ x k, (univ.image (fun i ↦ coord (f i x) k)).card ≤ D) :
    Fintype.card I ≤ (2*D^b)^a := by
  let B (n : Fin a) := univ.image (fun i ↦ f i (.inr n))
  let g (i : I) : ∀ n, ↥(B n) := fun n ↦ ⟨_,mem_image_of_mem _ (mem_univ i)⟩
  have hginj : Function.Injective g := by
    intro i j hij
    apply hf
    ext x
    cases x with
    | inl k => rw [hsame, hsame]
    | inr n => exact congrArg Subtype.val (congrFun hij n)
  calc
    _ ≤ Fintype.card (∀ n, ↥(B n)) := Fintype.card_le_of_injective g hginj
    _ = ∏ n, (B n).card := by simp [Fintype.card_pi]
    _ ≤ ∏ _ : Fin a, (2*D^b) := Finset.prod_le_prod' fun n _ ↦ tagged_image_bound _ (hc (.inr n))
    _ = _ := by simp

/-- A single uniform `L` for every root tuple, edge level, and large prime. -/
theorem rooted_fiber_bound (r a b : ℕ) (T : SimpleGraph (Vertex r a))
    (he : T.edgeFinset.card = b) (hbal : Balanced T b) :
    let s := b*r+a+2
    ∃ c : Fin a × Mons b s → ℤ, ∃ L N : ℕ, ∀ p > N, [Fact p.Prime] →
    ∀ (w : Fin a → ZMod p) (root : Fin r → Host b (ZMod p)) (I : Type) [Fintype I]
      (f : I → Vertex r a ↪ Host b (ZMod p)), Function.Injective f →
      (∀ i k, f i (.inl k) = root k) →
      (∀ i x y, T.Adj x y → (levelGraph (fun j ↦ (c j : ZMod p)) w).Adj (f i x) (f i y)) →
      Fintype.card I ≤ L := by
  obtain ⟨c,D,N,h⟩ := rooted_mark_bound r a b T he hbal
  refine ⟨c,(2*D^b)^a,N,?_⟩
  intro p hp _ w root I _ f hf hs ha
  exact placement_count f hf root hs (h p hp w root I f hs ha)

end
end BC
