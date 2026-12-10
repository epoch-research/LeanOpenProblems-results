import Submission.PathCount

/-! # Bounding the loss from forbidding path segments -/

namespace E571

/-- Taking a segment within a segment adds the two starting offsets. -/
theorem seg_seg {V : Type*} {L a j b l : ℕ} (h1 : a + j ≤ L) (h2 : b + l ≤ j)
    (p : PFrame V L) : seg b l h2 (seg a j h1 p) = seg (a + b) l (by omega) p := by
  funext i
  exact congrArg p (Fin.ext (Nat.add_assoc a b i.val).symm)

open Classical in
/-- Enlarging the path family also enlarges each fixed-endpoint fiber. -/
theorem fib_mono {V : Type*} {j : ℕ} {s t : Finset (PFrame V j)} {x y : V}
    (hst : s ⊆ t) : fib s x y ⊆ fib t x y :=
  Finset.filter_subset_filter _ hst

open Classical in
/-- Bound the weighted number of paths containing any forbidden segment. -/
theorem dirty_loss_le {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D L j W : ℕ} (hd : ∀ v, G.degree v ≤ D) (hj : j ≤ L) (s : Finset (PFrame V L))
    (hs : ∀ p ∈ s, IsSP G p) (B : Finset (PFrame V j))
    (hB : B.card * W ≤ Fintype.card V * D ^ j) :
    (s.filter (fun p => ∃ (a : ℕ) (h : a + j ≤ L), seg a j h p ∈ B)).card * W ≤
      (L + 1) * (Fintype.card V * D ^ L) := by
  classical
  let indices : Finset (Fin (L + 1) × PFrame V j) := Finset.univ ×ˢ B
  let paths (z : Fin (L + 1) × PFrame V j) : Finset (PFrame V L) :=
    if h : z.1.val + j ≤ L then
      Finset.univ.filter (fun p => IsSP G p ∧ seg z.1.val j h p = z.2)
    else ∅
  have hpaths (z : Fin (L + 1) × PFrame V j) : (paths z).card ≤ D ^ (L - j) := by
    dsimp only [paths]
    split
    · exact card_sp_seg_le G D hd L z.1 j _ z.2
    · simp
  have hcover : s.filter (fun p => ∃ (a : ℕ) (h : a + j ≤ L), seg a j h p ∈ B) ⊆
      indices.biUnion paths := by
    intro p hp
    obtain ⟨hps, a, h, hq⟩ := Finset.mem_filter.mp hp
    let z : Fin (L + 1) × PFrame V j := (⟨a, by omega⟩, seg a j h p)
    refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_product.mpr ⟨Finset.mem_univ _, hq⟩, ?_⟩
    simp [paths, z, h, hs p hps]
  calc
    _ ≤ (indices.card * D ^ (L - j)) * W := Nat.mul_le_mul_right W <|
      (Finset.card_le_card hcover).trans <|
        Finset.card_biUnion_le_card_mul indices paths _ (fun z _ => hpaths z)
    _ = (L + 1) * ((B.card * W) * D ^ (L - j)) := by
      simp only [indices, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      ac_rfl
    _ ≤ (L + 1) * ((Fintype.card V * D ^ j) * D ^ (L - j)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hB)
    _ = _ := by rw [Nat.mul_assoc (Fintype.card V), ← pow_add, Nat.add_sub_of_le hj]

end E571
