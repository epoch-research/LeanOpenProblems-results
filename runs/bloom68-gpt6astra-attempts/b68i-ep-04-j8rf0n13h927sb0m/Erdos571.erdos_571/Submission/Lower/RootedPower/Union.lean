import Submission.Construction.Oriented

/-! Balance for unions of arbitrarily overlapping labelled copies. -/
noncomputable section
open SimpleGraph
open scoped BigOperators
namespace Erdos571Proof.RootedPowerLower

variable {V W I : Type*} [Fintype V]

/-- All vertices used by the copies, together with the prescribed root images. -/
def unionVertices (R : Finset V) (w : V → W) (f : I → V → W) (t : Finset I) : Finset W := by
  classical
  exact R.image w ∪ t.biUnion (fun i => Finset.univ.image (f i))

/-- Ordinary, unoriented edges, with repetitions removed. -/
def unionEdges (G : SimpleGraph V) (f : I → V → W) (t : Finset I) : Finset (Sym2 W) := by
  classical
  exact t.biUnion (fun i => G.edgeFinset.image (Sym2.map (f i)))

theorem unionEdges_endpoints (G : SimpleGraph V) (R : Finset V) (w : V → W)
    (f : I → V → W) (t : Finset I) {e : Sym2 W} (he : e ∈ unionEdges G f t)
    {v : W} (hv : v ∈ e) : v ∈ unionVertices R w f t := by
  classical
  obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hei
  obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.mp hv
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨i, hi, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩)

theorem unionEdges_card_le (G : SimpleGraph V) (f : I → V → W) (t : Finset I) :
    (unionEdges G f t).card ≤ t.card * G.edgeSet.ncard := by
  classical
  calc
    _ ≤ ∑ i ∈ t, (G.edgeFinset.image (Sym2.map (f i))).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ t, G.edgeFinset.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = _ := by
      simp only [Finset.sum_const, smul_eq_mul]
      congr 1
      exact (Set.ncard_eq_toFinset_card' G.edgeSet).symm

/-- The division-free union inequality includes the roots in the vertex count.
No disjointness of the copies away from the roots is assumed. -/
theorem balanced_union (G : SimpleGraph V) (R : Finset V) (hbal : RootBalanced G R)
    (w : V → W) (f : I → V → W) (hf : ∀ i, Function.Injective (f i))
    (hroot : ∀ i v, v ∈ R → f i v = w v) (t : Finset I) :
    G.edgeSet.ncard * (unionVertices R w f t).card ≤
      (Fintype.card V - R.card) * (unionEdges G f t).card + G.edgeSet.ncard * R.card := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simpa [unionVertices, unionEdges] using
        Nat.mul_le_mul_left G.edgeSet.ncard (Finset.card_image_le (s := R) (f := w))
  | @insert i t hi ih =>
      let T := unionVertices R w f t
      let E := unionEdges G f t
      let S : Finset V := Finset.univ.filter (fun v => f i v ∉ T)
      let A : Finset W := Finset.univ.image (f i)
      let B : Finset (Sym2 W) := G.edgeFinset.image (Sym2.map (f i))
      have hdis : Disjoint S R := by
        rw [Finset.disjoint_left]
        intro v hv hr
        have hv' := (Finset.mem_filter.mp hv).2
        apply hv'
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hr, (hroot i v hr).symm⟩)
      have hS : S.image (f i) = A \ T := by
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, S, A]
        aesop
      have hScard : S.card = (A \ T).card := by
        rw [← hS, Finset.card_image_of_injective _ (hf i)]
      have hinc : (incidentEdges G S).image (Sym2.map (f i)) ⊆ B \ E := by
        intro e he
        obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨he₀, v, hv, hve⟩ := Finset.mem_filter.mp he₀
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩, ?_⟩
        intro hold
        have hvT := unionEdges_endpoints G R w f t hold
          (Sym2.mem_map.mpr ⟨v, hve, rfl⟩)
        exact (Finset.mem_filter.mp hv).2 hvT
      have hecard : (incidentEdges G S).card ≤ (B \ E).card := by
        rw [← Finset.card_image_of_injective (incidentEdges G S) (Sym2.map.injective (hf i))]
        exact Finset.card_le_card hinc
      have hstep : G.edgeSet.ncard * (A \ T).card ≤
          (Fintype.card V - R.card) * (B \ E).card := by
        rw [← hScard]
        exact (hbal S hdis).trans (Nat.mul_le_mul_left _ hecard)
      have hvins : unionVertices R w f (insert i t) = A ∪ T := by
        simp [unionVertices, A, T, Finset.union_left_comm, Finset.union_assoc]
      have heins : unionEdges G f (insert i t) = B ∪ E := by
        simp [unionEdges, B, E]
      rw [hvins, heins, ← Finset.card_sdiff_add_card A T,
        ← Finset.card_sdiff_add_card B E, Nat.mul_add, Nat.mul_add]
      simpa only [T, E, Nat.add_assoc] using Nat.add_le_add hstep ih

end Erdos571Proof.RootedPowerLower
