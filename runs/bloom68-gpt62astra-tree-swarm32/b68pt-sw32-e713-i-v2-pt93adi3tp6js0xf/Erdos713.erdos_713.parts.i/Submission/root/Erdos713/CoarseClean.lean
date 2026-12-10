import Submission.Erdos713.Moment
import Submission.Erdos713.HubTemplate
/-! # Removing rich ear links and bounding the remaining degree moment -/
open SimpleGraph Finset
namespace Erdos713.BoolNet
open scoped Classical
variable {V : Type*} [Fintype V]

@[simp] theorem mem_earFinset_iff {G : SimpleGraph V} {x y a b : V} :
    (a,b) ∈ earFinset G x y ↔
      (G.Adj x a ∧ G.Adj y b) ∧ a ≠ y ∧ b ≠ x ∧ G.Adj a b := by
  classical
  simp [earFinset]

theorem hasManyEars_symm {G : SimpleGraph V} {x y : V} {n : ℕ}
    (h : HasManyEars G x y n) : HasManyEars G y x n := by
  classical
  obtain ⟨F,hF,hc,hdis⟩ := h
  let s : V × V ↪ V × V := (Equiv.prodComm V V).toEmbedding
  refine ⟨F.map s, ?_, by rwa [card_map], ?_⟩
  · intro p hp
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_map.mp hp
    change (b,a) ∈ earFinset G y x
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄,h₅⟩ := mem_earFinset_iff.mp (hF hab)
    exact mem_earFinset_iff.mpr ⟨⟨h₂,h₁⟩,h₄,h₃,h₅.symm⟩
  · intro p hp q hq hn
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_map.mp hp
    obtain ⟨⟨c,d⟩,hcd,rfl⟩ := mem_map.mp hq
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hdis hab hcd (fun e => hn (congrArg s e))
    exact ⟨h₄,h₃,h₂,h₁⟩

theorem hasManyEars_mono {G H : SimpleGraph V} (hGH : G ≤ H) {x y : V} {n : ℕ}
    (h : HasManyEars G x y n) : HasManyEars H x y n := by
  classical
  obtain ⟨F,hF,hc,hp⟩ := h
  refine ⟨F,?_,hc,hp⟩
  rintro ⟨a,b⟩ hab
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄,h₅⟩ := mem_earFinset_iff.mp (hF hab)
  exact mem_earFinset_iff.mpr ⟨⟨hGH h₁,hGH h₂⟩,h₃,h₄,hGH h₅⟩

/-- Rich (or high-matching) edges of the original graph. -/
def heavyEarGraph (G : SimpleGraph V) (K : ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ HasManyEars G x y (K+1)
  symm := ⟨fun _ _ h => ⟨h.1.symm,hasManyEars_symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem heavyEarGraph_le (G : SimpleGraph V) (K : ℕ) : heavyEarGraph G K ≤ G :=
  fun _ _ h => h.1

/-- Removing the subgraph of heavy links, without changing the vertex type, gives a
second moment bounded solely by the matching threshold. `hlo` refers to original links. -/
theorem remove_heavy_ear_graph (G : SimpleGraph V) (K : ℕ) :
    ∃ I : SimpleGraph V, I ≤ G ∧ G.edgeFinset.card = I.edgeFinset.card + (heavyEarGraph G K).edgeFinset.card ∧
      (∀ x y, I.Adj x y → ¬ HasManyEars G x y (K+1)) ∧
      (∑ v : V, I.degree v ^ 2) ≤ (4*K+2)*(Fintype.card V)^2 := by
  classical
  let I : SimpleGraph V := G \ heavyEarGraph G K
  have hIG : I ≤ G := sdiff_le
  have hc : G.edgeFinset.card = I.edgeFinset.card + (heavyEarGraph G K).edgeFinset.card := by
    dsimp [I]
    rw [edgeFinset_sdiff]
    exact (card_sdiff_add_card_eq_card (edgeFinset_mono (heavyEarGraph_le G K))).symm
  have hlo (x y : V) (h : I.Adj x y) : ¬HasManyEars G x y (K+1) := fun hm => h.2 ⟨h.1,hm⟩
  refine ⟨I,hIG,?_,hlo,?_⟩
  · convert hc using 2; congr 1; ext w; simp
  · exact @degree_moment_of_earCount _ _ I (fun x y => Classical.propDecidable _) _ K (fun x y hxy =>
      card_earFinset_le_of_not_hasManyEars I x y K fun h => hlo x y hxy (hasManyEars_mono hIG h))
end Erdos713.BoolNet

namespace E713.Pattern

/-- The number of vertices to reserve while routing all the books grows only linearly
with the clone multiplicity `t`. The otherwise arbitrary core is fixed. -/
theorem vertex_card_linear (F : E713.Pattern) (k t : ℕ) :
    Fintype.card (Vertex F k t) ≤ (Fintype.card (Core F k) + 4*Fintype.card (Book F k))*(t+1) := by
  classical
  have h (b : Book F k) : b.length t ≤ 2*(t+1) := by cases b <;> simp [Book.length] <;> omega
  let f : Vertex F k t → Core F k ⊕ (Book F k × (Fin (2*(t+1)) × Bool))
    | .core c => .inl c
    | .ear b i s => .inr (b,⟨i,lt_of_lt_of_le i.isLt (h b)⟩,s)
  have hf : Function.Injective f := by
    rintro (c | ⟨b,i,s⟩) (d | ⟨b',j,r⟩) e <;> simp_all [f, Fin.ext_iff]
    rcases e with ⟨rfl,he,rfl⟩
    exact heq_of_eq (Fin.ext he)
  calc
    _ ≤ _ := Fintype.card_le_of_injective f hf
    _ ≤ _ := by simp [Fintype.card_prod, Nat.mul_add]; nlinarith

end E713.Pattern
