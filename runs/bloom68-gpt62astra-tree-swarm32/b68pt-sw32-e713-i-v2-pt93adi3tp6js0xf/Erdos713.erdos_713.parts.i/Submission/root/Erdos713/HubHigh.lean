import Submission.Erdos713.HubTemplate
import Submission.Erdos713.EarPack

/-! # Extending a bare gadget along edges with many disjoint ears -/
namespace E713.Pattern
open SimpleGraph Finset Erdos713.BoolNet

private abbrev EarIdx (F : Pattern) (k t : ℕ) := Σ b : Book F k, Fin (b.length t)

private def vertexSplit (F : Pattern) (k t : ℕ) :
    Vertex F k t ≃ Core F k ⊕ (EarIdx F k t × Bool) where
  toFun
    | .core c => .inl c
    | .ear b i s => .inr (⟨b,i⟩,s)
  invFun
    | .inl c => .core c
    | .inr (⟨b,i⟩,s) => .ear b i s
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro (_|⟨⟨_,_⟩,_⟩) <;> rfl

private theorem card_vertexSplit (F : Pattern) (k t : ℕ) :
    Fintype.card (Core F k) + 2*Fintype.card (EarIdx F k t) = Fintype.card (Vertex F k t) := by
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Nat.mul_comm] using
    (Fintype.card_congr (vertexSplit F k t)).symm

/-- A copy of the core whose book edges all have many internally disjoint ears extends
 to a copy of the full gadget. -/
theorem isContained_graph_of_high_core {V : Type*} [Fintype V] (G : SimpleGraph V)
    {F : Pattern} {k t n : ℕ} (hn : Fintype.card (Vertex F k t) ≤ n)
    (g : Core F k → V) (hg : Function.Injective g)
    (hc : ∀ {u v}, Arc F k t (.core u) (.core v) → G.Adj (g u) (g v))
    (hh : ∀ b : Book F k, HasManyEars G (g b.left) (g b.right) n) :
    F.graph k t ⊑ G := by
  classical
  let S := Finset.univ.image g
  let I := EarIdx F k t
  have hs (u : Core F k) : g u ∈ S := mem_image_of_mem _ (mem_univ u)
  have hsize : S.card + 2 * Fintype.card I ≤ n := by
    rw [← card_vertexSplit] at hn
    have h₀ : S.card ≤ Fintype.card (Core F k) := (card_image_le.trans_eq card_univ)
    exact (Nat.add_le_add_right h₀ _).trans hn
  obtain ⟨p,hp,hd⟩ := allocate_ears G (fun i : I => g i.1.left) (fun i => g i.1.right)
    S n hsize (fun i => hh i.1)
  have hadj (i : I) : G.Adj (g i.1.left) (p i).1 ∧ G.Adj (g i.1.right) (p i).2 ∧
      G.Adj (p i).1 (p i).2 := by
    have hmem := (hp i).1
    rw [earFinset, mem_filter, mem_product] at hmem
    exact ⟨G.mem_neighborFinset _ _ |>.mp hmem.1.1, G.mem_neighborFinset _ _ |>.mp hmem.1.2,
      hmem.2.2.2⟩
  let lab (i : I) (s : Bool) : V := if s then (p i).2 else (p i).1
  have hlab (i : I) (s : Bool) : lab i s ∉ S := by cases s <;> simp [lab,(hp i).2.1,(hp i).2.2]
  have hlinj : Function.Injective (fun q : I × Bool => lab q.1 q.2) := by
    rintro ⟨i,s⟩ ⟨j,t'⟩ heq
    change lab i s = lab j t' at heq
    by_cases h : i = j
    · subst j
      have hne := (hadj i).2.2.ne
      cases s <;> cases t' <;> simp_all [lab]
    · have hh' := hd i j h
      cases s <;> cases t' <;> simp_all [lab,EarsDisjoint]
  let phi (v : Vertex F k t) : V := match v with
    | .core c => g c
    | .ear b i s => lab ⟨b,i⟩ s
  have hinj : Function.Injective phi := by
    intro u v heq
    rcases u with c | ⟨b,i,s⟩ <;> rcases v with c' | ⟨b',i',s'⟩
    · exact congrArg Vertex.core (hg heq)
    · change g c = lab ⟨b',i'⟩ s' at heq
      exact False.elim ((hlab ⟨b',i'⟩ s') (heq ▸ hs c))
    · change lab ⟨b,i⟩ s = g c' at heq
      exact False.elim ((hlab ⟨b,i⟩ s) (heq.symm ▸ hs c'))
    · have hh₀ := hlinj (a₁:=(⟨b,i⟩,s)) (a₂:=(⟨b',i'⟩,s')) heq
      exact (vertexSplit F k t).injective (congrArg Sum.inr hh₀)
  have harc {u v : Vertex F k t} (ha : Arc F k t u v) : G.Adj (phi u) (phi v) := by
    cases ha with
    | book b => exact hc (.book b)
    | oldWing e j s => exact hc (.oldWing e j s)
    | newWing e j s => exact hc (.newWing e j s)
    | cross e => exact hc (.cross e)
    | earL b i => exact (hadj ⟨b,i⟩).1
    | earM b i => exact (hadj ⟨b,i⟩).2.2
    | earR b i => exact (hadj ⟨b,i⟩).2.1.symm
  exact ⟨⟨⟨phi,fun {u v} ha => by
    rw [graph, SimpleGraph.fromRel_adj] at ha
    exact ha.2.elim harc (fun h => (harc h).symm)⟩,hinj⟩⟩

end E713.Pattern
