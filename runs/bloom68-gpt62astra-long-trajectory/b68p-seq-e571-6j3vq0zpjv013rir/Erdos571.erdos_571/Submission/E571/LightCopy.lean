import Submission.E571.HeavyPath

/-! Restricting a routed window to an ordinary (not pre-colored) copy. The
orientation is a single global choice because the input pattern is connected. -/
namespace E571.Light
open Finset SimpleGraph Function

private lemma sides_ne {P : Pattern} {u v : P.V} (h : P.graph.Adj u v) : P.side u ≠ P.side v := by
  obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h <;> simp [P.side_a,P.side_b]

private lemma xor_step (a b c d : Bool) (h : a ≠ c) (h' : b ≠ d) : (a ^^ b) = (c ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- Two proper two-colorings of a connected graph differ by at most a global swap. -/
lemma copy_sides {P W : Pattern} (hc : P.graph.Connected) (g : P.graph.Copy W.graph) :
    (∀ u, W.side (g u) = P.side u) ∨ (∀ u, W.side (g u) = !(P.side u)) := by
  let d (u : P.V) := W.side (g u) ^^ P.side u
  have along {u v : P.V} (p : P.graph.Walk u v) : d u = d v := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (xor_step _ _ _ _ (sides_ne (g.toHom.map_rel h)) (sides_ne h)).trans ih
  obtain ⟨r⟩ := hc.nonempty
  have same (u : P.V) : d u = d r := (hc u r).elim along
  cases hr : d r with
  | false =>
    left; intro u; have hu := (same u).trans hr
    change (W.side (g u) ^^ P.side u) = false at hu
    cases h₁ : W.side (g u) <;> cases h₂ : P.side u <;> simp_all
  | true =>
    right; intro u; have hu := (same u).trans hr
    change (W.side (g u) ^^ P.side u) = true at hu
    cases h₁ : W.side (g u) <;> cases h₂ : P.side u <;> simp_all

private def flipped (W : Pattern) : Pattern where
  V := W.V
  E := W.E
  a := W.b
  b := W.a
  side := fun v => !(W.side v)
  side_a := fun e => by simp [W.side_b]
  side_b := fun e => by simp [W.side_a]
  edge_inj := fun e d h => W.edge_inj (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))

private lemma flip_graph (W : Pattern) : (flipped W).graph = W.graph := by
  ext u v; constructor <;> rintro ⟨e,h|h⟩
  · exact ⟨e,Or.inr ⟨h.2,h.1⟩⟩
  · exact ⟨e,Or.inl ⟨h.2,h.1⟩⟩
  · exact ⟨e,Or.inr ⟨h.2,h.1⟩⟩
  · exact ⟨e,Or.inl ⟨h.2,h.1⟩⟩

variable {V : Type} {G : SimpleGraph V} {k : ℕ}

private lemma backwards_middle (p : PathN G k) (j : Fin (k-1)) :
    (Heavy.backwards p).middle j = p.middle j.rev := by
  unfold Heavy.backwards PathN.middle; dsimp only
  apply congrArg p.v; apply Fin.ext
  simp only [Fin.val_rev]; have := j.isLt; omega

private lemma injective_of_agrees {α β : Type*} {f g : α → β} (hf : Injective f) (he : ∀ x, f x = g x) :
    Injective g := fun a b h => hf ((he a).trans (h.trans (he b).symm))

private def flip_layout {W : Pattern} (L : Layout W k G) : Layout (flipped W) k G where
  old := L.old
  pin := fun s => L.pin (!s)
  path := fun e => Heavy.backwards (L.path e)
  src e := by simpa [Heavy.backwards,PathN.start,PathN.finish,flipped] using L.dst e
  dst e := by simpa [Heavy.backwards,PathN.start,PathN.finish,flipped] using L.src e
  spoke u := by simpa [flipped] using L.spoke u
  inj := by
    let g := Sum.map (id : W.V → W.V) (Sum.map Bool.not (Prod.map (id : W.E → W.E) (Fin.rev : Fin (k-1) → _)))
    have hi : Injective g := injective_id.sumMap (Bool.not_injective.sumMap (injective_id.prodMap Fin.rev_injective))
    apply injective_of_agrees (L.inj.comp hi)
    rintro (u | (s | ⟨e,j⟩)) <;> first | rfl | exact (backwards_middle (L.path e) j).symm

private lemma pull_same {P W : Pattern} (L : Layout W k G) (g : P.V → W.V) (hg : Injective g)
    (hm : ∀ e, W.graph.Adj (g (P.a e)) (g (P.b e))) (hs : ∀ u, W.side (g u) = P.side u) :
    Nonempty (Layout P k G) := by
  have exists_edge (e : P.E) : ∃ d : W.E, g (P.a e) = W.a d ∧ g (P.b e) = W.b d := by
    obtain ⟨d,h|h⟩ := hm e
    · exact ⟨d,h⟩
    · have eq := congrArg W.side h.2; rw [hs,P.side_a,W.side_b] at eq; contradiction
  choose edge ha hb using exists_edge
  have hi : Injective edge := by
    intro e d he; apply P.edge_inj; apply Prod.ext
    · apply hg; rw [ha,ha,he]
    · apply hg; rw [hb,hb,he]
  refine ⟨{ old := L.old ∘ g, pin := L.pin, path := L.path ∘ edge,
            src := fun e => by simpa [ha] using L.src (edge e),
            dst := fun e => by simpa [hb] using L.dst (edge e),
            spoke := fun u => by simpa [hs] using L.spoke (g u), inj := ?_ }⟩
  let m := Sum.map g (Sum.map (id : Bool → Bool) (Prod.map edge (id : Fin (k-1) → _)))
  have hmi : Injective m := hg.sumMap (injective_id.sumMap (hi.prodMap injective_id))
  apply injective_of_agrees (L.inj.comp hmi); rintro (u| (b|⟨e,j⟩)) <;> rfl

/-- Restriction to a connected subpattern works for *unoriented* graph copies. -/
theorem layout_of_copy {P W : Pattern} (hc : P.graph.Connected) (h : P.graph ⊑ W.graph)
    (L : Layout W k G) : Nonempty (Layout P k G) := by
  obtain ⟨g⟩ := h
  have hm (e : P.E) : W.graph.Adj (g (P.a e)) (g (P.b e)) :=
    g.toHom.map_rel (show P.graph.Adj _ _ from ⟨e,Or.inl ⟨rfl,rfl⟩⟩)
  rcases copy_sides hc g with hs|hs
  · exact pull_same L g g.injective hm hs
  · exact pull_same (W := flipped W) (flip_layout L) g g.injective
      (fun e => by rw [flip_graph]; exact hm e) (fun u => by simp [flipped,hs])

/-- Edge names of a pattern are distinct even as *unordered* graph edges. -/
lemma named_edges_le (W : Pattern) [DecidableRel W.graph.Adj] : Fintype.card W.E ≤ W.graph.edgeFinset.card := by
  classical
  let e (i : W.E) : W.graph.edgeFinset := ⟨s(W.a i,W.b i),mem_edgeFinset.mpr (show W.graph.Adj _ _ from ⟨i,Or.inl ⟨rfl,rfl⟩⟩)⟩
  refine (Fintype.card_le_of_injective e ?_).trans (Fintype.card_coe _).le
  intro a b he
  rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with ⟨ha,hb⟩|⟨ha,_⟩
  · exact W.edge_inj (Prod.ext ha hb)
  · have h := congrArg W.side ha; simp [W.side_a,W.side_b] at h

end E571.Light
