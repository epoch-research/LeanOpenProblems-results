import Submission.Template
import Submission.Router

/-! # Auxiliary bipartite relations as ordinary graphs

In a connected pattern the two possible orientations of an ordinary copy differ everywhere by
the same swap. Reversing a route swaps both apices and reverses every path. -/

namespace E571
open SimpleGraph Function

abbrev BEdge {S T : Type*} (B : S → T → Prop) := {p : S × T // B p.1 p.2}

/-- Exactly the edges specified by `B`, with the two sides disjoint. -/
def bipGraph {S T : Type*} (B : S → T → Prop) : SimpleGraph (S ⊕ T) where
  Adj
    | .inl s, .inr t | .inr t, .inl s => B s t
    | _, _ => False
  symm.symm := by rintro (s|t) (s'|t') h <;> exact h
  loopless.irrefl := by rintro (s|t) h <;> exact h

theorem bipGraph_card {S T : Type*} (B : S → T → Prop) :
    Nat.card (bipGraph B).edgeSet = Nat.card (BEdge B) := by
  let p (e : BEdge B) : (S ⊕ T) × (S ⊕ T) := (.inl e.1.1, .inr e.1.2)
  have hc : Catalogues p (bipGraph B) := by
    rintro (s|t) (s'|t') <;> simp [bipGraph,p,Subtype.exists,BEdge]
  apply hc.card
  rintro i j (h|h)
  · exact Subtype.ext (Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inr.inj (congrArg Prod.snd h)))
  · have h₁ : (Sum.inl i.1.1 : S ⊕ T) = .inr j.1.2 := congrArg Prod.fst h
    contradiction

theorem bipGraph_card_edgeFinset {S T : Type*} (B : S → T → Prop)
    [Fintype (bipGraph B).edgeSet] [Fintype (BEdge B)] :
    (bipGraph B).edgeFinset.card = Fintype.card (BEdge B) := by
  simpa only [Nat.card_eq_fintype_card,SimpleGraph.card_edgeSet] using bipGraph_card B

open Classical in
theorem bipGraph_card_filter {S T : Type*} [Fintype S] [Fintype T] (B : S → T → Prop) :
    (bipGraph B).edgeFinset.card = (Finset.univ.filter (fun p : S × T => B p.1 p.2)).card := by
  rw [bipGraph_card_edgeFinset, Fintype.card_subtype]

theorem bipGraph_true (S T : Type*) : bipGraph (fun (_ : S) (_ : T) => True) = completeBipartiteGraph S T := by
  ext x y
  rcases x with s|t <;> rcases y with s'|t' <;> simp [bipGraph]

private theorem bipGraph_proper {S T : Type*} {B : S → T → Prop} {v w : S ⊕ T}
    (h : (bipGraph B).Adj v w) : v.isRight ≠ w.isRight := by
  cases v <;> cases w <;> simp_all [bipGraph]

/-- All ordinary copies of a connected bipartite pattern agree with its bicoloring globally,
or else globally reverse it. -/
theorem bipGraph_orient {W S T : Type*} {H : SimpleGraph W} {B : S → T → Prop}
    (h : H.Connected) (c : W → Bool) (hc : ∀ {v w}, H.Adj v w → c v ≠ c w)
    (f : H.Copy (bipGraph B)) :
    (∀ v, (f v).isRight = c v) ∨ ∀ v, (f v).swap.isRight = c v := by
  let d (v : W) := (f v).isRight
  have step {v w : W} (hw : H.Adj v w) : d v = c v ↔ d w = c w := by
    have h₁ := hc hw
    have h₂ : d v ≠ d w := bipGraph_proper (f.toHom.map_rel hw)
    cases h₃ : d v <;> cases h₄ : d w <;> cases h₅ : c v <;> cases h₆ : c w <;> simp_all
  obtain ⟨r⟩ := h.nonempty
  have every (w : W) : d r = c r ↔ d w = c w := by
    obtain ⟨p⟩ := h r w
    induction p with
    | nil => rfl
    | cons h p ih => exact (step h).trans ih
  by_cases h₀ : d r = c r
  · exact Or.inl (fun w => (every w).mp h₀)
  · right
    intro w
    have h₁ : (f w).isRight ≠ c w := fun he => h₀ ((every w).mpr he)
    cases hf : f w <;> cases hw : c w <;> simp_all

/-- Forgetting the specified coloring causes no loss in the complete-relation case. -/
theorem Template.power_complete (F : Template) {t m : ℕ} (hm : Fintype.card (F.PVertex t) ≤ m) :
    F.power t ⊑ bipGraph (fun (_ _ : Fin m) => True) := by
  classical
  obtain ⟨i : F.PVertex t ↪ Fin m⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card (F.PVertex t) ≤ Fintype.card (Fin m) by simpa only [Fintype.card_fin] using hm)
  let f (v : F.PVertex t) : Fin m ⊕ Fin m := if F.pcolor t v then .inr (i v) else .inl (i v)
  have hi (v) : Sum.elim id id (f v) = i v := by unfold f; split <;> rfl
  refine ⟨⟨⟨f,?_⟩,?_⟩⟩
  · intro v w h
    have hw := F.pcolor_proper h
    cases hx : F.pcolor t v <;> cases hy : F.pcolor t w <;> simp_all [f,bipGraph]
  · intro v w h
    exact i.injective ((hi v).symm.trans ((congrArg (Sum.elim id id) h).trans (hi w)))

/-- Swap the sides of the auxiliary graph, without changing any unordered adjacency. -/
def bipSwapCopy {S T : Type*} (B : S → T → Prop) :
    (bipGraph B).Copy (bipGraph (fun t s => B s t)) where
  toHom := ⟨Sum.swap, by rintro (s|t) (s'|t') h <;> exact h⟩
  injective' := (Equiv.sumComm S T).injective

namespace Routed
variable {S T V : Type*} {G : SimpleGraph V} {B : S → T → Prop}

private def swapCenter : (Bool ⊕ (T ⊕ S)) ↪ (Bool ⊕ (S ⊕ T)) :=
  (⟨not, Bool.not_injective⟩ : Bool ↪ Bool).sumMap (Equiv.sumComm T S).toEmbedding

private def swapEdge : BEdge (fun t s => B s t) ↪ BEdge B :=
  ⟨fun e => ⟨e.val.swap, e.property⟩, fun _ _ h => Subtype.ext (Prod.swap_injective (congrArg Subtype.val h))⟩

private theorem rev_internal {k : ℕ} {i : Fin (k+1)} (hi : Internal i) : Internal i.rev := by
  obtain ⟨hl,hr⟩ := hi
  simp only [Internal,Fin.val_rev]; omega

/-- Reverse all the paths, swap the branch sides, and relabel the apices. -/
def flip {k : ℕ} (r : Routed G k B) : Routed G k (fun t s => B s t) where
  nodes := swapCenter.trans r.nodes
  leftAdj := r.rightAdj
  rightAdj := r.leftAdj
  path e i := r.path (swapEdge e) i.rev
  good e := ⟨(r.good _).1.comp Fin.rev_injective, fun i => by
    simpa only [Fin.rev_castSucc,Fin.rev_succ] using! ((r.good (swapEdge e)).2 i.rev).symm⟩
  start e := by simpa only [Fin.rev_zero] using! r.finish (swapEdge e)
  finish e := by simpa only [Fin.rev_last] using! r.start (swapEdge e)
  avoid e i hi c := r.avoid _ _ (rev_internal hi) (swapCenter c)
  sep e f h i j hi hj := r.sep _ _ (fun eq => h (swapEdge.injective eq)) _ _ (rev_internal hi) (rev_internal hj)

private theorem positive_internal {s : ℕ} (i : Fin s) : Internal i.castSucc.succ := by
  simp [Internal]

/-- All center labels and all private internal positions inject simultaneously. -/
def layout {s : ℕ} (r : Routed G (s+1) B) :
    ((Bool ⊕ (S ⊕ T)) ⊕ BEdge B × Fin s) ↪ V where
  toFun := Sum.elim r.nodes (fun z => r.path z.1 z.2.castSucc.succ)
  inj' := by
    apply Injective.sumElim r.nodes.injective
    · rintro ⟨e,i⟩ ⟨f,j⟩ h
      by_cases h' : e = f
      · subst f
        exact Prod.ext rfl (Fin.castSucc_inj.mp (Fin.succ_inj.mp ((r.good e).1 h)))
      · exact (r.sep e f h' _ _ (positive_internal i) (positive_internal j) h).elim
    · intro c z h
      exact r.avoid z.1 _ (positive_internal z.2) c h.symm

end Routed
end E571
