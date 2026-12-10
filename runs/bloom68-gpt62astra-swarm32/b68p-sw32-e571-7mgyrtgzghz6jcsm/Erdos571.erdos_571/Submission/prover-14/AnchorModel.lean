import Submission.AnchorBase
import Submission.LowerGraph

/-! # Realization of an anchored path template in a host graph -/
namespace Erdos571.Anchor
open SimpleGraph Function

variable {R U V I : Type} {T : SimpleGraph (R ⊕ U)} {c : R ⊕ U → Bool} {m : ℕ} {G : SimpleGraph V}

/-- The routing data witnessing the containment of a power of the anchor transform. -/
structure Model (T : SimpleGraph (R ⊕ U)) (c : R ⊕ U → Bool) (m : ℕ) (I : Type) (G : SimpleGraph V) where
  branch : PowV R U I ↪ V
  pole : Bool ↪ V
  route : I → T.edgeSet → Fin (m+2) → V
  start : ∀ i e, route i e 0 = branch (inPetal i (src T c e))
  stop : ∀ i e, route i e (Fin.last (m+1)) = branch (inPetal i (dst T c e))
  walk : ∀ i e (h : Fin (m+1)), G.Adj (route i e h.castSucc) (route i e h.succ)
  attach : ∀ i (u : U), G.Adj (pole (c (.inr u))) (branch (.inr (i,u)))
  pole_branch : ∀ b v, pole b ≠ branch v
  mid_branch : ∀ i e (s : Fin m) v, route i e s.castSucc.succ ≠ branch v
  mid_pole : ∀ i e (s : Fin m) b, route i e s.castSucc.succ ≠ pole b
  mid_inj : Injective (fun t : I × T.edgeSet × Fin m ↦ route t.1 t.2.1 t.2.2.castSucc.succ)

namespace Model
variable (M : Model T c m I G)

def embed : PowV (Roots R) (FreeV T m) I → V
  | .inl (.inl r) => M.branch (.inl r)
  | .inl (.inr b) => M.pole b
  | .inr (i, .inl u) => M.branch (.inr (i,u))
  | .inr (i, .inr (e,s)) => M.route i e s.castSucc.succ

private theorem eq_mid {i j : I} {e f : T.edgeSet} {s t : Fin m}
    (h : M.route i e s.castSucc.succ = M.route j f t.castSucc.succ) : i = j ∧ e = f ∧ s = t := by
  simpa using (M.mid_inj (a₁ := (i,e,s)) (a₂ := (j,f,t)) h)

theorem embed_injective : Injective M.embed := by
  rintro ((r|b)|⟨i,(u|⟨e,s⟩)⟩) ((r'|b')|⟨j,(u'|⟨f,t⟩)⟩)
  all_goals dsimp only [embed]
  all_goals first | simp [M.branch.injective.eq_iff, M.pole.injective.eq_iff, M.pole_branch,
    (fun z b => (M.pole_branch b z).symm), M.mid_pole, (fun b i e s => (M.mid_pole i e s b).symm),
    M.mid_branch, (fun v i e s => (M.mid_branch i e s v).symm)]
  exact eq_mid M

private theorem embed_old (i : I) (v : R ⊕ U) :
    M.embed (inPetal i (old T m v)) = M.branch (inPetal i v) := by cases v <;> rfl

private theorem embed_pt (i : I) (e : T.edgeSet) (s : Fin (m+2)) :
    M.embed (inPetal i (pt T c m e s)) = M.route i e s := by
  refine Fin.cases ?_ (fun j => ?_) s
  · rw [pt_zero, embed_old, M.start]
  · refine Fin.lastCases ?_ (fun l => ?_) j
    · change M.embed (inPetal i (pt T c m e (Fin.last (m+1)))) = M.route i e (Fin.last (m+1))
      rw [pt_last, embed_old, M.stop]
    · rw [pt_mid]; rfl

private theorem embed_petal_adj (i : I) {v w : Vertex T m} (h : (graph T c m).Adj v w) :
    G.Adj (M.embed (inPetal i v)) (M.embed (inPetal i w)) := by
  obtain ⟨⟨idx,hE⟩,_⟩ := (fromEdgeSet_adj _).mp h
  rcases idx with u|⟨e,p⟩
  · change s(hub T m (c (.inr u)), old T m (.inr u)) = s(v,w) at hE
    rcases Sym2.eq_iff.mp hE with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact M.attach i u
    · exact (M.attach i u).symm
  · change s(pt T c m e p.castSucc,pt T c m e p.succ) = s(v,w) at hE
    rcases Sym2.eq_iff.mp hE with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simpa only [embed_pt] using M.walk i e p
    · simpa only [embed_pt] using (M.walk i e p).symm

include M in
/-- Gluing the data associated to each petal gives a copy of the entire rooted power. -/
theorem contained (hI : Nonempty I) : rootedPower (graph T c m) I ⊑ G := by
  refine ⟨⟨⟨M.embed, ?_⟩, M.embed_injective⟩⟩
  rintro (a|⟨i,u⟩) (b|⟨j,v⟩) h
  · exact M.embed_petal_adj hI.some (v := .inl a) (w := .inl b) h.1
  · exact M.embed_petal_adj j (v := .inl a) (w := .inr v) h.1
  · exact M.embed_petal_adj i (v := .inr u) (w := .inl b) h.1
  · have hij : i = j := h.2
    subst j
    exact M.embed_petal_adj i (v := .inr u) (w := .inr v) h.1
end Model

private theorem pt_root {e : T.edgeSet} {s : Fin (m+2)} {r : Roots R}
    (h : pt T c m e s = .inl r) :
    (s = 0 ∧ ∃ a : R, src T c e = .inl a) ∨
    (s = Fin.last (m+1) ∧ ∃ b : R, dst T c e = .inl b) := by
  revert h
  refine Fin.cases ?_ (fun j => ?_) s
  · cases he : src T c e with
    | inl a => exact fun _ ↦ Or.inl ⟨rfl,a,rfl⟩
    | inr u => simp [he,old]
  · refine Fin.lastCases ?_ (fun l => ?_) j
    · change pt T c m e (Fin.last (m+1)) = .inl r → _
      cases he : dst T c e with
      | inl b => exact fun _ ↦ Or.inr ⟨rfl,b,rfl⟩
      | inr u => simp [he,old]
    · simp [inter]

/-- No root-to-root edges are introduced by the anchored subdivision. -/
theorem independent_graph_roots (hr : ∀ a b : R, ¬T.Adj (.inl a) (.inl b)) :
    ∀ r r' : Roots R, ¬(graph T c m).Adj (.inl r) (.inl r') := by
  rintro r r' h
  obtain ⟨⟨idx,hE⟩,_⟩ := (fromEdgeSet_adj _).mp h
  rcases idx with u | ⟨e,p⟩
  · change s(hub T m (c (.inr u)), old T m (.inr u)) = s(.inl r,.inl r') at hE
    simp [old] at hE
  · change s(pt T c m e p.castSucc, pt T c m e p.succ) = s(.inl r, .inl r') at hE
    suffices hrt : ∀ a b : Roots R, pt T c m e p.castSucc = .inl a → pt T c m e p.succ = .inl b → False by
      rcases Sym2.eq_iff.mp hE with ha | ha <;> exact hrt _ _ ha.1 ha.2
    intro a b ha hb
    obtain ⟨_,r0,h0⟩|⟨h0,_⟩ := pt_root ha
    · obtain ⟨hz,_⟩|⟨_,r1,h1⟩ := pt_root hb
      · exact (Fin.succ_ne_zero _ hz)
      · exact hr _ _ (h0 ▸ h1 ▸ adj_src_dst T c e)
    · exact Fin.castSucc_ne_last _ h0

end Erdos571.Anchor