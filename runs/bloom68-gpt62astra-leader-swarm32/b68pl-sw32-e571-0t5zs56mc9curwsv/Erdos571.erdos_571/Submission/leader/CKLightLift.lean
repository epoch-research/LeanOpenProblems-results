import Submission.CKAnchor
import Submission.RoleOrient

/-! Restrict an anchored subdivision in a proxy graph to a bipartite subgraph, allowing
its connected source to interchange the two partite classes. -/

open SimpleGraph Function

namespace Erdos571.CK
namespace ProxyRestriction
variable {U V W : Type*} {H : SimpleGraph U} {B : SimpleGraph V} {c : U → Bool} {d : V → Bool}

/-- Preserving the orientation of every edge sends the labelled, oriented-edge set
injectively into the oriented edges of the proxy. -/
def preserveOE (f : H.Copy B) (hf : ∀ u, d (f u) = c u) : OE H c ↪ OE B d where
  toFun e := ⟨(f e.val.1, f e.val.2), f.toHom.map_rel' e.property.1,
    (hf _).trans e.property.2.1, (hf _).trans e.property.2.2⟩
  inj' := by
    rintro ⟨⟨u,v⟩,_⟩ ⟨⟨u',v'⟩,_⟩ h
    apply Subtype.ext
    exact Prod.ext (f.injective <| congrArg (fun e : OE B d => e.val.1) h)
      (f.injective <| congrArg (fun e : OE B d => e.val.2) h)

/-- A uniform interchange of the classes reverses every edge. -/
def flipOE (f : H.Copy B) (hf : ∀ u, d (f u) = !(c u)) : OE H c ↪ OE B d where
  toFun e := ⟨(f e.val.2, f e.val.1), f.toHom.map_rel' e.property.1.symm,
    by simp [hf, e.property.2.2], by simp [hf, e.property.2.1]⟩
  inj' := by
    rintro ⟨⟨u,v⟩,_⟩ ⟨⟨u',v'⟩,_⟩ h
    apply Subtype.ext
    exact Prod.ext (f.injective <| congrArg (fun e : OE B d => e.val.2) h)
      (f.injective <| congrArg (fun e : OE B d => e.val.1) h)

private def preserveEmb {l : ℕ} (f : H.Copy B) (hf : ∀ u, d (f u) = c u) :
    AnchorV H c l ↪ AnchorV B d l :=
  f.toEmbedding.sumMap <| (Function.Embedding.refl _).sumMap <|
    (preserveOE f hf).prodMap (Function.Embedding.refl _)

private def reverseEmb {l : ℕ} (f : H.Copy B) (hf : ∀ u, d (f u) = !(c u)) :
    AnchorV H c l ↪ AnchorV B d l :=
  f.toEmbedding.sumMap <| (⟨Bool.not,Bool.not_injective⟩ : Bool ↪ Bool).sumMap <|
    (flipOE f hf).prodMap Fin.revPerm.toEmbedding

private lemma apos_preserve {l : ℕ} (f : H.Copy B) (hf : ∀ u, d (f u) = c u)
    (e : OE H c) (i : Fin (l+2)) :
    preserveEmb f hf (apos e i) = apos (preserveOE f hf e) i := by
  refine Fin.cases ?_ (fun i => Fin.lastCases ?_ (fun j => ?_) i) i <;>
    simp only [apos, Fin.cases_zero, Fin.cases_succ, Fin.lastCases_last, Fin.lastCases_castSucc] <;> rfl

private lemma apos_reverse {l : ℕ} (f : H.Copy B) (hf : ∀ u, d (f u) = !(c u))
    (e : OE H c) (i : Fin (l+2)) :
    reverseEmb f hf (apos e i) = apos (flipOE f hf e) i.rev := by
  refine Fin.cases ?_ (fun i => Fin.lastCases ?_ (fun j => ?_) i) i
  · simp only [Fin.rev_zero, ← Fin.succ_last, apos, Fin.cases_zero, Fin.cases_succ, Fin.lastCases_last]; rfl
  · simp only [apos, Fin.cases_succ, Fin.lastCases_last, Fin.rev_succ, Fin.rev_last, Fin.castSucc_zero, Fin.cases_zero]; rfl
  · simp only [apos, Fin.cases_succ, Fin.lastCases_castSucc, Fin.rev_succ, Fin.rev_castSucc, Fin.castSucc_succ]; rfl

/-- Restrict an anchored model through an orientation-preserving copy. -/
def preserve {G : SimpleGraph W} {l : ℕ} (M : AnchorModel B d l G)
    (f : H.Copy B) (hf : ∀ u, d (f u) = c u) : AnchorModel H c l G where
  emb := (preserveEmb f hf).trans M.emb
  cap_adj u := by
    change G.Adj (M.emb (.inl (f u))) (M.emb (.inr (.inl (c u))))
    rw [← hf]; exact M.cap_adj _
  seg_adj e i := by
    change G.Adj (M.emb (preserveEmb f hf (apos e _))) (M.emb (preserveEmb f hf (apos e _)))
    simpa only [apos_preserve] using M.seg_adj (preserveOE f hf e) i

/-- Restrict an anchored model through an orientation-reversing copy. -/
def reverse {G : SimpleGraph W} {l : ℕ} (M : AnchorModel B d l G)
    (f : H.Copy B) (hf : ∀ u, d (f u) = !(c u)) : AnchorModel H c l G where
  emb := (reverseEmb f hf).trans M.emb
  cap_adj u := by
    change G.Adj (M.emb (.inl (f u))) (M.emb (.inr (.inl (!(c u)))))
    rw [← hf]; exact M.cap_adj _
  seg_adj e i := by
    change G.Adj (M.emb (reverseEmb f hf (apos e _))) (M.emb (reverseEmb f hf (apos e _)))
    rw [apos_reverse, apos_reverse, Fin.rev_castSucc, Fin.rev_succ]
    exact (M.seg_adj (flipOE f hf e) i.rev).symm
end ProxyRestriction

/-- An edge-disjoint-path proxy already modeled in the host can be replaced by any
preconnected bipartite graph which it contains. -/
theorem AnchorModel.of_copy {U V W : Type*} {H : SimpleGraph U} {B : SimpleGraph V} {G : SimpleGraph W}
    {c : U → Bool} {d : V → Bool} {l : ℕ} (M : AnchorModel B d l G)
    (hH : H.Preconnected) (hc : IsColor H c) (hd : IsColor B d) (f : H.Copy B) :
    Nonempty (AnchorModel H c l G) := by
  obtain ⟨bit, hf⟩ := Erdos571.RoleOrient.exists_bit_of_preconnected hH c d hc hd f
  cases bit
  · exact ⟨ProxyRestriction.preserve M f (by simpa using hf)⟩
  · exact ⟨ProxyRestriction.reverse M f (by simpa using hf)⟩
end Erdos571.CK
