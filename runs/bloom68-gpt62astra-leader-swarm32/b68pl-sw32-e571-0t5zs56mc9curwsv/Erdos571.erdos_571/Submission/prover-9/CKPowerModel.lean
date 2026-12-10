import Submission.CKPowerSlots
import Submission.CKAnchor
import Submission.CKTemplateDef

/-! # Lifting a powered anchored subdivision via the anchor model of the old power

Each old interior vertex of petal `j` is mapped to its corresponding old-power
image, each root anchor to its occupied side, and each new interior subdivision
point to the analogous position on the old-power edge. The common original
roots contain no edges, so the old-power edge determines its petal index. -/

open Function SimpleGraph

namespace Erdos571.CK

variable {R I J V : Type*}

private def powerSlots (T : SimpleGraph (R ⊕ I)) (c : R ⊕ I → Bool) (l : ℕ)
    (hr : ∀ r s, ¬ T.Adj (.inl r) (.inl s)) :
    NewR c ⊕ (J × NewI T c l) ↪ AnchorV (Rooted.power T J) (c ∘ Rooted.fold) l :=
  gatherSlots (Embedding.subtype _) (petalOE T c hr)

private theorem powerSlots_petal_old (T : SimpleGraph (R ⊕ I)) (c : R ⊕ I → Bool) (l : ℕ)
    (hr : ∀ r s, ¬ T.Adj (.inl r) (.inl s)) (j : J) (u : R ⊕ I) :
    powerSlots T c l hr (Rooted.petal j (old T c l u)) = .inl (Rooted.petal j u) := by
  cases u <;> rfl

private theorem powerSlots_petal_anchor (T : SimpleGraph (R ⊕ I)) (c : R ⊕ I → Bool) (l : ℕ)
    (hr : ∀ r s, ¬ T.Adj (.inl r) (.inl s)) (j : J) (b : Side c) :
    powerSlots T c l hr (Rooted.petal j (anchor T c l b)) = .inr (.inl b.val) := rfl

private theorem powerSlots_petal_chain (T : SimpleGraph (R ⊕ I)) (c : R ⊕ I → Bool) (l : ℕ)
    (hr : ∀ r s, ¬ T.Adj (.inl r) (.inl s)) (j : J) (e : OE T c) (i : Fin (l+2)) :
    powerSlots T c l hr (Rooted.petal j (chain T c l e i)) = apos (petalOE T c hr (j,e)) i := by
  refine Fin.cases ?_ (Fin.lastCases ?_ (fun h => ?_)) i
  · simp only [chain, Chain.node, apos, Fin.cases_zero]
    exact powerSlots_petal_old T c l hr j e.val.1
  · simp only [chain, Chain.node, apos, Fin.cases_succ, Fin.lastCases_last]
    exact powerSlots_petal_old T c l hr j e.val.2
  · simp only [chain, Chain.node, apos, Fin.cases_succ, Fin.lastCases_castSucc]
    rfl

/-- An anchored subdivision model of a whole rooted power contains the same
power of the transformed rooted template. -/
theorem power_contained_of_anchorModel (T : SimpleGraph (R ⊕ I)) (c : R ⊕ I → Bool) (l : ℕ)
    (hr : ∀ r s, ¬ T.Adj (.inl r) (.inl s)) {G : SimpleGraph V}
    (Q : AnchorModel (Rooted.power T J) (c ∘ Rooted.fold) l G) :
    Rooted.power (transform T c l) J ⊑ G := by
  let m := (powerSlots T c l hr).trans Q.emb
  refine ⟨⟨⟨m, ?_⟩, m.injective⟩⟩
  intro x y hxy
  obtain ⟨j,u,v,h,rfl,rfl⟩ := Rooted.power_adj.mp hxy
  obtain ⟨tag, htag⟩ : ∃ t, edgeOf T c l t = s(u,v) := (fromEdgeSet_adj _).mp h |>.1
  rcases tag with ⟨e,i⟩|i
  · change s(chain T c l e i.castSucc, chain T c l e i.succ) = s(u,v) at htag
    have he := Q.seg_adj (petalOE T c hr (j,e)) i
    rw [← powerSlots_petal_chain T c l hr j e i.castSucc,
        ← powerSlots_petal_chain T c l hr j e i.succ] at he
    rcases Sym2.eq_iff.mp htag with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact he
    · exact he.symm
  · change s(old T c l (.inr i),anchor T c l (sideOf c i)) = s(u,v) at htag
    have hh : G.Adj (m (Rooted.petal j (old T c l (.inr i))))
        (m (Rooted.petal j (anchor T c l (sideOf c i)))) := by
      simp only [m, Embedding.trans_apply, powerSlots_petal_old, powerSlots_petal_anchor]
      exact Q.cap_adj (Rooted.petal j (.inr i))
    rcases Sym2.eq_iff.mp htag with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hh
    · exact hh.symm

end Erdos571.CK
