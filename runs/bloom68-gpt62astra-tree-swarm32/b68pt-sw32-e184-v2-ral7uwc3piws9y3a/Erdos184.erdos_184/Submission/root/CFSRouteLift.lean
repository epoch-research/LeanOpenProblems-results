import Submission.CFSRouteIface
import Submission.DenseIface

/-! # Lifting local reservoir routes into the parent graph -/

namespace Erdos184.CFS
open SimpleGraph EG184

/-- The reservoir inside a cluster, regarded in the ambient vertex type. -/
def ambientPart {V : Type*} {k : ℕ} (cl : V → Fin k) (i : Fin k)
    (s : Finset {v // cl v = i}) : Finset V := s.map (.subtype _)

@[simp] theorem card_ambientPart {V : Type*} {k : ℕ} (cl : V → Fin k) (i : Fin k)
    (s : Finset {v // cl v = i}) : (ambientPart cl i s).card = s.card := by
  simp [ambientPart]

theorem cl_eq_of_mem_ambientPart {V : Type*} {k : ℕ} (cl : V → Fin k) (i : Fin k)
    (s : Finset {v // cl v = i}) {x : V} (hx : x ∈ ambientPart cl i s) : cl x = i := by
  rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
  exact a.property

private theorem card_pre_le {α β : Type*} (s : Finset β) (f : α ↪ β) :
    (s.preimage f f.injective.injOn).card ≤ s.card := by
  classical
  rw [Finset.card_preimage]; exact Finset.card_filter_le ..

theorem localSupply_of_fibres {V : Type*} (G : SimpleGraph V) {k : ℕ} (cl : V → Fin k)
    (S : (i : Fin k) → Finset {v // cl v = i}) (bad : Finset V) (wc ec lc : Fin k → ℕ)
    (hbad : ∀ i, ambientPart cl i (S i) ⊆ bad)
    (hcore : ∀ i, CoreRoute (G.induce {v | cl v = i}) (S i) (wc i) (ec i) (lc i)) :
    LocalSupply G bad cl (fun i ↦ ambientPart cl i (S i)) wc ec lc := by
  classical
  intro i x y hxy hx hy hxb hyb W F hsW hnW hsF hnF
  let f : {v // cl v = i} ↪ V := .subtype _
  let h : G.induce {v | cl v = i} ↪g G := Embedding.induce _
  let xs : {v // cl v = i} := ⟨x, hx⟩
  let ys : {v // cl v = i} := ⟨y, hy⟩
  let W' := W.preimage f f.injective.injOn
  let F' := F.preimage f.sym2Map f.sym2Map.injective.injOn
  have hWS : W' ⊆ S i := by
    intro w hw
    have hwU := hsW (Finset.mem_preimage.mp hw)
    exact (Finset.mem_map' f).mp hwU
  have he_sub : ∀ e ∈ F', ∀ a ∈ e, a ∈ S i := by
    intro e he v hv
    have heF : f.sym2Map e ∈ F := Finset.mem_preimage.mp he
    have hvF : f v ∈ f.sym2Map e := Sym2.mem_map.mpr ⟨v,hv,rfl⟩
    exact (Finset.mem_map' f).mp (hsF _ heF _ hvF)
  obtain ⟨p, hp, pn, ps, pedge, phit⟩ := hcore i xs ys
    (fun he ↦ hxy (congrArg Subtype.val he))
    (fun hh ↦ hxb (hbad i ((Finset.mem_map' f).mpr hh)))
    (fun hh ↦ hyb (hbad i ((Finset.mem_map' f).mpr hh))) _ _ hWS ((card_pre_le W f).trans hnW)
    he_sub ((card_pre_le F f.sym2Map).trans hnF)
  refine ⟨p.map h.toHom, hp.map h.injective, (Walk.length_map _ _).trans_le pn, ?_, ?_, ?_⟩
  · intro z hz
    change z ∈ (p.map h.toHom).support at hz
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    rcases ps w hw with rfl | rfl | ⟨hu,hn⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr <| Or.inr ⟨(Finset.mem_map' f).mpr hu, fun hc ↦ hn (Finset.mem_preimage.mpr hc)⟩
  · change Disjoint (p.map h.toHom).edgeSet (F : Set (Sym2 V))
    rw [Walk.edgeSet_map, Set.disjoint_left]
    rintro _ ⟨e,he,rfl⟩ hval
    exact Set.disjoint_left.mp pedge he (Finset.mem_preimage.mpr hval : e ∈ F')
  · intro e he
    change e ∈ (p.map h.toHom).edgeSet at he
    rw [Walk.edgeSet_map] at he
    obtain ⟨e0,h0,rfl⟩ := he
    obtain ⟨w, hw, hw'⟩ := phit e0 h0
    exact ⟨f w,(Finset.mem_map' f).mpr hw, Sym2.mem_map.mpr ⟨w,hw', rfl⟩⟩

end Erdos184.CFS
