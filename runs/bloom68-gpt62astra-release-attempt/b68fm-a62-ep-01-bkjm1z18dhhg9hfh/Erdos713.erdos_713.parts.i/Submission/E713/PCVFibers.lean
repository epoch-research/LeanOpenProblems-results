import Submission.E713.PCVCut

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Fibers of the separated entries. With a point and a resource prescribed,
choose a mover neighboring that resource, even when it belongs only to the
alternate palette. Then use a two-row cap. -/
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PCV
variable {V I : Type} [Fintype V] [Fintype I] {G : SimpleGraph V}

omit [Fintype I] in
private lemma row_cap (a b k : I → V) (good : ∀ i, Candidate G {a i,b i,k i})
    (sep : ∀ i j, a i = a j → k i = k j → i = j) (v u : V) :
    num (fun i ↦ a i = v ∧ b i = u) ≤ 3 := by
  let F := {i // a i = v ∧ b i = u}
  let T := {w // Candidate G {v,u,w}}
  let tag (i : F) : T := ⟨k i.val,by simpa only [i.property.1,i.property.2] using good i.val⟩
  have inj : Function.Injective tag := fun i j h ↦ Subtype.ext
    (sep _ _ (i.property.1.trans j.property.1.symm) (congrArg Subtype.val h))
  exact (Nat.card_le_card_of_injective tag inj).trans (completion_cap G v u)

private lemma resource_cap (s : Entries G I)
    (xz : ∀ v u, num (fun i ↦ s.x i = v ∧ s.z i = u) ≤ 3)
    (xy : ∀ v u, num (fun i ↦ s.x i = v ∧ s.y i = u) ≤ 1) (v u : V) :
    num (fun i ↦ (∃ b e, s.pal i b e = v) ∧ (s.x i = u ∨ s.y i = u ∨ s.z i = u)) ≤ 5*Dmax G+1 := by
  let N (a : V) := G.Adj v a
  have deg : num N ≤ Dmax G := by
    change Nat.card (G.neighborSet v) ≤ _
    rw [Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree]
    exact le_sup (f := fun a ↦ G.degree a) (mem_univ v)
  let X (i : I) := s.x i = u ∧ N (s.y i)
  let Y (i : I) := s.y i = u ∧ N (s.x i)
  let Z (i : I) := s.z i = u ∧ N (s.x i)
  have hx : num X ≤ 1*num N := num_and_preimage_le s.y _ N (fun a _ ↦ xy u a)
  have hy : num Y ≤ 1*num N := num_and_preimage_le s.x _ N (fun a _ ↦ (num_mono
    (fun _ h ↦ And.intro h.2 h.1)).trans (xy a u))
  have hz : num Z ≤ 3*num N := num_and_preimage_le s.x _ N (fun a _ ↦ (num_mono
    (fun _ h ↦ And.intro h.2 h.1)).trans (xz a u))
  apply (num_mono (q := fun i ↦ X i ∨ Y i ∨ Z i) ?_).trans
    ((num_or_le ..).trans ((Nat.add_le_add_left (num_or_le Y Z) _).trans (by omega)))
  rintro i ⟨⟨b,e,rfl⟩,h|h|h⟩
  · exact Or.inl ⟨h,(s.ay i b e).symm⟩
  · exact Or.inr (Or.inl ⟨h,(s.ax i b e).symm⟩)
  · exact Or.inr (Or.inr ⟨h,(s.ax i b e).symm⟩)

lemma kept_cap (G : SimpleGraph V) (c : V → Fin 5) :
    EntryCap (entries G c) (Nat.card V) 3 1 (5*Dmax G+1) := by
  let s := entries G c
  have sep (i j : Kept G c) (hx : s.x i = s.x j) (hy : s.y i = s.y j) : i = j :=
    Subtype.ext (Raw.ext_xy hx hy)
  have xz := row_cap s.x s.z s.y (G := G) (fun i ↦ by
    change Candidate G {i.val.x,i.val.z,i.val.y}
    rw [Finset.pair_comm i.val.z]; exact i.val.first) sep
  have yz := row_cap s.y s.z s.x (G := G) (fun i ↦ by
    change Candidate G {i.val.y,i.val.z,i.val.x}
    rw [Finset.pair_comm i.val.z,insert_comm i.val.y i.val.x]; exact i.val.first)
    (fun i j hy hx ↦ sep i j hx hy)
  have xy (v u : V) : num (fun i ↦ s.x i = v ∧ s.y i = u) ≤ 1 :=
    Finite.card_le_one_iff_subsingleton.mpr ⟨fun i j ↦ Subtype.ext (sep _ _ (i.property.1.trans j.property.1.symm)
      (i.property.2.trans j.property.2.symm))⟩
  refine ⟨?_,?_,?_,xz,yz,xy,resource_cap s xz xy⟩ <;>
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem cut_entries (cut : CutLemma) (G : SimpleGraph V) : ∃ c : V → Fin 5,
    num (Usable G) ≤ 5^8 * Nat.card (Kept G c) ∧ EntryCap (entries G c) (Nat.card V) 3 1 (5*Dmax G+1) := by
  obtain ⟨c,hc⟩ := cut (prescribe (G := G)) consistent
  exact ⟨c,hc,kept_cap G c⟩

end Erdos713Partial.Prism.PCV
