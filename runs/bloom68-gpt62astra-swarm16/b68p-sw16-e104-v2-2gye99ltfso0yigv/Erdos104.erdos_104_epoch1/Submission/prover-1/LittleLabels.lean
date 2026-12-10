import Submission.LittleTiles

/-! Finite-height capture. -/
set_option linter.style.openClassical false

noncomputable section
open Finset Function
open scoped Classical
namespace Erdos104.LittleTiles
variable {E V : Type*} {T : Finset E} {w : E → Fin 3 → V} {r L D : ℕ}

private theorem name_set {X : Type*} {s : Finset X} {m : ℕ} (hne : s.Nonempty) (hm : s.card ≤ m) :
    ∃ (S : Finset (Fin m)) (back : Fin m → X) (encode : ↥s → Fin m), S.card = s.card ∧
      Set.BijOn back ↑S ↑s ∧ (∀ x : ↥s, encode x ∈ S ∧ back (encode x) = x) := by
  let g : ↥s ↪ Fin m := s.equivFin.toEmbedding.trans (Fin.castLEEmb hm)
  let : Nonempty ↥s := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let back := invFun g
  have left : LeftInverse back g := leftInverse_invFun g.injective
  let S := univ.map g
  have hg (x : ↥s) : g x ∈ S := mem_map.mpr ⟨x,mem_univ x,rfl⟩
  refine ⟨S,fun i => (back i).val,g,by simp [S],⟨?_,?_,?_⟩,fun x => ⟨hg x,congrArg Subtype.val (left x)⟩⟩
  · exact fun _ _ => (back _).2
  · intro i hi j hj h; obtain ⟨x,_,rfl⟩ := mem_map.mp hi; obtain ⟨y,_,rfl⟩ := mem_map.mp hj
    exact congrArg g (by simpa only [left x,left y] using (Subtype.ext h : back (g x) = back (g y)))
  · intro x hx; let x' : ↥s := ⟨x,hx⟩; exact ⟨g x',hg x',congrArg Subtype.val (left x')⟩

theorem Packet.labels (p : Packet T w r L D) (hr : 0 < r) :
    ∃ (M : Finset (Fin (r^2))) (S : Finset (Fin (L*r))) (ev : Fin (r^2) → E)
        (vtx : Fin (L*r) → V) (slot : Fin (r^2) → Fin 3 → Fin (L*r)),
      M.card = p.marks.card ∧ S.card = (participants p.marks w).card ∧
      Set.BijOn ev ↑M ↑p.marks ∧ Set.BijOn vtx ↑S ↑(participants p.marks w) ∧
      ∀ e ∈ M, ∀ j, slot e j ∈ S ∧ vtx (slot e j) = w (ev e) j := by
  have hne : p.marks.Nonempty := by
    apply card_pos.mp; by_contra! ha
    have hm := p.mass; rw [Nat.eq_zero_of_le_zero ha, mul_zero] at hm
    have : 0 < r^2 := by positivity
    omega
  have hpart (e) (he : e ∈ p.marks) (j) : w e j ∈ participants p.marks w := mem_participants.mpr ⟨e,he,j,rfl⟩
  have hn : (participants p.marks w).Nonempty := ⟨_, hpart _ hne.choose_spec 0⟩
  obtain ⟨M,ev,_,hM,bM,_⟩ := name_set hne p.marks_le
  obtain ⟨S,vtx,encode,hS,bS,dS⟩ := name_set hn p.sites_le
  let slot (e : Fin (r^2)) (j : Fin 3) := encode (if h : e ∈ M then ⟨_, hpart _ (bM.mapsTo h) j⟩ else
    ⟨_,hn.choose_spec⟩)
  refine ⟨M,S,ev,vtx,slot,hM,hS,bM,bS,?_⟩
  intro e he j; dsimp only [slot]; rw [dif_pos he]; exact dS _

end Erdos104.LittleTiles
