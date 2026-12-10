import Submission.ChainPin

/-! # Port interfaces and the connected frame with the active ends deleted -/
namespace E571.Chain.Word
open Finset SimpleGraph Piece
variable (W : Word) {l h : ℕ}

/-- The candidate to pass to the induction hypothesis at an existing port. -/
def satellite (ok : W.Valid l h) (e : End) (ex : W.Exits l h e) : Word :=
  match e,ex with
  | .left,he => W.restrict W.start l ⟨le_rfl,he,ok.2.1.le.trans ok.2.2⟩
  | .right,he => W.restrict h W.stop ⟨ok.1.trans ok.2.1.le,he,le_rfl⟩

@[simp] theorem satellite_k (ok : W.Valid l h) (e : End) (ex : W.Exits l h e) : (W.satellite ok e ex).k = W.k := by cases e <;> rfl
@[simp] theorem satellite_shape (ok : W.Valid l h) (e : End) (ex : W.Exits l h e) :
    (W.satellite ok e ex).shape = W.sat l h e := by cases e <;> rfl

theorem satellite_eligible {P B : ℕ} (el : W.Eligible P B) (ok : W.Valid l h) (e : End) (ex : W.Exits l h e) :
    (W.satellite ok e ex).Eligible P B := by
  cases e
  · exact el.restrict ⟨le_rfl,ex,ok.2.1.le.trans ok.2.2⟩
  · exact el.restrict ⟨ok.1.trans ok.2.1.le,ex,le_rfl⟩

theorem satellite_smaller (ok : W.Valid l h) (e : End) (ex : W.Exits l h e) :
    (W.satellite ok e ex).measure < W.measure := by
  cases e
  · exact W.restrict_smaller ⟨le_rfl,ex,ok.2.1.le.trans ok.2.2⟩ (Or.inr (ok.2.1.trans_le ok.2.2))
  · exact W.restrict_smaller ⟨ok.1.trans ok.2.1.le,ex,le_rfl⟩ (Or.inl (ok.1.trans_lt ok.2.1))

theorem satellite_center (ok : W.Valid l h) (e : End) (ex : W.Exits l h e) :
    let F := W.satellite ok e ex; F.start ≤ port l h e ∧ port l h e < F.stop := by
  have := W.port_guard ok e ex; cases e <;> exact mem_panel_guard.mp this

/-- Slice-level common names are *exactly* copies of the port, not one
common root name. This works for either end, including a missing end. -/
theorem live_port {t : ℕ} (ok : W.Valid l h) (e : End) (p : Name t) :
    Live (W.tile l h) W.k (Permanent W.k) p ∧ Live (W.sat l h e) W.k (Permanent W.k) p ↔
      W.Exits l h e ∧ ∃ i : Fin t, p = (some i,Role.core (port l h e)) := by
  have hm : (W.tile l h).verts W.k ∩ (W.sat l h e).verts W.k =
      (if W.Exits l h e then {Role.core (port l h e)} else ∅) := by
    cases e
    · rw [inter_comm]; exact W.split_left_overlap ok
    · exact W.split_right_overlap ok
  rcases p with ⟨tag,x⟩
  by_cases he : W.Exits l h e
  · rw [if_pos he] at hm
    have heq : x ∈ (W.tile l h).verts W.k ∧ x ∈ (W.sat l h e).verts W.k ↔ x = .core (port l h e) := by
      rw [← mem_inter,hm,mem_singleton]
    constructor
    · rintro ⟨h₁,h₂⟩; obtain rfl := heq.mp ⟨h₁.1,h₂.1⟩
      cases tag with
      | none => exact (h₁.2.mp rfl).elim
      | some i => exact ⟨he,i,rfl⟩
    · rintro ⟨_,i,hh⟩; cases hh; obtain ⟨h₁,h₂⟩ := heq.mpr rfl
      exact ⟨⟨h₁,by simp [Permanent]⟩,⟨h₂,by simp [Permanent]⟩⟩
  · rw [if_neg he] at hm; simp only [he,false_and,iff_false]
    rintro ⟨h₁,h₂⟩; exact notMem_empty x (hm ▸ mem_inter.mpr ⟨h₁.1,h₂.1⟩)

/-- For the limb split the only intersection in the target power is likewise
private, with one vertex for each slice. -/
theorem Limb.live_center {W : Word} (L : W.Limb) {t : ℕ} (p : Name t) :
    Live L.F.shape W.k (Permanent W.k) p ∧ Live L.part W.k (Permanent W.k) p ↔
      ∃ i : Fin t, p = (some i,Role.core L.center) := by
  rcases p with ⟨tag,x⟩
  have heq : x ∈ L.F.shape.verts W.k ∧ x ∈ L.part.verts W.k ↔ x = Role.core L.center := by
    rw [← mem_inter,L.meet,mem_singleton]
  constructor
  · rintro ⟨h₁,h₂⟩; obtain rfl := heq.mp ⟨h₁.1,h₂.1⟩
    cases tag with
    | none => exact (h₁.2.mp rfl).elim
    | some i => exact ⟨i,rfl⟩
  · rintro ⟨i,hh⟩; cases hh; obtain ⟨h₁,h₂⟩ := heq.mpr rfl
    exact ⟨⟨h₁,by simp [Permanent]⟩,⟨h₂,by simp [Permanent]⟩⟩

/-- Work on the native labelled test vertex type; do not remove permanent roots. -/
def frameSet (l h : ℕ) : Finset ((W.tile l h).Vertex W.k) :=
  (W.tile l h).roots W.k (fun x => x ∉ W.active l h)

abbrev frame (l h : ℕ) := (W.testGraph l h).induce (W.frameSet l h : Set _)

theorem frame_tree (ok : W.Valid l h) : (W.frame l h).IsTree := by
  have tree := W.tile_tree ok
  refine ⟨@Connected.mk _ _ (tree.connected.preconnected.induce_of_degree_eq_one ?_) ?_,tree.isAcyclic.induce _⟩
  · intro v hv; change v ∉ (W.tile l h).roots W.k (fun x => x ∉ W.active l h) at hv
    have ha : v.val ∈ W.active l h := by_contra (fun he => hv (mem_roots.mpr he))
    obtain ⟨e,ex,he⟩ := W.active_iff_port.mp ha
    intro x hx y hy; change Next _ _ v.val x.val at hx; change Next _ _ v.val y.val at hy
    rw [he] at hx hy
    exact Subtype.ext ((W.port_only_neighbor ok e ex hx).trans (W.port_only_neighbor ok e ex hy).symm)
  · have hs : Strand.guard l ∈ W.tile l h := mem_panel_guard.mpr ⟨le_rfl,ok.2.1⟩
    refine ⟨⟨⟨.guard l,guard_mem.mpr hs⟩,mem_roots.mpr ?_⟩⟩
    rw [mem_active]; simp

theorem frame_order (ok : W.Valid l h) : Fintype.card ↥(W.frameSet l h) + W.width l h = Fintype.card ((W.tile l h).Vertex W.k) := by
  have hs : W.active l h ⊆ (W.tile l h).verts W.k := fun _ => W.active_mem_tile ok
  rw [Fintype.card_coe,frameSet,card_roots_filter, ← W.active_card ok,Fintype.card_coe]
  have he : ((W.tile l h).verts W.k).filter (fun x => x ∉ W.active l h) = (W.tile l h).verts W.k \ W.active l h := by ext; simp
  rw [he,card_sdiff_of_subset hs]; have := card_le_card hs; omega

open scoped Classical in
theorem frame_edges (ok : W.Valid l h) : (W.frame l h).edgeFinset.card + W.width l h = (W.testGraph l h).edgeFinset.card := by
  have h₁ := (W.frame_tree ok).card_edgeFinset
  have h₂ := (W.tile_tree ok).card_edgeFinset
  have h₃ := W.frame_order ok
  change _ + 1 = Fintype.card ↥(W.frameSet l h) at h₁
  omega

end E571.Chain.Word
