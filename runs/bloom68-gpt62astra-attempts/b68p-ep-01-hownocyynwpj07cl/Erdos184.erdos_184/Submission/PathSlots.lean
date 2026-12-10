import Submission.PathLocal

/-! Each complete distance block in a half contains exactly one input and one
output. A slot is specified by its side, block number, and direction. -/
namespace EG184.PathProof
noncomputable section
open Finset BipProof
open scoped Classical

variable {E : Edges}

def num (E : Edges) (v : ℕ) (b : Bool) : ℕ := (full E v b).card / 2

structure Slot (C : Coloring E) (v : ℕ) (b : Bool) (k : ℕ) (t : Bool) (w : ℕ) : Prop where
  edge : s(v,w) ∈ E
  half : side v w = b
  mem : gap v w ∈ full E v b
  index : block (full E v b) (gap v w) = k
  dir : C.color (v,w) = t

lemma Slot.lt {C : Coloring E} {v b k t w} (h : Slot C v b k t w) : k < num E v b :=
  h.index ▸ block_lt (trim_even _) h.mem

lemma Slot.indices {C : Coloring E} {v b k t w b' k' t'} (h : Slot C v b k t w)
    (h' : Slot C v b' k' t' w) : b = b' ∧ k = k' := by
  obtain rfl := h.half.symm.trans h'.half
  exact ⟨rfl,h.index.symm.trans h'.index⟩

lemma Slot.unique {C : Coloring E} {v b k t x y} (h : Slot C v b k t x)
    (h' : Slot C v b k t y) : x = y := by
  have hx : endpoint v b (gap v x) = x := by rw [← h.half,endpoint_gap]
  have hy : endpoint v b (gap v y) = y := by rw [← h'.half,endpoint_gap]
  rcases block_cases (trim_even _) h.mem h'.mem (h'.index.trans h.index.symm) with eq|eq
  · exact hx.symm.trans ((congrArg (endpoint v b) eq.symm).trans hy)
  · have hp : paired E v x := by unfold paired; rw [h.half]; exact h.mem
    have hp' : partner E v x = y := by rw [partner,h.half,full,← eq,hy]
    have bad := C.opp _ _ hp; rw [hp',h.dir,h'.dir] at bad
    exact (Bool.not_ne_self _ bad.symm).elim

lemma slot_exists (C : Coloring E) (v : ℕ) (b : Bool) {k : ℕ} (hk : k < num E v b) (t : Bool) :
    ∃ w, Slot C v b k t w := by
  let s := full E v b
  have hi : 2*k < s.card := by change k < s.card/2 at hk; omega
  let d := atIdx s (2*k)
  have hd : d ∈ s := atIdx_mem hi
  have hb : block s d = k := by rw [block,idx_at hi]; omega
  let w := endpoint v b d
  obtain ⟨he, hs, hg⟩ := coords (trim_sub _ hd)
  change side v w = b at hs
  change gap v w = d at hg
  have hslot (h : C.color (v,w) = t) : Slot C v b k t w :=
    ⟨he, hs, hg ▸ hd, hg ▸ hb, h⟩
  by_cases hc : C.color (v,w) = t
  · exact ⟨w,hslot hc⟩
  have hp : paired E v w := by unfold paired; rw [hs,hg]; exact hd
  have hm : mate s d ∈ s := mate_mem (trim_even _) hd
  obtain ⟨he',hs',hg'⟩ := coords (trim_sub _ hm)
  have hp' : partner E v w = endpoint v b (mate s d) := by rw [partner,hs,hg]
  have hh := C.opp _ _ hp; rw [hp',Bool.eq_not_of_ne hc,Bool.not_not] at hh
  refine ⟨_,he',hs',?_,?_,hh⟩
  · rw [hg']; exact hm
  · rw [hg']; exact (block_mate (trim_even _) hd).trans hb

/-- Actual neighbor in a prescribed slot (arbitrary if the block does not exist). -/
def rep (C : Coloring E) (v : ℕ) (b : Bool) (k : ℕ) (t : Bool) :=
  if h : k < num E v b then (slot_exists C v b h t).choose else 0

lemma rep_slot (C : Coloring E) (v : ℕ) (b : Bool) {k : ℕ} (hk : k < num E v b) (t : Bool) :
    Slot C v b k t (rep C v b k t) := by
  rw [rep,dif_pos hk]; exact (slot_exists C v b hk t).choose_spec

lemma Slot.eq_rep {C : Coloring E} {v b k t w} (h : Slot C v b k t w) : w = rep C v b k t :=
  h.unique (rep_slot C v b h.lt t)

end
end EG184.PathProof
