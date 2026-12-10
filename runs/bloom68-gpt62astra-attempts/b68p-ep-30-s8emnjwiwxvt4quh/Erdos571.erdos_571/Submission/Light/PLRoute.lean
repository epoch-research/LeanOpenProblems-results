import Submission.Light.PLPinTwo
import Submission.Light.PLOrder

/-! # From an allowed ordered run of actual positions to a footprint -/
namespace PP.PL
open Finset
noncomputable section
open Classical
variable {T : Page} {P : Pin T}

structure Run (P : Pin T) where
  j : ℕ
  pos : ℕ→Pos
  long : 2≤j
  size : j≤T.k
  vertex : ∀ s≤j, pos s∈T.vertices
  edge : ∀ s < j, Touch T (pos s) (pos (s+1))
  inj : ∀ i≤j, ∀ s≤j, pos i=pos s → i=s
  left : pos 0∈P.val
  right : pos j∈P.val
  free : ∀ s, 0<s → s<j → pos s∉P.val
  full : 3≤j → j=T.k → T.k%2=0 → (depth T (pos 0))%2=0

namespace Run
variable (L : Run P)

def dom := (range (L.j+1)).image L.pos
lemma atD {s} (hs : s≤L.j) : L.pos s∈L.dom := mem_image_of_mem _ (mem_range.mpr (by omega))
lemma fromD {p} (hp : p∈L.dom) : ∃ s≤L.j, L.pos s=p := by obtain ⟨i,hi,e⟩ := mem_image.mp hp; exact ⟨i,Nat.lt_succ_iff.mp (mem_range.mp hi),e⟩
lemma domSub : L.dom⊆T.vertices := by intro p hp; obtain ⟨i,hi,rfl⟩ := L.fromD hp; exact L.vertex _ hi
lemma domSize : L.dom.card=L.j+1 := by
  unfold dom; rw [card_image_iff.mpr (by intro i hi s hs e; exact L.inj _ (Nat.lt_succ_iff.mp (mem_range.mp hi)) _ (Nat.lt_succ_iff.mp (mem_range.mp hs)) e),card_range]
def foot (h : T.lo<T.hi) : Foot T P where
  dom := L.dom
  leaves := {L.pos 0,L.pos L.j}
  sub := L.domSub
  lsub := insert_subset (L.atD (Nat.zero_le _)) (singleton_subset_iff.mpr (L.atD le_rfl))
  pinned := insert_subset L.left (singleton_subset_iff.mpr L.right)
  free := by intro p hp; obtain ⟨hv,hn⟩ := mem_sdiff.mp hp; obtain ⟨s,hs,rfl⟩ := L.fromD hv; refine mem_sdiff.mpr ⟨L.vertex _ hs,L.free _ ?_ ?_⟩
             · by_contra! he; exact hn (mem_insert.mpr (Or.inl (congrArg L.pos (by omega))))
             · by_contra! he; exact hn (mem_insert_of_mem (mem_singleton.mpr (congrArg L.pos (by omega))))
  nonempty := by
    have hj := L.long; refine ⟨L.pos 1,mem_sdiff.mpr ⟨L.atD (by omega),?_⟩⟩
    rintro he; rcases mem_insert.mp he with he|he
    · have := L.inj _ (by omega) _ (by omega) he; omega
    · have := L.inj _ (by omega) _ le_rfl (mem_singleton.mp he); omega
  f := L.j
  edges_le := by have := card_le_card L.domSub; have := size_page h (by have := L.long; have := L.size; omega : 0<T.k); rw [L.domSize] at *; omega

def ord (h : T.lo<T.hi) : Fin (L.j+1) ≃ (L.foot h).dom := by
  let f (s : Fin (L.j+1)) : (L.foot h).dom := ⟨L.pos s.val,L.atD (by omega)⟩
  exact Equiv.ofBijective f ⟨fun x y eq => Fin.ext (L.inj _ (by omega) _ (by omega) (congrArg Subtype.val eq)),by
    intro x; obtain ⟨s,hs,e⟩ := L.fromD x.prop; exact ⟨⟨s,by omega⟩,Subtype.ext e⟩⟩

def ordered (h : T.lo<T.hi) (hj : 3≤L.j) : OrderedWitness (L.foot h) where
  ord := L.ord h
  touch s hs := L.edge s hs
  short := hj
  length := L.size
  full := L.full hj

lemma tri (h : L.j=2) : Tri P := by
  refine ⟨L.pos 0,L.pos 1,L.pos 2,L.left,h ▸ L.right,L.vertex _ (by omega),L.free _ (by decide) (by omega),?_,L.edge _ (by omega),L.edge _ (by omega)⟩
  intro e; have := L.inj _ (by omega) _ (by omega) e; omega

end Run
end
end PP.PL
