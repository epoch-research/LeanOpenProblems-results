import Submission.Light.PLRegion
import Submission.Light.PLBranch

/-! # Interval partition and unshortened k=2 cut geometry -/
namespace PP.PL
open Finset
noncomputable section
open Classical

lemma sub_edges {T : Page} {a b : ℕ} (ha : T.lo≤a) (hb : b≤T.hi) : (T.sub a b).edges⊆T.edges := by
  intro e he; rcases mem_union.mp he with h|h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h; exact mem_union_left _ (mem_image_of_mem _ ((Ico_subset_Ico ha hb) hi))
  · obtain ⟨l,hl,hh⟩ := mem_biUnion.mp h; apply mem_union_right _; apply mem_biUnion.mpr; refine ⟨l,?_,hh⟩
    cases l with
    | spine i => have H := (has_spine ..).mp hl; change a ≤ i ∧ i<b-1 at H; exact (has_spine ..).mpr ⟨ha.trans H.1,by omega⟩
    | arm i j => have H := (has_arm ..).mp hl; exact (has_arm ..).mpr ⟨(Ico_subset_Ico ha hb) H.1,H.2⟩

theorem spine_left {T : Page} (hk : T.k=2) {g : ℕ} (hg : Link.spine g∈T.links) : Touch T (.hub g) (.mid (.spine g) 1) := by
  apply Or.inl; apply mem_union_right _; apply mem_biUnion.mpr; refine ⟨.spine g,hg,?_⟩; apply mem_image.mpr; exact ⟨0,by simp [hk],by simp [hk,Link.atPos]⟩
theorem spine_right {T : Page} (hk : T.k=2) {g : ℕ} (hg : Link.spine g∈T.links) : Touch T (.mid (.spine g) 1) (.hub (g+1)) := by
  apply Or.inl; apply mem_union_right _; apply mem_biUnion.mpr; refine ⟨.spine g,hg,?_⟩; apply mem_image.mpr; exact ⟨1,by simp [hk],by simp [hk,Link.atPos]⟩

structure Block (T : Page) where
  a : ℕ
  b : ℕ
  lo : T.lo≤a
  pos : a<b
  hi : b≤T.hi

namespace Block
variable {T : Page} (I : Block T)

def L := T.sub T.lo I.a
def R := T.sub I.b T.hi
def C := T.sub I.a I.b
def lc := T.lo<I.a
def rc := I.b<T.hi
def z := Pos.mid (.spine (I.a-1)) 1
def y := Pos.mid (.spine (I.b-1)) 1

def plus (p : Prop) (x : Pos) (S : Finset Pos) := if p then insert x S else S
lemma plus_mem {p : Prop} {x t : Pos} {S} : t∈plus p x S ↔ (p ∧ t=x) ∨ t∈S := by by_cases hp : p <;> simp [plus,hp]

def O := I.L.vertices∪I.R.vertices
def Q := plus I.lc I.z (plus I.rc I.y I.C.vertices)
def M := plus I.lc (.hub (I.a-1)) (plus I.rc (.hub I.b) I.Q)
def X := I.C.roots
def outside := I.L.edges∪I.R.edges
def inside := T.edges.filter (fun e => e.1∈I.M ∧ e.2∈I.M)

macro "pp_unblock" : tactic => `(tactic| (simp_all [M,Q,X,O,L,R,C,plus_mem,lc,rc,z,y,Page.roots,Page.sub,Page.hubs] <;> omega))
lemma cover (hk : T.k=2) : T.vertices ⊆ I.O∪I.M := by
  have := I.lo; have := I.pos; have := I.hi; intro x hx; cases x with
  | hub i | direct i | tip i j => pp_unblock
  | mid l s => cases l <;> pp_unblock
lemma msub (hk : T.k=2) : I.M ⊆ T.vertices := by
  have := I.lo; have := I.pos; have := I.hi; intro x hx; cases x with
  | hub i | direct i | tip i j => pp_unblock
  | mid l s => cases l <;> pp_unblock
lemma rootCover : ∀ x∈T.vertices, x.Root → x∈I.O∪I.X := by
  have := I.lo; have := I.pos; have := I.hi; intro x hx hr; cases x with
  | hub i | direct i | tip i j => pp_unblock
  | mid l s => cases l <;> pp_unblock
lemma apart : Disjoint I.O I.X := by
  have := I.lo; have := I.pos; have := I.hi; apply disjoint_left.mpr; intro x hx hy; cases x with
  | hub i | direct i | tip i j => pp_unblock
  | mid l s => cases l <;> pp_unblock
lemma disj : Disjoint I.L.vertices I.R.vertices := by
  have := I.pos; apply disjoint_left.mpr; intro x hx hy; cases x with
  | hub i | direct i | tip i j => pp_unblock
  | mid l s => cases l <;> pp_unblock
lemma cuts : ∀ x∈I.M, x∈I.O → (I.lc ∧ x=.hub (I.a-1)) ∨ (I.rc ∧ x=.hub I.b) := by
  have := I.lo; have := I.pos; have := I.hi; intro x hx hy; cases x with
  | hub i | direct i | tip i j => pp_unblock
  | mid l s => cases l <;> pp_unblock
lemma qsub : I.Q⊆I.M := by simp [M,plus_mem,subset_iff]; tauto
lemma fixed : I.X⊆I.Q := by intro x hx; simp only [Q,plus_mem]; exact Or.inr (Or.inr (mem_union_left _ hx))
lemma xRoot {x} (hx : x∈I.X) : x.Root := memroots_root hx
lemma pinX : Pos.direct I.a∈I.X := by have := I.pos; pp_unblock
lemma pinT : Pos.direct I.a∈T.vertices := (has_direct ..).mpr (mem_Ico.mpr ⟨I.lo,I.pos.trans_le I.hi⟩)
lemma zAdj (hk : T.k=2) (hl : I.lc) : Touch T I.z (.hub (I.a-1)) ∧ Touch T (.hub I.a) I.z := by
  have := I.pos; have := I.hi; change T.lo<I.a at hl
  have h : Link.spine (I.a-1)∈T.links := (has_spine ..).mpr ⟨by omega,by omega⟩
  exact ⟨(spine_left hk h).symm, by simpa [Touch,z,Nat.sub_add_cancel (by omega : 1≤I.a)] using (spine_right hk h).symm⟩
lemma yAdj (hk : T.k=2) (hr : I.rc) : Touch T I.y (.hub I.b) ∧ Touch T (.hub (I.b-1)) I.y := by
  have := I.pos; have := I.lo; change I.b<T.hi at hr
  have h : Link.spine (I.b-1)∈T.links := (has_spine ..).mpr ⟨by omega,by omega⟩
  exact ⟨by simpa [y,Nat.sub_add_cancel (by omega : 1≤I.b)] using spine_right hk h,spine_left hk h⟩

lemma qConn (hk : T.k=2) : Linked I.Q (Touch T) := by
  have h : Linked I.C.vertices (Touch T) := (linked_page (T := I.C) (by change 2≤T.k; omega)).mono (by
    intro x y h; rcases h with h|h; exacts [Or.inl (sub_edges I.lo I.hi h),Or.inr (sub_edges I.lo I.hi h)])
  have h' : Linked (plus I.rc I.y I.C.vertices) (Touch T) := by
    by_cases hr : I.rc
    · rw [plus,if_pos hr]; have a := (I.yAdj hk hr).2
      apply linked_insert h _ a.symm a; apply (has_hub ..).mpr; apply mem_Ico.mpr; have := I.pos; change I.a≤I.b-1 ∧ I.b-1<I.b; omega
    · simpa [plus,hr] using h
  unfold Q; by_cases hl : I.lc
  · rw [plus,if_pos hl]; have a := (I.zAdj hk hl).2
    apply linked_insert h' _ a.symm a; exact plus_mem.mpr (Or.inr ((has_hub ..).mpr (mem_Ico.mpr ⟨le_rfl,I.pos⟩)))
  · simpa [plus,hl] using h'

lemma mConn (hk : T.k=2) : Linked I.M (Touch T) := by
  have h : Linked (plus I.rc (.hub I.b) I.Q) (Touch T) := by
    by_cases hr : I.rc
    · rw [plus,if_pos hr]; have a := (I.yAdj hk hr).1
      apply linked_insert (I.qConn hk) _ a.symm a; exact plus_mem.mpr (Or.inr (plus_mem.mpr (Or.inl ⟨hr,rfl⟩)))
    · simpa [plus,hr] using I.qConn hk
  unfold M; by_cases hl : I.lc
  · rw [plus,if_pos hl]; have a := (I.zAdj hk hl).1
    apply linked_insert h _ a.symm a; exact plus_mem.mpr (Or.inr (plus_mem.mpr (Or.inl ⟨hl,rfl⟩)))
  · simpa [plus,hl] using h

end Block
end
end PP.PL
