import Submission.Light.PLBlockMiddle
import Submission.Light.PLRoute

/-! # Disjoint peripheral rays of a free interval, in outward order

The base page has all internal spine links and private edges but no arms.
Every terminal arm or crossing spine is represented once, with its free hub
at distance zero. The base and the positive parts of these rays decompose
all truncated reference sets used for both shifted and unshifted ends. -/
namespace PP.PL
open Finset
noncomputable section
open Classical

inductive Ray where | left | right | arm (i j : ℕ) deriving DecidableEq, Repr
namespace Block
variable {T : Page} (I : Block T)

def base : Page := { I.C with m := fun _ => 0 }
def rays := (({Ray.left} : Finset Ray).filter (fun _ => I.lc)) ∪ (({Ray.right} : Finset Ray).filter (fun _ => I.rc)) ∪
  I.C.hubs.biUnion (fun i => (range (T.m i)).image (Ray.arm i))
@[simp] lemma rLeft : Ray.left∈I.rays ↔ I.lc := by by_cases hl : I.lc <;> by_cases hr : I.rc <;> simp [rays,hl,hr]
@[simp] lemma rRight : Ray.right∈I.rays ↔ I.rc := by by_cases hl : I.lc <;> by_cases hr : I.rc <;> simp [rays,hl,hr]
@[simp] lemma rArm (i j : ℕ) : Ray.arm i j∈I.rays ↔ i∈I.C.hubs ∧ j<T.m i := by by_cases hl : I.lc <;> by_cases hr : I.rc <;> simp [rays,hl,hr]

def link : Ray→Link | .left => .spine (I.a-1) | .right => .spine (I.b-1) | .arm i j => .arm i j
def head : Ray→Pos | .left => .hub I.a | .right => .hub (I.b-1) | .arm i _ => .hub i
def endp : Ray→Pos | .left => .hub (I.a-1) | .right => .hub I.b | .arm i j => .tip i j
def rp (r : Ray) (s : ℕ) := (I.link r).atPos T.k (if r=.left then T.k-s else s)

theorem rLink {r} (hr : r∈I.rays) : I.link r∈T.links := by
  have := I.lo; have := I.pos; have := I.hi; cases r <;> simp_all [lc,rc,C,Page.hubs,Page.sub,link] <;> omega
lemma baseHead {r} (hr : r∈I.rays) : I.head r∈I.base.vertices := by
  have := I.pos; cases r <;> simp_all [base,head,C,Page.hubs,Page.sub] <;> omega
lemma startRay (hk : 0<T.k) {r} (hr : r∈I.rays) : I.rp r 0=I.head r := by
  have := I.pos; cases r <;> simp_all [rp,link,head,Link.atPos,lc,hk.ne'] <;> omega
lemma endRay (hk : 0<T.k) {r} (hr : r∈I.rays) : I.rp r T.k=I.endp r := by
  have := I.pos; cases r <;> simp_all [rp,link,endp,Link.atPos,hk.ne'] <;> omega
lemma midRay {r} {s : ℕ} (hs : 0<s) (ht : s<T.k) : I.rp r s=.mid (I.link r) (if r=.left then T.k-s else s) := by
  cases r <;> simp [rp,Link.atPos,hs.ne',ht.ne,show T.k-s≠0 by omega,show T.k-s≠T.k by omega]
lemma rpV {r s} (hr : r∈I.rays) (hs : s≤T.k) : I.rp r s∈T.vertices := page_at_pos (I.rLink hr) (by split_ifs <;> omega)
lemma rayTouch {r} (hr : r∈I.rays) {s} (hs : s<T.k) : Touch T (I.rp r s) (I.rp r (s+1)) := by
  have ed j (hj : j<T.k) : ((I.link r).atPos T.k j,(I.link r).atPos T.k (j+1))∈T.edges := mem_union_right _ (mem_biUnion.mpr ⟨_,I.rLink hr,mem_image_of_mem _ (mem_range.mpr hj)⟩)
  by_cases h : r=.left
  · apply Or.inr; simpa [rp,h,show T.k-(s+1)+1=T.k-s by omega] using ed (T.k-(s+1)) (by omega)
  · exact Or.inl (by simpa [rp,h] using ed s hs)
lemma rpInj {r} {s j} (hs : s≤T.k) (hj : j≤T.k) (eq : I.rp r s=I.rp r j) : s=j := by
  by_cases h : r=.left <;> simp only [rp,h,if_true,if_false] at eq
  · have := at_inj _ (Nat.sub_le ..) (Nat.sub_le ..) eq; omega
  · exact at_inj _ hs hj eq

lemma linksDiff {r p} (hr : r∈I.rays) (hp : p∈I.rays) (e : I.link r=I.link p) : r=p := by
  have := I.pos; cases r <;> cases p <;> simp_all [link,lc,rc] <;> omega
lemma endDiff {r p} (hr : r∈I.rays) (hp : p∈I.rays) (e : I.endp r=I.endp p) : r=p := by
  have := I.pos; cases r <;> cases p <;> simp_all [endp,lc,rc] <;> omega
lemma rpUnique {r p} (hr : r∈I.rays) (hp : p∈I.rays) {s j} (hs : 0<s) (hs' : s≤T.k) (hj : 0 < j) (hj' : j≤T.k)
    (eq : I.rp r s=I.rp p j) : r=p ∧ s=j := by
  have hk : 0<T.k := by omega
  have same : r=p := by
    rcases eq_or_lt_of_le hs' with e|e <;> rcases eq_or_lt_of_le hj' with f|f
    · rw [e,f,I.endRay hk hr,I.endRay hk hp] at eq; exact I.endDiff hr hp eq
    · rw [e,I.endRay hk hr,I.midRay hj f] at eq; cases r <;> cases eq
    · rw [f,I.endRay hk hp,I.midRay hs e] at eq; cases p <;> cases eq
    · rw [I.midRay hs e,I.midRay hj f] at eq; exact I.linksDiff hr hp (Pos.mid.inj eq).1
  subst p; exact ⟨rfl,I.rpInj hs' hj' eq⟩
lemma offBase {r} (hr : r∈I.rays) {s : ℕ} (hs : 0<s) (hs' : s≤T.k) : I.rp r s∉I.base.vertices := by
  have := I.pos; have := I.lo; have := I.hi
  rcases eq_or_lt_of_le hs' with e|e
  · rw [e,I.endRay (by omega) hr]; cases r <;> simp_all [base,endp,C,Page.hubs,Page.sub,lc,rc] <;> omega
  · rw [I.midRay hs e]; cases r <;> simp_all [base,link,C,Page.hubs,Page.sub,lc,rc] <;> omega

end Block
end
end PP.PL
