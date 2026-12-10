import Submission.OddSpine
import Submission.AllRatPatterns
import Submission.AnchorLinkSystem

/-! Canonical lower-pattern adapter. Only this adapter needs the external
`AllRatPatterns`/`AnchorLinkSystem` modules, not the odd-spine assembler. -/
namespace Erdos571.OddSpine
open SimpleGraph Finset Pattern
variable {V O E X : Type*} {G : SimpleGraph V} {S : Finset V} {B q t n m j A : ℕ}

/-- Direct adapter for other consumers of the canonical `SP.LinkSystem`. -/
def Completed.toLinkSystem {g : O ↪ V} {s d : E → O} {k : ℕ} (L : Completed G g s d k) :
    SP.LinkSystem G g s d k where
  path := L.path
  start := L.start
  finish := L.finish
  fresh e w := by
    rintro h; obtain ⟨i,hi,hj,eq⟩ := (SP.Path.mem_inside ..).mp h
    exact L.fresh e i hi hj w eq
  sep := by
    intro e f hn; apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨i,hi,hj,eq⟩ := (SP.Path.mem_inside ..).mp hv
    obtain ⟨l,hl,hk,eq'⟩ := (SP.Path.mem_inside ..).mp hw
    exact L.sep hn i l hi hj hl hk (eq.trans eq'.symm)

@[simp] theorem Cat.endpoint_eq_linkEnd (lab : Fin n ⊕ X ≃ E) (parent : X → Fin (n+1)) (a : Fin t × E) (z : Bool) :
    Cat.endpoint lab parent a z = (Pattern.caterpillar lab parent).linkEnd a z := by rfl'

theorem Needs.contains [Fintype X] (need : Needs S (SP.Rich G j A) q ((m+1)-j) B q t G)
    (hj : j ≤ m+1) (hrows : n ≤ 2*B) (hleaves : Fintype.card X ≤ q)
    (hamp : amplitude n (Fintype.card X) t (m+1) ≤ A)
    (lab : Fin n ⊕ X ≃ E) (parent : X → Fin (n+1)) :
    ((Pattern.caterpillar lab parent).anchored m).power t ⊑ G := by
  obtain ⟨g,star,⟨C⟩⟩ := need.powerPaths hj hrows hleaves hamp lab parent
  apply (Pattern.caterpillar lab parent).anchoredPower_of_orientedLinkSystem g star (Cat.flip lab parent)
  have src_eq : Cat.fromEnd lab parent (t:=t) = fun a => (Pattern.caterpillar lab parent).linkEnd a (Cat.flip lab parent a) := by rfl'
  have dst_eq : Cat.toEnd lab parent (t:=t) = fun a => (Pattern.caterpillar lab parent).linkEnd a (!(Cat.flip lab parent a)) := by rfl'
  rw [← src_eq,← dst_eq]; exact C.toLinkSystem

theorem Needs.contains_rat {e : ℕ} (he : n+1 ≤ e)
    (need : Needs S (SP.Rich G j A) q ((m+1)-j) B q t G)
    (hj : j ≤ m+1) (hrows : n ≤ 2*B) (hleaves : e-n ≤ q) (hamp : amplitude n (e-n) t (m+1) ≤ A) :
    ((ratCaterpillar he).anchored m).power t ⊑ G := by
  obtain ⟨lab,parent,eq⟩ := ratCaterpillar_presentation he
  rw [eq]; exact need.contains hj hrows (by simpa using hleaves) (by simpa using hamp) lab parent
end Erdos571.OddSpine
