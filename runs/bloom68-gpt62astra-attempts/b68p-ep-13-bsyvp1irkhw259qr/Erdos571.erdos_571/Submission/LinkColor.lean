import Submission.LinkGraph
import Submission.HeavyPath

/-! Convert link role colors to host colors. `poleCol` collapses both roles
precisely when the central path has even length. -/
namespace T571.PairedLink
open Finset HeavyAux
variable {X : Type} {m : ℕ} {Q : Finset (Raw X m)} {G : SimpleGraph X} {u v : X} {c : X → Bool}

theorem pole_color (h : Rooted Q G u v) (hc : Proper G c) (p : Q) (b : Bool) :
    c (point (node p b)) = (poleCol m b ^^ !(c u)) := by
  obtain ⟨hp,h0,_⟩ := h _ p.property
  have he := path_color hc hp (poleIdx m b)
  rw [h0] at he
  change c (p.val (poleIdx m b)) = _
  cases b
  · simpa [poleIdx,poleCol] using he
  · have even : m%2=1 ↔ ¬ m%2=0 := by omega
    by_cases hm : m%2=0 <;> simpa [poleIdx,poleCol,even,hm] using he

theorem point_color (h : Rooted Q G u v) (hc : Proper G c) (x : Vertex Q) :
    c (point x) = (poleCol m x.1 ^^ !(c u)) := by
  obtain ⟨p,b,rfl⟩ := exists_node x
  exact pole_color h hc p b

theorem anchor_color (h : Rooted Q G u v) (hc : Proper G c) (hne : Q.Nonempty) (b : Bool) :
    c (anchor u v b) = !(poleCol m b ^^ !(c u)) := by
  obtain ⟨p,hp⟩ := hne
  let q : Q := ⟨p,hp⟩
  have he := Bool.eq_not_of_ne (hc (short h q b)).symm
  rw [← pole_color h hc q b]
  exact he

theorem shift (m : ℕ) (b flip s : Bool) :
    (poleCol m (b ^^ flip) ^^ s) = (poleCol m b ^^ (poleCol m flip ^^ s)) := by
  by_cases h : m%2=0 <;> simp [poleCol,h]

end T571.PairedLink
