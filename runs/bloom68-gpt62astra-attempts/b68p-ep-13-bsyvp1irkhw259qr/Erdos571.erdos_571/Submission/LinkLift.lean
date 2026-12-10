import Submission.LinkPaths
import Submission.LinkColor
import Submission.HeavyFit

/-! Lift a role-colored copy in the link to a colored copy of the whole
stretch. Simplicity is used only to assign distinct path witnesses to edges. -/
namespace T571.PairedLink
open Finset HeavyAux
open scoped Sym2
variable {X : Type} {m : ℕ} {Q : Finset (Raw X m)} {G : SimpleGraph X} {u v : X} {c : X → Bool}

theorem lift_fit (D : Diagram) (hsimp : D.Simple) (hc : Proper G c) (huv : u ≠ v)
    (hne : Q.Nonempty) (h : Rooted Q G u v) (hs : ByPosition Q) (ht : Thinned Q)
    (fit : D.Fits (graph Q) Sigma.fst) : (stretch D m).Fits G c := by
  classical
  obtain ⟨f, hf, flip, hflip⟩ := fit
  have edge (e : D.E) : ∃ (p : Q) (b : Bool),
      f (D.src e) = node p b ∧ f (D.dst e) = node p (!b) := hf e
  choose w b src dst using edge
  have endpoints (e : D.E) : s(f (D.src e), f (D.dst e)) = s(node (w e) false, node (w e) true) := by
    rw [src,dst]
    cases b e
    · rfl
    · exact Sym2.eq_swap
  have winj : Function.Injective w := by
    intro e e' he
    apply hsimp
    apply Sym2.map.injective f.injective
    change s(f (D.src e), f (D.dst e)) = s(f (D.src e'), f (D.dst e'))
    rw [endpoints,endpoints,he]
  let pole (a : D.V) := point (f a)
  let root (t : Bool) := anchor u v (t ^^ flip)
  have anchor_inj : Function.Injective (anchor u v) := by
    intro a b eq
    cases a <;> cases b <;> simp_all [anchor]
  have hr : Function.Injective root := fun _ _ he ↦ Bool.xor_left_inj.mp (anchor_inj he)
  have hshort (a : D.V) : G.Adj (pole a) (root (D.col a)) := by
    simpa only [pole,root,← hflip a] using point_adj h (f a)
  let offset := poleCol m flip ^^ !(c u)
  have hpc (a : D.V) : c (pole a) = (poleCol m (D.col a) ^^ offset) := by
    dsimp only [pole]
    rw [point_color h hc,hflip,shift]
  have hrc (t : Bool) : c (root t) = (!(poleCol m t) ^^ offset) := by
    dsimp only [root]
    rw [anchor_color h hc hne,shift,Bool.not_xor]
  let paths (e : D.E) := track (w e).val (b e)
  have realizes (e : D.E) : Realizes G (occupied Q u v) (pole (D.src e)) (pole (D.dst e)) (paths e) := by
    dsimp only [pole]
    rw [src,dst]
    exact track_realizes h hs (w e) (b e)
  apply glue D m hc offset pole root (occupied Q u v) paths
    ((point_injective hs).comp f.injective) hr (fun a t ↦ point_ne_anchor h (f a) (t ^^ flip))
    (fun a ↦ point_mem (f a)) (fun t ↦ anchor_mem (t ^^ flip)) hshort hpc hrc realizes
  rintro ⟨e,i⟩ ⟨e',j⟩ he
  have same : e = e' := winj (same_path_of_hit hs ht he)
  subst e'
  have ij : i = j := inside_inj ((realizes e).path.1 he)
  subst j
  rfl

end T571.PairedLink
