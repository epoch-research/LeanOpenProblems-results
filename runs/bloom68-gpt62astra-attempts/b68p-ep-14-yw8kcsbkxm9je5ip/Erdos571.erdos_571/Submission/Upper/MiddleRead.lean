import Submission.Upper.MiddleTransition
import Submission.Upper.MiddleExposure

/-! # Escaping a bounded blacklist in the pruned transition family

From a fixed source read the `b+1` actual steps of the middle, then the `t`
destination slots. The last step of the middle reads the new center; this
position would be missing for support length two. -/

namespace Erdos571.Local.Middle
open Finset SimpleGraph Batch

variable {V : Type*} {G : SimpleGraph V} {b t u D : ℕ} {R : V → V → Prop}

abbrev Positions (b t : ℕ) := Fin (b+t+1)

def read (e : Witness G b t) (i : Positions b t) : V :=
  if h : i.val ≤ b then e.1.get (i.val+1) else e.2.1 ⟨i.val-(b+1),by omega⟩

def centerPos (b t : ℕ) : Positions b t := ⟨b,by omega⟩
def listPos (b : ℕ) (i : Fin t) : Positions b t := ⟨b+1+i.val,by omega⟩

@[simp] theorem read_center (e : Witness G b t) : read e (centerPos b t) = (dst e).1 := dif_pos le_rfl
@[simp] theorem read_list (e : Witness G b t) (i : Fin t) : read e (listPos b i) = (dst e).2 i := by
  simp [read,listPos,dst,show ¬b+1+i.val ≤ b by omega]

private def anchor (e : Witness G b t) (i : Positions b t) := e.1.get (min i.val (b+1))

private lemma legal {e : Witness G b t} (edges : ∀ j, G.Adj (dst e).1 ((dst e).2 j))
    (i : Positions b t) : G.Adj (anchor e i) (read e i) := by
  by_cases hi : i.val ≤ b
  · simpa [anchor,read,hi,min_eq_left (show i.val ≤ b+1 by omega)] using e.1.adj (a := i.val) (by omega)
  · simpa [anchor,read,hi,min_eq_right (show b+1 ≤ i.val by omega),dst] using edges ⟨i.val-(b+1),by omega⟩

private theorem middle_known {e f : Witness G b t} (hs : src e = src f) (a : ℕ) (ha : a ≤ b+1)
    (prev : ∀ i : Positions b t, i.val < a → read e i = read f i) : e.1.get a = f.1.get a := by
  by_cases h : a = 0
  · subst a; exact congrArg Sigma.fst hs
  let i : Positions b t := ⟨a-1,by omega⟩
  have he := prev i (by dsimp [i]; omega)
  simpa only [read,i,dif_pos (show a-1 ≤ b by omega),show a-1+1 = a by omega] using he

private lemma anchor_known {e f : Witness G b t} (hs : src e = src f) (i : Positions b t)
    (prev : ∀ j < i, read e j = read f j) : anchor e i = anchor f i :=
  middle_known hs _ (min_le_right ..) (fun j hj ↦ prev j (hj.trans_le (min_le_left ..)))

private theorem witness_eq {e f : Witness G b t} (hs : src e = src f) (hr : read e = read f) : e = f := by
  have hm := Bounce.segment_ext (p := e.1) (q := f.1) (fun a ha ↦ middle_known hs a ha (fun i _ ↦ congrFun hr i))
  have hx := congrArg (fun s : Star V t ↦ s.2) hs
  have hy : e.2.1 = f.2.1 := funext fun j ↦ by simpa only [read_list,dst] using congrFun hr (listPos b j)
  rcases e with ⟨p,y,x⟩; rcases f with ⟨q,y',x'⟩
  cases hm; cases hx; cases hy; rfl

/-- Move from the head of any retained witness. The new center, its ordinary
list and *all* newly explored auxiliary positions are injective and avoid `T`. -/
theorem Core.extend [Fintype V] [DecidableRel G.Adj] (C : Core G b t R u)
    (deg : ∀ v, G.degree v ≤ D) {e} (he : e ∈ C.family) (T : Finset V)
    (room : (b+t+1)*(T.card+(b+t+1))*D^(b+t) < u) :
    ∃ f ∈ C.family, src f = dst e ∧ Function.Injective (read f) ∧ ∀ i, read f i ∉ T := by
  classical
  let U := binAt C.family src (dst e)
  have fiber (v : U) : v.val ∈ C.family ∧ src v.val = dst e := by
    simpa only [U,binAt,mem_filter] using v.property
  have lower : u ≤ U.card := by simpa only [src_flip] using C.degree (flip e) (C.reversible e he)
  obtain ⟨f,hf,fresh⟩ := fresh_read (fun v : U ↦ read v.val) (fun v ↦ anchor v.val) (fun z ↦ G.neighborFinset z)
    (fun z ↦ deg z) (fun v i ↦ (G.mem_neighborFinset ..).mpr (legal ((mem_transitions.mp (C.valid (fiber v).1)).1) i))
    (fun v w ↦ anchor_known ((fiber v).2.trans (fiber w).2.symm))
    (fun v w h ↦ Subtype.ext (witness_eq ((fiber v).2.trans (fiber w).2.symm) h)) T
    (by simpa only [Fintype.card_coe] using room.trans_le lower)
  exact ⟨f.val,(fiber f).1,(fiber f).2,hf,fresh⟩

end Erdos571.Local.Middle
