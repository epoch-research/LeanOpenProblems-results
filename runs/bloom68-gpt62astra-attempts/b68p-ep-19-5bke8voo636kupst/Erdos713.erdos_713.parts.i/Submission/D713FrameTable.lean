import Submission.D713FrameCount
import Submission.D713Latin

/-! Padded pencil tables. A filled cell records a point off the baseline,
incident with one actual line from each of the three specified pencils. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Frame
open SimpleGraph Function Latin BookBounds
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : ℕ} (M : Lists G D)
abbrev Base (V : Type*) (D : ℕ) := V × (Fin 3 → Fin D)
def axis (t : Base V D) (z : Fin 3) := M.get t.1 (t.2 z)

structure Hit (b u : V) (i : Fin D) (p : V) : Prop where
  through : G.Adj u (M.get u i)
  distinct : M.get u i ≠ b
  atPoint : G.Adj p (M.get u i)
  indexed : M.tag through = i

theorem hit {b u l p : V} (hl : G.Adj u l) (hne : l ≠ b) (hp : G.Adj p l) : Hit M b u (M.tag hl) p := by
  have e := M.get_tag hl
  refine ⟨by rw [e]; exact hl,by rw [e]; exact hne,by rw [e]; exact hp,?_⟩
  apply congrArg (M.idx u); exact Subtype.ext e

theorem Hit.same {b u p p' : V} {i j : Fin D} (h : Hit M b u i p) (h' : Hit M b u j p')
    (e : M.get u i = M.get u j) : i = j := h.indexed.symm.trans ((congrArg (M.idx u) (Subtype.ext e)).trans h'.indexed)

def Filled (t : Base V D) (i : Fin 3 → Fin D) : Prop := Injective (axis M t) ∧
  (∀ z, G.Adj (axis M t z) t.1) ∧ ∃ p, ¬ G.Adj p t.1 ∧ ∀ z, Hit M t.1 (axis M t z) (i z) p

def table (t : Base V D) (r c s : Fin D) := Filled M t ![r,c,s]

/-- Two indices determine the third in any two positions. The off-line check
makes the last join unique; indices of padding slots are never used. -/
theorem filled_det (sf : SquareFree G) {t : Base V D} {i j : Fin 3 → Fin D} (h : Filled M t i) (g : Filled M t j)
    {a b : Fin 3} (ne : a ≠ b) (ha : i a = j a) (hb : i b = j b) : i = j := by
  obtain ⟨inj,hon,p,np,H⟩ := h
  obtain ⟨_,_,v,_,K⟩ := g
  have diff : M.get (axis M t a) (i a) ≠ M.get (axis M t b) (i b) := by
    intro e; exact (H a).distinct (sf (inj.ne ne) (H a).through (by rw [e]; exact (H b).through) (hon a) (hon b))
  have ep : p = v := sf diff (H a).atPoint.symm (H b).atPoint.symm (by rw [ha]; exact (K a).atPoint.symm) (by rw [hb]; exact (K b).atPoint.symm)
  subst v; funext z
  exact Hit.same M (H z) (K z) (sf (show p ≠ axis M t z from fun e ↦ np (by rw [e]; exact hon z))
    (H z).atPoint (H z).through (K z).atPoint (K z).through)

theorem table_latin (sf : SquareFree G) (t : Base V D) : PartialLatin (table M t) := by
  constructor
  · intro r c s u hs hu; exact congrFun (filled_det M sf hs hu (by decide : (0:Fin 3) ≠ 1) rfl rfl) 2
  · intro r c d s hc hd; exact congrFun (filled_det M sf hc hd (by decide : (0:Fin 3) ≠ 2) rfl rfl) 1
  · intro r u c s hr hu; exact congrFun (filled_det M sf hr hu (by decide : (1:Fin 3) ≠ 2) rfl rfl) 0

end
end D713.Frame
