import Submission.Proof.MatchedSliceModel

/-! An actual `HeightCalibrate.Reading` at the *original* split placement,
with first jets in its regular ring, and the cleared bar equations upstairs. -/
namespace Audit104.MatchedSlice
noncomputable section
open MvPolynomial HeightCalibrate
open scoped ComplexConjugate Audit104.JetDeform Audit104.SliceLine

variable {k : Type} [Field k] [Algebra k ℂ] {b : ℕ} {ι I E : Type*}
  {s : Fin b → ℂ} {δ : Derivation k ℂ ℂ} {f : ι → Row b k} (M : Model s δ f)
  {pos : I → ℂ} {center : E → ℂ} {edge : I → E → Prop} (A : Chart s f pos center edge)

namespace Mark.Matches
variable {L C : Type*} [CommRing L] [CommRing C] {N : Mark L C} {x : L} {c : C}

theorem mem (h : N.Matches x c) : x ∈ N.reg := h.choose_spec.1 ▸ h.choose.2

def entry (h : N.Matches x c) : N.reg := ⟨x,h.mem⟩

theorem read_entry (h : N.Matches x c) : N.ev h.entry = c :=
  (show N.Matches x (N.ev h.entry) from ⟨h.entry,rfl,rfl⟩).unique h
end Mark.Matches

namespace Model
variable {p q : Split b k} {z w : ℂ}

/-- Numerical signs are not built into the generic field; matching really is
at the specified ordinary `z,conj z`, including their actual derivatives. -/
theorem split_jet (h : Split.Fits p s z) :
    (M.mark.Matches (M.val p.x) z ∧ M.mark.Matches (M.val p.y) (conj z)) ∧
    (M.mark.Matches (M.dt (M.val p.x)) (δ z) ∧ M.mark.Matches (M.dt (M.val p.y)) (δ (conj z))) := by
  have hx := M.jet _ h.xden; have hy := M.jet _ h.yden
  rw [h.xval] at hx; rw [h.yval] at hy
  exact ⟨⟨hx.1,hy.1⟩,hx.2,hy.2⟩

def regPt (h : Split.Fits p s z) : Pt M.mark.reg :=
  ⟨(M.split_jet h).1.1.entry,(M.split_jet h).1.2.entry⟩

def regVel (h : Split.Fits p s z) : Pt M.mark.reg :=
  ⟨(M.split_jet h).2.1.entry,(M.split_jet h).2.2.entry⟩

/-- No embedding `M.field → ℂ` is used by this definition. -/
def reading : Reading I E M.field where
  reg := M.mark.reg
  atMark := M.mark.ev
  pinR i := M.regPt (A.pin_fits i)
  siteR e := M.regPt (A.site_fits e)
  pin_real i := (M.split_jet (A.pin_fits i)).1.2.read_entry.trans
    (congrArg conj (M.split_jet (A.pin_fits i)).1.1.read_entry.symm)
  site_real e := (M.split_jet (A.site_fits e)).1.2.read_entry.trans
    (congrArg conj (M.split_jet (A.site_fits e)).1.1.read_entry.symm)

@[simp] theorem pos_eq (i : I) : (M.reading A).pos i = pos i := (M.split_jet (A.pin_fits i)).1.1.read_entry
@[simp] theorem center_eq (e : E) : (M.reading A).center e = center e := (M.split_jet (A.site_fits e)).1.1.read_entry

theorem pin_eq (i : I) : (M.reading A).pin i = (A.pin i).point M.evalHom := rfl
theorem site_eq (e : E) : (M.reading A).site e = (A.site e).point M.evalHom := rfl

theorem pin_velocity (i : I) : let G := M.reading A
    ∃ v : Pt G.reg, (v.x : M.field) = M.dt (G.pin i).x ∧ (v.y : M.field) = M.dt (G.pin i).y ∧
      G.atMark v.x = δ (pos i) ∧ G.atMark v.y = δ (conj (pos i)) :=
  ⟨M.regVel (A.pin_fits i),rfl,rfl,(M.split_jet (A.pin_fits i)).2.1.read_entry,(M.split_jet (A.pin_fits i)).2.2.read_entry⟩

theorem site_velocity (e : E) : let G := M.reading A
    ∃ v : Pt G.reg, (v.x : M.field) = M.dt (G.site e).x ∧ (v.y : M.field) = M.dt (G.site e).y ∧
      G.atMark v.x = δ (center e) ∧ G.atMark v.y = δ (conj (center e)) :=
  ⟨M.regVel (A.site_fits e),rfl,rfl,(M.split_jet (A.site_fits e)).2.1.read_entry,(M.split_jet (A.site_fits e)).2.2.read_entry⟩

/-- Bar equality in the common finite extension, by the *seed equations* and
nonvanishing denominators, not inferred backwards from a residue equality. -/
theorem bar {i : I} {e : E} (he : edge i e) : D ((M.reading A).pin i) ((M.reading A).site e) = 1 :=
  (Split.bar_iff _ _ _ (M.den_ne (A.pin_fits i).xden) (M.den_ne (A.pin_fits i).yden)
    (M.den_ne (A.site_fits e).xden) (M.den_ne (A.site_fits e).yden)).mp (M.solves_radical (A.bar_mem i e he))

theorem good (T : Slots I E) (U : Finset E) (pins : Set.InjOn pos (Reading.used T U))
    (sites : Set.InjOn center U) (bars : ∀ e ∈ U, ∀ l, edge (Reading.marks T e l) e) :
    (M.reading A).Good T U :=
  ⟨by simpa only [Set.InjOn,M.pos_eq] using pins,by simpa only [Set.InjOn,M.center_eq] using sites,
   fun e he l ↦ M.bar A (bars e he l)⟩

/-- Match the full split squared norm *and* its clock derivative on any two
readouts. This preserves physical nonstationarity on the same field as bars. -/
theorem distance_jet (h : Split.Fits p s z) (g : Split.Fits q s w) :
    let u := D (p.point M.evalHom) (q.point M.evalHom)
    let a := (z-w)*(conj z-conj w)
    M.mark.Matches u a ∧ M.mark.Matches (M.dt u) (δ a) := by
  obtain ⟨⟨px,py⟩,dx,dy⟩ := M.split_jet h
  obtain ⟨⟨qx,qy⟩,ex,ey⟩ := M.split_jet g
  have X := px.sub qx; have Y := py.sub qy
  refine ⟨X.mul Y,?_⟩
  change M.mark.Matches (M.dt ((M.val p.x-M.val q.x)*(M.val p.y-M.val q.y))) _
  simp only [M.dt.leibniz,δ.leibniz,map_sub,smul_eq_mul]
  exact (X.mul (dy.sub ey)).add (Y.mul (dx.sub ex))

end Model
end
end Audit104.MatchedSlice
