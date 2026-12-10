import Submission.Proof.HeightCalibrateFit
import Submission.Proof.HeightCalibrateSeed
import Submission.Proof.MesoPackTable

/-! A matched reading consists of regular split entries and specialization at
one ordinary point, not a homomorphism out of the function field to the plane.
The unit equations live upstairs. In particular site keys must remain distinct
*physically*, not just be different labels. -/
namespace HeightCalibrate
open Finset Matrix Audit104.FollowLocal
noncomputable section
open scoped Classical ComplexConjugate
variable {I E F : Type*} [Field F]

structure Reading (I E F : Type*) [Field F] where
  reg : Subring F
  atMark : reg →+* ℂ
  pinR : I → Pt reg
  siteR : E → Pt reg
  pin_real : ∀ i, atMark (pinR i).y = conj (atMark (pinR i).x)
  site_real : ∀ h, atMark (siteR h).y = conj (atMark (siteR h).x)

namespace Reading
variable (G : Reading I E F)
def pin (i : I) : Pt F := ⟨(G.pinR i).x,(G.pinR i).y⟩
def site (e : E) : Pt F := ⟨(G.siteR e).x,(G.siteR e).y⟩
def pos (i : I) := G.atMark (G.pinR i).x
def center (e : E) := G.atMark (G.siteR e).x

def used (T : Slots I E) (S : Finset E) := S.image T.p ∪ S.image T.q ∪ S.image T.r

def marks (T : Slots I E) (e : E) : Fin 3 → I := ![T.q e,T.r e,T.p e]
theorem members {T : Slots I E} {S : Finset E} {e : E} (h : e ∈ S) :
    T.p e ∈ used T S ∧ T.q e ∈ used T S ∧ T.r e ∈ used T S := by simp [used,mem_image_of_mem _ h]

structure Good (T : Slots I E) (S : Finset E) : Prop where
  pins : Set.InjOn G.pos ↑(used T S)
  sites : Set.InjOn G.center ↑S
  bars : ∀ e ∈ S, ∀ i, D (G.pin (marks T e i)) (G.site e) = 1

variable {G} {T : Slots I E} {S : Finset E}
theorem Good.mono (h : G.Good T S) {U : Finset E} (hs : U ⊆ S) : G.Good T U :=
  ⟨h.pins.mono (union_subset_union (union_subset_union (image_mono _ hs) (image_mono _ hs)) (image_mono _ hs)),
    h.sites.mono hs,fun e he => h.bars e (hs he)⟩

theorem Good.ac (h : G.Good T S) : G.Good T.ac S := by
  refine ⟨?_,h.sites,?_⟩
  · simpa only [used,Slots.ac,union_comm,union_left_comm,union_assoc] using h.pins
  · intro e he i; fin_cases i <;> first | exact h.bars e he 0 | exact h.bars e he 1 | exact h.bars e he 2

theorem Good.bc (h : G.Good T S) : G.Good T.bc S := by
  refine ⟨?_,h.sites,?_⟩
  · simpa only [used,Slots.bc,union_comm,union_left_comm,union_assoc] using h.pins
  · intro e he i; fin_cases i <;> first | exact h.bars e he 0 | exact h.bars e he 1 | exact h.bars e he 2

private theorem sep_lift {R : Subring F} (ev : R →+* ℂ) (a b : Pt R)
    (ha : ev a.y = conj (ev a.x)) (hb : ev b.y = conj (ev b.x)) (ne : ev a.x ≠ ev b.x) :
    ((a.x:F)-b.x)*((a.y:F)-b.y) ≠ 0 := by
  refine mul_ne_zero (sub_ne_zero.mpr ?_) (sub_ne_zero.mpr ?_)
  · exact fun hh => ne (congrArg ev (Subtype.ext hh))
  · intro hh; have ht := congrArg ev (Subtype.ext hh : a.y = b.y); rw [ha,hb] at ht; exact ne ((starRingEnd ℂ).injective ht)

theorem Good.pin_sep (h : G.Good T S) {i j : I} (hi : i ∈ used T S) (hj : j ∈ used T S) (ne : i ≠ j) :
    D (G.pin i) (G.pin j) ≠ 0 := sep_lift G.atMark _ _ (G.pin_real i) (G.pin_real j) (fun e => ne (h.pins hi hj e))
theorem Good.site_sep (h : G.Good T S) {i j : E} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) :
    D (G.site i) (G.site j) ≠ 0 := sep_lift G.atMark _ _ (G.site_real i) (G.site_real j) (fun e => ne (h.sites hi hj e))

/-- Ordinary REAL Cartesian conic of total degree at most two (including lines).
A nonzero functional on the six formal coefficients is a nonzero polynomial. -/
def Conic (pos : I → ℂ) (A : Finset I) := ∃ f : (Six → ℝ) →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∀ i ∈ A, f (mon (pos i).re (pos i).im) = 0

theorem six_rows (pos : I → ℂ) (A : Finset I) (free : ¬Conic pos A) :
    ∃ r : Six → I, (∀ i, r i ∈ A) ∧ (evalMat (fun i => (pos (r i)).re) (fun i => (pos (r i)).im)).det ≠ 0 := by
  let f (i : I) := mon (pos i).re (pos i).im; let V := f '' (A : Set I)
  have full : ⊤ ≤ Submodule.span ℝ V := by
    by_contra! h
    obtain ⟨l,ne,zero⟩ := (Submodule.span ℝ V).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr (by intro eq; simp [eq] at h))
    exact free ⟨l,ne,fun i hi => zero (Submodule.subset_span (Set.mem_image_of_mem f hi))⟩
  let B := Module.Basis.ofSpan full; let e := (Pi.basisFun ℝ Six).indexEquiv B; let b := B.reindex e.symm
  have br (i : Six) : b i ∈ V := Module.Basis.ofSpan_subset full ⟨e i,by simp [b,B]⟩
  choose r hr eq using br
  refine ⟨r,hr,?_⟩
  have h := ((Pi.basisFun ℝ Six).isUnit_det b).ne_zero
  rw [Module.Basis.det_apply] at h
  have mat : (evalMat (fun i => (pos (r i)).re) (fun i => (pos (r i)).im)).transpose = (Pi.basisFun ℝ Six).toMatrix b := by
    ext i j; simp only [Module.Basis.toMatrix_apply,Pi.basisFun_repr]; exact congrFun (eq j) i
  rwa [← Matrix.det_transpose,mat]

private theorem mon_map {R K : Type*} [CommRing R] [CommRing K] (g : R →+* K) (x y : Six → R) :
    g.mapMatrix (evalMat x y) = evalMat (g ∘ x) (g ∘ y) := by
  ext i j; change g (mon (x i) (y i) j) = mon (g (x i)) (g (y i)) j; fin_cases j <;> simp [mon]

/-- Rank transfers BEFORE changing to range-difference coordinates. -/
theorem rank_lift (r : Six → I) (ord : (evalMat (fun i => (G.pos (r i)).re) (fun i => (G.pos (r i)).im)).det ≠ 0) :
    (evalMat (fun i => (G.pin (r i)).x) (fun i => (G.pin (r i)).y)).det ≠ 0 := by
  let z := G.pos ∘ r; let w := fun i => conj (z i)
  have cm := Complex.ofRealHom.map_det (evalMat (fun i => (z i).re) (fun i => (z i).im))
  rw [mon_map] at cm
  have cre (i) : (1/2:ℂ)*z i+1/2*w i+0 = (z i).re := by rw [Complex.re_eq_add_conj]; dsimp [w]; ring
  have cim (i) : (1/(2*Complex.I))*z i+(-(1/(2*Complex.I)))*w i+0 = (z i).im := by rw [Complex.im_eq_sub_conj]; dsimp [w]; ring
  have h := affine_rank z w (1/2) (1/2) 0 (1/(2*Complex.I)) (-(1/(2*Complex.I))) 0 (by
    simp only [cre,cim]; change (evalMat (Complex.ofRealHom ∘ _) (Complex.ofRealHom ∘ _)).det ≠ 0
    rw [← cm]; exact Complex.ofReal_ne_zero.mpr ord)
  let x (i : Six) := (G.pinR (r i)).x; let y (i : Six) := (G.pinR (r i)).y
  have eq : G.atMark ((evalMat x y).det) = (evalMat (G.pos ∘ r) (fun i => conj (G.pos (r i)))).det := by
    rw [RingHom.map_det,mon_map]; congr 1; congr 1; funext i; exact G.pin_real _
  have fm := G.reg.subtype.map_det (evalMat x y); rw [mon_map] at fm
  intro zero; apply h; change (evalMat (G.pos ∘ r) (fun i => conj (G.pos (r i)))).det = 0; rw [← eq]; have zz : (evalMat x y).det = 0 := Subtype.ext (fm.trans zero); rw [zz,map_zero]

end Reading
end
end HeightCalibrate
