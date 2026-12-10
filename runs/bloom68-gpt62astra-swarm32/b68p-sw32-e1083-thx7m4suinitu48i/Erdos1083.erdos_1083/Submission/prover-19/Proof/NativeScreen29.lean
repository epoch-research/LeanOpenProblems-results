import Submission.Proof.ScreenBill29
import Submission.Proof.SceneCover29
import Submission.Proof.RankRoot29
import Submission.Proof.Work.CanonicalBill

/-! .                                                           

                                                                                       
                                                                                           
                                                                                        
                                                                                     
                                                                         
-/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Erdos1083.NativeScreen29
open PolarClaims5 PolarForest32 SplitRoot32 SplitEndpoint32 SceneCover29
open RegularScreen29 Strat Strat.Block Safe26 Polar24.SplitScreen

variable {d e f L δ θ D F : ℕ} {i : SplitInput RealCanon d e f L}
local notation "idR" => RingHom.id ℝ
variable {X Y : Finset (Space i.A.V)} {I J : Type*}
    {S : Set (Fin (width d (e+δ)) → ℝ)} {V : Set (Fin (width d (f+θ)) → ℝ)}

/-- .                                                                                    
                                                                                        -/
structure Scene (T : Charts i X Y δ θ) (E : Finset (Space i.A.V × Space i.A.V))
    (R : Cover idR S I) (B : Cover idR V J) (D F : ℕ) : Prop where
  eligible : E ⊆ (splitFamily RealCanon d e f L).flags i
  ends : E ⊆ X ×ˢ Y
  red_sub : S ⊆ T.redRoot
  blue_sub : V ⊆ T.blueRoot
  sites : ∀ z ∈ E, T.rx z.1 ∈ S ∧ T.by' z.2 ∈ V
  red_bounded : R.Bounded D
  blue_bounded : B.Bounded F
  he : 2 ≤ d-e
  hf : 2 ≤ d-f
  hδ : δ ≤ 1
  hθ : θ ≤ 1

variable {T : Charts i X Y δ θ} {E : Finset (Space i.A.V × Space i.A.V)}
    {R : Cover idR S I} {B : Cover idR V J}

/-- .                                                                                       -/
abbrev Scene.P (C : Scene T E R B D F) := partition R B T.rx T.by' E C.sites

/-- .                                                                                     -/
structure Cell (C : Scene T E R B D F) (ij : I × J) : Prop where
  occupied : (C.P.bin ij).Nonempty

theorem Scene.cell (C : Scene T E R B D F) (ij : I × J) (h : (C.P.bin ij).Nonempty) : Cell C ij := ⟨h⟩

private theorem singleton_zeros {n : ℕ} (p : Safe26.Poly n) :
    queryZeros {p} idR = {w | eval w p = 0} := by
  ext w
  change (∀ q ∈ ({p} : Finset _), eval w q = 0) ↔ _
  simp

namespace Cell
variable {C : Scene T E R B D F} {ij : I × J} (c : Cell C ij)
include c

theorem slots : ij.1 ∈ R.slots ∧ ij.2 ∈ B.slots :=
  mem_product.mp (C.P.sites c.occupied.choose_spec).1

/-- .                                                                                    -/
def red : Shore (Space i.A.V) (Space i.A.V) (width d (e+δ)) (max D 2) where
  b := R.b ij.1
  U := R.U ij.1
  nonempty := ⟨_, (C.P.sites c.occupied.choose_spec).2.1⟩
  regular := R.regular _ c.slots.1
  guard := (C.red_bounded.complexity_le _ c.slots.1).trans (le_max_left ..)
  p := T.rx
  Q y := {T.redEq y}
  degree y q hq := ((RankRoot29.query_degrees T).1 y q hq).trans (le_max_right ..)

def blue : Shore (Space i.A.V) (Space i.A.V) (width d (f+θ)) (max F 2) where
  b := B.b ij.2
  U := B.U ij.2
  nonempty := ⟨_, (C.P.sites c.occupied.choose_spec).2.2⟩
  regular := B.regular _ c.slots.2
  guard := (C.blue_bounded.complexity_le _ c.slots.2).trans (le_max_left ..)
  p := T.by'
  Q x := {T.blueEq x}
  degree x q hq := ((RankRoot29.query_degrees T).2 x q hq).trans (le_max_right ..)

@[simp] theorem red_b : c.red.b = R.b ij.1 := rfl
@[simp] theorem blue_b : c.blue.b = B.b ij.2 := rfl
@[simp] theorem red_U : c.red.U = R.U ij.1 := rfl
@[simp] theorem blue_U : c.blue.U = B.U ij.2 := rfl
@[simp] theorem red_p : c.red.p = T.rx := rfl
@[simp] theorem blue_p : c.blue.p = T.by' := rfl
@[simp] theorem red_Q (y : Space i.A.V) : c.red.Q y = {T.redEq y} := rfl
@[simp] theorem blue_Q (x : Space i.A.V) : c.blue.Q x = {T.blueEq x} := rfl
@[simp] theorem red_h : c.red.h = width d (e+δ) - (R.b ij.1).k := rfl
@[simp] theorem blue_h : c.blue.h = width d (f+θ) - (B.b ij.2).k := rfl

@[simp] theorem red_fiber (y : Space i.A.V) :
    c.red.fiber y = R.U ij.1 ∩ {w | eval w (T.redEq y) = 0} := by
  change R.U ij.1 ∩ queryZeros {T.redEq y} idR = _
  rw [singleton_zeros]

@[simp] theorem blue_fiber (x : Space i.A.V) :
    c.blue.fiber x = B.U ij.2 ∩ {w | eval w (T.blueEq x) = 0} := by
  change B.U ij.2 ∩ queryZeros {T.blueEq x} idR = _
  rw [singleton_zeros]

theorem red_t (y : Space i.A.V) : c.red.t y = min (c.red.h-1)
    (RealRank.dim (R.U ij.1 ∩ {w | eval w (T.redEq y) = 0})) := by rw [Shore.t, c.red_fiber]

theorem blue_t (x : Space i.A.V) : c.blue.t x = min (c.blue.h-1)
    (RealRank.dim (B.U ij.2 ∩ {w | eval w (T.blueEq x) = 0})) := by rw [Shore.t, c.blue_fiber]

@[simp] theorem red_loc (x : Space i.A.V) : c.red.loc x = T.rx x ∘ c.red.free := rfl
@[simp] theorem blue_loc (y : Space i.A.V) : c.blue.loc y = T.by' y ∘ c.blue.free := rfl

theorem red_subRoot : c.red.U ⊆ T.redRoot := (R.sub _ c.slots.1).trans C.red_sub
theorem blue_subRoot : c.blue.U ⊆ T.blueRoot := (B.sub _ c.slots.2).trans C.blue_sub

theorem formats : RQE.HasFormat idR c.red.U D ∧ RQE.HasFormat idR c.blue.U F :=
  ⟨C.red_bounded.format _ c.slots.1, C.blue_bounded.format _ c.slots.2⟩

/-- .                                                                                  -/
theorem incident : ∀ z ∈ C.P.bin ij,
    c.red.p z.1 ∈ c.red.fiber z.2 ∧ c.blue.p z.2 ∈ c.blue.fiber z.1 := by
  intro z hz
  obtain ⟨_,hx,hy⟩ := C.P.sites hz
  obtain ⟨rq,bq⟩ := RankRoot29.selected_queries T C.eligible C.ends z (C.P.bin_subset ij hz)
  exact ⟨⟨hx,rq⟩, ⟨hy,bq⟩⟩

/-- .                                                                                       -/
theorem trace_bounds :
    (∀ y ∈ Y, RealRank.dim (c.red.fiber y) ≤ ((d-e)+(d-f))-1-θ) ∧
    (∀ x ∈ X, RealRank.dim (c.blue.fiber x) ≤ ((d-e)+(d-f))-1-δ) := by
  have h := RankRoot29.dim_queries T c.red_subRoot c.blue_subRoot C.he C.hf C.hδ C.hθ
  have he := C.he
  have hf := C.hf
  rwa [show 2*d-e-f = ((d-e)+(d-f)) by omega] at h

/-- .                                                                           -/
theorem absolute : ∀ z ∈ C.P.bin ij,
    RealRank.dim (c.red.fiber z.2) ≤ ((d-e)+(d-f))-1-θ ∧ RealRank.dim (c.blue.fiber z.1) ≤ ((d-e)+(d-f))-1-δ := by
  intro z hz
  obtain ⟨hx,hy⟩ := mem_product.mp (C.ends (C.P.bin_subset ij hz))
  exact ⟨c.trace_bounds.1 _ hy, c.trace_bounds.2 _ hx⟩

/-- .                                                                 -/
def mask : Mask (Space i.A.V) (Space i.A.V) (mode e f) ((d-e)+(d-f)) c.red.h c.blue.h δ θ :=
  screen (mode e f) c.red c.blue (C.P.bin ij) c.incident c.absolute

theorem mask_eq_screen : c.mask = screen (mode e f) c.red c.blue (C.P.bin ij) c.incident c.absolute := rfl

@[simp] theorem mask_E : c.mask.E = residual c.red c.blue (C.P.bin ij) := rfl
@[simp] theorem mask_tx : c.mask.tx = c.red.t := rfl
@[simp] theorem mask_ty : c.mask.ty = c.blue.t := rfl

theorem mask_subset : c.mask.E ⊆ C.P.bin ij := filter_subset ..

theorem eligible : c.mask.E ⊆ (splitFamily RealCanon d e f L).flags i :=
  c.mask_subset.trans ((C.P.bin_subset ij).trans C.eligible)

theorem ends : c.mask.E ⊆ X ×ˢ Y := c.mask_subset.trans ((C.P.bin_subset ij).trans C.ends)

/-- .                                                                                 -/
theorem free_pos (h : c.mask.E.Nonempty) : 0 < c.red.h ∧ 0 < c.blue.h := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨⟨hx,_⟩,hy,_⟩ := c.mask.bounds z hz
  exact ⟨(Nat.zero_le _).trans_lt hx, (Nat.zero_le _).trans_lt hy⟩

theorem free_widths : c.red.h ≤ width d (e+δ) ∧ c.blue.h ≤ width d (f+θ) :=
  ⟨Nat.sub_le .., Nat.sub_le ..⟩

/-- .                                                                                 -/
theorem free_bounds : c.red.h ≤ 2*d-e ∧ c.blue.h ≤ 2*d-f := by
  obtain ⟨hx,hy⟩ := T.dim_roots C.he C.hf C.hδ C.hθ
  rw [← c.red.dim_U, ← c.blue.dim_U]
  exact ⟨(Finset.sup_mono (f := Finset.card) (RealRank.active_mono c.red_subRoot)).trans hx,
    (Finset.sup_mono (f := Finset.card) (RealRank.active_mono c.blue_subRoot)).trans hy⟩

theorem shape (hp : 0 < e+f) : Shape (d-e) (d-f) c.red.h c.blue.h (mode e f) := by
  have he := C.he
  have hf := C.hf
  exact shape_of_orders (by omega) (by omega) hp c.free_bounds.1 c.free_bounds.2

/-- .                                                                                   
                                                                                       -/
theorem paid : (C.P.bin ij \ c.mask.E).card ≤
    (maskPrice (width d (e+δ)) (max D 2) + maskPrice (width d (f+θ)) (max F 2)) * (max 2 L * i.R^(((d-e)+(d-f))-1)) := by
  have he := C.he
  have hf := C.hf
  have original := (C.P.bin_subset ij).trans C.eligible
  have ends := (C.P.bin_subset ij).trans C.ends
  have rectangle (A : Finset (Space i.A.V × Space i.A.V)) (hA : A ⊆ C.P.bin ij)
      (cross : ∀ z ∈ A, ∀ w ∈ A, Perp (AmbientForm i.A) z.1 w.2) :=
    CanonicalBill.split_rectangle (by omega : e < d) (by omega : f < d) i.R_one i.A.Q
      i.hdim i.hpos i.hneg i.hX i.hY A (hA.trans original) cross
  apply bill_paid c.red c.blue (C.P.bin ij) (fun z hz => ⟨(c.incident z hz).1.1,(c.incident z hz).2.1⟩)
  · intro A hA cross
    apply rectangle A hA
    intro z hz w hw
    exact (RankRoot29.red_query_iff T (mem_product.mp (ends (hA hz))).1
      (mem_product.mp (ends (hA hw))).2).mp (cross z hz w hw)
  · intro A hA cross
    apply rectangle A hA
    intro z hz w hw
    exact (RankRoot29.blue_query_iff T (mem_product.mp (ends (hA hz))).1
      (mem_product.mp (ends (hA hw))).2).mp (cross w hw z hz)

/-- .                                                                                        
                                                                                            -/
theorem highCol {z} (hz : z ∈ c.mask.highCol) :
    z ∈ E ∧ z ∈ (splitFamily RealCanon d e f L).flags i ∧ z ∈ X ×ˢ Y ∧
    T.rx z.1 ∈ R.U ij.1 ∧ T.by' z.2 ∈ B.U ij.2 ∧
    Exceptional (mode e f) ((d-e)+(d-f)) c.red.h c.blue.h θ (c.red.t z.2) ∧
    ProjGE (R.U ij.1 ∩ {w | eval w (T.redEq z.2) = 0}) (c.red.t z.2) := by
  obtain ⟨hb,ex,ge⟩ := highCol_geometry (mode e f) c.red c.blue _ c.incident c.absolute hz
  have hE := C.P.bin_subset ij hb
  obtain ⟨_,hx,hy⟩ := C.P.sites hb
  exact ⟨hE,C.eligible hE,C.ends hE,hx,hy,ex,c.red_fiber _ ▸ ge⟩

/-- .                                                                         -/
theorem highRow {z} (hz : z ∈ c.mask.highRow) :
    z ∈ E ∧ z ∈ (splitFamily RealCanon d e f L).flags i ∧ z ∈ X ×ˢ Y ∧
    T.rx z.1 ∈ R.U ij.1 ∧ T.by' z.2 ∈ B.U ij.2 ∧
    Exceptional (mode e f).rev ((d-e)+(d-f)) c.blue.h c.red.h δ (c.blue.t z.1) ∧
    ProjGE (B.U ij.2 ∩ {w | eval w (T.blueEq z.1) = 0}) (c.blue.t z.1) := by
  obtain ⟨hb,ex,ge⟩ := highRow_geometry (mode e f) c.red c.blue _ c.incident c.absolute hz
  have hE := C.P.bin_subset ij hb
  obtain ⟨_,hx,hy⟩ := C.P.sites hb
  exact ⟨hE,C.eligible hE,C.ends hE,hx,hy,ex,c.blue_fiber _ ▸ ge⟩

/-- .                                                                                
                                                                                     -/
theorem low :
    (∀ y, Relations (probe c.mask.low Prod.fst Prod.snd c.red.loc y)
      (cap (mode e f) ((d-e)+(d-f)) c.red.h c.blue.h θ) (Shore.relationPrice (width d (e+δ)) (max D 2))) ∧
    (∀ x, Relations (probe c.mask.low Prod.snd Prod.fst c.blue.loc x)
      (cap (mode e f).rev ((d-e)+(d-f)) c.blue.h c.red.h δ) (Shore.relationPrice (width d (f+θ)) (max F 2))) :=
  screen_low (mode e f) c.red c.blue _ c.incident c.absolute

end Cell
end Erdos1083.NativeScreen29
end
