import Submission.Proof.MinorExtractPoor
import Submission.Proof.MinorExtractGeneric
import Submission.Proof.FollowForceFrame

/-! # An ordinary reading of a slotted frame
Re-key the marks by their actual Euclidean sites. The physical estimates can
now be applied directly to a `MesoPack.Table`, with its own unit witnesses.
Unused ambient physical pins may be kept in the pool. -/
namespace MinorExtract
open MixedMinor Finset Audit104.FollowForce Audit104.PoleLayer HeightCalibrate
open scoped Classical
noncomputable section
variable {I E F : Type*} [Field F] {D : Frame I E F}

/-- An actual real-plane reading; the field-unit equations already belong to
`D.bars`. These numbers need not be the constant terms of functions in `F`. -/
structure Ordinary (D : Frame I E F) where
  pos : I → ℂ
  key : E → ℂ
  pins : Set.InjOn pos ↑D.pool
  sites : Function.Injective key
  p_unit : ∀ e, dist (key e) (pos (D.T.p e)) = 1
  q_unit : ∀ e, dist (key e) (pos (D.T.q e)) = 1
  r_unit : ∀ e, dist (key e) (pos (D.T.r e)) = 1

namespace Ordinary
variable (O : Ordinary D)
private def role (D : Frame I E F) (e : E) : Fin 3 → I := ![D.T.p e,D.T.q e,D.T.r e]
private theorem role_mem (e : E) (j : Fin 3) : role D e j ∈ D.pool := by
  fin_cases j <;> first | exact D.p_in e | exact D.q_in e | exact D.r_in e
private theorem role_inj (e : E) : Function.Injective (role D e) := by
  have pq : D.T.p e ≠ D.T.q e := fun h => disjoint_left.mp D.T.hl (D.T.p_mem _) (h ▸ D.T.q_mem _)
  have pr : D.T.p e ≠ D.T.r e := fun h => disjoint_left.mp D.T.hr (D.T.p_mem _) (h ▸ D.T.r_mem _)
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact (pq h).elim | exact (pq h.symm).elim | exact (pr h).elim | exact (pr h.symm).elim | exact (D.T.qr_ne e h).elim | exact (D.T.qr_ne e h.symm).elim
private def wire (M : Finset E) (h : ℂ) (j : Fin 3) :=
  if ex : ∃ e ∈ M, O.key e = h then O.pos (role D ex.choose j) else 0
private theorem wire_at {M : Finset E} {e : E} (he : e ∈ M) (j : Fin 3) :
    O.wire M (O.key e) j = O.pos (role D e j) := by
  have ex : ∃ f ∈ M, O.key f = O.key e := ⟨e,he,rfl⟩
  rw [wire,dif_pos ex,O.sites ex.choose_spec.2]

/-- Numerical real-plane table on exactly these marks. No freely chosen
third pin and no count of all common unit-circle intersections. -/
def table (M : Finset E) : MesoPack.Table where
  pins := D.pool.image O.pos
  sites := M.image O.key
  w := O.wire M
  pin_mem h hh j := by obtain ⟨e,he,rfl⟩ := mem_image.mp hh; rw [wire_at _ he]; exact mem_image_of_mem _ (role_mem e j)
  distinct h hh := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hh; intro i j h; rw [wire_at _ he,wire_at _ he] at h
    exact role_inj e (O.pins (role_mem e i) (role_mem e j) h)
  incident h hh j := by obtain ⟨e,he,rfl⟩ := mem_image.mp hh; rw [wire_at _ he]; fin_cases j <;> first | exact O.p_unit _ | exact O.q_unit _ | exact O.r_unit _

@[simp] theorem pin_count (M : Finset E) : (O.table M).pins.card = D.n := card_image_of_injOn O.pins
@[simp] theorem site_count (M : Finset E) : (O.table M).sites.card = M.card := card_image_of_injective _ O.sites

theorem price {S M : Finset E} (sub : S ⊆ M) {L d : ℕ} (lp : 0 < L) (h : PoorAt d L D.n (O.table M)) :
    WallPrice (Carried O.pos d) D.T.p D.T.q S (D.n^2/L) :=
  wallPrice_of_keys S O.pos O.key _ _ _ 0 1 (by decide) O.sites.injOn
    (fun e he => ⟨mem_image_of_mem _ (sub he),O.wire_at (sub he) 0,O.wire_at (sub he) 1⟩) lp h

end Ordinary
end
end MinorExtract
