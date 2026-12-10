import Submission.ShadowHighPolarity
import Submission.ShadowHighPlane

/-! Avoidance of the actual once-subdivided tester with its split flag. The
seven entries are read in the plane of branch vertex 14. Branch vertices
7 through 13 define (not necessarily distinct) affine line traces there. -/

namespace Shadow713.HighPolarity

open HighPlane

variable {K : Type*} [Field K]

/-- Equation of the trace of `b` on the pole plane of `p`, in `xy` coordinates. -/
def traceForm (σ : K →+* K) (p b : Label K) : Form K :=
  ⟨y p - y b, x b - x p, z σ p - z σ b⟩

variable {σ : K →+* K}

theorem trace_iff {a p b : Label K} (hp : Perp σ a p) :
    (traceForm σ p b).eval (xy a) = 0 ↔ Perp σ a b := by
  change (y p - y b) * x a + (x b - x p) * y a + (z σ p - z σ b) = 0 ↔ _
  unfold Perp at *
  constructor
  · intro h; linear_combination hp + h
  · intro h; linear_combination h - hp

/-- If the two poles are different and there is an entry on both planes,
the trace equation is nonconstant. -/
private theorem trace_nonconst {a p b : Label K} (hpb : p ≠ b) (hp : Perp σ a p) (hb : Perp σ a b) :
    (traceForm σ p b).u ≠ 0 ∨ (traceForm σ p b).v ≠ 0 := by
  by_contra! h
  apply hpb (eq_of_plane_xy (perp_symm hp) (perp_symm hb) _)
  exact Prod.ext (sub_eq_zero.mp h.2).symm (sub_eq_zero.mp h.1)

private theorem area_of_planes {p b u v w : Label K} (hpb : p ≠ b)
    (hu : Perp σ u p) (hv : Perp σ v p) (hw : Perp σ w p)
    (hu' : Perp σ u b) (hv' : Perp σ v b) (hw' : Perp σ w b) : area (xy u) (xy v) (xy w) = 0 :=
  area_zero_of_eval (trace_nonconst hpb hu hu') ((trace_iff hu).mpr hu')
    ((trace_iff hv).mpr hv') ((trace_iff hw).mpr hw')

private def entryId (i : Fin 7) : Fin 16 := ⟨i.val, by omega⟩
private def centerId (j : Fin 7) : Fin 16 := ⟨7 + j.val, by omega⟩
private def radial (i : Fin 7) : Fin 29 := ⟨21 + i.val, by omega⟩
private def sideSlot (j : Fin 6) (s : Fin 3) : Fin 29 := ⟨3 * j.val + s.val, by omega⟩

private theorem radial_ids : ∀ i : Fin 7, fst (radial i) = entryId i ∧ snd (radial i) = 14 := by decide

private theorem side_ids : ∀ (j : Fin 6) (s : Fin 3),
    fst (sideSlot j s) = entryId (rows j.castSucc s) ∧ snd (sideSlot j s) = centerId j.castSucc := by decide

/-- The ordinary affine polarity graph is `J`-free. -/
theorem host_free [CharP K 2] (σ : K →+* K) (hσ : ∀ a, σ (σ a) = a ^ 2) : J.Free (host σ) := by
  intro h
  obtain ⟨a, b, ha, hb, _, he⟩ := contains_iff.mp h
  have pair (j : Fin 29) : Perp σ (a (fst j)) (a (snd j)) := common_perp hσ (he j).1 (he j).2
  let P (i : Fin 7) := a (entryId i)
  have rad (i : Fin 7) : Perp σ (P i) (a 14) := by
    simpa only [(radial_ids i).1, (radial_ids i).2, P] using pair (radial i)
  have side (j : Fin 6) (s : Fin 3) : Perp σ (P (rows j.castSucc s)) (a (centerId j.castSucc)) := by
    simpa only [(side_ids j s).1, (side_ids j s).2, P] using pair (sideSlot j s)
  have hP : Function.Injective (fun i ↦ xy (P i)) := by
    intro i j hxy
    exact Fin.ext (congrArg (fun k : Fin 16 ↦ k.val) (ha (eq_of_plane_xy (rad i) (rad j) hxy)))
  have diff : ∀ j : Fin 7, (14 : Fin 16) ≠ centerId j := by decide
  have sides (j : Fin 6) : area (xy (P (rows j.castSucc 0))) (xy (P (rows j.castSucc 1)))
      (xy (P (rows j.castSucc 2))) = 0 :=
    area_of_planes (ha.ne (diff j.castSucc)) (rad _) (rad _) (rad _) (side j 0) (side j 1) (side j 2)
  have hu : Perp σ (P 4) (a 13) := pair 18
  have hv : Perp σ (P 5) (a 13) := pair 19
  have hw := diagonal (fun i ↦ xy (P i)) hP sides (traceForm σ (a 14) (a 13))
    ((trace_iff (rad 4)).mpr hu) ((trace_iff (rad 5)).mpr hv)
  have hclose : Perp σ (P 6) (a 13) := (trace_iff (rad 6)).mp hw
  exact no_four_detour hσ (he 28).1 (he 28).2 (he 20).1 (he 20).2
    (ha.ne (by decide)) (ha.ne (by decide)) (hb.ne (by decide)) hclose

end Shadow713.HighPolarity
