import Submission.VisitCounts18
import Submission.VisitEscape18
import Submission.MotionRows11
import Submission.CommonPlane31

/-! # No dense visiting branch for a common register of nonlinear bounded-complexity motions

The escape hypothesis is in raw static coordinates and arbitrary original slot order.
`VisitEscape18.escape_of_panel` supplies it directly from a retained dense real panel. -/

noncomputable section

namespace Erdos101.VisitEnd18

open Polynomial Tangent18 TangentCert18 VisitSelect18 MotionRows Trajectory31 TauCeti

variable {k F T J : Type*} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharZero k]

private lemma asPoint {x y : F} {f : Bi k} : point f x y = aevalAeval x y f := point_eq_aevalAeval _ _ _

set_option maxHeartbeats 1200000 in
/-- The visiting conclusion of the geometric dichotomy is impossible. The static
function, moving rays, and implicit equations are specified *before* any choice
of an affine shear. Distinguished columns `u,v` can be any distinct slots.

No monicity, tangent, field derivation, good valuation or bound on exceptional
centers is assumed. `model` is the uniform register from `named_plane_rows`.
The shared raw curve is indexed by `w`, and its equality to the two visiting
raw curves need only hold up to association. -/
theorem visited (hF : IsFunctionField k F) (hc : IsIntegrallyClosedIn k F)
    (V : Submodule k F) (hv : V.FG) (Q : J → Fin 3 → F) (li : ∀ j, LinearIndependent k (Q j))
    (mem : ∀ j i, Q j i ∈ V) (raw : J → Bi k) (d : ℕ)
    (model : ∀ j, Implicit (Q j 0 / Q j 2) (Q j 1 / Q j 2) d (raw j) ∧
      NoLine k (Q j 0 / Q j 2) (Q j 1 / Q j 2))
    (G : T → Prop) (A : T → k × k) (rows : T → Fin 3 → J)
    (esc : Escapable G A rows) (u v : Fin 3) (huv : u≠v) (w : J)
    (visit : ∀ e, G e → (raw w).evalEval (A e).1 (A e).2 = 0 ∧
      Associated (raw w) (raw (rows e u)) ∧ Associated (raw w) (raw (rows e v)))
    (sep : ∀ e, G e → Pairwise fun i j ↦ Separate (Q (rows e i)) (Q (rows e j)))
    (line : ∀ e, G e → ∀ i j, bracket (A e).1 (A e).2 (Q (rows e i)) (Q (rows e j))=0) : False := by
  classical
  let R := commonChart hc (fun i ↦ (model i).1) (fun i ↦ (model i).2) w
  let sh (p : k × k) : k × k := (p.1-R.c*p.2,p.2)
  obtain ⟨π,hπ0,hπ1⟩ := RealPatch24.pair_permutation u v huv
  let a (e : T) (i : Fin 3) := rows e (π i)
  have escapes : Escapable G (sh ∘ A) a := esc.map _ (RealPatch24.shear_constant_inj R.c) id π
  obtain ⟨t,ht⟩ := hv
  let seed : t → F := (↑)
  have hspan (j : J) (i : Fin 3) : Q j i ∈ Submodule.span k (Set.range seed) := by
    rw [show Set.range seed = (t : Set F) from Subtype.range_val,ht]; exact mem j i
  obtain ⟨δ,C,L,hC⟩ := MotionRows.register hF seed Q li hspan
  let Lines (e : T) := Q ∘ a e
  have hsep e (he : G e) : Pairwise fun i j ↦ Separate (Lines e i) (Lines e j) :=
    fun _ _ hij ↦ sep _ he (π.injective.ne hij)
  have hline e (he : G e) (i : Fin 3) : bracket (A e).1 (A e).2 (Lines e 0) (Lines e i)=0 := line e he _ _
  have hsame₀ e (he : G e) : Associated (raw w) (raw (a e 0)) := by simpa [a,hπ0] using (visit e he).2.1
  have hsame₁ e (he : G e) : Associated (raw w) (raw (a e 1)) := by simpa [a,hπ1] using (visit e he).2.2
  have hon e (he : G e) : point R.main (sh (A e)).1 (sh (A e)).2=0 := by
    rw [asPoint]; apply (R.main_static _ _).mpr
    rw [coe_aevalAeval_eq_evalEval]; exact (visit _ he).1
  have hm := R.main_degree
  have hi := R.main_model.irred
  have htri (i : ℕ) (_ : i ≤ R.main.natDegree) : (R.main.coeff i).natDegree ≤ R.main.natDegree-i :=
    (triangular_bound R.main i).trans_eq (by rw [hm.2.2.2])
  have hFmt (i : J) : Format (2*d) (R.other i) := ⟨(R.other_model i).deg_y,fun j ↦
    (triangular_bound _ j).trans ((Nat.sub_le _ _).trans ((Shear31.totalDegree_shear ..).le.trans (R.raw_bound i)))⟩
  have hxeq (j : J) : MotionRows.xcoord R.c (Q j) = R.xcoord j := xcoord_eq _ _
  have h3 (e : T) (he : G e) : 3 ≤ R.main.natDegree := by
    obtain ⟨m,htrans,hx,hm⟩ := true_pencil R.c (A e).1 (A e).2 (Lines e) (fun i ↦ li _) (hsep _ he) (hline _ he)
    apply visited_degree R.main_degree.1 hi htri (sh (A e)).1 (sh (A e)).2 m htrans _ _
      (fun i ↦ trans_of_noconst (x_ne_const _ (Lines e i) (li _) )) (hx.ne (by decide)) hm (hon _ he)
    · rw [asPoint,show xcoord R.c (Lines e 0) = R.xcoord (a e 0) from hxeq _]; exact (R.main_row _).mpr (hsame₀ _ he)
    · rw [asPoint,show xcoord R.c (Lines e 1) = R.xcoord (a e 1) from hxeq _]; exact (R.main_row _).mpr (hsame₁ _ he)
  apply VisitSelect18.contradiction G (sh ∘ A) a escapes R.main R.other (2*d) C hm.1 hi hm.2.2.1 htri
    (fun i ↦ (R.other_model i).irred) hFmt (fun j ↦ (L R.c j).points) (fun j ↦ (L R.c j).slopes)
    (fun j ↦ (hC R.c j).1) (fun j ↦ (hC R.c j).2)
    (fun hj ↦ (VisitCounts18.counts R.main hm.1 hi hj htri).1) (fun hj ↦ (VisitCounts18.counts R.main hm.1 hi hj htri).2)
    (fun e he ↦ hon e he) (fun e he ↦ (R.same_iff_dvd _).mp (hsame₀ e he))
    (fun e he ↦ (R.same_iff_dvd _).mp (hsame₁ e he)) h3
  intro e he m q W
  let forms : Fin 3 → Bi k := representative R.main ∘ R.other ∘ a e
  have hform₀ : forms 0=R.main := by simp [forms,representative,(R.same_iff_dvd _).mp (hsame₀ e he)]
  have hforms (i : Fin 3) : aevalAeval (MotionRows.xcoord R.c (Lines e i)) (ycoord (Lines e i)) (forms i) = 0 := by
    change aevalAeval (MotionRows.xcoord R.c (Q (a e i))) _ (representative _ _) = 0
    rw [hxeq,← asPoint]; exact representative_vanish hi (R.other_model _).irred (asPoint.trans (R.other_model _).eval_zero)
  have hgen (p : Bi k) : aevalAeval (MotionRows.xcoord R.c (Lines e 0)) (ycoord (Lines e 0)) p = 0 → forms 0 ∣ p := by
    rw [hform₀,show MotionRows.xcoord R.c (Lines e 0) = R.xcoord (a e 0) from hxeq _]
    exact (R.main_generator _ (hsame₀ e he) p).mp
  let b := (A e).2-m*(sh (A e)).1
  have eqCut (p : Bi k) : MovingPencil.cut p m b = slice p m b := MovingPencil.cut_as_slice ..
  exact MotionRows.registered_collision hF δ R.c (A e).1 (A e).2 m q (Lines e) forms
    (fun i ↦ L R.c (a e i)) (fun i ↦ li _) (hsep _ he) (hline _ he) hforms hgen W.contact.different b
    (by dsimp [b,sh];ring) ((eqCut _).symm ▸ W.contact.ordinary.1) ((eqCut _).symm ▸ W.contact.nonvertical)
    ((eqCut _).symm ▸ W.contact.ordinary.2.1) ((eqCut _).symm ▸ W.contact.ordinary.2.2.1)
    (fun i z hz hz' ↦ W.common _ _ ((eqCut _).symm ▸ hz) ((eqCut _).symm ▸ hz')) W.points W.slope

end Erdos101.VisitEnd18
