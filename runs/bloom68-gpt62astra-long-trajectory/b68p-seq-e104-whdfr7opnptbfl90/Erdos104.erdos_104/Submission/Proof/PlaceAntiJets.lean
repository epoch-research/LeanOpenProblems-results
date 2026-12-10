import Submission.Proof.PlaceAntiAnchor

/-! # Exact divided differences in a parabolic box
Use the reciprocal rather than the affine shear at the reference. This
subtracts the common A curvature: A becomes affine (horizontal for a strict
reference), B is quadratic. The uncentered difference of the diagonal
slopes is unchanged. -/
namespace PlaceAnti
noncomputable section
open SecantZoom PlaceOrder PlaceEqual Research104.PlaceShort
open scoped Classical
variable {K : Type*} [Field K] {C : Clock K} {s p c z u r : K} {d : ℤ}

abbrev kick (s p z u : K) := (s-p)*(z+u-s-p)/((z-s)*(z-p)*(u-s)*(u-p))
theorem jj_diff (p : Point K) (hz : z-s≠0) (hu : u-s≠0) (hp : z-p.1≠0) (hq : u-p.1≠0) :
    jj s p z-jj s p u=(z-u)*kick s p.1 z u := by unfold jj graph rx kick; field_simp; ring

theorem kick_diag (s p q z : K) (hs : z-s≠0) (hp : z-p≠0) (hq : z-q≠0) :
    kick s p z z-kick s q z z=(q-p)*(2*z-p-q)/((z-p)^2*(z-q)^2) := by unfold kick; field_simp; ring

theorem res_div_unit {x t : K} {a b : C.k} (h : Res C x a) (ht : (G C).At 0 t) (j : Res C t b) : Res C (x/t) (a/b) := by
  simpa only [div_eq_mul_inv] using h.mul (j.inv ht.nz (clock_ord ht))

theorem res_unit {x : K} {a : C.k} (h : Res C x a) (v : (G C).At 0 x) : a≠0 := h.nz v.nz (clock_ord v)
theorem res_close {x y : K} {a : C.k} (h : Res C x a) (v : (G C).Deep 0 (y-x)) : Res C y a := by
  have e := res_add (deep_res.mp v) h; simpa using e

abbrev den (s p z u : K) := (z-s)*(z-p)*(u-s)*(u-p)
abbrev resD (C : Clock K) (s p c : K) := (coeff C (c-s)*coeff C (c-p))^2

theorem den_units (hs : (G C).At 0 (c-s)) (hp : (G C).At 0 (c-p)) (hz : (G C).Deep 0 (z-c)) (hu : (G C).Deep 0 (u-c)) :
    (G C).At 0 (den s p z u) ∧ Res C (den s p z u) (resD C s p c) := by
  have move {x q : K} (h : (G C).Deep 0 (x-c)) (v : (G C).At 0 (c-q)) : Res C (x-q) (coeff C (c-q)) := res_close (coeff_res v.le) (by simpa only [sub_sub_sub_cancel_right] using h)
  exact ⟨by simpa using ((((hs.changeLeft hz).mul (hp.changeLeft hz)).mul (hs.changeLeft hu)).mul (hp.changeLeft hu)),by simpa only [den,resD,pow_two,mul_assoc] using ((((move hz hs).mul (move hz hp)).mul (move hu hs)).mul (move hu hp))⟩

def linA (C : Clock K) (s p c : K) (d : ℤ) := lc C d (s-p)*(coeff C (c-s)+coeff C (c-p))/resD C s p c
def curvB (C : Clock K) (s p c : K) := coeff C (s-p)/resD C s p c
def linB (C : Clock K) (s p c : K) (d : ℤ) := curvB C s p c*lc C d (2*c-s-p)

theorem jet_A (hs : (G C).At 0 (c-s)) (hp : (G C).At 0 (c-p)) (hz : (G C).Deep 0 (z-c)) (hu : (G C).Deep 0 (u-c)) (anc : (G C).Near d (s-p)) :
    Res C (kick s p z u/C.π^d) (linA C s p c d) := by
  obtain ⟨vd,rd⟩ := den_units hs hp hz hu
  have a := res_close (coeff_res hs.le) (show (G C).Deep 0 ((z-s)-(c-s)) by simpa using hz)
  have b := res_close (coeff_res hp.le) (show (G C).Deep 0 ((u-p)-(c-p)) by simpa using hu)
  have eq := res_div_unit ((lc_read anc).mul (res_add a b)) vd rd
  convert eq using 1 <;> first | rfl | unfold kick den; ring

theorem jet_B (hs : (G C).At 0 (c-s)) (hp : (G C).At 0 (c-p)) (sp : (G C).At 0 (s-p)) (dp : 0<d)
    (hz : (G C).Near d (z-c)) (hu : (G C).Near d (u-c)) (cen : (G C).Near d (2*c-s-p)) :
    Res C (kick s p z u/C.π^d) (linB C s p c d+curvB C s p c*(lc C d (z-c)+lc C d (u-c))) := by
  obtain ⟨vd,rd⟩ := den_units hs hp (hz.deep dp) (hu.deep dp)
  have e := res_div_unit ((coeff_res sp.le).mul (res_add (lc_read cen) (res_add (lc_read hz) (lc_read hu)))) vd rd
  convert e using 1 <;> first | unfold kick den; ring | unfold linB curvB; ring

theorem curvature_ne (hs : (G C).At 0 (c-s)) (hp : (G C).At 0 (c-p)) (sp : (G C).At 0 (s-p)) : curvB C s p c≠0 :=
  div_ne_zero (res_unit (coeff_res sp.le) sp) (pow_ne_zero _ (mul_ne_zero (res_unit (coeff_res hs.le) hs) (res_unit (coeff_res hp.le) hp)))

theorem jet_transverse {q : K} {a b : C.k} (hs : (G C).At 0 (z-s)) (hp : (G C).At 0 (z-p)) (hq : (G C).At 0 (z-q))
    (gap : (G C).At 0 (q-p)) (defect : (G C).At d (2*z-p-q))
    (ra : Res C (kick s p z z/C.π^d) a) (rb : Res C (kick s q z z/C.π^d) b) : a≠b := by
  have e := res_sub ra rb; rw [←sub_div,kick_diag s p q z hs.nz hp.nz hq.nz] at e
  have v : (G C).At 0 ((q-p)*(2*z-p-q)/((z-p)^2*(z-q)^2)/C.π^d) := by simpa using (((gap.mul defect).div ((at_sq hp).mul (at_sq hq))).div (pi_scale C d))
  exact sub_ne_zero.mp (res_unit e v)

end
end PlaceAnti
