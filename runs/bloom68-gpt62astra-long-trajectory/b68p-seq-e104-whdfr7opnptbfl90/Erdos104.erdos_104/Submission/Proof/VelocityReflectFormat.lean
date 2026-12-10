import Submission.Proof.VelocityReflectFormula
import Submission.Proof.VelocityReflectFibers

/-! # Explicit lifted real-polynomial format, before quantifier elimination

Four free real coordinates and eight quantified real coordinates suffice.
All atoms are equalities, not inequalities with denominators or charts.
-/
namespace Audit104.VelocityReflect.Format
noncomputable section
open scoped ComplexConjugate Classical

private theorem unit_test {x s : Row → ℂ} (hx : CDeg 1 x) (hs : CDeg 1 s) :
    Presents 1 2 (fun r ↦ ‖x r - s r‖ = 1) := by
  let h := hx.sub hs
  apply (Presents.real_eq (h.mul h.conj').re (.const 1 2)).congr
  intro r; simp only [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  constructor
  · intro he; nlinarith only [he,norm_nonneg (x r-s r)]
  · intro he; rw [he]; norm_num

private theorem bar_test {s a z v : Row → ℂ} (hs : CDeg 1 s) (ha : CDeg 1 a)
    (hz : CDeg 1 z) (hv : CDeg 1 v) : Presents 2 2 (fun r ↦ Bar (s r) (a r) (z r) (v r)) :=
  (unit_test hz hs).both (Presents.eq_zero ((hv.sub ha).mul (hz.sub hs).conj').re)

private theorem transverse_test {s p x : Row → ℂ} (hs : CDeg 1 s) (hp : CDeg 1 p) (hx : CDeg 1 x) :
    Presents 2 2 (fun r ↦ Trans (s r) (p r) (x r)) :=
  (Presents.complex_eq ((hp.sub hs).pow₁ 2) ((hx.sub hs).pow₁ 2)).neg

private theorem bad_test (e : Test) {s a : Row → ℂ} (hs : CDeg 1 s) (ha : CDeg 1 a) :
    Presents (3+e.width) 2 (fun r ↦ e.Bad (s r) (a r)) := by
  cases e with
  | none => exact ((Presents.yes 2).neg.congr (fun _ ↦ by simp [Test.Bad])).widen (by decide) le_rfl
  | poles b bs =>
    have hu (t : ℂ) (_ : t ∈ bs) : Presents 1 2 (fun r ↦ PoleCircle b t (s r)) :=
      Presents.real_eq (((CDeg.const b 1).sub hs).mul ((CDeg.const t 1).sub hs.conj')).re (.const _ _)
    exact ((Presents.complex_eq (hs.weaken (by decide : 1 ≤ 2)) (.const b 2)).either
      (Presents.any bs _ hu)).widen (by simp [Test.width]) le_rfl
  | rigid A B E =>
    have hv : CDeg 2 (fun r ↦ qval A B E (s r) + conj A) :=
      (((((CDeg.const A 0).mul (hs.pow₁ 2)).add (((CDeg.const B 0).mul hs).weaken (by decide))).add
        (.const E 2)).add (.const _ 2))
    have hl : CDeg 1 (fun r ↦ lin A B (s r)) := ((CDeg.const (2*A) 0).mul hs).add (.const B 1)
    exact (Presents.complex_eq (ha.weaken (by decide)) hv).both (Presents.eq_zero (hl.re.weaken (by decide)))

private theorem safe_test {D : ℕ} (W : Wall D) {s a : Row → ℂ} (hs : CDeg 1 s) (ha : CDeg 1 a) :
    Presents (D+D*(3+D)) 2 (fun r ↦ W.Safe (s r) (a r)) := by
  have hV (b : ℂ) (_ : b ∈ W.parts.vertical) : Presents 1 2 (fun r ↦ dist (s r) b ≠ 1) :=
    (unit_test hs (.const b 1)).neg.congr (by simp [dist_eq_norm])
  have hG (G : Plane) (hg : G ∈ W.parts.curves) : Presents (3+D) 2 (fun r ↦ ¬ (W.test G).Bad (s r) (a r)) :=
    ((bad_test _ hs ha).neg).widen (Nat.add_le_add_left (W.test_spec _ hg).1 3) le_rfl
  exact ((Presents.all _ _ hV).both (Presents.all _ _ hG)).widen (Nat.add_le_add
    (by simpa using W.num_vertical) (Nat.mul_le_mul_right _ W.num_curves)) le_rfl

private theorem hit_test {D : ℕ} (W : Wall D) {z v : Row → ℂ} (hz : CDeg 1 z) (hv : CDeg 1 v) :
    Presents (D*2) (2*D) (fun r ↦ W.Hit (z r) (v r)) := by
  apply (Presents.any W.parts.curves (fun G r ↦ value G (z r) (v r) = 0) ?_).widen
    (Nat.mul_le_mul_right 2 W.num_curves) le_rfl
  exact fun G hg ↦ Presents.complex_eq (CDeg.wall (W.piece_bound G hg) hz hv) (.const 0 _)

/-- Slots: left position, right position, center position, center velocity,
left velocity, right velocity. The pivot jet is a constant. -/
def Lift {D : ℕ} (U W : Wall D) (p w : ℂ) (r : Row) : Prop :=
    (Bar (r 2) (r 3) p w ∧ Bar (r 2) (r 3) (r 0) (r 4) ∧ Bar (r 2) (r 3) (r 1) (r 5)) ∧
    (U.Safe (r 2) (r 3) ∧ W.Safe (r 2) (r 3)) ∧
    (Trans (r 2) p (r 0) ∧ Trans (r 2) p (r 1)) ∧ U.Hit (r 0) (r 4) ∧ W.Hit (r 1) (r 5)

theorem lift_format {D : ℕ} (U W : Wall D) (p w : ℂ) :
    Presents (2*D^2+12*D+10) (max 2 (2*D)) (Lift U W p w) := by
  have hb := (bar_test (.var 2) (.var 3) (.const p 1) (.const w 1)).both
    ((bar_test (.var 2) (.var 3) (.var 0) (.var 4)).both (bar_test (.var 2) (.var 3) (.var 1) (.var 5)))
  have hc := (safe_test U (.var 2) (.var 3)).both (safe_test W (.var 2) (.var 3))
  have ht := (transverse_test (.var 2) (.const p 1) (.var 0)).both (transverse_test (.var 2) (.const p 1) (.var 1))
  have hv := (hit_test U (.var 0) (.var 4)).both (hit_test W (.var 1) (.var 5))
  exact ((hb.widen le_rfl (le_max_left ..)).both ((hc.widen le_rfl (le_max_left ..)).both
    ((ht.widen le_rfl (le_max_left ..)).both (hv.widen le_rfl (le_max_right ..))))).widen (by nlinarith only) le_rfl

/-- An actual syntax tree of real polynomial zero tests with explicit format
whose existential projection is the finite-to-finite plane correspondence. -/
theorem projected_format {D : ℕ} (U W : Wall D) (p w : ℂ) :
    ∃ f : Formula, f.atoms ≤ 2*D^2+12*D+10 ∧ f.deg ≤ max 2 (2*D) ∧ ∀ x y,
      Rel U W p w x y ↔ ∃ s a v u : ℂ, f.Holds ![x,y,s,a,v,u] := by
  obtain ⟨f,hn,hd,he⟩ := lift_format U W p w
  refine ⟨f,hn,hd,fun x y ↦ ?_⟩
  constructor
  · rintro ⟨s,a,hp,hU,hW,⟨tx,v,hv,hx⟩,ty,u,hu,hy⟩
    exact ⟨s,a,v,u,(he _).mpr ⟨⟨hp,hx,hy⟩,⟨hU,hW⟩,⟨tx,ty⟩,hv,hu⟩⟩
  · rintro ⟨s,a,v,u,hr⟩
    obtain ⟨⟨hp,hx,hy⟩,⟨hU,hW⟩,⟨tx,ty⟩,hv,hu⟩ := (he _).mp hr
    exact ⟨s,a,hp,hU,hW,⟨tx,v,hv,hx⟩,ty,u,hu,hy⟩

end
end Audit104.VelocityReflect.Format
