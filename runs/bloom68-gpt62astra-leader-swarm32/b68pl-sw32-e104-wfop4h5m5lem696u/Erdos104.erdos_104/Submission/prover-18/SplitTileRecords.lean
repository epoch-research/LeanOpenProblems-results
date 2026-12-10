import Submission.SplitGerms

/-! Split every point and center of the **same** finite realization in iterated
real germs. There is no generic specialization or reassignment of a flag. -/

namespace Erdos104.SplitGerms
open Filter
noncomputable section

variable {κ R C : Type*} [Field R] [Field C] {u : Ultrafilter κ}

/-- Split charts retain the original site and center labels and flag map.
Separate injectivity is included for all four coordinate arrays. -/
structure Records [Algebra C (G u C)] (p : Plane R C) {ι : Type*} (A : ι→Type*)
    (Q : Type*) (flag : (q:Q)→(r:ι)→A r) (c : ι) where
  z : ((r:ι)×A r)→ G u C
  w : ((r:ι)×A r)→ G u C
  Z : Q→ G u C
  W : Q→ G u C
  conjSite : ∀ x, (p.germ u).conj (z x) = w x
  conjCenter : ∀ q, (p.germ u).conj (Z q) = W q
  inj_z : Function.Injective z
  inj_w : Function.Injective w
  inj_Z : Function.Injective Z
  inj_W : Function.Injective W
  hit : ∀q r, (Z q-z ⟨r,flag q r⟩)*(W q-w ⟨r,flag q r⟩)=1
  fixed : ∀x:A c, ∃b:C, z ⟨c,x⟩=diag u b ∧ w ⟨c,x⟩=diag u (p.conj b)
  moving : ∀r,r≠c→∀x:A r, Transcendental C (z ⟨r,x⟩) ∧ Transcendental C (w ⟨r,x⟩)

namespace Plane
variable [Algebra R (G u R)] [Algebra C (G u C)]

/-- Upgrade the concrete `Realization` interface (site, center, three flags,
Cartesian unit equations, one diagonal role, all other sites moving) to
simultaneous split records. Indexing, cardinalities and the original marking
are not touched. -/
def records (p : Plane R C) [IsAlgClosed C]
    (hr : ∀x:R, algebraMap R (G u R) x = diag u x)
    (hc : ∀x:C, algebraMap C (G u C) x = diag u x)
    {ι : Type*} {A : ι→Type*} {Q : Type*}
    (flag : (q:Q)→(r:ι)→A r) (c : ι)
    (site : ((r:ι)×A r)→G u R × G u R) (center : Q→G u R × G u R)
    (hs : Function.Injective site) (hq : Function.Injective center)
    (hit : ∀q r, ((center q).1-(site ⟨r,flag q r⟩).1)^2+
        ((center q).2-(site ⟨r,flag q r⟩).2)^2=1)
    (fix : ∀x:A c, ∃a b:R,site ⟨c,x⟩=(diag u a, diag u b))
    (mov : ∀r,r≠c→∀x:A r, Transcendental R (site ⟨r,x⟩).1 ∨ Transcendental R (site ⟨r,x⟩).2) :
    Records (u:=u) p A Q flag c where
  z x := (p.germ u).z (site x).1 (site x).2
  w x := (p.germ u).w (site x).1 (site x).2
  Z q := (p.germ u).z (center q).1 (center q).2
  W q := (p.germ u).w (center q).1 (center q).2
  conjSite _ := (p.germ u).conj_z ..
  conjCenter _ := (p.germ u).conj_z ..
  inj_z _ _ h := hs (Prod.ext ((p.germ u).z_inj.mp h).1 ((p.germ u).z_inj.mp h).2)
  inj_w _ _ h := hs (Prod.ext ((p.germ u).w_inj.mp h).1 ((p.germ u).w_inj.mp h).2)
  inj_Z _ _ h := hq (Prod.ext ((p.germ u).z_inj.mp h).1 ((p.germ u).z_inj.mp h).2)
  inj_W _ _ h := hq (Prod.ext ((p.germ u).w_inj.mp h).1 ((p.germ u).w_inj.mp h).2)
  hit q r := by rw [(p.germ u).chord,hit q r,map_one]
  fixed x := by
    obtain ⟨a,b,hab⟩ := fix x
    exact ⟨p.z a b, by simp [hab], by simp [hab]⟩
  moving r h x := p.moving u hr hc _ _ (mov r h x)
end Plane

/-- Natively usable with `StaticGerms.Scalar`: both layers use this same
ultrafilter and the actual diagonal as algebra map. -/
abbrev H := Filter.hyperfilter ℕ
abbrev Scalar (T : Type*) := G H T
abbrev kR := Scalar ℝ
abbrev kC := Scalar ℂ
abbrev LR := Scalar kR
abbrev LC := Scalar kC
abbrev kPlane := standard.germ H
abbrev LPlane := kPlane.germ H

scoped instance complexChar : CharZero kC := field_charZero H
scoped instance complexClosed : IsAlgClosed kC := field_isAlgClosed H
scoped instance ambientChar : CharZero LC := field_charZero H
scoped instance ambientClosed : IsAlgClosed LC := field_isAlgClosed H

/-- No prime model embedding is required: conjugations on both levels are
literally the iterated germ maps of ordinary complex conjugation. -/
theorem conj_compat (s:kC) : LPlane.conj (diag H s)=diag H (kPlane.conj s) := rfl

/-- The complete split-coordinate realization from two hyperreal levels. The
`Algebra` instances implementing the diagonal are caller-provided; e.g. a
`StaticGerms.scalarAlgebra` discharges both map-compatibility tests by `rfl`.
The input `fix` and `mov` are exactly `Tile.Realization.fixed` and `.moving`. -/
abbrev real_records [Algebra kR LR] [Algebra kC LC]
    (hr : ∀x:kR, algebraMap kR LR x = diag H x)
    (hc : ∀x:kC, algebraMap kC LC x = diag H x)
    {ι : Type*} {A : ι→Type*} {Q : Type*}
    (flag : (q:Q)→(r:ι)→A r) (c : ι)
    (site : ((r:ι)×A r)→LR×LR) (center : Q→LR×LR)
    (hs : Function.Injective site) (hq : Function.Injective center)
    (hit : ∀q r, ((center q).1-(site ⟨r,flag q r⟩).1)^2+
        ((center q).2-(site ⟨r,flag q r⟩).2)^2=1)
    (fix : ∀x:A c, ∃a b:kR,site ⟨c,x⟩=(diag H a, diag H b))
    (mov : ∀r,r≠c→∀x:A r, Transcendental kR (site ⟨r,x⟩).1 ∨ Transcendental kR (site ⟨r,x⟩).2) :
    Records (u:=H) kPlane A Q flag c :=
  kPlane.records hr hc flag c site center hs hq hit fix mov

end
end Erdos104.SplitGerms
