import Submission.PlaneRows31
import Submission.PlaneOverlap10

/-! # Canonical names and bounded pairwise overlap for arbitrary trajectory families -/
namespace Erdos101.Trajectory31
open Polynomial TauCeti
open scoped Polynomial.Bivariate
variable {I k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Only names that actually occur are needed. In particular no decidability, finite range or
enumeration of the trajectories, nor a simultaneous common scalar normalization, is needed. -/
abbrev CurveName (raw : I → k[X][Y]) : Type _ := ↥(Set.range (fun i => Associates.mk (raw i)))

noncomputable def name (raw : I → k[X][Y]) (i : I) : CurveName raw := ⟨_,i,rfl⟩

noncomputable def CurveName.rep {raw : I → k[X][Y]} (n : CurveName raw) : I := n.property.choose

noncomputable abbrev CurveName.form {raw : I → k[X][Y]} (n : CurveName raw) := raw n.rep

lemma CurveName.mk_form {raw : I → k[X][Y]} (n : CurveName raw) :
    Associates.mk n.form = n.val := n.property.choose_spec

lemma CurveName.assoc_iff_eq {raw : I → k[X][Y]} (a b : CurveName raw) :
    Associated a.form b.form ↔ a = b := by
  rw [← Associates.mk_eq_mk_iff_associated, a.mk_form, b.mk_form, Subtype.ext_iff]

lemma name_assoc (raw : I → k[X][Y]) (i : I) : Associated ((name raw i).form) (raw i) :=
  Associates.mk_eq_mk_iff_associated.mp (name raw i).mk_form

/-- Replacing every equation by the shared representative of its name preserves its full vanishing
ideal, not just its zero set on the static labels. -/
theorem named_model {raw : I → k[X][Y]} {x y : I → F} {d : ℕ}
    (model : ∀ i, Implicit (x i) (y i) d (raw i)) (i : I) :
    Implicit (x i) (y i) d ((name raw i).form) := by
  let n := name raw i
  have h := name_assoc raw i
  have H := model n.rep
  refine ⟨H.irred, ?_, H.deg_y, H.deg_x, fun p => (model i).ideal p |>.trans h.dvd_iff_dvd_left.symm⟩
  exact (Associated.map (aevalAeval (x i) (y i)).toRingHom h).eq_zero_iff.mpr (model i).eval_zero

/-- Translate the coordinate-degree conventions without changing the degree budget. -/
lemma Implicit.bounded {x y : F} {d : ℕ} {f : k[X][Y]} (H : Implicit x y d f) :
    PlaneOverlap.Bounded d f := by
  refine ⟨H.deg_y, fun j => ?_⟩
  by_cases hz : f.coeff j = 0
  · simp [hz]
  · have hn : (f.coeff j).coeff (f.coeff j).natDegree ≠ 0 := by simpa using hz
    rw [← Shear31.coeff_coeff_swap] at hn
    exact (le_natDegree_of_ne_zero fun h0 => hn (by rw [h0,coeff_zero])).trans H.deg_x

/-- This conclusion is definitionally `MotionCommon24.Overlap Z (2*d^3)`. -/
theorem names_overlap {raw : I → k[X][Y]} {x y : I → F} {d : ℕ}
    (model : ∀ i, Implicit (x i) (y i) d (raw i)) :
    ∀ u v : CurveName raw, u ≠ v → ∀ s : Finset (k × k),
    (∀ p ∈ s, p ∈ {p : k × k | evalEval p.1 p.2 u.form = 0} ∩
      {p : k × k | evalEval p.1 p.2 v.form = 0}) → s.card ≤ 2*d^3 := by
  intro u v h s hs
  exact PlaneOverlap.overlap u.form v.form d (model u.rep).bounded (model v.rep).bounded
    (model u.rep).irred (model v.rep).irred (fun ha => h ((u.assoc_iff_eq v).mp ha)) s hs

end Erdos101.Trajectory31

universe u
namespace Erdos101.Trajectory31
open Polynomial TauCeti
open scoped Polynomial.Bivariate
variable {I F : Type*} {k : Type u} [Field k] [Field F] [Algebra k F]

/-- One unsheared register for all rows. It exposes explicit bounds and a genuine name per row
shared up to associates. Its final field plugs directly into the finite visit-mask dichotomy. -/
theorem named_plane_rows (hF : IsFunctionField k F) (hconst : IsIntegrallyClosedIn k F)
    (V : Submodule k F) (hV : V.FG) (q : I → Fin 3 → F)
    (hm : ∀ i j, q i j ∈ V) (hi : ∀ i, LinearIndependent k (q i)) :
    ∃ (d D : ℕ) (N : Type u) (nm : I → N) (poly : N → k[X][Y]),
      (∀ i, Implicit (q i 0/q i 2) (q i 1/q i 2) d (poly (nm i)) ∧
        NoLine k (q i 0/q i 2) (q i 1/q i 2)) ∧
      (∀ u v, Associated (poly u) (poly v) ↔ u = v) ∧
      (∀ u v, u ≠ v → ∀ s : Finset (k × k), (∀ p ∈ s,
        p ∈ {p : k × k | evalEval p.1 p.2 (poly u) = 0} ∩
            {p : k × k | evalEval p.1 p.2 (poly v) = 0}) → s.card ≤ D) := by
  obtain ⟨d,raw,h⟩ := plane_rows hF hconst V hV q hm hi
  have model := fun i => (h i).1
  exact ⟨d,2*d^3,CurveName raw, name raw, CurveName.form, fun i => ⟨named_model model i, (h i).2⟩,
    CurveName.assoc_iff_eq, names_overlap model⟩

end Erdos101.Trajectory31
#print axioms Erdos101.Trajectory31.named_plane_rows
