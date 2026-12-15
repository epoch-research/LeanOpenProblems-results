import Submission.Y.Base

/-! Transfer the Euclidean circle count to rich centers in coordinates. Two witnesses
and the side of their line containing the center give a finite encoding of circles. -/

noncomputable section
namespace Erdos104.Count
open Erdos104 Cu A D Filter Topology Finset EuclideanGeometry
open scoped Classical EuclideanGeometry

private def coord (x : ℝ²) : Pt := (x 0, x 1)

private lemma coord_injective : Function.Injective coord := by
  intro x y h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

private lemma unit_of_mem {s : Sphere ℝ²} {x : ℝ²} (hr : s.radius = 1) (hx : x ∈ s) :
    eqOne (coord x) (coord s.center) := by
  have h : dist s.center x ^ 2 = 1 := by rw [dist_comm, mem_sphere.mp hx, hr, one_pow]
  simpa only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs, eqOne, coord]
    using h

private lemma circle_rich {P : Finset ℝ²} {s : Sphere ℝ²} (hs : s ∈ circles P) :
    Rich (P.image coord) (coord s.center) := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    (Set.two_lt_ncard_iff (P.finite_toSet.sep (· ∈ s))).mp hs.2
  exact ⟨coord a, mem_image_of_mem coord ha.1, coord b, mem_image_of_mem coord hb.1,
    coord c, mem_image_of_mem coord hc.1, unit_of_mem hs.1 ha.2, unit_of_mem hs.1 hb.2,
    unit_of_mem hs.1 hc.2, coord_injective.ne hab, coord_injective.ne hbc,
    coord_injective.ne hac.symm⟩

private lemma center_injOn (P : Finset ℝ²) :
    Set.InjOn (fun s : Sphere ℝ² => coord s.center) (circles P) := by
  intro s hs t ht h
  exact Sphere.ext (coord_injective h) (hs.1.trans ht.1.symm)

lemma circles_finite (P : Finset ℝ²) : (circles P).Finite := by
  let U := P.image coord
  have witnesses : ∀ s : circles P, ∃ a b : U, eqOne a (coord s.val.center) ∧
      eqOne b (coord s.val.center) ∧ (a : Pt) ≠ b := by
    intro s
    obtain ⟨a, ha, b, hb, _, _, hx, hy, _, hab, _⟩ := circle_rich s.property
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hx, hy, hab⟩
  choose a b hw using witnesses
  let f : circles P → U × U × Bool := fun s => (a s, b s, side (coord s.val.center) (a s) (b s))
  refine Set.finite_coe_iff.mp (Finite.of_injective f ?_)
  intro s t h
  simp only [f, Prod.mk.injEq] at h
  obtain ⟨ha, hb, hs⟩ := h
  have ht := hw t
  rw [← ha, ← hb] at ht hs
  exact Subtype.ext (center_injOn P s.property t.property
    (fixed (hw s).2.2 ((hw s).1.trans ht.1.symm) ((hw s).2.1.trans ht.2.1.symm) hs))

lemma original (P : Finset ℝ²) :
    ∃ U V : Finset Pt, U.card = P.card ∧ V.card = (circles P).ncard ∧ ∀ p ∈ V, Rich U p := by
  have h := circles_finite P
  refine ⟨P.image coord, h.toFinset.image (fun s => coord s.center),
    card_image_of_injective P coord_injective, ?_, ?_⟩
  · rw [Set.ncard_eq_toFinset_card _ h]
    apply card_image_of_injOn
    rw [Set.Finite.coe_toFinset]
    exact center_injOn P
  · intro p hp
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hp
    exact circle_rich (h.mem_toFinset.mp hs)

end Erdos104.Count
