import Submission.Geometry.Junction
import Submission.Geometry.Transitions
import Submission.Geometry.Repeated
import Submission.Fivefold.Obstruction

/-! # Exclusion of the higher junctions

For multiplicity five, rotate the entire finite chart into the regular
traces of its respective radii. For multiplicity four, use the transitions
between regular words. Lists at exceptional feet in the latter argument are
not identified with either of the nearby regular words.
-/
namespace Erdos508.Geometry
open Set Filter Topology

/-- At a fivefold center simultaneous regularity on the two-sum chart would
supply a list assignment to the certified impossible finite problem. -/
theorem Cover.multiplicity_le_four (C : Cover) (ho : C.Opposite) (x : ℂ) : (C.L x).card ≤ 4 := by
  classical
  by_contra! hlo
  have hbound : (C.L x).card ≤ 5 := Finset.card_le_univ _
  have hx : C.L x = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
  let V := Fivefold.V
  have hg : ∀ᶠ u : Circle in residual Circle, ∀ p : ↥V, C.RegularAt x ((u:ℂ)*(p:ℂ)) :=
    Filter.eventually_all.mpr fun p => C.eventually_regular x p
  obtain ⟨u,hr⟩ := (frequently_of_residual 1 hg).exists
  let A := fun p : ℂ => C.L (x+(u:ℂ)*p)
  have sm (p : ℂ) (hp : p ∈ V) : (A p).card ≤ 2 :=
    C.small _ _ (mul_ne_zero u.coe_ne_zero (fun e => Fivefold.zero_notMem_V (e ▸ hp))) (hr ⟨p,hp⟩)
  apply Fivefold.no_lists A (fun p hp => ⟨C.nonempty _, sm _ hp⟩)
  · intro p hp q _ hd ht
    have hnorm : ‖(u:ℂ)*(q-p)‖ = 1 := by rwa [norm_mul, Circle.norm_coe, one_mul, norm_sub_rev, ← dist_eq_norm]
    have htr : (star ((u:ℂ)*p)*((u:ℂ)*(q-p))).im ≠ 0 := by
      rw [turn_det, mul_sub, Complex.sub_im]
      simpa only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im, sub_zero] using ht
    apply Finset.disjoint_left.mpr
    intro i hi
    have hh := C.shadows _ _ _ i ((hr ⟨p,hp⟩).arc hi) hnorm htr
    convert hh using 2
    dsimp [A]; congr 1; ring
  · intro p _ q _ hd hh
    exact C.pins _ _ ((Fivefold.place_dist x (Circle.norm_coe u) p q).trans hd) hh
  · intro p hp hu
    have hrp := hr ⟨p,hp⟩
    have normp : ‖(u:ℂ)*p‖ = 1 := by rw [norm_mul,Circle.norm_coe,hu,one_mul]
    have e : (A p).card ≠ 1 := by
      intro hs
      have pin := C.pins x (x+(u:ℂ)*p) (by simpa [dist_eq_norm] using normp) (.inr hs)
      obtain ⟨i,hi⟩ := C.nonempty (x+(u:ℂ)*p)
      exact Finset.disjoint_left.mp pin (hx ▸ Finset.mem_univ i) hi
    have opposite := hr ⟨-p, Fivefold.Chart.neg_mem_V hp⟩
    have n := ho x ((u:ℂ)*p) (by omega) normp hrp (by simpa only [Subtype.coe_mk, mul_neg] using opposite)
    refine ⟨?_, ?_⟩
    · have lo : 0 < (A p).card := Finset.card_pos.mpr (C.nonempty _)
      have := sm p hp; omega
    · simpa only [A, hx, mul_neg] using n

/-- No family of five open unit-independent sets has dense union. -/
theorem no_cover (C : Cover) : False := by
  obtain ⟨D,hop,x,hx⟩ := C.exists_high_cover
  have cap := D.multiplicity_le_four hop
  have four := (cap x).antisymm hx
  obtain ⟨e,he⟩ : ∃ e, e ∉ D.L x := by
    by_contra! hall
    rw [Finset.eq_univ_of_forall hall, Finset.card_univ, Fintype.card_fin] at four; omega
  have alt (W) (hw : D.Occurs x W) := D.alternates_of_occurs D.small hop D.shadows cap D.returnFilter four he hw
  obtain ⟨W,hw,rep⟩ := D.exists_occurs_repeated D.small hop D.shadows cap D.returnFilter four he
  exact D.not_repeated_of_occurs D.shadows x e alt W hw rep

end Erdos508.Geometry
