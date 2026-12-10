import Submission.Proof.Chord
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Data.Fin.Tuple.Embedding

/-! # A base for distinct unit summands

Choose the base off the unit circles about all common unit neighbors of two
pins. The two chord centers for each pin and the base can then be translated
into a pair of unit summands, with no summand repeated anywhere.
-/

namespace Audit104.PhaseMatching

open Metric PairRoots

/-- Every common unit neighbor of two distinct pins belongs to a finite list:
it is a root of the chord quadratic for that pair. -/
private theorem exists_center_cover (P : Finset ℂ) :
    ∃ G : Finset ℂ, ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ g : ℂ,
      ‖p - g‖ = 1 → ‖q - g‖ = 1 → g ∈ G := by
  classical
  refine ⟨P.offDiag.biUnion (fun e ↦ (chord e.1 e.2).roots.toFinset), ?_⟩
  intro p hp q hq hpq g hpg hqg
  refine Finset.mem_biUnion.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, ?_⟩
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (chord_ne_zero p q)).mpr
    (isRoot_chord_of_unit hpq hpg hqg))

private theorem dense_off_circles (G : Finset ℂ) :
    Dense (⋂ g ∈ G, (sphere g 1)ᶜ) := by
  classical
  induction G using Finset.induction_on with
  | empty => simp
  | insert g G _ ih =>
    rw [Finset.set_biInter_insert]
    exact (interior_eq_empty_iff_dense_compl.mp (interior_sphere' g 1)).inter_of_isOpen_left
      ih isClosed_sphere.isOpen_compl

/-- In every open disk there is a point off both finite sets and off the unit
circle about every common unit neighbor of distinct pins. -/
private theorem exists_generic_base (P H : Finset ℂ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ o : ℂ, dist o c < r ∧ o ∉ H ∧ o ∉ P ∧ ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      ∀ g : ℂ, ‖p - g‖ = 1 → ‖q - g‖ = 1 → dist o g ≠ 1 := by
  classical
  obtain ⟨G, hG⟩ := exists_center_cover P
  obtain ⟨o, ho, hcircles, hpoints⟩ := ((dense_off_circles G).sdiff_finset (P ∪ H)).inter_open_nonempty
    (ball c r) isOpen_ball (nonempty_ball.mpr hr)
  refine ⟨o, ho, fun h ↦ hpoints (Finset.mem_union_right _ h),
    fun h ↦ hpoints (Finset.mem_union_left _ h), ?_⟩
  intro p hp q hq hpq g hpg hqg
  exact Set.mem_iInter₂.mp hcircles g (hG p hp q hq hpq g hpg hqg)

/-- For a nondegenerate chord shorter than a diameter, its two oriented centers
are distinct unit neighbors of both endpoints and sum to the endpoint sum. -/
private theorem exists_chord_sites {p o : ℂ} (hne : p ≠ o) (hd : ‖p - o‖ < 2) :
    ∃ s : Fin 2 ↪ ℂ, (∀ k, ‖p - s k‖ = 1 ∧ ‖o - s k‖ = 1) ∧ s 0 + s 1 = p + o := by
  have hdiff : center p o ≠ center o p := (center_eq_swap_iff hne hd.le).not.mpr hd.ne
  refine ⟨Function.Embedding.embFinTwo hdiff, ?_, center_add_swap p o⟩
  exact Fin.forall_fin_two.mpr ⟨center_unit hne hd.le,
    (center_unit hne.symm ((norm_sub_rev o p).le.trans hd.le)).symm⟩

/-- Choose a base in the given open disk, avoiding `H`, such that all pins
relative to the base split into pairs of globally distinct unit summands. -/
theorem exists_matching_base (P H : Finset ℂ) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hsize : ∀ p ∈ P, dist p c + r ≤ 2) :
    ∃ o : ℂ, dist o c < r ∧ o ∉ H ∧ ∃ v : P × Fin 2 ↪ ℂ,
      (∀ j, ‖v j‖ = 1) ∧ ∀ i : P,
        v (i, 0) + v (i, 1) = (i : ℂ) - o ∧ (i : ℂ) ≠ o := by
  classical
  obtain ⟨o, ho, hoH, hoP, hav⟩ := exists_generic_base P H c hr
  have hne (i : P) : (i : ℂ) ≠ o := fun h ↦ hoP (h ▸ i.property)
  have hd (i : P) : ‖(i : ℂ) - o‖ < 2 := calc
    ‖(i : ℂ) - o‖ = dist (i : ℂ) o := (dist_eq_norm ..).symm
    _ ≤ dist (i : ℂ) c + dist o c := dist_triangle_right _ _ _
    _ < dist (i : ℂ) c + r := add_lt_add_right ho _
    _ ≤ 2 := hsize i i.property
  choose s hunit hsum using fun i : P ↦ exists_chord_sites (hne i) (hd i)
  refine ⟨o, ho, hoH, ⟨fun j ↦ s j.1 j.2 - o, ?_⟩, ?_, ?_⟩
  · rintro ⟨i, k⟩ ⟨j, l⟩ h
    have he : s i k = s j l := sub_left_inj.mp h
    have hij : i = j := by
      by_contra hn
      -- A shared site is a common unit neighbor whose circle contains the base.
      exact hav i i.property j j.property (Subtype.val_injective.ne hn) (s j l)
        (he ▸ (hunit i k).1) (hunit j l).1 ((dist_eq_norm ..).trans (hunit j l).2)
    subst j
    exact Prod.ext rfl ((s i).injective he)
  · rintro ⟨i, k⟩
    exact (norm_sub_rev (s i k) o).trans (hunit i k).2
  · intro i
    refine ⟨?_, hne i⟩
    change s i 0 - o + (s i 1 - o) = (i : ℂ) - o
    linear_combination hsum i

end Audit104.PhaseMatching
