import Submission.TreeParams
import Submission.TreeDetector

/-!
# Modular separation of detector profiles

The auxiliary-sum residues of minimal configurations contain zero and are closed
under subtraction of `q k`. Since `q k` is a unit modulo `p k`, these residues
cover `ZMod (p k)`. The cardinality of the minimal configurations then makes the
residue map bijective. Passing to a minimal representative in each profile fiber
shows that equality of auxiliary sums modulo `p k` implies equality of profiles.
-/

namespace TreeDSS

namespace Modular

/-- In a nonzero finite residue ring, zero and closure under subtraction of a unit
already generate every residue. -/
theorem eq_univ_of_zero_mem_sub_mem {n : ℕ} [NeZero n]
    (a : ZMod n) (ha : IsUnit a) (S : Set (ZMod n)) (hzero : 0 ∈ S)
    (hsub : ∀ x ∈ S, x - a ∈ S) : S = Set.univ := by
  obtain ⟨u, rfl⟩ := ha
  have hmul : ∀ m : ℕ, -((m : ZMod n) * (u : ZMod n)) ∈ S := by
    intro m
    induction m with
    | zero => simpa only [Nat.cast_zero, zero_mul, neg_zero] using hzero
    | succ m ih =>
        simpa only [Nat.cast_succ, add_mul, one_mul, neg_add, sub_eq_add_neg]
          using hsub _ ih
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨m, hm⟩ := ZMod.natCast_zmod_surjective (-(x * (↑(u⁻¹) : ZMod n)))
  simpa [hm, mul_assoc] using hmul m

end Modular

/-- Configurations in the same profile fiber have equal auxiliary-sum residues. -/
theorem auxSum_mod_of_profile {k : ℕ} {x y : Config k}
    (hp : profile k x = profile k y) :
    (auxSum k x : ZMod (p k)) = (auxSum k y : ZMod (p k)) := by
  apply sub_eq_zero.mp
  have h := congrArg (fun a : ℤ => (a : ZMod (p k))) (auxSum_profile hp)
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    zero_mul] using h

/-- The auxiliary-sum residue of a recursively minimal configuration. -/
def minAuxResidue (k : ℕ) (x : MinConfig k) : ZMod (p k) := auxSum k x.val

/-- Every residue modulo `p k` occurs at a recursively minimal configuration. -/
theorem minAuxResidue_surjective (k : ℕ) : Function.Surjective (minAuxResidue k) := by
  let : NeZero (p k) := ⟨ne_of_gt (p_pos k)⟩
  have hunit : IsUnit (q k : ZMod (p k)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (p_q_coprime k).symm
  have hzero : (0 : ZMod (p k)) ∈ Set.range (minAuxResidue k) := by
    exact ⟨⟨emptyConfig k, empty_isMin k⟩, by simp [minAuxResidue, auxSum_empty]⟩
  have hsub : ∀ a ∈ Set.range (minAuxResidue k),
      a - (q k : ZMod (p k)) ∈ Set.range (minAuxResidue k) := by
    rintro a ⟨x, rfl⟩
    obtain ⟨z, hz, hp⟩ := exists_max_profile k x.val
    obtain ⟨w, hw, he⟩ := endpoint_exists k z hz
    refine ⟨⟨w, hw⟩, ?_⟩
    change (auxSum k w : ZMod (p k)) =
      (auxSum k x.val : ZMod (p k)) - (q k : ZMod (p k))
    rw [he, Int.cast_sub, Int.cast_natCast, auxSum_mod_of_profile hp]
  exact Set.range_eq_univ.mp
    (Modular.eq_univ_of_zero_mem_sub_mem _ hunit _ hzero hsub)

/-- Minimal configurations are in bijection with their auxiliary-sum residues. -/
theorem minAuxResidue_bijective (k : ℕ) : Function.Bijective (minAuxResidue k) := by
  let : NeZero (p k) := ⟨ne_of_gt (p_pos k)⟩
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  exact ⟨minAuxResidue_surjective k, by rw [minConfig_card, ZMod.card]⟩

/-- Equality of auxiliary sums modulo `p k` separates detector profiles. -/
theorem auxSum_mod_profile {k : ℕ} (x y : Config k)
    (h : (auxSum k x : ZMod (p k)) = (auxSum k y : ZMod (p k))) :
    profile k x = profile k y := by
  obtain ⟨xmin, hxmin, hxp⟩ := exists_min_profile k x
  obtain ⟨ymin, hymin, hyp⟩ := exists_min_profile k y
  have hm : (⟨xmin, hxmin⟩ : MinConfig k) = ⟨ymin, hymin⟩ :=
    (minAuxResidue_bijective k).injective
      ((auxSum_mod_of_profile hxp).trans (h.trans (auxSum_mod_of_profile hyp).symm))
  have hp : profile k xmin = profile k ymin :=
    congrArg (fun z : MinConfig k => profile k z.val) hm
  exact hxp.symm.trans (hp.trans hyp)

end TreeDSS
