import Submission.AffineDegree

/-!
# Degree-one affine curves are lines

In the degree-one slice of the coordinate ring, the constant `1` and a transcendental
coordinate already span a plane. If the Hilbert function at `1` is at most two, every
coordinate is therefore affine in that coordinate. Its transcendence ensures that the
resulting parametrization gives the whole line, not merely a subset of it.
-/

namespace Erdos1083.RadialIdeals

open MvPolynomial BezoutCut

variable {k : Type*} [Field k]
local notation "Pols" => MvPolynomial (Fin 3) k

/-- If all three coordinates were algebraic, so would be every polynomial in them. -/
private theorem exists_transcendental_coord (I : Ideal Pols) (hdim : Affine.dim k I = 1) :
    ∃ i : Fin 3, Transcendental k (Ideal.Quotient.mk I (X i)) := by
  classical
  by_contra h
  let q := Ideal.Quotient.mkₐ k I
  have hX (i : Fin 3) : IsAlgebraic k (q (X i)) := by
    by_contra hi
    exact h ⟨i, hi⟩
  have halg : Algebra.IsAlgebraic k (Pols ⧸ I) := by
    constructor
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I y
    change IsAlgebraic k (q p)
    induction p using MvPolynomial.induction_on with
    | C c => exact isAlgebraic_algebraMap c
    | add p r hp hr => rw [map_add]; exact hp.add hr
    | mul_X p j hp => rw [map_mul]; exact hp.mul (hX j)
  simp [Affine.dim, trdeg_eq_zero_iff.mpr halg] at hdim

/-- Extract the affine coordinate relations in the quotient itself. -/
private theorem exists_affine_coordinates (I : Ideal Pols) [I.IsPrime]
    (hdim : Affine.dim k I = 1) (h1 : hilb I 1 ≤ 2) :
    ∃ i : Fin 3, Transcendental k (Ideal.Quotient.mk I (X i)) ∧
      ∃ origin dir : Fin 3 → k, dir ≠ 0 ∧ ∀ j,
        origin j • (1 : Pols ⧸ I) + dir j • Ideal.Quotient.mk I (X i) = Ideal.Quotient.mk I (X j) := by
  classical
  let q := Ideal.Quotient.mkₐ k I
  let z (j : Fin 3) := q (X j)
  obtain ⟨i, hi⟩ := exists_transcendental_coord I hdim
  have hnc (c : k) : c • (1 : Pols ⧸ I) ≠ z i := by
    intro h
    apply hi
    change IsAlgebraic k (z i)
    rw [← h]
    exact isAlgebraic_one.smul c
  have hli : LinearIndependent k ![z i, (1 : Pols ⧸ I)] :=
    linearIndependent_fin2.mpr ⟨one_ne_zero, hnc⟩
  have hX (j : Fin 3) : z j ∈ slice I 1 :=
    ⟨X j, (mem_restrictTotalDegree _ _ _).mpr (by simp), rfl⟩
  have hunit : (1 : Pols ⧸ I) ∈ slice I 1 :=
    ⟨1, (mem_restrictTotalDegree _ _ _).mpr (by simp), map_one q⟩
  have hspan : Submodule.span k {z i, (1 : Pols ⧸ I)} = slice I 1 := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.pair_subset (hX i) hunit))
    rw [← Matrix.range_cons_cons_empty (z i) (1 : Pols ⧸ I) ![], finrank_span_eq_card hli,
      Fintype.card_fin]
    exact h1
  have hrel (j : Fin 3) := Submodule.mem_span_pair.mp (hspan.symm ▸ hX j)
  choose dir origin hcoord using hrel
  refine ⟨i, hi, origin, dir, ?_, fun j => (add_comm ..).trans (hcoord j)⟩
  intro h
  apply hnc (origin i)
  simpa only [h, Pi.zero_apply, zero_smul, zero_add] using hcoord i

/-- A one-dimensional prime with degree-one slice of dimension at most two has as its
`k`-points exactly the indicated affine line. This works over an arbitrary field. -/
theorem line_of_hilb_one_le_two (I : Ideal Pols) [I.IsPrime] (hdim : Affine.dim k I = 1)
    (h1 : hilb I 1 ≤ 2) :
    ∃ origin dir : Fin 3 → k, dir ≠ 0 ∧ ∀ x,
      (I ≤ RingHom.ker (aeval x)) ↔ ∃ t : k, origin + t • dir = x := by
  obtain ⟨i, hi, origin, dir, hdir, hcoord⟩ := exists_affine_coordinates I hdim h1
  refine ⟨origin, dir, hdir, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    let E := Ideal.Quotient.liftₐ I (aeval x) (fun _ hp => hx hp)
    have hE (j : Fin 3) : E (Ideal.Quotient.mk I (X j)) = x j := by
      change aeval x (X j) = x j
      simp
    refine ⟨x i, funext fun j => ?_⟩
    simpa only [map_add, map_smul, map_one, hE, smul_eq_mul, mul_one, Pi.add_apply,
      Pi.smul_apply, mul_comm] using congrArg E (hcoord j)
  · rintro ⟨t, rfl⟩
    let L : Pols →ₐ[k] Polynomial k :=
      aeval fun j => origin j • (1 : Polynomial k) + dir j • Polynomial.X
    let e := Polynomial.aeval (R := k) (Ideal.Quotient.mk I (X i))
    have hcomp : e.comp L = Ideal.Quotient.mkₐ k I := by
      ext j
      simpa only [e, L, AlgHom.comp_apply, aeval_X, map_add, map_smul, map_one,
        Polynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk] using hcoord j
    have hL (p : Pols) (hp : p ∈ I) : L p = 0 := by
      apply (transcendental_iff_injective.mp hi)
      rw [map_zero]
      change (e.comp L) p = 0
      rw [hcomp]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
    have ht : (Polynomial.aeval (R := k) t).comp L = aeval (origin + t • dir) := by
      ext j
      simp [L, mul_comm]
    intro p hp
    change aeval _ p = 0
    rw [← ht, AlgHom.comp_apply, hL p hp, map_zero]

/-- A degree-one Hilbert witness for a prime curve gives an exact affine line. -/
theorem line_of_degree_one (I : Ideal Pols) [I.IsPrime] (hdim : Affine.dim k I = 1)
    (hdeg : Affine.HasDegree I 1) :
    ∃ origin dir : Fin 3 → k, dir ≠ 0 ∧ ∀ x,
      (I ≤ RingHom.ker (aeval x)) ↔ ∃ t : k, origin + t • dir = x :=
  line_of_hilb_one_le_two I hdim (by simpa [hdim] using hdeg.upper 1)

/-- Either the degree certificate or just its linear Hilbert bound suffices. -/
theorem line_of_degree_one_or_hilb_le (I : Ideal Pols) [I.IsPrime] (hdim : Affine.dim k I = 1)
    (h : Affine.HasDegree I 1 ∨ ∀ n, hilb I n ≤ n + 1) :
    ∃ origin dir : Fin 3 → k, dir ≠ 0 ∧ ∀ x,
      (I ≤ RingHom.ker (aeval x)) ↔ ∃ t : k, origin + t • dir = x :=
  h.elim (line_of_degree_one I hdim) (fun hle => line_of_hilb_one_le_two I hdim (hle 1))

end Erdos1083.RadialIdeals

#print axioms Erdos1083.RadialIdeals.line_of_hilb_one_le_two
#print axioms Erdos1083.RadialIdeals.line_of_degree_one
#print axioms Erdos1083.RadialIdeals.line_of_degree_one_or_hilb_le
