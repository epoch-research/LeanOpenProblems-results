import FormalConjecturesUtil

/-! Finite admissible configurations of every cardinality, obtained from a parabola. -/

namespace Erdos101

open EuclideanGeometry

noncomputable def parabolaPoint (t : ℝ) : ℝ² := WithLp.toLp 2 ![t, t ^ 2]

lemma parabolaPoint_injective : Function.Injective parabolaPoint := by
  intro s t h
  have := congrArg (fun p : ℝ² => p 0) h
  simpa [parabolaPoint] using this

lemma parabolaPoint_mem_line {s t u : ℝ}
    (h : parabolaPoint u ∈ affineSpan ℝ ({parabolaPoint s, parabolaPoint t} : Set ℝ²)) :
    u = s ∨ u = t := by
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  have hx := congrArg (fun p : ℝ² => p 0) hr
  have hy := congrArg (fun p : ℝ² => p 1) hr
  simp [AffineMap.lineMap_apply, parabolaPoint, vsub_eq_sub, vadd_eq_add,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] at hx hy
  have hmul := congrArg (fun x : ℝ => x * (t + s)) hx
  have heq : (u - s) * (u - t) = 0 := by nlinarith [hmul]
  rcases mul_eq_zero.mp heq with hs | ht
  · exact Or.inl (sub_eq_zero.mp hs)
  · exact Or.inr (sub_eq_zero.mp ht)

lemma parabola_nonCollinearFor_five : NonCollinearFor 5 (Set.range parabolaPoint) := by
  intro A hA hfin hcard hcol
  obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ :=
    (Set.two_lt_ncard_iff hfin).mp (by omega)
  obtain ⟨s, rfl⟩ := hA hp
  obtain ⟨t, rfl⟩ := hA hq
  obtain ⟨u, rfl⟩ := hA hr
  rcases parabolaPoint_mem_line (hcol.mem_affineSpan_of_mem_of_ne hp hq hr hpq)
    with hus | hut
  · exact hpr (congrArg parabolaPoint hus.symm)
  · exact hqr (congrArg parabolaPoint hut.symm)

lemma exists_admissible (n : ℕ) :
    ∃ S : Set ℝ², S.ncard = n ∧ S.Finite ∧ NonCollinearFor 5 S := by
  let f : Fin n → ℝ² := fun i => parabolaPoint (i : ℝ)
  have hf : Function.Injective f := by
    intro i j hij
    have h := parabolaPoint_injective hij
    exact Fin.ext (Nat.cast_injective h)
  refine ⟨Set.range f, ?_, Set.finite_range _, ?_⟩
  · simpa using Set.ncard_range_of_injective hf
  · apply NonCollinearFor.subset (S := Set.range f) (T := Set.range parabolaPoint)
      _ parabola_nonCollinearFor_five
    rintro p ⟨i, rfl⟩
    exact ⟨(i : ℝ), rfl⟩

end Erdos101
