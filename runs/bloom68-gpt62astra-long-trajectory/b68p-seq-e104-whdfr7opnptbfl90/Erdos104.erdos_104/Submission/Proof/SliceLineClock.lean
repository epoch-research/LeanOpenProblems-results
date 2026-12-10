import Submission.Proof.SliceLineField
import Submission.Proof.SliceLineUnique

/-! # Recovering the clock from a moving seed parameter

The seeds always generate over `K(T)`. If the original tangent moves even
one member of the seed field, they generate over `K` alone: the affine line
for a moving parameter can be solved for `T`.
-/
namespace Audit104.SliceLine.LineSlice
noncomputable section
open IntermediateField Audit104.LocalDeriv
variable {k E K : Type*} [Field k] [Field E] [Field K] [Algebra k E] [Algebra k K] {b : ℕ}
  {s : Fin b → E} {j : E →ₐ[k] K} {D : Derivation k E E} (S : LineSlice s j D)

theorem moving_parameter [CharZero k] (hm : ∃ a : SeedField k s, D (a : E) ≠ 0) :
    ∃ i : Fin S.d, D (s (S.param i)) ≠ 0 := by
  obtain ⟨a,ha⟩ := hm
  by_contra! h
  have := Algebra.charZero_of_charZero k (SeedField k s)
  exact ha (stationary_of_parameters _ S.basis (SeedField k s).val j D h a)

theorem seed_affine (i : Fin S.d) : S.seed (S.param i) =
    algebraMap K S.field (j (s (S.param i))) + algebraMap K S.field (j (D (s (S.param i)))) * clock K S.field := by
  rw [S.seed_line]; simp only [lineValue,map_add,map_mul]; rfl

/-- Explicit rational recovery; the denominator is a nonzero constant. -/
theorem clock_eq (i : Fin S.d) (hi : D (s (S.param i)) ≠ 0) : clock K S.field =
    (S.seed (S.param i) - algebraMap K S.field (j (s (S.param i)))) /
      algebraMap K S.field (j (D (s (S.param i)))) := by
  rw [S.seed_affine]; field_simp [(map_ne_zero_iff _ (algebraMap K S.field).injective).mpr
    ((map_ne_zero_iff j j.injective).mpr hi)]; ring

/-- If a rational readout moves, the seed tuple itself generates the entire
one-variable field over the constants (without adjoining `T` separately). -/
theorem generate_constants [CharZero k] (hm : ∃ a : SeedField k s, D (a : E) ≠ 0) :
    adjoin K (Set.range S.seed) = ⊤ := by
  let A := adjoin K (Set.range S.seed)
  obtain ⟨i,hi⟩ := S.moving_parameter hm
  have ht : clock K S.field ∈ A := by
    rw [S.clock_eq i hi]
    exact A.div_mem (A.sub_mem (subset_adjoin K _ ⟨_,rfl⟩) (A.algebraMap_mem _)) (A.algebraMap_mem _)
  have hr (r : RatFunc K) : algebraMap (RatFunc K) S.field r ∈ A := by
    have h : r ∈ adjoin K {RatFunc.X} := by rw [RatFunc.adjoin_X]; trivial
    induction h using adjoin_induction with
    | mem x hx => obtain rfl := Set.mem_singleton_iff.mp hx; exact ht
    | algebraMap x => exact A.algebraMap_mem x
    | add x y _ _ hx hy => rw [map_add]; exact A.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact A.mul_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact A.inv_mem hx
  apply top_unique; intro y hyTop; clear hyTop
  have hy : y ∈ adjoin (RatFunc K) (Set.range S.seed) := by rw [S.generate]; trivial
  induction hy using adjoin_induction with
  | mem x hx => exact subset_adjoin K _ hx
  | algebraMap x => exact hr x
  | add x y _ _ hx hy => exact A.add_mem hx hy
  | mul x y _ _ hx hy => exact A.mul_mem hx hy
  | inv x _ hx => exact A.inv_mem hx

end
end Audit104.SliceLine.LineSlice
