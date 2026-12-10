import Submission.WebTaylor104
import Submission.SlotRealization19

/-!
# Excluding a differential three-curve web on a generic unit section

`all_at` is the Taylor conclusion on the actual unary fields `k(zᵢ)(wᵢ,aᵢ)`.
Its two residue embeddings are quantified independently. The residue parameter and
its unit-speed derivation are constructed here, not required from the caller.
`no_web_of_section` combines this law with the generic-section obstruction. The
center may be given only in the section overfield, not in the source field.
-/

namespace Erdos104.NoWeb

open IntermediateField Polynomial SlotRealization19

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

private lemma exists_derivation_one {Ω : Type*} [Field Ω] [CharZero Ω] [Algebra k Ω]
    {t : Ω} (ht : Transcendental k t) : ∃ D : Derivation k Ω Ω, D t = 1 := by
  have h : AlgebraicIndependent k (fun _ : Unit ↦ t) :=
    (algebraicIndependent_singleton_iff ()).2 ht
  obtain ⟨D, hD⟩ := h.exists_derivation (fun _ ↦ 1)
  exact ⟨D, hD ()⟩

private lemma sum_three_ordered {M : Type*} [AddCommMonoid M] (g : Fin 3 → M)
    (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∑ x, g x = g i + g j + g l := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases l <;> first | contradiction | ac_rfl

/-- The all-embeddings-at-`X` law for the three canonical unary fields. All differential
and circle hypotheses are in the original source. No input on residue lifts is needed. -/
theorem all_at [IsAlgClosed k] {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    {u v : E} (z w a : Fin 3 → E)
    (hpair : ∀ i j, i ≠ j → AlgebraicIndependent k ![z i, z j])
    (hsurf : ∀ i j, i ≠ j → Algebra.IsAlgebraic k⟮z i, z j⟯ E)
    (hunit : ∀ i, (z i - u) * (w i - v) = 1)
    (hw : ∀ i, IsAlgebraic k⟮z i⟯ (w i)) (halg : ∀ i, IsAlgebraic k⟮z i⟯ (a i))
    (ha : ∀ i, a i ≠ 0) (hrel : ∀ D : Derivation k E E, ∑ i, a i * D (z i) = 0) :
    ∀ (i j : Fin 3), i ≠ j →
      ∀ (e : slotField k (z i) (w i) (a i) →ₐ[k] Ω) (f : slotField k (z j) (w j) (a j) →ₐ[k] Ω),
      e (slotZ k (z i) (w i) (a i)) = algebraMap (RatFunc k) Ω RatFunc.X →
      f (slotZ k (z j) (w j) (a j)) = algebraMap (RatFunc k) Ω RatFunc.X →
      e (slotW k (z i) (w i) (a i)) ≠ f (slotW k (z j) (w j) (a j)) →
      e (slotA k (z i) (w i) (a i)) + f (slotA k (z j) (w j) (a j)) = 0 := by
  have ht : Transcendental k (algebraMap (RatFunc k) Ω RatFunc.X) :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc k) Ω).injective).2 RatFunc.transcendental_X
  obtain ⟨D, hD⟩ := exists_derivation_one ht
  have hne (i j : Fin 3) (h : i ≠ j) : z i ≠ z j :=
    (hpair i j h).injective.ne (a₁ := (0 : Fin 2)) (a₂ := 1) (by decide)
  intro i j hij e f he hf hneW
  obtain ⟨l, hil, hjl⟩ : ∃ l : Fin 3, i ≠ l ∧ j ≠ l := by
    revert hij; fin_cases i <;> fin_cases j <;> decide
  let ei := slotInclusion (k := k) (z i) (w i) (a i)
  let ej := slotInclusion (k := k) (z j) (w j) (a j)
  have := slotField_isAlgebraic (hw i) (halg i)
  have := slotField_isAlgebraic (hw j) (halg j)
  have := slotPair_isAlgebraic (w i) (a i) (w j) (a j) (hsurf i j hij)
  exact WebTaylor.oppositeSlope ei ej (slotZ ..) (slotW ..) (slotA ..)
    (slotZ ..) (slotW ..) (slotA ..) (hpair i j hij) (z l) (w l) (a l) u v (hw l)
    (fun h ↦ ha i (congrArg ei h)) (fun h ↦ ha j (congrArg ej h)) (ha l)
    (hne i j hij) (hne i l hil) (hne j l hjl) (hunit i) (hunit j) (hunit l)
    (fun d ↦ (sum_three_ordered (fun r ↦ a r * d (z r)) i j l hij hil hjl).symm.trans (hrel d))
    e f ht D hD he hf hneW

/-- A split unit circle through three distinct source points has a source center,
 even when the equations were initially witnessed only in an overfield. -/
theorem exists_source_center {L : Type*} [Field L] [Algebra k L] (φ : E →ₐ[k] L)
    {U V : L} {z w : Fin 3 → E} (hinj : Function.Injective z)
    (hunit : ∀ i, (φ (z i) - U) * (φ (w i) - V) = 1) :
    ∃ u v : E, φ u = U ∧ φ v = V := by
  have hq (i j : Fin 3) (hij : i ≠ j) :
      φ ((z i - z j) / (w j - w i)) = (φ (z i) - U) * (φ (z j) - U) := by
    have h : (φ (z i) - U) * (φ (z j) - U) * (φ (w j) - φ (w i)) = φ (z i) - φ (z j) := by
      linear_combination (φ (z i) - U) * hunit j - (φ (z j) - U) * hunit i
    have hn := right_ne_zero_of_mul (h.trans_ne (sub_ne_zero.mpr (φ.injective.ne (hinj.ne hij))))
    rw [map_div₀, map_sub, map_sub, div_eq_iff hn]; exact h.symm
  let t := ((z 0 - z 1) / (w 1 - w 0) - (z 0 - z 2) / (w 2 - w 0)) / (z 1 - z 2)
  have h12 : φ (z 1) - φ (z 2) ≠ 0 := sub_ne_zero.mpr (φ.injective.ne (hinj.ne (by decide)))
  have ht : φ t = φ (z 0) - U := by
    dsimp only [t]
    rw [map_div₀, map_sub, map_sub, hq 0 1 (by decide), hq 0 2 (by decide),
      div_eq_iff h12, ← mul_sub,
      sub_sub_sub_cancel_right]
  have hV : φ (w 0) - V = (φ (z 0) - U)⁻¹ := eq_inv_of_mul_eq_one_right (hunit 0)
  exact ⟨z 0 - t, w 0 - t⁻¹, by rw [map_sub, ht, sub_sub_cancel],
    by rw [map_sub, map_inv₀, ht, ← hV, sub_sub_cancel]⟩

/-- An algebraic surface satisfying the three proper generic section equations cannot
carry a separated three-term differential relation with nonzero algebraic unary slopes.
The supports determine ordinate algebraicity; the generic center determines pairwise
independence. The `SectionCert`s live in the section field and need not descend to `E`. -/
theorem no_web_of_section [IsAlgClosed k] [CharZero k]
    {K L : Type*} [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] [Normal K L] [IsAlgClosed L] [CharZero K] [CharZero L]
    (φ : E →ₐ[k] L) {u v : K}
    (hgen : AlgebraicIndependent k ![algebraMap K L u, algebraMap K L v])
    (z w a : Fin 3 → E) (hinj : Function.Injective z)
    (hunit : ∀ i, (φ (z i) - algebraMap K L u) * (φ (w i) - algebraMap K L v) = 1)
    (Γ : Fin 3 → k[X][X]) (hir : ∀ i, Irreducible (Γ i)) (hd : ∀ i, (Γ i).natDegree ≠ 0)
    (hroot : ∀ i, (Γ i).eval₂ (aeval (z i)).toRingHom (w i) = 0)
    (Q : ∀ i, SectionJoin19.SectionCert u v (Γ i) L)
    (hsurf : ∀ i j, i ≠ j → Algebra.IsAlgebraic k⟮z i, z j⟯ E)
    (halg : ∀ i, IsAlgebraic k⟮z i⟯ (a i)) (ha : ∀ i, a i ≠ 0) :
    ¬ ∀ D : Derivation k E E, ∑ i, a i * D (z i) = 0 := by
  intro hrel
  obtain ⟨u₀, v₀, hu, hv⟩ := exists_source_center φ hinj hunit
  have hU (i : Fin 3) : (z i - u₀) * (w i - v₀) = 1 := by
    apply (show Function.Injective φ from φ.injective)
    simpa only [map_mul, map_sub, map_one, hu, hv] using hunit i
  have hgen₀ : AlgebraicIndependent k ![u₀, v₀] := by
    apply (φ.algebraicIndependent_iff φ.injective).mp
    convert hgen using 1
    ext i; fin_cases i
    · exact hu
    · exact hv
  have hw i := SectionTrace19.ordinate_algebraic (hir i) (hd i) (hroot i)
  have hrev (i : Fin 3) : (u₀ - z i) * (v₀ - w i) = 1 := by
    rw [← neg_sub (z i), ← neg_sub (w i), neg_mul_neg]; exact hU i
  have hpair i j hij := SectionTrace19.independent_section_pair hgen₀ (hinj.ne hij)
    (hw i) (hw j) (hrev i) (hrev j)
  have hz (i : Fin 3) : Transcendental k (z i) := by
    obtain ⟨j, hj⟩ := exists_ne i
    exact (hpair i j hj.symm).transcendental (0 : Fin 2)
  let Ω := AlgebraicClosure (RatFunc k)
  exact not_all_at_of_section (Ω := Ω) φ hgen z w a hz hinj hunit Γ hir hd hroot Q halg ha hrel
    (all_at (Ω := Ω) z w a hpair hsurf hU hw halg ha hrel)

end Erdos104.NoWeb
