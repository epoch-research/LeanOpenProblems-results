import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Avoidance of bounded-degree relations over a finite field

`GenericUpTo F D x` says that no nonzero polynomial over `F` of total degree at most `D`
vanishes at `x`. The extension field need not be algebraically closed, nor need it be
infinite. The same natural number `genericBound F ι D` is used for a box with coordinate
type `ι` and for the exceptional values of a newly adjoined coordinate when `ι = Option σ`.
-/

namespace Erdos571

open MvPolynomial

/-- Bounded-degree algebraic independence over `F`. The index and extension field are inferred
from `x`; `F` and `D` are explicit. -/
def GenericUpTo (F : Type*) [Field F] {σ K : Type*} [Field K] [Algebra F K]
    (D : ℕ) (x : σ → K) : Prop :=
  ∀ p : MvPolynomial σ F, p ≠ 0 → p.totalDegree ≤ D → aeval x p ≠ 0

variable {F σ τ K : Type*} [Field F] [Field K] [Algebra F K] {D : ℕ} {x : σ → K}

/-- Decreasing the degree bound preserves genericity. -/
theorem GenericUpTo.mono (hx : GenericUpTo F D x) {d : ℕ} (hd : d ≤ D) :
    GenericUpTo F d x := fun p hp hdeg ↦ hx p hp (hdeg.trans hd)

/-- Restrict or reindex the coordinates by an injection (in particular, by an equivalence). -/
theorem GenericUpTo.comp_injective (hx : GenericUpTo F D x) (e : τ → σ)
    (he : Function.Injective e) : GenericUpTo F D (x ∘ e) := by
  intro p hp hd
  rw [← aeval_rename]
  exact hx _ (by simpa only [map_zero] using (rename_injective (R := F) e he).ne hp)
    ((totalDegree_rename_le e p).trans hd)

section FiniteBase

variable (F σ) [Finite F] [Finite σ] (D)

/-- The finite list of all nonzero bounded-degree relations in these variables. -/
noncomputable def boundedRelations : Finset (MvPolynomial σ F) :=
  letI : Finite (restrictTotalDegree σ F D) := Module.finite_of_finite F
  ((Set.toFinite (restrictTotalDegree σ F D : Set (MvPolynomial σ F))).subset
    (t := {p : MvPolynomial σ F | p ≠ 0 ∧ p.totalDegree ≤ D})
    (fun p hp ↦ (mem_restrictTotalDegree σ D p).mpr hp.2)).toFinset

@[simp] theorem mem_boundedRelations (p : MvPolynomial σ F) :
    p ∈ boundedRelations F σ D ↔ p ≠ 0 ∧ p.totalDegree ≤ D :=
  Set.Finite.mem_toFinset _

/-- A uniform natural-number bound, involving only the finite base field, variables, and degree. -/
noncomputable def genericBound : ℕ := (boundedRelations F σ D).card * D

/-- Package simultaneous nonvanishing as the nonvanishing of a single polynomial. -/
private noncomputable def avoidanceProduct : MvPolynomial σ F := ∏ p ∈ boundedRelations F σ D, p

private theorem avoidanceProduct_ne_zero : avoidanceProduct F σ D ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp ↦ ((mem_boundedRelations F σ D p).mp hp).1

private theorem avoidanceProduct_degree : (avoidanceProduct F σ D).totalDegree ≤ genericBound F σ D := by
  calc
    _ ≤ ∑ p ∈ boundedRelations F σ D, p.totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ _p ∈ boundedRelations F σ D, D := Finset.sum_le_sum fun p hp ↦
      ((mem_boundedRelations F σ D p).mp hp).2
    _ = _ := by simp [genericBound]

private theorem genericUpTo_iff_eval_product (x : σ → K) :
    GenericUpTo F D x ↔ aeval x (avoidanceProduct F σ D) ≠ 0 := by
  classical
  simp only [GenericUpTo, avoidanceProduct, map_prod, Finset.prod_ne_zero_iff, mem_boundedRelations,
    and_imp]

/-- Generic points exist even when each coordinate is restricted to its own large finset. -/
theorem exists_genericUpTo_on_finsets (S : σ → Finset K)
    (hS : ∀ i, genericBound F σ D < (S i).card) :
    ∃ x : σ → K, (∀ i, x i ∈ S i) ∧ GenericUpTo F D x := by
  classical
  let P := avoidanceProduct F σ D
  let Q := MvPolynomial.map (algebraMap F K) P
  have hQ : Q ≠ 0 := by
    simpa only [Q, map_zero] using
      (MvPolynomial.map_injective _ (algebraMap F K).injective).ne (avoidanceProduct_ne_zero F σ D)
  have hdeg : Q.totalDegree ≤ P.totalDegree := Finset.sup_mono (support_map_subset _ P)
  have h : ∃ x : σ → K, (∀ i, x i ∈ S i) ∧ eval x Q ≠ 0 := by
    by_contra! h
    exact hQ <| eq_zero_of_eval_zero_at_prod_finset Q S (fun i ↦
      ((degreeOf_le_totalDegree Q i).trans (hdeg.trans (avoidanceProduct_degree F σ D))).trans_lt
        (hS i)) h
  obtain ⟨x, hx, hne⟩ := h
  refine ⟨x, hx, (genericUpTo_iff_eval_product F σ D x).mpr ?_⟩
  simpa only [Q, P, eval_map, ← aeval_def] using hne

/-- In particular, over any finite extension field with more than `genericBound F σ D`
elements there exists a tuple avoiding all the bounded-degree relations. -/
theorem exists_genericUpTo_of_lt_card [Finite K] (h : genericBound F σ D < Nat.card K) :
    ∃ x : σ → K, GenericUpTo F D x := by
  classical
  let _ := Fintype.ofFinite K
  obtain ⟨x, _, hx⟩ := exists_genericUpTo_on_finsets F σ D (fun _ ↦ (Finset.univ : Finset K))
    (fun _ ↦ by simpa only [Finset.card_univ, Nat.card_eq_fintype_card] using h)
  exact ⟨x, hx⟩

end FiniteBase

section Specialization

variable (F)

/-- Evaluate the old coordinates but keep the new coordinate `none` as an indeterminate. -/
private noncomputable def specializeLast (x : σ → K) : MvPolynomial (Option σ) F →ₐ[F] Polynomial K :=
  (Polynomial.mapAlgHom (aeval x)).comp (optionEquivLeft F σ).toAlgHom

private theorem eval_specializeLast (x : σ → K) (w : K) (p : MvPolynomial (Option σ) F) :
    Polynomial.eval w (specializeLast F x p) = aeval (fun o : Option σ ↦ o.elim w x) p := by
  have h : ((Polynomial.aeval w : Polynomial K →ₐ[K] K).restrictScalars F).comp (specializeLast F x) =
      aeval (fun o : Option σ ↦ o.elim w x) := by
    apply MvPolynomial.algHom_ext
    rintro (_ | i) <;> simp [specializeLast]
  exact DFunLike.congr_fun h p

private theorem specializeLast_degree (x : σ → K) (p : MvPolynomial (Option σ) F) :
    (specializeLast F x p).natDegree ≤ p.totalDegree :=
  calc
    _ ≤ (optionEquivLeft F σ p).natDegree := Polynomial.natDegree_map_le
    _ = p.degreeOf none := natDegree_optionEquivLeft F p
    _ ≤ _ := degreeOf_le_totalDegree _ _

private theorem specializeLast_ne_zero (hx : GenericUpTo F D x) (p : MvPolynomial (Option σ) F)
    (hp : p ≠ 0) (hd : p.totalDegree ≤ D) : specializeLast F x p ≠ 0 := by
  obtain ⟨i, hi⟩ := nonempty_support_optionEquivLeft F hp
  have hne := hx _ (Polynomial.mem_support_iff.mp hi)
    ((totalDegree_coeff_optionEquivLeft_le F σ p i).trans hd)
  intro h0
  have h : (specializeLast F x p).coeff i = aeval x ((optionEquivLeft F σ p).coeff i) :=
    Polynomial.coeff_map _ _
  rw [h0, Polynomial.coeff_zero] at h
  exact hne h.symm

end Specialization

section Extension

variable [Finite F] [Finite σ]

/-- The entire exceptional set for adjoining one coordinate is a finset of uniformly bounded
cardinality. This statement is valid for infinite extension fields as well. -/
theorem GenericUpTo.exists_exceptionalFinset (hx : GenericUpTo F D x) :
    ∃ bad : Finset K, bad.card ≤ genericBound F (Option σ) D ∧
      ∀ w, w ∈ bad ↔ ¬ GenericUpTo F D (fun o : Option σ ↦ o.elim w x) := by
  classical
  let P := avoidanceProduct F (Option σ) D
  let r := specializeLast F x P
  have hr : r ≠ 0 := by
    dsimp only [r, P, avoidanceProduct]
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    obtain ⟨hp0, hd⟩ := (mem_boundedRelations F (Option σ) D p).mp hp
    exact specializeLast_ne_zero F hx p hp0 hd
  refine ⟨r.roots.toFinset, ?_, fun w ↦ ?_⟩
  · exact (r.roots.toFinset_card_le.trans (Polynomial.card_roots' r)).trans
      ((specializeLast_degree F x P).trans (avoidanceProduct_degree F (Option σ) D))
  · rw [Multiset.mem_toFinset, Polynomial.mem_roots hr]
    change r.eval w = 0 ↔ _
    rw [genericUpTo_iff_eval_product, not_ne_iff, ← eval_specializeLast]

theorem GenericUpTo.exceptional_finite_ncard_le (hx : GenericUpTo F D x) :
    let bad : Set K := {w | ¬ GenericUpTo F D (fun o : Option σ ↦ o.elim w x)}
    bad.Finite ∧ bad.ncard ≤ genericBound F (Option σ) D := by
  obtain ⟨s, hs, hmem⟩ := hx.exists_exceptionalFinset
  let bad : Set K := {w | ¬ GenericUpTo F D (fun o : Option σ ↦ o.elim w x)}
  have he : bad = (s : Set K) := Set.ext fun w ↦ (hmem w).symm
  change bad.Finite ∧ bad.ncard ≤ _
  rw [he, Set.ncard_coe_finset]
  exact ⟨s.finite_toSet, hs⟩

/-- From any sufficiently large finite set of distinct candidates, one may adjoin a coordinate
preserving genericity with the **same** degree bound. -/
theorem GenericUpTo.exists_mem_option (hx : GenericUpTo F D x) (S : Finset K)
    (hS : genericBound F (Option σ) D < S.card) :
    ∃ w ∈ S, GenericUpTo F D (fun o : Option σ ↦ o.elim w x) := by
  classical
  obtain ⟨bad, hbad, hmem⟩ := hx.exists_exceptionalFinset
  obtain ⟨w, hw, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card (hbad.trans_lt hS)
  exact ⟨w, hw, not_not.mp (fun hn ↦ hnot ((hmem w).mpr hn))⟩

/-- A `Sum`-indexed form of `GenericUpTo.exists_mem_option`. -/
theorem GenericUpTo.exists_mem_sum_unit (hx : GenericUpTo F D x) (S : Finset K)
    (hS : genericBound F (Option σ) D < S.card) :
    ∃ w ∈ S, GenericUpTo F D (Sum.elim x (fun _ : Unit ↦ w)) := by
  obtain ⟨w, hw, hg⟩ := hx.exists_mem_option S hS
  let e : σ ⊕ Unit ≃ Option σ := (Equiv.optionEquivSumPUnit σ).symm
  have he : (fun o : Option σ ↦ o.elim w x) ∘ e = Sum.elim x (fun _ : Unit ↦ w) := by
    funext t; cases t <;> rfl
  exact ⟨w, hw, he ▸ hg.comp_injective e e.injective⟩

/-- When candidates come as distinct `b`-tuples, more than `genericBound F (Option σ) D ^ b`
candidates suffice to find a coordinate of one tuple that can be adjoined. -/
theorem GenericUpTo.exists_coord_of_lt_card (hx : GenericUpTo F D x) {b : ℕ}
    (T : Finset (Fin b → K)) (hT : genericBound F (Option σ) D ^ b < T.card) :
    ∃ v ∈ T, ∃ j : Fin b, GenericUpTo F D (fun o : Option σ ↦ o.elim (v j) x) := by
  classical
  obtain ⟨bad, hbad, hmem⟩ := hx.exists_exceptionalFinset
  by_contra! hall
  have hsub : T ⊆ Fintype.piFinset (fun _ : Fin b ↦ bad) := fun v hv ↦
    Fintype.mem_piFinset.mpr fun j ↦ (hmem (v j)).mpr (hall v hv j)
  exact hT.not_ge <| (Finset.card_le_card hsub).trans <|
    (Fintype.card_piFinset_const bad b).le.trans (Nat.pow_le_pow_left hbad _)

end Extension

end Erdos571
