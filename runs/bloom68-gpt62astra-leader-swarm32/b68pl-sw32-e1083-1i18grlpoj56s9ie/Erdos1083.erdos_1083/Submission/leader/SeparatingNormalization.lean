import Submission.ApexLines
import Submission.SimultaneousNormalization

/-!
# Simultaneous normalization separating finite apex sets

Add generic lines in all forbidden difference directions before normalizing.
-/

noncomputable section
namespace Erdos1083.PencilDegree

open Erdos1083.NormField IntermediateField

universe u
variable {K : Type u} [Field K] [Infinite K] {J N : Type*} {F : J → Type u}
    [∀ j, Field (F j)] [∀ j, Algebra K (F j)] {d : ℕ}

/-- A common finite normalization row for `J` curves, avoiding `N` given
orthogonalities. -/
theorem exists_projection_avoiding [Finite J] [Nonempty J] [Finite N]
    (x : ∀ j, Fin d → F j) (hx : ∀ j, base K (x j) = ⊤)
    (hdim : ∀ j, Algebra.trdeg K (F j) = 1)
    (v : N → Fin d → K) (hv : ∀ l, v l ≠ 0) :
    ∃ c : Fin 1 → Fin d → K,
      (∀ j, FiniteProjection c (x j)) ∧ ∀ l, ∑ i, c 0 i * v l i ≠ 0 := by
  obtain ⟨r, -, c, h⟩ := exists_simultaneous (K := K) (joinedTuples K F x v)
    (joined_gen K F x v hx hv) (fun j k ↦ (joined_dim K F hdim j).trans (joined_dim K F hdim k).symm)
  have hr := (h (.inl (Classical.arbitrary J))).basis.lift_cardinalMk_eq_trdeg
  rw [joined_dim K F hdim] at hr
  have hr1 : r = 1 := by simpa using congrArg Cardinal.toNat hr
  subst r
  refine ⟨c,fun j ↦ h (.inl j),?_⟩
  intro l hzero
  apply (h (.inr l)).basis.1.transcendental 0
  change IsAlgebraic K (∑ i, c 0 i • lineTuple (v l) i)
  rw [linear_lineTuple, hzero, zero_smul]
  exact isAlgebraic_zero

/-- One degree-preserving normalization on all curves, injective on any
prescribed finite set of apices. -/
theorem exists_projection_separating [Finite J] [Nonempty J]
    (x : ∀ j, Fin d → F j) (hx : ∀ j, base K (x j) = ⊤)
    (hdim : ∀ j, Algebra.trdeg K (F j) = 1) (A : Finset (Fin d → K)) :
    ∃ c : Fin 1 → Fin d → K,
      (∀ j, FiniteProjection c (x j)) ∧ Set.InjOn (fun a : Fin d → K ↦ linParam c a 0) (↑A) := by
  classical
  let N := {q : A × A // q.1 ≠ q.2}
  let v (l : N) := l.1.1.val - l.1.2.val
  have hv (l : N) : v l ≠ 0 := sub_ne_zero.mpr (fun he ↦ l.2 (Subtype.ext he))
  obtain ⟨c,hc,hn⟩ := exists_projection_avoiding x hx hdim v hv
  refine ⟨c,hc,?_⟩
  intro a ha b hb he
  by_contra hab
  let l : N := ⟨(⟨a,ha⟩,⟨b,hb⟩),fun h ↦ hab (congrArg Subtype.val h)⟩
  apply hn l
  change (∑ i, c 0 i * (a i - b i)) = 0
  change ∑ i, c 0 i * a i = ∑ i, c 0 i * b i at he
  simpa only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using he

end Erdos1083.PencilDegree

namespace Erdos1083.PencilDegree

open Erdos1083.NormField IntermediateField

universe u
variable {K : Type u} [Field K] [Infinite K] {J : Type*} {F : J → Type u}
    [∀ j, Field (F j)] [∀ j, Algebra K (F j)] {d : ℕ}

private def rowHom {E : Type*} [AddCommMonoid E] [Module K E] (x : Fin d → E) :
    (Fin d → K) →ₗ[K] E where
  toFun c := ∑ i, c i • x i
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, smul_smul]

omit [Infinite K] in
private theorem rowHom_single {E : Type*} [AddCommMonoid E] [Module K E] (x : Fin d → E) (i : Fin d) :
    rowHom x (Pi.single i (1:K)) = x i := by simp [rowHom, Pi.single_apply, ite_smul]

/-- Simultaneous relative primitive-element theorem for tuples of generators:
ONE constant-field linear form is primitive on every member of a finite list.
Indeed every proper intermediate field excludes a proper linear subspace of
its candidate coefficient rows, and there are only finitely many. -/
theorem exists_common_primitive_row_avoiding [Finite J] (B : ∀ j, IntermediateField K (F j))
    [∀ j, FiniteDimensional (B j) (F j)] [∀ j, Algebra.IsSeparable (B j) (F j)]
    (x : ∀ j, Fin d → F j) (hx : ∀ j, base K (x j) = ⊤)
    (W : Finset (Submodule K (Fin d → K))) (hW : ∀ m ∈ W, m ≠ ⊤) :
    ∃ t : Fin d → K, (∀ j, (B j)⟮∑ i, t i • x j i⟯ = ⊤) ∧ ∀ m ∈ W, t ∉ m := by
  classical
  let H := Σ j, {p : IntermediateField (B j) (F j) // p ≠ ⊤}
  have fF : ∀ j, Finite (IntermediateField (B j) (F j)) :=
    fun j ↦ Field.finite_intermediateField_of_exists_primitive_element _ _
      (Field.exists_primitive_element (B j) (F j))
  let cut (q : H) : Submodule K (Fin d → K) :=
    (q.2.val.restrictScalars K).toSubalgebra.toSubmodule.comap (rowHom (x q.1))
  have proper (q : H) : cut q ≠ ⊤ := by
    intro ht
    have hle : base K (x q.1) ≤ q.2.val.restrictScalars K := by
      apply adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      have hv : Pi.single i (1:K) ∈ cut q := ht ▸ Submodule.mem_top
      exact (rowHom_single (K := K) (x q.1) i) ▸ hv
    rw [hx] at hle
    exact q.2.property (restrictScalars_eq_top_iff.mp (top_unique hle))
  let bad : H ⊕ W → Submodule K (Fin d → K) := Sum.elim cut Subtype.val
  have hn : (⋃ q, (bad q : Set (Fin d → K))) ≠ Set.univ := by
    intro hc
    obtain ⟨q,hq⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hc
    cases q with
    | inl l => exact proper l hq
    | inr m => exact hW m m.2 hq
  obtain ⟨t, ht⟩ := not_forall.mp (mt Set.eq_univ_of_forall hn)
  refine ⟨t, fun j ↦ ?_,fun m hm htm ↦ ht (Set.mem_iUnion.mpr ⟨.inr ⟨m,hm⟩,htm⟩)⟩
  by_contra ha
  let p := (B j)⟮∑ i, t i • x j i⟯
  apply ht
  apply Set.mem_iUnion.mpr
  exact ⟨.inl ⟨j,⟨p,ha⟩⟩,mem_adjoin_simple_self (B j) (∑ i, t i • x j i)⟩

/-- Apply one row to an actual (possibly field-extended) coordinate tuple. -/
def rowCoord {E : Type*} [Field E] [Algebra K E] (c : Fin 3 → K) (x : Fin 3 → E) : E :=
  ∑ i, c i • x i

omit [Infinite K] in
theorem base_one_eq {E : Type*} [Field E] [Algebra K E] (y : Fin 1 → E) :
    base K y = K⟮y 0⟯ := by
  apply congrArg (adjoin K)
  exact Set.range_eq_singleton (fun i ↦ congrArg y (Subsingleton.elim i 0))

/-- One GL₃(k) matrix adapted to all the given curves and apices.  Its
first row computes the degree of each curve (finite projection); its second
row generates the function field of each over that first row. -/
theorem exists_joint_frame [CharZero K] [Finite J] [Nonempty J]
    (x : ∀ j, Fin 3 → F j) (hx : ∀ j, base K (x j) = ⊤)
    (hdim : ∀ j, Algebra.trdeg K (F j) = 1) (A : Finset (Fin 3 → K)) :
    ∃ M : Matrix (Fin 3) (Fin 3) K, IsUnit M ∧
      Set.InjOn (fun a : Fin 3 → K ↦ rowCoord (M 0) a) ↑A ∧
      ∀ j, FiniteProjection (fun _ : Fin 1 ↦ M 0) (x j) ∧
        K⟮rowCoord (M 0) (x j),rowCoord (M 1) (x j)⟯ = ⊤ := by
  classical
  obtain ⟨c,hc,hsep⟩ := exists_projection_separating x hx hdim A
  let B (j : J) := base K (linParam c (x j))
  have hfin : ∀ j, FiniteDimensional (B j) (F j) := fun j ↦ (hc j).finite
  have hchar : ∀ j, CharZero (B j) := fun j ↦ charZero_of_injective_algebraMap
    ((algebraMap K (B j)).injective)
  have hsepar : ∀ j, Algebra.IsSeparable (B j) (F j) := fun j ↦ inferInstance
  have hn : c 0 ≠ 0 := by
    intro h0
    let j := Classical.arbitrary J
    apply (hc j).basis.1.transcendental 0
    change IsAlgebraic K (∑ i, c 0 i • x j i)
    simpa [h0] using (isAlgebraic_zero (R := K) (A := F j))
  let V : Submodule K (Fin 3 → K) := K ∙ (c 0)
  have hV : V ≠ ⊤ := by
    have hr : Module.finrank K V = 1 := finrank_span_singleton hn
    intro htop
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hr
    omega
  obtain ⟨t,ht,hout⟩ := exists_common_primitive_row_avoiding B x hx {V} (by simpa using hV)
  have htc (r : K) : r • c 0 ≠ t := fun he ↦ hout V (Finset.mem_singleton_self V)
      (Submodule.mem_span_singleton.mpr ⟨r,he⟩)
  have hpair : LinearIndependent K ![t,c 0] := linearIndependent_fin2.mpr ⟨hn,htc⟩
  obtain ⟨u,hu⟩ := exists_linearIndependent_cons_of_lt_finrank hpair (by simp)
  let M : Matrix (Fin 3) (Fin 3) K := (Fin.cons u ![t,c 0] : Fin 3 → Fin 3 → K) ∘ Fin.rev
  have hM : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.mp (hu.comp Fin.rev Fin.rev_injective)
  have hc0 : (fun _ : Fin 1 ↦ M 0) = c := funext (fun i ↦ congrArg c (Subsingleton.elim 0 i))
  refine ⟨M,hM,hsep,fun j ↦ ⟨hc0 ▸ hc j,?_⟩⟩
  change K⟮linParam c (x j) 0, ∑ i,t i • x j i⟯ = ⊤
  rw [← adjoin_simple_adjoin_simple, restrictScalars_eq_top_iff,
    ← base_one_eq (linParam c (x j))]
  exact ht j

end Erdos1083.PencilDegree
