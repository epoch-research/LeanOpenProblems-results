import Submission.PacketInput104
import Submission.PacketNoGo104

/-!
# Unconditional heavy real curve in clean nine-slot unit-circle packets

The endpoints are functions of just the row or column. For every pair in a dense marked
graph, nine proper and distinct lenses share one unit neighbor, and the nine matched
displacements are distinct. Then there is a slot, on one side, lying on a bounded-degree
real curve on many of the *actual marked pairs*. The degree bound and the density factor
do not depend on the array index.
-/

namespace Erdos104.PacketDichotomy
open Filter Set DenseSampling PacketGerm PacketSelection PacketReal PacketTensor PacketInput
open scoped EuclideanGeometry TensorProduct Erdos104.PacketTensor
noncomputable section

universe u

/-- The abstract packet theorem's row and column embeddings into the witness field
are the actual subtype inclusions for the tensor field of a disjoint pair of subfields. -/
theorem pL_compositum {k L : Type u} [Field k] [Field L] [Algebra k L]
    (F G : IntermediateField k L) (x : F × F) :
    PacketClass.pL k F G ↥(F ⊔ G) L x = ((x.1:L),(x.2:L)) := by
  apply Prod.ext <;> change ((compositumMul F G ((Algebra.TensorProduct.includeLeft : F →ₐ[k] F ⊗[k] G) _)) : L) = _
    <;> simp

theorem rL_compositum {k L : Type u} [Field k] [Field L] [Algebra k L]
    (F G : IntermediateField k L) (y : G × G) :
    PacketClass.rL k F G ↥(F ⊔ G) L y = ((y.1:L),(y.2:L)) := by
  apply Prod.ext <;> change ((compositumMul F G ((Algebra.TensorProduct.includeRight : G →ₐ[k] F ⊗[k] G) _)) : L) = _
    <;> simp

variable {I A B : Type} {U : Ultrafilter I} {N : I → ℕ} {w : I → Finset (A × B)}
  {hN : ∀ᶠ i in U, 0 < N i}

theorem chosen_heavy {a : I → A → Fin 9 → ℝ²} {b : I → B → Fin 9 → ℝ²}
    (E : Chosen U N w hN a b)
    (hshift : ∀ᶠ i in U, ∀ m ∈ w i, Function.Injective fun t => b i m.2 t - a i m.1 t) :
    (∃ t, Heavy U N w (fun j => atRow a j t)) ∨ (∃ t, Heavy U N w (fun j => atCol b j t)) := by
  by_contra! hn
  let T := E.T
  let V := T.val
  let k := K U ℂ
  let L := K V ℂ
  let := sampleAlg (C := ℂ) T
  let x₀ := atRow (B := B) a
  let y₀ := atCol (A := A) b
  let F := coordField k (zd x₀ V)
  let G := coordField k (zd y₀ V)
  let K' := ↥(F ⊔ G)
  let x := fieldPt (U := U) V x₀
  let y := fieldPt (U := U) V y₀
  have : IsFractionRing (F ⊗[k] G) K' := isFractionRing_of_polynomialTests E.tests
  let hπ := tendsto_fst T.property
  let σ := (conjugation (U : Filter I)).toRingHom
  let σF := (starSlots U V Prod.fst hπ x₀).toRingHom
  let σG := (starSlots U V Prod.fst hπ y₀).toRingHom
  have hX (t : Fin 9) : PacketClass.pL k F G K' L (x t) = point x₀ V t := pL_compositum ..
  have hY (t : Fin 9) : PacketClass.rL k F G K' L (y t) = point y₀ V t := rL_compositum ..
  apply PacketNoGo.no_dominant_packet (k := k) (F := F) (G := G) (K := K') (L := L) x y E.q E.c σ σF σG
    (starSlots_commutes U V _ hπ x₀) (starSlots_commutes U V _ hπ y₀)
    (paired_slots U V _ hπ x₀) (paired_slots U V _ hπ y₀)
    (fun t => (dominant_or_heavy T x₀ t).resolve_right (hn.1 t))
    (fun t => (dominant_or_heavy T y₀ t).resolve_right (hn.2 t)) E.inc.injQ
  · intro t; rw [hX t]; exact E.inc.neAC t
  · intro t; rw [hY t]; exact E.inc.neBC t
  · intro t; rw [hX t]; exact E.inc.left_unit t
  · intro t; rw [hY t]; exact E.inc.right_unit t
  · exact E.inc.hub_unit
  · simp_rw [hX,hY]
    intro t s e
    apply E.clean hshift
    change point y₀ V t - point x₀ V t = point y₀ V s - point x₀ V s
    rw [← neg_sub, ← neg_sub (point x₀ V s)]
    exact congrArg Neg.neg e

/-- The positive-density heavy-curve alternative, stated entirely on the finite arrays. -/
theorem nine_slots_heavy (X : I → Finset A) (Y : I → Finset B)
    (a : I → A → Fin 9 → ℝ²) (b : I → B → Fin 9 → ℝ²)
    (hN : ∀ᶠ i in U, 0 < N i)
    (hXY : ∀ᶠ i in U, (X i).card*(Y i).card ≤ N i) (hw : ∀ᶠ i in U, w i ⊆ X i ×ˢ Y i)
    (hden : Dense U N w univ)
    (hinc : ∀ᶠ i in U, ∀ m ∈ w i, ∃ q c, EuInc (a i m.1) (b i m.2) q c)
    (hshift : ∀ᶠ i in U, ∀ m ∈ w i, Function.Injective fun t => b i m.2 t - a i m.1 t) :
    (∃ t, Heavy U N w (fun j => atRow a j t)) ∨ (∃ t, Heavy U N w (fun j => atCol b j t)) :=
  chosen_heavy (exists_chosen (hN := hN) X Y a b hXY hw hden hinc).some hshift


open Classical in
/-- Finite-stage formulation, with the ordinary evaluation variables of `ℝ²`. -/
noncomputable def Rich {M : Type*} (N d D : ℕ) (e : Finset M) (p : M → ℝ²) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ D ∧
    N ≤ d * (e.filter fun m => MvPolynomial.eval ![(p m) 0,(p m) 1] P = 0).card

private theorem rich_mono {M : Type*} {N d D R : ℕ} {e : Finset M} {p : M → ℝ²}
    (h : Rich N d D e p) (hd : d ≤ R) (hD : D ≤ R) : Rich N R R e p := by
  obtain ⟨P,hP,hPD,hcount⟩ := h
  exact ⟨P,hP,hPD.trans hD,hcount.trans (Nat.mul_le_mul_right _ hd)⟩

private theorem limits_heavy {I M T : Type} {U : Ultrafilter I} {N : I → ℕ}
    {w : I → Finset (M × T)} (p : I → M × T → ℝ²)
    (h : Heavy U N w (fun j => zEu (p j.1 j.2))) :
    ∃ D d : ℕ, ∀ᶠ i in U, Rich (N i) d D (w i) (p i) := by
  obtain ⟨D,d,hd⟩ := h
  refine ⟨D,d,hd.mono fun i hi => ?_⟩
  simpa only [Rich, zEu, Complex.orthonormalBasisOneI_repr_symm_apply, Complex.add_re,
    Complex.add_im, Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
    neg_zero, add_zero, zero_add] using hi

/-- Positive density of clean nine-slot packets uniformly forces a bounded-degree real
curve with a positive-density set of *packet edges* in a single actual slot. Both finite
bounds depend only on `k` for the two specified packet label types. No quantifier over
ultrafilters or over fields appears in the statement. -/
theorem nine_slots_uniform (A B : Type) (k : ℕ) : ∃ R : ℕ,
    ∀ (N : ℕ) (X : Finset A) (Y : Finset B) (w : Finset (A × B))
      (a : A → Fin 9 → ℝ²) (b : B → Fin 9 → ℝ²),
      0 < N → X.card*Y.card ≤ N → w ⊆ X ×ˢ Y → N ≤ k*w.card →
      (∀ m ∈ w, ∃ q c, EuInc (a m.1) (b m.2) q c) →
      (∀ m ∈ w, Function.Injective fun t => b m.2 t - a m.1 t) →
      (∃ t, Rich N R R w (fun m => a m.1 t)) ∨ (∃ t, Rich N R R w (fun m => b m.2 t)) := by
  classical
  by_contra! hx
  choose N X Y w a b hN hXY hw hden hinc hshift hfail using hx
  let U := hyperfilter ℕ
  have hh (R : ℕ) : ∀ᶠ i : ℕ in U, R ≤ i := Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop (eventually_ge_atTop R)
  have H := nine_slots_heavy (U := U) (w := w) X Y a b (.of_forall hN)
    (.of_forall hXY) (.of_forall hw) ⟨k,.of_forall fun i => by simpa [fiber] using hden i⟩
    (.of_forall hinc) (.of_forall hshift)
  obtain ⟨t,ht⟩ | ⟨t,ht⟩ := H
  · obtain ⟨D,d,hr⟩ := limits_heavy (w := w) (fun i m => a i m.1 t) ht
    obtain ⟨i,hi,hd,hD⟩ := (hr.and ((hh d).and (hh D))).exists
    exact (hfail i).1 t (rich_mono hi hd hD)
  · obtain ⟨D,d,hr⟩ := limits_heavy (w := w) (fun i m => b i m.2 t) ht
    obtain ⟨i,hi,hd,hD⟩ := (hr.and ((hh d).and (hh D))).exists
    exact (hfail i).2 t (rich_mono hi hd hD)

end
end Erdos104.PacketDichotomy
