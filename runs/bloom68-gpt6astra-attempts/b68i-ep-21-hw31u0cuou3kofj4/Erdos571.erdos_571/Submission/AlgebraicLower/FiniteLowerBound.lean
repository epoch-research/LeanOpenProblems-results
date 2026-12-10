import Submission.AlgebraicLower.PowerAvoidance

/-! The complete finite-field alteration: a fixed power-free graph with half
of the expected number of edges, on the original 2q^b-vertex host. -/
noncomputable section
open Finset
namespace Erdos571Lower
namespace EmbeddingFamily
variable {V E : Type} [Fintype V] [Fintype E] (F : RootedGraph.Frame V E)

@[simp] theorem flip_degree : degree (Frame.flip F) = degree F := rfl
@[simp] theorem flip_coefficientCount : coefficientCount (Frame.flip F) = coefficientCount F := rfl

def totalBadConstant : ℕ := badConstant F + badConstant (Frame.flip F)
def powerSize : ℕ := max (cutoff F) (cutoff (Frame.flip F)) + 1

@[simp] theorem powerSize_pos : 0 < powerSize F := Nat.succ_pos _

omit [Fintype E] in
theorem a_pos (hF : F.Valid) : 0 < F.a := by
  let := hF.nonroot_nonempty
  exact Fintype.card_pos

theorem coefficientCount_pos (hF : F.Valid) : 0 < coefficientCount F := by
  let : Nonempty (BoundedMonomial (Fin F.b ⊕ Fin F.b) (degree F)) := ⟨⟨0, by simp⟩⟩
  exact Nat.mul_pos (a_pos F hF) Fintype.card_pos

variable {K : Type*} [Field K] [Fintype K]

omit [Field K] in
@[simp] theorem sample_card : Fintype.card (Samples F (K := K)) =
    Fintype.card K ^ coefficientCount F := by
  simp [Samples, Coeff, coefficientCount]

/-- Both orientations contribute a fixed sum of constants. -/
theorem sum_deleted_le (hF : F.Balanced) (r₀ : F.Root) :
    (∑ f : Samples F (K := K), (deleted F r₀ f).card) ≤
      totalBadConstant F * Fintype.card K ^ (coefficientCount F - 1) := by
  calc
    _ ≤ ∑ f : Samples F (K := K), ((badRoots F f).card + (badRoots (Frame.flip F) f).card) :=
      sum_le_sum (fun f _ ↦ deleted_card_le F r₀ f)
    _ = (∑ f : Samples F (K := K), (badRoots F f).card) +
        ∑ f : Samples F (K := K), (badRoots (Frame.flip F) f).card := sum_add_distrib
    _ ≤ badConstant F * Fintype.card K ^ (coefficientCount F - 1) +
        badConstant (Frame.flip F) * Fintype.card K ^ (coefficientCount F - 1) :=
      Nat.add_le_add (sum_badRoots_le F hF) (sum_badRoots_le (Frame.flip F) (Frame.flip_balanced F hF))
    _ = _ := by unfold totalBadConstant; ring

/-- Expected number of bad tuples, with the root assignments already summed. -/
theorem mean_deleted_le (hF : F.Valid) (hB : F.Balanced) (r₀ : F.Root) :
    (∑ f : Samples F (K := K), ((deleted F r₀ f).card : ℝ)) ≤
      Fintype.card (Samples F (K := K)) * ((totalBadConstant F : ℝ) / Fintype.card K) := by
  have h := sum_deleted_le F (K := K) hB r₀
  have hp := coefficientCount_pos F hF
  have hq : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := K)).ne'
  have hpw : (Fintype.card K : ℝ) ^ coefficientCount F =
      (Fintype.card K : ℝ) ^ (coefficientCount F - 1) * Fintype.card K := by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  have he : (Fintype.card (Samples F (K := K)) : ℝ) *
      ((totalBadConstant F : ℝ) / Fintype.card K) =
      totalBadConstant F * (Fintype.card K : ℝ) ^ (coefficientCount F - 1) := by
    rw [sample_card, Nat.cast_pow, hpw]
    field_simp
  rw [he]
  exact_mod_cast h

/-- A genuine power-free polynomial host after alteration. -/
theorem exists_large_free_host (hF : F.Valid) (hB : F.Balanced) (hab : F.a ≤ F.b)
    (hq : 4 * totalBadConstant F ≤ Fintype.card K) :
    ∃ G : SimpleGraph (TaggedPoint F.b K),
      (F.power hF.independent (powerSize F)).graph.Free G ∧
      (Fintype.card K : ℝ) ^ (2 * F.b - F.a) / 2 ≤ (Nat.card G.edgeSet : ℝ) := by
  classical
  obtain ⟨r₀⟩ := hF.root_nonempty
  have he : (Fintype.card (Samples F (K := K)) : ℝ) *
      (Fintype.card K : ℝ) ^ (2 * F.b - F.a) ≤
      ∑ f : Samples F (K := K), (Nat.card (PolynomialHost.graph F.a F.b (degree F) f).edgeSet : ℝ) := by
    have h := PolynomialHost.sum_edges (K := K) F.a F.b (degree F) (by omega)
    have hc : Fintype.card (PolynomialHost.Coeff F.a F.b (degree F)) = coefficientCount F := by
      simp [PolynomialHost.Coeff, Coeff, coefficientCount]
    rw [hc] at h
    rw [sample_card]
    exact_mod_cast h.ge
  obtain ⟨f, hf⟩ := exists_large_retained
    (fun f : Samples F (K := K) ↦ PolynomialHost.graph F.a F.b (degree F) f)
    (deleted F r₀) ((Fintype.card K : ℝ) ^ (2 * F.b - F.a))
    ((totalBadConstant F : ℝ) / Fintype.card K) he (mean_deleted_le F hF hB r₀)
  refine ⟨surviving F r₀ f, surviving_free F hF r₀ f (Nat.lt_succ_self _), ?_⟩
  have hqpos : (0 : ℝ) < Fintype.card K := by exact_mod_cast (Fintype.card_pos (α := K))
  have hqone : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast (Fintype.card_pos (α := K))
  have hq' : (4 : ℝ) * totalBadConstant F ≤ Fintype.card K := by exact_mod_cast hq
  have hc : (totalBadConstant F : ℝ) / Fintype.card K ≤ 1 / 4 := by
    apply (div_le_iff₀ hqpos).mpr
    linarith
  have hb : (Fintype.card K : ℝ) ^ F.b ≤ (Fintype.card K : ℝ) ^ (2 * F.b - F.a) :=
    pow_le_pow_right₀ hqone (by omega)
  have hhost : Fintype.card (TaggedPoint F.b K) = 2 * Fintype.card K ^ F.b := by
    simp [TaggedPoint]
  rw [hhost, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at hf
  have hl := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 * (Fintype.card K : ℝ) ^ F.b)
  change _ ≤ (Nat.card (isolate (PolynomialHost.graph F.a F.b (degree F) f) (deleted F r₀ f)).edgeSet : ℝ)
  nlinarith

/-- The extremal lower bound at every sufficiently large finite-field size. -/
theorem extremal_at_field (hF : F.Valid) (hB : F.Balanced) (hab : F.a ≤ F.b)
    (hq : 4 * totalBadConstant F ≤ Fintype.card K) :
    (Fintype.card K : ℝ) ^ (2 * F.b - F.a) / 2 ≤
      (SimpleGraph.extremalNumber (2 * Fintype.card K ^ F.b)
        (F.power hF.independent (powerSize F)).graph : ℝ) := by
  classical
  obtain ⟨G, hfree, hG⟩ := exists_large_free_host F hF hB hab hq
  have he := SimpleGraph.card_edgeFinset_le_extremalNumber hfree
  have hhost : Fintype.card (TaggedPoint F.b K) = 2 * Fintype.card K ^ F.b := by
    simp [TaggedPoint]
  rw [hhost, ← SimpleGraph.card_edgeSet, ← Nat.card_eq_fintype_card] at he
  exact hG.trans (by exact_mod_cast he)

end EmbeddingFamily
end Erdos571Lower
