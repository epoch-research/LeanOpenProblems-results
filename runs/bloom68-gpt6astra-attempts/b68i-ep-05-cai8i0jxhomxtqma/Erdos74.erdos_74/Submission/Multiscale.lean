import Submission.Phase
import Submission.ShortCycles
import Submission.Bounds

/-!
# Multiscale exclusion of a fourth color

At scale `i` we hit the short odd cycles with at most `2^i` edges.  The
next cutoff is the square of the current cutoff.  Starting with a bipartite
finite graph at the last scale, the phase-repair lemma restores the deleted
edges.  The error at scale `i` is bounded by `1 / 2^(4 * 2^i)`.
-/

namespace Erdos74Proof

open SimpleGraph

universe u
variable {V : Type u}

private def cutoff (i : ℕ) : ℕ := 2 ^ (8 * 2 ^ i)
private noncomputable def phaseError (i : ℕ) : ℝ := 1 / (2 : ℝ) ^ (4 * 2 ^ i)

private lemma cutoff_pos (i : ℕ) : 0 < cutoff i := by
  unfold cutoff
  positivity

private lemma phaseError_nonneg (i : ℕ) : 0 ≤ phaseError i := by
  unfold phaseError
  positivity

private lemma index_le_cutoff (i : ℕ) : i ≤ cutoff i := by
  have hi : i ≤ 2 ^ i := Nat.lt_two_pow_self.le
  have hpow : 2 ^ i ≤ 2 ^ (8 * 2 ^ i) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact hi.trans hpow

private lemma cutoff_next (i : ℕ) : cutoff (i + 1) = 2 ^ (16 * 2 ^ i) := by
  unfold cutoff
  rw [pow_succ]
  congr 1
  ring

private lemma certificate_size (i : ℕ) :
    (cutoff (i + 1) + 1) ^ (2 ^ i + 1) ≤ witnessBound (2 ^ i + 1) := by
  rw [cutoff_next]
  have hbase : (2 : ℕ) ^ (16 * 2 ^ i) + 1 ≤ 2 ^ (16 * 2 ^ i + 1) := by
    have hpos : 1 ≤ (2 : ℕ) ^ (16 * 2 ^ i) := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    omega
  calc
    (2 ^ (16 * 2 ^ i) + 1) ^ (2 ^ i + 1) ≤
        (2 ^ (16 * 2 ^ i + 1)) ^ (2 ^ i + 1) :=
      Nat.pow_le_pow_left hbase _
    _ = 2 ^ ((16 * 2 ^ i + 1) * (2 ^ i + 1)) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (64 * (2 ^ i + 1) ^ 2) := by
      apply Nat.pow_le_pow_right (by decide)
      calc
        (16 * 2 ^ i + 1) * (2 ^ i + 1) ≤
            (64 * (2 ^ i + 1)) * (2 ^ i + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = 64 * (2 ^ i + 1) ^ 2 := by ring
    _ = witnessBound (2 ^ i + 1) := rfl

private lemma restoration_bound (i r : ℕ) (hr : r ≤ 2 ^ i) :
    (2 : ℝ) ^ r * phaseError (i + 1) +
      ((2 : ℝ) ^ r - 1) / (cutoff i : ℝ) ≤ phaseError i := by
  have hq : 1 ≤ (2 : ℕ) ^ i := one_le_pow₀ (by norm_num)
  have he : 4 * 2 ^ (i + 1) = 8 * 2 ^ i := by rw [pow_succ]; ring
  have hpow : (2 : ℝ) ^ (r + 1) ≤ (2 : ℝ) ^ (4 * 2 ^ i) := by
    apply pow_le_pow_right₀ (by norm_num)
    omega
  simp only [phaseError, cutoff, Nat.cast_pow, Nat.cast_ofNat, he]
  calc
    (2 : ℝ) ^ r * (1 / 2 ^ (8 * 2 ^ i)) +
        (2 ^ r - 1) / 2 ^ (8 * 2 ^ i) =
        (2 ^ (r + 1) - 1) / 2 ^ (8 * 2 ^ i) := by rw [pow_succ]; ring
    _ ≤ (2 : ℝ) ^ (4 * 2 ^ i) / 2 ^ (8 * 2 ^ i) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    _ = 1 / (2 : ℝ) ^ (4 * 2 ^ i) := by
      rw [show 8 * 2 ^ i = 4 * 2 ^ i + 4 * 2 ^ i by omega, pow_add]
      field_simp

private lemma hasPhase_from_cutoff [Fintype V] (N i : ℕ) (G : SimpleGraph V)
    (h : SmallBipartizations G witnessBound) (hshort : NoShortOddCycles G (cutoff i))
    (hcard : Fintype.card V ≤ cutoff (i + N)) : HasPhase G (phaseError i) := by
  classical
  induction N generalizing i G with
  | zero =>
      have hb : G.IsBipartite :=
        isBipartite_of_noShortOddCycles_of_card_le hshort (by simpa using hcard)
      exact (hasPhase_zero_of_isBipartite hb).mono_error (phaseError_nonneg i)
  | succ N ih =>
      obtain ⟨F, _, hF, hnext⟩ :=
        short_odd_cycle_transversal h (cutoff (i + 1)) (2 ^ i) (certificate_size i)
      have htail : HasPhase (G.deleteEdges (↑F : Set (Sym2 V))) (phaseError (i + 1)) :=
        ih (i + 1) (G.deleteEdges ↑F) (h.mono (G.deleteEdges_le _)) hnext (by
          have heq : i + 1 + N = i + (N + 1) := by omega
          simpa only [heq] using hcard)
      have hrest := hasPhase_restore (cutoff_pos i) hshort F
        (phaseError_nonneg (i + 1)) htail
      exact hrest.mono_error (restoration_bound i F.card hF)

/-- The finite form of the obstruction: the prescribed small-subgraph
bipartizations imply a three-coloring. -/
theorem finite_colorable_three_of_smallBipartizations [Fintype V] (G : SimpleGraph V)
    (h : SmallBipartizations G witnessBound) : G.Colorable 3 := by
  have hshort : NoShortOddCycles G (cutoff 0) :=
    h.noShortOddCycles (cutoff 0) (by norm_num [cutoff, witnessBound])
  have hphase := hasPhase_from_cutoff (Fintype.card V) 0 G h hshort
    (by simpa using index_le_cutoff (Fintype.card V))
  exact colorable_three_of_hasPhase (by norm_num [phaseError]) hphase

/-- Compactness passes the finite obstruction to graphs on an arbitrary type. -/
theorem colorable_three_of_smallBipartizations (G : SimpleGraph V)
    (h : SmallBipartizations G witnessBound) : G.Colorable 3 := by
  classical
  exact SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
    (F := SimpleGraph.completeGraph (Fin 3)) (fun A hA => by
      letI : Fintype A.verts := hA.fintype
      exact (finite_colorable_three_of_smallBipartizations A.coe (h.coe A)).some)

end Erdos74Proof
