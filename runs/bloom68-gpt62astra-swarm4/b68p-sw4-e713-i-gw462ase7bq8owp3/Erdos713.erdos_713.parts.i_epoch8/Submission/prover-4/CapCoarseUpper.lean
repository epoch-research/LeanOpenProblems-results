import Submission.CapCoarseFill
import Submission.CapQuotient

/-! # Coarse upper bound for the explicit cap template

Peel vertices below a multiple of `√n`, and apply the ordinary rich-wedge
embedding to the induced graph on the surviving support. Only the input order
is used to pay for the deletions; the core may have any degree sequence.
-/

namespace Cap713
open SimpleGraph Finset
open scoped Classical

namespace Coarse

private lemma cutoff_bounds (k n : ℕ) :
    2*k+12 ≤ (10*k+12)*(n.sqrt+1) ∧
    100*k*k*n < ((10*k+12)*(n.sqrt+1))*((10*k+12)*(n.sqrt+1)) := by
  constructor
  · exact (show 2*k+12 ≤ 10*k+12 by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  · calc
      _ ≤ ((10*k+12)*(10*k+12))*n := Nat.mul_le_mul_right _ (by nlinarith)
      _ < ((10*k+12)*(10*k+12))*((n.sqrt+1)*(n.sqrt+1)) :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_sqrt n) (by positivity)
      _ = _ := by ring

private theorem free_bound {n k : ℕ} (hk : Budget k) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hf : H.Free G) : G.edgeFinset.card ≤ (10*k+12)*(n.sqrt+1)*n := by
  let d := (10*k+12)*(n.sqrt+1)
  obtain ⟨room, scale⟩ := cutoff_bounds k n
  change 2*k+12 ≤ d at room
  change 100*k*k*n < d*d at scale
  obtain ⟨Y, hYG, -, active, loss⟩ := exists_spanning_active_core G d
  have bot : Y = ⊥ := by
    by_contra ne
    obtain ⟨v, w, hvw⟩ := ne_bot_iff_exists_adj.mp ne
    have : Nonempty Y.support := ⟨⟨v, hvw.mem_support_left⟩⟩
    let T := Y.induce Y.support
    have hd (x : Y.support) : d ≤ (Nhood T x).card := by
      rw [card_Nhood]; change d ≤ (Y.induce Y.support).degree x
      rw [degree_induce_support]
      exact active x ((Y.degree_pos_iff_mem_support x).mpr x.property)
    have hs : Fintype.card Y.support ≤ n := by simpa using Fintype.card_subtype_le (· ∈ Y.support)
    obtain ⟨r⟩ := select_roots T k d hk.root hd room ((Nat.mul_le_mul_left _ hs).trans_lt scale)
    have hc := fill_roots T r hk (fun x ↦ (show 2*k ≤ d by omega).trans (hd x))
    exact hf ((hc.trans ⟨Copy.induce Y Y.support⟩).mono_right hYG)
  have hs : Nat.card G.support ≤ n := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective
      (Subtype.val : G.support → Fin n) Subtype.val_injective
  subst Y
  simp only [edgeFinset_card, ← Nat.card_eq_fintype_card] at loss ⊢
  have empty : Nat.card (∅ : Set (Sym2 (Fin n))) = 0 := by simp
  simp only [edgeSet_bot, empty, zero_add] at loss
  exact loss.trans (Nat.mul_le_mul (Nat.sub_le d 1) hs)

private theorem extremal_nat {k : ℕ} (hk : Budget k) (n : ℕ) :
    extremalNumber n H ≤ (10*k+12)*(n.sqrt+1)*n := by
  simpa only [Fintype.card_fin] using
    ((extremalNumber_le_iff (V := Fin n) H ((10*k+12)*(n.sqrt+1)*n)).2 (fun _ _ hf ↦ free_bound hk _ hf))

end Coarse

/-- The ordinary extremal number of the explicit graph `H` is `O(n^(3/2))`,
with a single positive constant for all orders, including zero. -/
theorem coarse_upper : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (extremalNumber n H : ℝ) ≤ C * (n : ℝ)^(3/2 : ℝ) := by
  obtain ⟨k, hk⟩ := Coarse.exists_budget
  let A := 10*k+12
  refine ⟨2*(A:ℝ), by dsimp [A]; positivity, fun n ↦ ?_⟩
  have bound : (extremalNumber n H : ℝ) ≤ (A:ℝ)*((n.sqrt:ℝ)+1)*n := by
    exact_mod_cast Coarse.extremal_nat hk n
  by_cases hz : n = 0
  · subst n; simpa [Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0)] using bound
  have h₁ : (n.sqrt:ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
  have h₂ : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz)
  have hp : (n:ℝ)^(3/2:ℝ) = n * Real.sqrt n := by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add_of_nonneg (by positivity)
      (by norm_num) (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
  calc
    _ ≤ _ := bound
    _ ≤ (A:ℝ)*(Real.sqrt n + Real.sqrt n)*n := by gcongr
    _ = _ := by rw [hp]; ring

end Cap713
