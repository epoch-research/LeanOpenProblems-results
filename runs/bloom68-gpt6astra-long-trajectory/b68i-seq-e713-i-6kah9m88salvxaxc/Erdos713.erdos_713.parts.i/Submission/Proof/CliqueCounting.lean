import Submission.Proof.CliqueBad
import Submission.Proof.CliqueTuples
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# General finite clique counting

The recursion keeps the ORIGINAL regular pairs fixed. Candidate subsets shrink
by a factor `q` per step. Bad vertices are charged against the original source
cluster, and their union costs at most half of the current candidate cluster.
The fiber sums and the final unordered-clique injection are actual finset maps,
proved in `CliqueTuples`; no multiplicativity of clique counts is assumed.
-/
set_option maxHeartbeats 0

open Finset Fintype
namespace SimpleGraph

/-- A positive counting constant: `2⁻ⁿ q^(n choose 2)`. -/
noncomputable def cliqueCountingFactor (q : ℝ) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ n * q ^ (n.choose 2)

@[simp] lemma cliqueCountingFactor_zero (q : ℝ) : cliqueCountingFactor q 0 = 1 := by
  simp [cliqueCountingFactor]

lemma cliqueCountingFactor_succ (q : ℝ) (n : ℕ) :
    cliqueCountingFactor q (n + 1) = (1 / 2) * q ^ n * cliqueCountingFactor q n := by
  simp only [cliqueCountingFactor, Nat.choose_succ_succ, Nat.choose_one_right, pow_succ,
    pow_add]
  ring

lemma cliqueCountingFactor_pos {q : ℝ} (hq : 0 < q) (n : ℕ) :
    0 < cliqueCountingFactor q n := by
  unfold cliqueCountingFactor
  positivity

namespace CliqueCounting

variable {α : Type*} [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj]

/-- A quantitative induction invariant, allowing arbitrary candidate subsets
inside the original regular clusters. `a` is their common relative-size lower
bound. Its update is `a ↦ a*q`; the original regularity hypotheses do not change. -/
lemma cliqueTuples_lower_bound {n : ℕ} {q ε a : ℝ}
    (V W : Fin n → Finset α) (hq : 0 < q) (hq1 : q ≤ 1) (hε : 0 < ε)
    (ha : 0 ≤ a) (hbudget : 2 * ((n : ℝ) + 1) * ε ≤ a * q ^ n)
    (hsub : ∀ i, W i ⊆ V i) (hsize : ∀ i, a * #(V i) ≤ #(W i))
    (hreg : Pairwise (fun i j => G.IsUniform ε (V i) (V j)))
    (hdens : Pairwise (fun i j => q + ε ≤ G.edgeDensity (V i) (V j))) :
    cliqueCountingFactor q n * ∏ i, (#(W i) : ℝ) ≤ #(G.cliqueTuples W) := by
  classical
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have hsmall : 2 * ((n : ℝ) + 2) * ε ≤ a := by
      calc
        _ = 2 * (((n + 1 : ℕ) : ℝ) + 1) * ε := by push_cast; ring
        _ ≤ a * q ^ (n + 1) := hbudget
        _ ≤ a := mul_le_of_le_one_right ha (pow_le_one₀ hq.le hq1)
    have hεa : ε ≤ a := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hneps : (n : ℝ) * ε ≤ a / 2 := by nlinarith
    let B : Finset α := univ.biUnion fun j : Fin n =>
      badVertices G ε (V 0) (V j.succ) (W j.succ)
    let A : Finset α := W 0 \ B
    have hB : (#B : ℝ) ≤ (n : ℝ) * (#(V 0) * ε) := by
      calc
        _ ≤ ∑ j : Fin n, (#(badVertices G ε (V 0) (V j.succ) (W j.succ)) : ℝ) :=
          by exact_mod_cast (card_biUnion_le (s := univ))
        _ ≤ ∑ _j : Fin n, (#(V 0) : ℝ) * ε := by
          apply sum_le_sum
          intro j _
          refine card_badVertices_le G ?_ (hreg ((Fin.succ_ne_zero j).symm)) (hsub _) ?_
          · exact (le_add_of_nonneg_left hq.le).trans (hdens ((Fin.succ_ne_zero j).symm))
          · calc
              _ ≤ a * #(V j.succ) := by
                simpa [mul_comm] using
                  mul_le_mul_of_nonneg_right hεa (Nat.cast_nonneg #(V j.succ))
              _ ≤ _ := hsize _
        _ = _ := by simp
    have hA : (#(W 0) : ℝ) / 2 ≤ #A := by
      have hcost : (n : ℝ) * (#(V 0) * ε) ≤ #(W 0) / 2 := by
        calc
          _ = ((n : ℝ) * ε) * #(V 0) := by ring
          _ ≤ (a / 2) * #(V 0) := mul_le_mul_of_nonneg_right hneps (Nat.cast_nonneg _)
          _ ≤ _ := by linarith [hsize 0]
      have hsplit : (#(W 0) : ℝ) ≤ #A + #B := by
        exact_mod_cast (card_le_card_sdiff_add_card (s := W 0) (t := B))
      linarith
    have hgood (x : α) (hx : x ∈ A) (j : Fin n) :
        q * #(W j.succ) ≤ #((W j.succ).filter (G.Adj x)) := by
      have hxV : x ∈ V 0 := hsub 0 (mem_sdiff.1 hx).1
      have hxnot : x ∉ badVertices G ε (V 0) (V j.succ) (W j.succ) := by
        intro h
        exact (mem_sdiff.1 hx).2 (mem_biUnion.2 ⟨j, mem_univ j, h⟩)
      have hdeg : (G.edgeDensity (V 0) (V j.succ) - ε) * #(W j.succ) ≤
          #((W j.succ).filter (G.Adj x)) := by
        exact le_of_not_gt fun h => hxnot (mem_filter.2 ⟨hxV, h⟩)
      apply le_trans _ hdeg
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      linarith [hdens ((Fin.succ_ne_zero j).symm)]
    have htail (x : α) (hx : x ∈ A) :
        cliqueCountingFactor q n * q ^ n * ∏ j : Fin n, (#(W j.succ) : ℝ) ≤
          #(G.cliqueTuples (fun j : Fin n => (W j.succ).filter (G.Adj x))) := by
      have hb : 2 * ((n : ℝ) + 1) * ε ≤ (a * q) * q ^ n := by
        simp only [Nat.cast_add, Nat.cast_one, pow_succ] at hbudget
        nlinarith
      have hi := ih (a := a * q) (fun j => V j.succ)
        (fun j => (W j.succ).filter (G.Adj x)) (mul_nonneg ha hq.le) hb
        (fun j => (filter_subset _ _).trans (hsub _))
        (fun j => (show (a * q) * #(V j.succ) ≤ q * #(W j.succ) by
          nlinarith [hsize j.succ]).trans (hgood x hx j))
        (fun _ _ hij => hreg (fun h => hij (Fin.succ_inj.mp h)))
        (fun _ _ hij => hdens (fun h => hij (Fin.succ_inj.mp h)))
      apply le_trans _ hi
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (cliqueCountingFactor_pos hq n).le
      calc
        q ^ n * ∏ j : Fin n, (#(W j.succ) : ℝ) =
            ∏ j : Fin n, q * (#(W j.succ) : ℝ) := by simp [prod_mul_distrib]
        _ ≤ _ := prod_le_prod (fun _ _ => by positivity) (fun j _ => hgood x hx j)
    calc
      _ = ((#(W 0) : ℝ) / 2) *
          (cliqueCountingFactor q n * q ^ n * ∏ j : Fin n, (#(W j.succ) : ℝ)) := by
        rw [cliqueCountingFactor_succ, Fin.prod_univ_succ]
        ring
      _ ≤ (#A : ℝ) *
          (cliqueCountingFactor q n * q ^ n * ∏ j : Fin n, (#(W j.succ) : ℝ)) := by
        apply mul_le_mul_of_nonneg_right hA
        exact mul_nonneg (mul_nonneg (cliqueCountingFactor_pos hq n).le (pow_nonneg hq.le _))
          (prod_nonneg fun _ _ => Nat.cast_nonneg _)
      _ ≤ ∑ x ∈ A, (#(G.cliqueTuples
          (fun j : Fin n => (W j.succ).filter (G.Adj x))) : ℝ) := by
        simpa [nsmul_eq_mul] using card_nsmul_le_sum A _ _ htail
      _ ≤ #(G.cliqueTuples W) := by
        exact_mod_cast sum_card_cliqueTuples_le G W A sdiff_subset

end CliqueCounting

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
  [DecidableRel G.Adj]

/-- **General clique counting lemma** for pairwise disjoint regular clusters.
The clusters may be empty. The count is of unordered `n`-element cliques, not
homomorphisms or assumed products. -/
lemma clique_counting {n : ℕ} {q ε : ℝ} (V : Fin n → Finset α)
    (hq : 0 < q) (hq1 : q ≤ 1) (hε : 0 < ε)
    (hbudget : 2 * ((n : ℝ) + 1) * ε ≤ q ^ n)
    (hdisj : Pairwise (fun i j => Disjoint (V i) (V j)))
    (hreg : Pairwise (fun i j => G.IsUniform ε (V i) (V j)))
    (hdens : Pairwise (fun i j => q + ε ≤ G.edgeDensity (V i) (V j))) :
    cliqueCountingFactor q n * ∏ i, (#(V i) : ℝ) ≤ #(G.cliqueFinset n) := by
  apply (CliqueCounting.cliqueTuples_lower_bound G V V hq hq1 hε zero_le_one
    (by simpa using hbudget) (fun _ => Subset.rfl) (by simp) hreg hdens).trans
  exact_mod_cast CliqueCounting.card_cliqueTuples_le G hdisj

end SimpleGraph
