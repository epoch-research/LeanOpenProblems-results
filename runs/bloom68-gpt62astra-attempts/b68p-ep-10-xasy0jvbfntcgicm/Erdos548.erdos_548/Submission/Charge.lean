import Submission.Disjoint
import Submission.Shape

/-! # Charging failed rooted placements to the directed edges

An arc `x → y` uses `x` as the root and holds `y` in reserve. Its charge is the
bad prefix mass on the pool omitting both endpoints. A weld adds the two budgets.
A unary root costs at most one new unit per vertex: in searching the neighbors
of `x`, only the first successful child can complete the first successful prefix.
The two prefix recurrences implement this argument without probability theory. -/

open Finset SimpleGraph
namespace E548

variable {V : Type*} [Fintype V] [DecidableEq V]

def pool (x y : V) : Finset V := (univ.erase x).erase y

private lemma pool_swap (x y : V) : pool x y = pool y x := by
  ext z; simp [pool, and_comm]

noncomputable def charge (G : SimpleGraph V) (t : Shape) (x y : V) : ℚ :=
  risk (t.Fits G x) (pool x y)

noncomputable def total (G : SimpleGraph V) [DecidableRel G.Adj] (t : Shape) : ℚ :=
  ∑ x, ∑ y ∈ G.neighborFinset x, charge G t x y

variable (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma reverse_charge (t : Shape) :
    (∑ x, ∑ y ∈ G.neighborFinset x, charge G t y x) = total G t := by
  unfold total
  apply Finset.sum_comm'
  intro x y
  simp only [mem_univ, true_and, and_true, mem_neighborFinset]
  exact G.adj_comm x y

private lemma unary_local (t : Shape) (x : V) :
    (∑ z ∈ G.neighborFinset x, charge G t.adjoin x z) ≤
      1 + ∑ z ∈ G.neighborFinset x, charge G t z x := by
  classical
  let W : Finset V := univ.erase x
  let P := t.adjoin.Fits G x
  let D := fun z : V => risk P (W.erase z) - risk (fun U => P (insert z U)) (W.erase z)
  have hD (z : V) : 0 ≤ D z := by
    apply sub_nonneg.mpr
    exact risk_antitone fun U _ h => t.adjoin.fits_mono G x (subset_insert z U) h
  have hW : G.neighborFinset x ⊆ W := by
    intro z hz
    exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hz).ne.symm, mem_univ _⟩
  have hbound : (∑ z ∈ G.neighborFinset x, D z) ≤ 1 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hW (fun z _ _ => hD z)) ?_
    dsimp only [D]
    rw [Finset.sum_sub_distrib]
    have h₁ := risk_first P W
    have h₂ := risk_last P W
    have he : miss (P ∅) ≤ 1 := by by_cases h : P ∅ <;> simp [miss, h]
    have hf : 0 ≤ miss (P W) := by by_cases h : P W <;> simp [miss, h]
    linarith
  have hloc (z : V) (hz : z ∈ G.neighborFinset x) :
      charge G t.adjoin x z ≤ D z + charge G t z x := by
    have hc : risk (fun U => P (insert z U)) (W.erase z) ≤ risk (t.Fits G z) (W.erase z) := by
      apply risk_antitone
      intro U hU h
      refine ⟨z, mem_insert_self .., (G.mem_neighborFinset _ _).mp hz, ?_⟩
      simpa only [erase_insert (subset_erase.mp hU).2] using h
    unfold charge
    rw [pool_swap z x]
    change risk P (W.erase z) ≤
      (risk P (W.erase z) - risk (fun U => P (insert z U)) (W.erase z)) + risk (t.Fits G z) (W.erase z)
    linarith
  have h := Finset.sum_le_sum hloc
  rw [Finset.sum_add_distrib] at h
  exact h.trans (add_le_add_left hbound _)

/-- At most one unit per tree edge per host vertex is charged to failed prefixes. -/
theorem total_le (t : Shape) : total G t ≤ (t.edges : ℚ) * Fintype.card V := by
  classical
  induction t with
  | one =>
    have hc (x y : V) : charge G .one x y = 0 := risk_all_good (fun _ _ => trivial)
    simp [total, hc, Shape.edges]
  | adjoin t ih =>
    have h := Finset.sum_le_sum (s := (univ : Finset V)) (fun x _ => unary_local G t x)
    rw [Finset.sum_add_distrib, reverse_charge, Finset.sum_const, card_univ, nsmul_eq_mul, mul_one] at h
    change total G t.adjoin ≤ (((t.edges + 1 : ℕ) : ℚ) * Fintype.card V)
    change total G t.adjoin ≤ (Fintype.card V : ℚ) + total G t at h
    push_cast; linarith
  | weld t u ht hu =>
    have h (x y : V) : charge G (t.weld u) x y ≤ charge G t x y + charge G u x y := by
      apply risk_disjoint
      intro S _ A hA B hB hAB ft fu
      exact ⟨A, hA, B, hB, hAB, ft, fu⟩
    have hs := Finset.sum_le_sum (s := (univ : Finset V)) (fun x _ =>
      Finset.sum_le_sum (s := G.neighborFinset x) (fun y _ => h x y))
    simp only [Finset.sum_add_distrib] at hs
    change total G (t.weld u) ≤ total G t + total G u at hs
    change total G (t.weld u) ≤ ((t.edges + u.edges : ℕ) : ℚ) * Fintype.card V
    push_cast; linarith

end E548
