import Submission.Proof.Work.WCutScene14
import Submission.Proof.Work3.FoldedForest

/-! # Rank-folded matrix and non-matrix witness packets

The two high endpoint masks are sent to an already-affordable class; only the native
wall recurses in the witness rank. All of them retain original pair IDs. -/

namespace Erdos1083.WitnessCut14.Forest
open PolarForest32 PolarClaims5 FoldedForest Finset HamCut.Partition
open scoped Classical
noncomputable section

variable {a b z : ℕ} {F : Family a b} {i : F.ι} {ε η τ : ℝ} {B : Bounds}
  {E E₀ : Finset (F.Pair i)} {p : F.Pair i → Point z} {L : Mask F}

/-- A lower wall can either switch to an external endpoint method or keep the
witness method while decreasing the actual number of active witness projections. -/
def Prior (N : ℕ → Mask F) (H : Mask F) (h : ℕ) : Mask F :=
  anyOf fun k : Option (Fin h) ↦ match k with | none => H | some j => N j.val

theorem Prior.high {N : ℕ → Mask F} {H : Mask F} {h d : ℕ} (o : H d i E) :
    Prior N H h d i E := ⟨none,o⟩

theorem Prior.native {N : ℕ → Mask F} {H : Mask F} {h t d : ℕ}
    (lt : t < h) (o : N t d i E) : Prior N H h d i E := ⟨some ⟨t,lt⟩,o⟩

/-- Use the actual f847 induction and pricing; no simultaneous absolute incidence
hypothesis is placed on a proper endpoint locus at parent scale. -/
theorem affordable_of_ranked {N : ℕ → Mask F} (high : Affordable F ε L) (bill : DirtyBill F ε)
    (step : ∀ h, Captures F ε (N h) (Prior N L h)) : ∀ h, Affordable F ε (N h) := by
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    apply assemble (step h) _ bill
    apply Affordable.anyOf
    intro k
    cases k with
    | none => exact high
    | some j => exact ih j.val j.isLt

/-- Numerical masks are sufficient: the two high sets can overlap. Any directly
paid portion of the parent is permitted and charged only here. With a full window use
`direct = ∅` and `hfrac : q.frac ≤ 3/4`. For a precovered fraction supply the resulting
`retain` at the net fraction rather than claiming all original edges were seen. -/
def Packet.capture3 (c : Packet F E₀ p ε η B) (q : Limits) (ratio : B.ratio ≤ q.M)
    (fan : B.fan ≤ q.strictMax) (nw : 3 ≤ q.wallMax)
    (red blue : Finset (F.Pair i)) (hred : red ⊆ F.flags i) (hblue : blue ⊆ F.flags i)
    (h₀ : E₀ ⊆ F.flags i) (xr : L q.nextFmt i red) (yb : L q.nextFmt i blue)
    (wg : L q.nextFmt i (zeroMask E₀ p c.g))
    (retain : q.frac*(E.card:ℝ) ≤ q.A*price a b (F.R i) ε + red.card + blue.card + (3/4:ℝ)*E₀.card)
    (budget : η ≤ q.frac*τ) : Capture F ε τ L q E where
  ns := c.ns
  strict j := growLeaf (c.strict j) ratio
  ns_le := c.bound.trans fan
  nw := 3
  lower := ![red,blue,zeroMask E₀ p c.g]
  nw_le := nw
  eligible k := by
    fin_cases k
    · exact hred
    · exact hblue
    · exact (filter_subset ..).trans h₀
  routed k := by fin_cases k <;> first | exact xr | exact yb | exact wg
  cover := by
    change q.frac*E.card ≤ q.A*price a b (F.R i) ε + (∑ j, ((c.strict j).E.card:ℝ)) +
      ∑ j : Fin 3, ((![red,blue,zeroMask E₀ p c.g] j).card:ℝ)
    rw [Fin.sum_univ_three]
    change q.frac*E.card ≤ q.A*price a b (F.R i) ε + (∑ j, ((c.strict j).E.card:ℝ)) +
      (red.card + blue.card + ((zeroMask E₀ p c.g).card:ℝ))
    linarith only [retain,c.cover]
  packing := c.pack.trans (mul_le_mul_of_nonneg_right budget (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Net retained fraction of a full chart when only the double-low tail is pruned. -/
theorem retain_of_three {X Y : Finset (F.Pair i)} (hits : ∀ e∈E, e∈X ∨ e∈Y ∨ e∈E₀)
    (q : Limits) (hq : q.frac ≤ (3/4:ℝ)) :
    q.frac*(E.card:ℝ) ≤ q.A*price a b (F.R i) ε + X.card + Y.card + (3/4:ℝ)*E₀.card := by
  have sub : E ⊆ X ∪ (Y ∪ E₀) := by intro e he; simpa only [mem_union] using hits e he
  have hN := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le Y E₀) _))
  have hR : (E.card:ℝ) ≤ X.card + (Y.card + (E₀.card:ℝ)) := by exact_mod_cast hN
  have h := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α:=ℝ) E.card)
  have hp : 0 ≤ q.A*price a b (F.R i) ε := mul_nonneg q.A_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  linarith only [hp,h,hR,Nat.cast_nonneg (α:=ℝ) X.card,Nat.cast_nonneg (α:=ℝ) Y.card]

/-- A directly billed mask, in particular for zero-dimensional witness windows.
No dummy lower exit is used, even at rank zero. -/
def debitCapture (q : Limits) (hτ : 0 ≤ τ) (paid : q.frac*E.card ≤ q.A*price a b (F.R i) ε) :
    Capture F ε τ L q E where
  ns := 0
  strict := Fin.elim0
  ns_le := Nat.zero_le _
  nw := 0
  lower := Fin.elim0
  nw_le := Nat.zero_le _
  eligible k := Fin.elim0 k
  routed k := Fin.elim0 k
  cover := by simpa using paid
  packing := by
    simp only [Fintype.sum_empty]
    exact mul_nonneg (mul_nonneg q.frac_pos.le hτ) (show 0 ≤ price a b (F.R i) ε from Real.rpow_nonneg (Nat.cast_nonneg _) _)

end
end Erdos1083.WitnessCut14.Forest
