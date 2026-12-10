import Submission.ResidualCore
import Submission.DenseAssembly

/-! # Packing the unspent edges of a strong expanding core -/
namespace Erdos184.ResidualCore
open Erdos184.DenseAssembly Erdos184.Partition SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
/-- Exact union-of-routes conversion from the dispatcher's two finite used-edges terms to the
set union appearing in `Pack.combineCoreParts`. -/
theorem coe_used {I J : Type*} [Fintype I] [Fintype J] {x y : I → V} {u v : J → V}
    (p : ∀ i, G.Walk (x i) (y i)) (r : ∀ j, G.Walk (u j) (v j)) :
    (↑((univ.biUnion fun i ↦ (p i).edges.toFinset) ∪ (univ.biUnion fun j ↦ (r j).edges.toFinset)) :
      Set (Sym2 V)) = (⋃ i, (p i).edgeSet) ∪ (⋃ j, (r j).edgeSet) := by
  simp [coe_biUnion, Walk.edgeSet]

/-- The final dispatcher incidence cap is smaller than half of the original expansion value,
allowing the denominator `4*A` in the expansion-cost theorem. -/
theorem cap_half {n A s b : ℕ} (hn : n ≤ A*s) (ha : 64 ≤ A) (hr : A^10 ≤ n)
    (hb : b ≤ 4*(n/A^10)+16*(n/A^20)+32) : 2*b ≤ s := by
  have hap : 0 < A := by omega
  have ha10 : 0 < A^10 := pow_pos hap _
  have h1 : 1 ≤ n/A^10 := (Nat.le_div_iff_mul_le ha10).mpr (by simpa using hr)
  have h20 : n/A^20 ≤ n/A^10 := Nat.div_le_div_left (Nat.pow_le_pow_right hap (by decide)) ha10
  have h12 : 104 * A ≤ A^10 := by
    apply le_trans (b := A^3) _ (Nat.pow_le_pow_right hap (by decide))
    nlinarith [Nat.mul_le_mul (show 64 ≤ A from ha) ha, Nat.mul_le_mul_left A (show 104 ≤ A*A by nlinarith)]
  have hmul : 104*(n/A^10) ≤ s := by
    apply Nat.le_of_mul_le_mul_left (c := A) _ hap
    calc A * (104*(n/A^10)) = n/A^10 * (104*A) := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ h12
         _ ≤ n := Nat.div_mul_le_self _ _
         _ ≤ A*s := hn
  omega

/-- The residual-core slot of `Pack.combineCoreParts`, parameterized by the linear strong-
expander bound on the residual induced subtype graph. `E` is exactly the set of used route
edges (the union of routes for both sticks and portal pairs). -/
theorem pack_of_expander_cost {C : Finset V} (E : Finset (Sym2 V))
    {s b A R k : ℕ} (hg : ExpansionLoss.Expands G C s)
    (hcap : ∀ x ∈ C, (E.filter (fun e ↦ x ∈ e)).card ≤ b)
    (hs : Fintype.card V ≤ A*s) (hc : s ≤ C.card) (hroom : A^(2*R+1) ≤ Fintype.card V)
    (hA : 64 ≤ A) (hAlog : Nat.log 2 (Fintype.card V) + 1 ≤ A) (hb : 2*b ≤ s)
    (hcost : ExpansionLoss.Expands (resid G C E) univ (s-b) →
         64 ≤ 4*A → Nat.log 2 C.card + 1 ≤ 4*A → C.card ≤ 4*A*(s-b) → (4*A)^R ≤ C.card →
         CostLE (resid G C E) k) :
    Pack G ((G.between C C).edgeSet \ (E : Set (Sym2 V))) k := by
  obtain ⟨ha, hl, hh, hr⟩ := local_scale hs hc (card_le_univ C) hroom hA hAlog hb
  have h := hcost (expands hg E hcap) ha hl hh hr
  simpa only [image_edges] using Pack.ofCostLE (hom G C E) (hom_inj G C E) h

end Erdos184.ResidualCore
