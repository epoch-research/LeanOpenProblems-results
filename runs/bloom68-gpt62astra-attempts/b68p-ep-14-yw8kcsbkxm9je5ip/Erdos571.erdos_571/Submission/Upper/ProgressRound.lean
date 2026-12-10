import Submission.Upper.ProgressFlower

/-! # Paying for a marking round

The bin count times the extension multiplicity is the actual interval fee.
The extra cost of discarding non-through originals is bounded uniformly over
all interval ranks, before the host and the sequence of intervals are known.
-/

namespace Erdos571.Hub.Mark
open Finset SimpleGraph Batch

variable {h k : ℕ} {a : Hubs h → ℕ}

/-- Additive loss in units of the common host budget `L`. -/
def roundLoss (a : Hubs h → ℕ) (k s P : ℕ) : ℕ :=
  (range (Fintype.card (Role a k) + 1)).sup (flowerCost P) * Interval.feeConst k s

open Classical in
private theorem paid_petals {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (B : Interval h) (hk : 2 ≤ k) (O : Finset (Interval.Row a k G)) (s P q D L : ℕ)
    (typed : TypedOn O (fun g ↦ ⇑g)) (light : ∀ g ∈ O, Light (template a k) G k s g)
    (hs : s ≤ P) (htwo : 2 ≤ P) (deg : ∀ v, G.degree v ≤ D)
    (budget : (Fintype.card V)^(1+B.Y a)*D^(Interval.b a k-(k*B.Y a+B.u)) ≤ L)
    (large : roundLoss a k s P * L + 2^(h+1)*q < O.card) :
    ∃ C ⊆ B.inside, C.Nonempty ∧ ∃ A' ⊆ O, q < A'.card ∧ ∀ f ∈ A', Petals B hk C O f P := by
  classical
  have flower_le : flowerCost P (B.roles (a:=a) hk).card ≤
      (range (Fintype.card (Role a k) + 1)).sup (flowerCost P) :=
    le_sup (mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)))
  have fee := B.fee hk O D s deg typed light
  rw [Nat.mul_assoc] at fee
  have paid := fee.trans (Nat.mul_le_mul_left (Interval.feeConst k s) budget)
  apply uniform_petals B hk O s P q typed light hs htwo
  apply lt_of_le_of_lt (Nat.add_le_add_right ?_ _) large
  calc _ = flowerCost P (B.roles (a:=a) hk).card * ((O.image (B.rowKey hk)).card * B.maxMult hk O) := by ac_rfl
       _ ≤ (range (Fintype.card (Role a k) + 1)).sup (flowerCost P) * (Interval.feeConst k s * L) :=
         Nat.mul_le_mul flower_le paid
       _ = roundLoss a k s P * L := (Nat.mul_assoc ..).symm

/-- Choose one move *after* uniformizing the colour. Thus its new root names
are common to the entire surviving subfamily. The old certificates used by
a join still range over the full current family, not just the survivors. -/
theorem certified_round {hk : 2 ≤ k} (moves : HasMoves a hk) (joins : Joins a hk)
    {n D L s P q t old : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {O : Finset (Interval.Row a k G)} {M : Finset (Hubs h)} {lab : Root a → Role a k}
    (legal : Legal M lab) (incomplete : M ≠ univ)
    (typed : TypedOn O (fun g ↦ ⇑g)) (light : ∀ g ∈ O, Light (template a k) G k s g)
    (deg : ∀ v, G.degree v ≤ D)
    (budget : ∀ B : Interval h, n^(1+B.Y a)*D^(Interval.b a k-(k*B.Y a+B.u)) ≤ L)
    (hs : s ≤ P) (htwo : 2 ≤ P) (ht : t ≤ P)
    (room : (2*t+1)*Fintype.card (Role a k) < old)
    (large : roundLoss a k s P * L + 2^(h+1)*q < O.card) (cert : ∀ f ∈ O, Cert G M lab f old) :
    ∃ M' lab', Legal M' lab' ∧ M'ᶜ.card < Mᶜ.card ∧
      ∃ A' ⊆ O, q < A'.card ∧ ∀ f ∈ A', Cert G M' lab' f t := by
  obtain ⟨B,disj,chooseMove⟩ := moves M lab legal incomplete
  obtain ⟨C,hC,hn,A',sub,big,petals⟩ := paid_petals B hk O s P q D L typed light hs htwo deg
    (by simpa only [Fintype.card_fin] using budget B) large
  obtain ⟨mv⟩ := chooseMove C hC hn
  refine ⟨M ∪ C,mv.newLab,mv.legal,?_,A',sub,big,fun f hf ↦ ?_⟩
  · obtain ⟨i,hi⟩ := hn
    apply card_lt_card (compl_ssubset_compl.mpr ((ssubset_iff_of_subset subset_union_left).mpr ?_))
    exact ⟨i,mem_union_right _ hi,fun hM ↦ disjoint_left.mp disj hM (hC hi)⟩
  · exact joins M C B lab mv n G O f P t old typed (petals f hf) ht room cert

end Erdos571.Hub.Mark
