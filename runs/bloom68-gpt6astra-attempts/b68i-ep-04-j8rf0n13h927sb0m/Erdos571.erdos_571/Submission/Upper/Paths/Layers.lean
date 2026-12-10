import Submission.Upper.Paths.Counting

/-!
# First-crossing layers

The recursive counting proof below is equivalent to the first-crossing walk
argument in manuscript Lemma 2. It deliberately counts all walks, not only
simple paths. It uses the manuscript's (slightly slack) threshold `k D Δ^(k-1)`.
-/

open Finset
open Classical

set_option backward.isDefEq.respectTransparency false

namespace Erdos571Proof.Paths

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `layer G Y D i` consists of vertices with at least `D` neighbours in the
preceding layer; the zeroth layer is `Y`. -/
noncomputable def layer (Y : Set V) (D : ℕ) : ℕ → Finset V
  | 0 => Finset.univ.filter (fun v => v ∈ Y)
  | i + 1 => Finset.univ.filter fun v => D ≤ (G.neighborFinset v ∩ layer Y D i).card

@[simp] theorem mem_layer_zero (Y : Set V) (D : ℕ) (v : V) :
    v ∈ layer G Y D 0 ↔ v ∈ Y := by simp [layer]

@[simp] theorem mem_layer_succ (Y : Set V) (D i : ℕ) (v : V) :
    v ∈ layer G Y D (i + 1) ↔ D ≤ (G.neighborFinset v ∩ layer G Y D i).card := by
  simp [layer]

variable {G}

omit [DecidableRel G.Adj] in
/-- No zero-step walk from a vertex outside `Y` ends in `Y`. -/
theorem card_walkFromTo_zero_of_not_mem (Y : Set V) (z : V) (hz : z ∉ Y) :
    Fintype.card (WalkFromTo G 0 z Y) = 0 := by
  let : IsEmpty (WalkFromTo G 0 z Y) := ⟨fun p => by
    apply hz
    rw [← p.property.1]
    exact p.property.2⟩
  simp

/-- Recursive first-crossing bound: a vertex outside the `k`th layer starts at
most `k D Δ^(k-1)` walks into `Y`. No lower bound on `Δ` or `D` is assumed. -/
theorem card_walkFromTo_le_of_not_mem_layer {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ)
    (Y : Set V) (D k : ℕ) (z : V) (hz : z ∉ layer G Y D k) :
    Fintype.card (WalkFromTo G k z Y) ≤ k * D * Δ ^ (k - 1) := by
  induction k generalizing z with
  | zero =>
    have hz' : z ∉ Y := by simpa using hz
    simp [card_walkFromTo_zero_of_not_mem Y z hz']
  | succ k ih =>
    let good : Finset (G.neighborSet z) := Finset.univ.filter fun v => v.val ∈ layer G Y D k
    have hgood : good.card ≤ D := by
      have hcard : good.card = (G.neighborFinset z ∩ layer G Y D k).card := by
        rw [← Finset.card_image_of_injective good Subtype.val_injective]
        congr 1
        ext v
        simp [good, and_comm]
      rw [hcard]
      have hh : ¬ D ≤ (G.neighborFinset z ∩ layer G Y D k).card := by
        simpa only [mem_layer_succ] using hz
      omega
    have hpoint (v : G.neighborSet z) :
        Fintype.card (WalkFromTo G k v.val Y) ≤
          (if v.val ∈ layer G Y D k then Δ ^ k else 0) + k * D * Δ ^ (k - 1) := by
      by_cases hv : v.val ∈ layer G Y D k
      · simp only [hv, if_true]
        exact (card_walkFromTo_le hΔ k v.val Y).trans (Nat.le_add_right _ _)
      · simpa only [hv, if_false, Nat.zero_add] using ih v.val hv
    calc
      _ ≤ ∑ v : G.neighborSet z, Fintype.card (WalkFromTo G k v.val Y) :=
        card_walkFromTo_succ_le z Y k
      _ ≤ ∑ v : G.neighborSet z,
          ((if v.val ∈ layer G Y D k then Δ ^ k else 0) + k * D * Δ ^ (k - 1)) :=
        Finset.sum_le_sum fun v _ => hpoint v
      _ = good.card * Δ ^ k + G.degree z * (k * D * Δ ^ (k - 1)) := by
        rw [Finset.sum_add_distrib]
        simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Finset.card_univ,
          G.card_neighborSet_eq_degree]
        rfl
      _ ≤ D * Δ ^ k + Δ * (k * D * Δ ^ (k - 1)) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hgood) (Nat.mul_le_mul_right _ (hΔ z))
      _ = (k + 1) * D * Δ ^ (k + 1 - 1) := by
        cases k with
        | zero => simp
        | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring

/-- Many simple paths force the root into the required layer. -/
theorem mem_layer_of_many_paths {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ)
    (Y : Set V) (D k : ℕ) (z : V)
    (hpaths : k * D * Δ ^ (k - 1) < Fintype.card (PathFromTo G k z Y)) :
    z ∈ layer G Y D k := by
  by_contra hz
  have hupper := card_walkFromTo_le_of_not_mem_layer hΔ Y D k z hz
  have hsimple := card_pathFromTo_le_walkFromTo (G := G) k z Y
  omega

end Erdos571Proof.Paths
