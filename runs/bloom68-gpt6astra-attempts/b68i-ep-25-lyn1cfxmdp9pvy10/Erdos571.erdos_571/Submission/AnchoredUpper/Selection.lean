import Submission.AnchoredUpper.Packing

/-! # Role selection, fixed anchors, and private packing -/

namespace Erdos571Proof
namespace AnchoredUpper

open SimpleGraph
open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [Nonempty V]

/-- Role-color averaging, averaging over ordered anchors, and greedy packing
lose only fixed factors and the necessary factor `n²`. -/
theorem select_private_paths (f : ℕ → ℕ) (hf : 1 ≤ f 1) {k : ℕ} (hk : 0 < k) :
    ∃ (color : V → Fin (k + 3)) (x y : V) (T : Finset (Path G (k + 2))),
      (∀ p ∈ T, p.initial = x) ∧ (∀ p ∈ T, p.terminal = y) ∧
      (∀ p ∈ T, ∀ i, color (p i) = i) ∧
      (T : Set (Path G (k + 2))).Pairwise Compatible ∧
      Nat.card {p : Path G (k + 2) // Clean f k p} ≤
        (k + 3) ^ (k + 3) * Fintype.card V ^ 2 * packingBudget f k * T.card := by
  classical
  let A := Finset.univ.filter (Clean f k : Path G (k + 2) → Prop)
  obtain ⟨color, hc⟩ := role_color_averaging_fintype A
    (fun (p : Path G (k + 2)) i => p i) (fun p _ => p.injective)
  let R := A.filter (fun p => ∀ i, color (p i) = i)
  let fiber (z : V × V) := R.filter (fun p => (p.initial, p.terminal) = z)
  obtain ⟨z, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun z => (fiber z).card)
    Finset.univ_nonempty
  have hsum : R.card ≤ Fintype.card V ^ 2 * (fiber z).card := by
    calc
      R.card = ∑ a : V × V, (fiber a).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
      _ ≤ ∑ _a : V × V, (fiber z).card := Finset.sum_le_sum hmax
      _ = _ := by simp [pow_two]
  have hfiber (p : Path G (k + 2)) (hp : p ∈ fiber z) :
      Clean f k p ∧ (∀ i, color (p i) = i) ∧ p.initial = z.1 ∧ p.terminal = z.2 := by
    obtain ⟨hpR, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpA, hcol⟩ := Finset.mem_filter.mp hpR
    exact ⟨(Finset.mem_filter.mp hpA).2, hcol, congrArg Prod.fst he, congrArg Prod.snd he⟩
  obtain ⟨T, hT, hpair, hcard⟩ := private_packing f hf hk (fiber z) color z.1 z.2
    (fun p hp => (hfiber p hp).1) (fun p hp => (hfiber p hp).2.2.1)
    (fun p hp => (hfiber p hp).2.2.2) (fun p hp => (hfiber p hp).2.1)
  refine ⟨color, z.1, z.2, T, (fun p hp => (hfiber p (hT hp)).2.2.1),
    (fun p hp => (hfiber p (hT hp)).2.2.2), (fun p hp => (hfiber p (hT hp)).2.1), hpair, ?_⟩
  calc
    _ = A.card := by simp only [A, Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ ≤ (k + 3) ^ (k + 3) * R.card := by
      convert hc using 1
      simp only [R, Fintype.card_fin, Nat.add_assoc]
      congr 1
      congr 1
      ext p
      simp
    _ ≤ (k + 3) ^ (k + 3) * (Fintype.card V ^ 2 * (packingBudget f k * T.card)) :=
      Nat.mul_le_mul_left _ (hsum.trans (Nat.mul_le_mul_left _ hcard))
    _ = _ := by ring

end AnchoredUpper
end Erdos571Proof
