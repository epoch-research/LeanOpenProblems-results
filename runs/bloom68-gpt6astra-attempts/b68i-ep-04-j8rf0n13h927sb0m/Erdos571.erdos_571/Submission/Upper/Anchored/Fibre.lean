import Submission.Upper.Anchored.TransferCopy

/-! # Multiplicities in a fixed-anchor fibre

Every bound in this file counts good segments, not all paths.
-/

open SimpleGraph Finset
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Erdos571Proof.Anchored
open Paths

variable {W : Type*} [Fintype W] {G : SimpleGraph W} {m : ℕ}

def middleIndex (i : Fin (m - 1)) : Fin (m + 3) := ⟨i.val + 2, by omega⟩

/-- The replacement path between the two middle branch vertices. -/
def middle (p : Path G (m + 2)) : Path G m := p.segment 1 m (by omega)

@[simp] theorem middle_start (p : Path G (m + 2)) : (middle p).start = p ⟨1, by omega⟩ := rfl
@[simp] theorem middle_finish (p : Path G (m + 2)) : (middle p).finish = p ⟨m + 1, by omega⟩ := by
  change p ⟨1 + m, by omega⟩ = _
  congr 1
  exact Fin.ext (by simp [Nat.add_comm])

theorem middle_left_spoke (p : Path G (m + 2)) : G.Adj p.start (middle p).start := p.consecutive 0

theorem middle_right_spoke (p : Path G (m + 2)) : G.Adj p.finish (middle p).finish := by
  have hh := (p.consecutive ⟨m + 1, by omega⟩).symm
  rw [middle_finish]
  exact hh

theorem mem_middle_internal (p : Path G (m + 2)) (w : W) :
    w ∈ (middle p).internal ↔ ∃ i : Fin (m - 1), p ⟨i.val + 2, by omega⟩ = w := by
  constructor
  · intro hw
    obtain ⟨i, hi0, him, hi⟩ := (Path.mem_internal _ _).mp hw
    refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
    change p ⟨1 + i.val, by omega⟩ = w at hi
    convert hi using 1 <;> congr 1 <;> apply Fin.ext <;> dsimp <;> omega
  · rintro ⟨i, hi⟩
    apply (Path.mem_internal _ _).mpr
    refine ⟨⟨i.val + 1, by omega⟩, by simp, by dsimp; omega, ?_⟩
    change p ⟨1 + (i.val + 1), by omega⟩ = w
    convert hi using 1 <;> congr 1 <;> apply Fin.ext <;> dsimp <;> omega

theorem Retained.middle_internal {φ : W → Fin 4} {p : Path G (m + 2)}
    (hp : Retained φ m p) {w : W} (hw : w ∈ (middle p).internal) : φ w = 2 := by
  obtain ⟨i, rfl⟩ := (mem_middle_internal p w).mp hw
  exact hp.interior i

/-- With both outer endpoints fixed, a long path is determined by its middle. -/
theorem middle_injective_on (P : Finset (Path G (m + 2))) (a b : W)
    (hend : ∀ p ∈ P, p.start = a ∧ p.finish = b) : Set.InjOn middle (P : Set (Path G (m + 2))) := by
  intro p hp q hq hpq
  ext i
  by_cases hi0 : i.val = 0
  · have hi : i = 0 := Fin.ext hi0
    simpa only [hi, Path.start] using (hend p hp).1.trans (hend q hq).1.symm
  by_cases hil : i.val = m + 2
  · have hi : i = Fin.last (m + 2) := Fin.ext hil
    simpa only [hi, Path.finish] using (hend p hp).2.trans (hend q hq).2.symm
  · have hh := congrArg (fun r : Path G m => r ⟨i.val - 1, by omega⟩) hpq
    change p ⟨1 + (i.val - 1), by omega⟩ = q ⟨1 + (i.val - 1), by omega⟩ at hh
    have hi : (⟨1 + (i.val - 1), by omega⟩ : Fin (m + 3)) = i := Fin.ext (by dsimp; omega)
    simpa only [hi] using hh

theorem middle_key_count (f : ℕ → ℕ) (hf : ∀ k, 1 ≤ f k)
    (P : Finset (Path G (m + 2))) (a b : W)
    (hend : ∀ p ∈ P, p.start = a ∧ p.finish = b)
    (hclean : ∀ p ∈ P, Clean f m p) (key : W × W) :
    (P.filter fun p => (middle p).endpoints = key).card ≤ f m := by
  let Q := P.filter fun p => (middle p).endpoints = key
  have hi : Set.InjOn middle (Q : Set (Path G (m + 2))) := by
    intro p hp q hq hpq
    exact middle_injective_on P a b hend (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hpq
  rw [← Finset.card_image_of_injOn hi]
  apply card_good_family_le f hf _ key.1 key.2
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hqP, hkey⟩ := Finset.mem_filter.mp hq
  exact ⟨hclean q hqP 1 m (by omega) le_rfl, congrArg Prod.fst hkey, congrArg Prod.snd hkey⟩

/-- A fixed middle internal vertex occurs at most `(m-1) f_m^2` times. -/
theorem middle_label_count (f : ℕ → ℕ) (hf : ∀ k, 1 ≤ f k) (hmono : Monotone f)
    (P : Finset (Path G (m + 2))) (a b : W)
    (hend : ∀ p ∈ P, p.start = a ∧ p.finish = b)
    (hclean : ∀ p ∈ P, Clean f m p) (w : W) :
    (P.filter fun p => w ∈ (middle p).internal).card ≤ (m - 1) * (f m) ^ 2 := by
  have hcover : (P.filter fun p => w ∈ (middle p).internal) ⊆
      Finset.univ.biUnion (fun i : Fin (m - 1) => P.filter fun p => p (middleIndex i) = w) := by
    intro p hp
    obtain ⟨hp, hw⟩ := Finset.mem_filter.mp hp
    obtain ⟨i, hi⟩ := (mem_middle_internal p w).mp hw
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp, hi⟩⟩
  have hpos (i : Fin (m - 1)) : (P.filter fun p => p (middleIndex i) = w).card ≤ (f m) ^ 2 := by
    let Q : Finset (Path G (m + 2)) := P.filter fun p => p (middleIndex i) = w
    have hh : Q.card ≤ f (i.val + 2) * f (m + 2 - (i.val + 2)) := by
      apply card_split_good_le (G := G) (k := m + 2) f hf Q a b w (i.val + 2) (by omega)
      · intro p hp
        obtain ⟨hp, hw⟩ := Finset.mem_filter.mp hp
        exact ⟨(hend p hp).1, (hend p hp).2, hw⟩
      · intro p hp
        exact hclean p (Finset.mem_filter.mp hp).1 0 (i.val + 2) (by omega) (by omega)
      · intro p hp
        exact hclean p (Finset.mem_filter.mp hp).1 (i.val + 2) (m + 2 - (i.val + 2)) (by omega) (by omega)
    apply hh.trans
    simpa only [pow_two] using Nat.mul_le_mul (hmono (by omega : i.val + 2 ≤ m))
      (hmono (by omega : m + 2 - (i.val + 2) ≤ m))
  calc
    _ ≤ (Finset.univ.biUnion (fun i : Fin (m - 1) => P.filter fun p => p (middleIndex i) = w)).card :=
      Finset.card_le_card hcover
    _ ≤ ∑ i : Fin (m - 1), (P.filter fun p => p (middleIndex i) = w).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin (m - 1), (f m) ^ 2 := Finset.sum_le_sum fun i _ => hpos i
    _ = _ := by simp

/-- The deletion cost in the fixed-anchor greedy selection. -/
def packingLoss (f : ℕ → ℕ) (m : ℕ) := (m - 1) * ((m - 1) * (f m) ^ 2) + f m

theorem select_anchor_fibre (f : ℕ → ℕ) (hf : ∀ k, 1 ≤ f k) (hmono : Monotone f)
    (P : Finset (Path G (m + 2))) (a b : W)
    (hend : ∀ p ∈ P, p.start = a ∧ p.finish = b)
    (hclean : ∀ p ∈ P, Clean f m p) :
    ∃ S ⊆ P, (S : Set (Path G (m + 2))).Pairwise
        (fun p q => Disjoint (middle p).internal (middle q).internal) ∧
      Set.InjOn (fun p => (middle p).endpoints) (S : Set (Path G (m + 2))) ∧
      P.card ≤ S.card * packingLoss f m := by
  apply exists_disjoint_labels_distinct_keys P (fun p => (middle p).internal)
    (fun p => (middle p).endpoints) (m - 1) ((m - 1) * (f m) ^ 2) (f m)
    (fun p _ => le_of_eq (middle p).card_internal)
    (middle_label_count f hf hmono P a b hend hclean)
  intro e
  convert middle_key_count f hf P a b hend hclean e using 1 <;> congr!

end Erdos571Proof.Anchored
