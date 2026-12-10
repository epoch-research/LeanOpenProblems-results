import Submission.AnchoredUpper.CleanPaths

/-! # Globally private packing of clean paths with fixed anchors -/

namespace Erdos571Proof
namespace AnchoredUpper

open SimpleGraph
open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V}

/-- The two branch roles inside a length-`k+2` path. -/
def leftRole (k : ℕ) : Fin (k + 3) := ⟨1, by omega⟩
def rightRole (k : ℕ) : Fin (k + 3) := ⟨k + 1, by omega⟩
def privateRole (k : ℕ) (i : Fin (k - 1)) : Fin (k + 3) := ⟨i.val + 2, by omega⟩

def branchPair {k : ℕ} (p : Path G (k + 2)) : V × V := (p (leftRole k), p (rightRole k))

def middle {k : ℕ} (p : Path G (k + 2)) : Path G k := p.subpath 1 k (by omega)

@[simp] theorem middle_initial {k : ℕ} (p : Path G (k + 2)) :
    (middle p).initial = p (leftRole k) := rfl
@[simp] theorem middle_terminal {k : ℕ} (p : Path G (k + 2)) :
    (middle p).terminal = p (rightRole k) := by
  simp only [middle, Path.terminal_subpath, rightRole, Nat.add_comm 1 k]
@[simp] theorem middle_inner {k : ℕ} (p : Path G (k + 2)) (i : Fin (k - 1)) :
    middle p ⟨i.val + 1, by omega⟩ = p (privateRole k i) := by
  simp only [middle, Path.subpath_apply, privateRole]
  apply congrArg p
  apply Fin.ext
  dsimp
  omega

theorem middle_injective_on_anchors {k : ℕ} {p q : Path G (k + 2)}
    (hx : p.initial = q.initial) (hy : p.terminal = q.terminal)
    (hm : middle p = middle q) : p = q := by
  ext i
  by_cases hi : i.val = 0
  · have he : i = 0 := Fin.ext hi
    simpa only [he, Path.initial] using hx
  · by_cases hj : i.val = k + 2
    · have he : i = Fin.last (k + 2) := Fin.ext hj
      simpa only [he, Path.terminal] using hy
    · have hh := congrArg (fun r : Path G k => r ⟨i.val - 1, by omega⟩) hm
      simpa only [middle, Path.subpath_apply, Nat.add_sub_of_le (by omega : 1 ≤ i.val)] using hh

/-- Distinct packed paths may share branch vertices, but not branch pairs and
not any private vertex, even at different positions. -/
def Compatible {k : ℕ} (p q : Path G (k + 2)) : Prop :=
  branchPair p ≠ branchPair q ∧
    ∀ i j : Fin (k - 1), p (privateRole k i) ≠ q (privateRole k j)

/-- Exact conflict budget: one endpoint-pair fiber, plus one split fiber for
each of the private roles. The sum is empty when `k = 1`. -/
def packingBudget (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  f k + ∑ i : Fin (k - 1), f (i.val + 2) * f (k - i.val)

variable [Fintype V]

open Classical in
/-- Fixed anchors and branch pair leave at most `f k` clean middle paths. -/
theorem card_branch_fiber_le (f : ℕ → ℕ) (hf : 1 ≤ f 1) {k : ℕ} (hk : 0 < k)
    (A : Finset (Path G (k + 2))) (x y : V)
    (hclean : ∀ p ∈ A, Clean f k p) (hx : ∀ p ∈ A, p.initial = x)
    (hy : ∀ p ∈ A, p.terminal = y) (u v : V) :
    (A.filter (fun p => branchPair p = (u, v))).card ≤ f k := by
  classical
  let M := {p : Path G k // Good f p ∧ p.initial = u ∧ p.terminal = v}
  let map : (A.filter (fun p => branchPair p = (u, v))) → M := fun p =>
    ⟨middle p.1, hclean p.1 (Finset.mem_filter.mp p.2).1 1 k le_rfl (by omega),
      by simpa only [middle_initial, branchPair] using congrArg Prod.fst (Finset.mem_filter.mp p.2).2,
      by simpa only [middle_terminal, branchPair] using congrArg Prod.snd (Finset.mem_filter.mp p.2).2⟩
  have hinj : Function.Injective map := by
    intro p q he
    apply Subtype.ext
    exact middle_injective_on_anchors
      ((hx _ (Finset.mem_filter.mp p.2).1).trans (hx _ (Finset.mem_filter.mp q.2).1).symm)
      ((hy _ (Finset.mem_filter.mp p.2).1).trans (hy _ (Finset.mem_filter.mp q.2).1).symm)
      (congrArg Subtype.val he)
  calc
    _ ≤ Nat.card M := by simpa only [Nat.card_eq_finsetCard] using Nat.card_le_card_of_injective map hinj
    _ ≤ f k := GoodPaths.card_good_endpoints_le f hf hk u v

open Classical in
/-- At an internal role, split at that vertex into two good pieces, both of
length at most `k`. This bound is global over all branch pairs. -/
theorem card_private_fiber_le (f : ℕ → ℕ) (hf : 1 ≤ f 1) {k : ℕ}
    (A : Finset (Path G (k + 2))) (x y : V)
    (hclean : ∀ p ∈ A, Clean f k p) (hx : ∀ p ∈ A, p.initial = x)
    (hy : ∀ p ∈ A, p.terminal = y) (i : Fin (k - 1)) (z : V) :
    (A.filter (fun p => p (privateRole k i) = z)).card ≤ f (i.val + 2) * f (k - i.val) := by
  classical
  let L := {q : Path G (i.val + 2) // Good f q ∧ q.initial = x ∧ q.terminal = z}
  let R := {q : Path G (k - i.val) // Good f q ∧ q.initial = z ∧ q.terminal = y}
  let split : (A.filter (fun p => p (privateRole k i) = z)) → L × R := fun p =>
    (⟨p.1.subpath 0 (i.val + 2) (by omega),
      hclean p.1 (Finset.mem_filter.mp p.2).1 0 (i.val + 2) (by omega) (by omega),
      hx p.1 (Finset.mem_filter.mp p.2).1,
      by simpa only [Path.terminal_subpath, Nat.zero_add, privateRole] using
        (Finset.mem_filter.mp p.2).2⟩,
    ⟨p.1.subpath (i.val + 2) (k - i.val) (by omega),
      hclean p.1 (Finset.mem_filter.mp p.2).1 (i.val + 2) (k - i.val) (by omega) (by omega),
      (Finset.mem_filter.mp p.2).2,
      by simpa only [Path.terminal, Path.subpath_apply, Fin.last,
        show i.val + 2 + (k - i.val) = k + 2 by omega] using hy p.1 (Finset.mem_filter.mp p.2).1⟩)
  have hinj : Function.Injective split := by
    intro p q he
    apply Subtype.ext
    ext j
    by_cases hj : j.val ≤ i.val + 2
    · have hh := congrArg (fun r : L × R => r.1.1 ⟨j.val, by omega⟩) he
      simpa only [split, Path.subpath_apply, Nat.zero_add] using hh
    · have hh := congrArg (fun r : L × R => r.2.1 ⟨j.val - (i.val + 2), by omega⟩) he
      simpa only [split, Path.subpath_apply, Nat.add_sub_of_le (by omega : i.val + 2 ≤ j.val)] using hh
  calc
    _ ≤ Nat.card (L × R) := by
      simpa only [Nat.card_eq_finsetCard] using Nat.card_le_card_of_injective split hinj
    _ = Nat.card L * Nat.card R := Nat.card_prod _ _
    _ ≤ f (i.val + 2) * f (k - i.val) :=
      Nat.mul_le_mul (GoodPaths.card_good_endpoints_le f hf (by omega) x z)
        (GoodPaths.card_good_endpoints_le f hf (by omega) z y)

/-- Greedy selection is globally private, not a matching on branch vertices. -/
theorem private_packing (f : ℕ → ℕ) (hf : 1 ≤ f 1) {k : ℕ} (hk : 0 < k)
    (A : Finset (Path G (k + 2))) (color : V → Fin (k + 3)) (x y : V)
    (hclean : ∀ p ∈ A, Clean f k p) (hx : ∀ p ∈ A, p.initial = x)
    (hy : ∀ p ∈ A, p.terminal = y)
    (hcolor : ∀ p ∈ A, ∀ i, color (p i) = i) :
    ∃ T : Finset (Path G (k + 2)), T ⊆ A ∧
      (T : Set (Path G (k + 2))).Pairwise Compatible ∧
      A.card ≤ packingBudget f k * T.card := by
  classical
  let C : Path G (k + 2) → Path G (k + 2) → Prop := fun p q =>
    branchPair p = branchPair q ∨
      ∃ i j : Fin (k - 1), p (privateRole k i) = q (privateRole k j)
  have hbound : ∀ p ∈ A, (A.filter (C p)).card ≤ packingBudget f k := by
    intro p hp
    let E := A.filter (fun q => branchPair q = branchPair p)
    let I (i : Fin (k - 1)) := A.filter (fun q => q (privateRole k i) = p (privateRole k i))
    have hsub : A.filter (C p) ⊆ E ∪ Finset.univ.biUnion I := by
      intro q hq
      obtain ⟨hqA, hq⟩ := Finset.mem_filter.mp hq
      rcases hq with he | ⟨i, j, hij⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqA, he.symm⟩)
      · have hi : i = j := by
          have hh : privateRole k i = privateRole k j :=
            (hcolor p hp _).symm.trans ((congrArg color hij).trans (hcolor q hqA _))
          apply Fin.ext
          have := congrArg Fin.val hh
          dsimp [privateRole] at this
          omega
        subst j
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hqA, hij.symm⟩⟩)
    calc
      _ ≤ (E ∪ Finset.univ.biUnion I).card := Finset.card_le_card hsub
      _ ≤ E.card + (Finset.univ.biUnion I).card := Finset.card_union_le _ _
      _ ≤ f k + ∑ i : Fin (k - 1), (I i).card := Nat.add_le_add
        (card_branch_fiber_le f hf hk A x y hclean hx hy _ _) (Finset.card_biUnion_le)
      _ ≤ packingBudget f k := Nat.add_le_add_left
        (Finset.sum_le_sum (fun i _ => card_private_fiber_le f hf A x y hclean hx hy i _)) _
  obtain ⟨T, hT, hpair, hcard⟩ := finite_greedy_packing A C (packingBudget f k)
    (fun _ _ => Or.inl rfl) (by
      intro p hp q hq h
      rcases h with h | ⟨i, j, h⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨j, i, h.symm⟩) hbound
  refine ⟨T, hT, ?_, hcard⟩
  intro p hp q hq hpq
  have hn := hpair hp hq hpq
  exact ⟨fun he => hn (Or.inl he), fun i j hij => hn (Or.inr ⟨i, j, hij⟩)⟩

end AnchoredUpper
end Erdos571Proof
