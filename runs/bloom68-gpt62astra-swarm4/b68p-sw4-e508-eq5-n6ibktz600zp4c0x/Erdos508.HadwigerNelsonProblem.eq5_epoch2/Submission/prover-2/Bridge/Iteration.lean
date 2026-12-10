import Mathlib

/-! Countable basis part of the ball-surgery proof, independent of any estimate on
areas of shells. `M` indexes finite-stage models (partition plus persistent pins).
The one-step lifting hypothesis is supplied by §§2–3 of SURGERY.md. -/
namespace BPmin

open Set TopologicalSpace

/-- Iterating the local-paint step actually produces open independent sets of
dense union; no limit of the finite-stage colorings is assumed to be proper. -/
theorem denseOpensOfStep {X L M : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (adj : X → X → Prop) (P : M → L → Set X) (start : M)
    (op : ∀ m i, IsOpen (P m i))
    (indep : ∀ m i, ∀ x ∈ P m i, ∀ y ∈ P m i, ¬ adj x y)
    (step : ∀ m D, IsOpen D → D.Nonempty → ∃ m',
      (∀ i, P m i ⊆ P m' i) ∧ ∃ i, (D ∩ P m' i).Nonempty) :
    ∃ O : L → Set X, (∀ i, IsOpen (O i)) ∧ Dense (⋃ i, O i) ∧
      ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, ¬ adj x y := by
  classical
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_seq_basis X
  have choices (a : M) (n : ℕ) : ∃ b : M, (∀ i, P a i ⊆ P b i) ∧
      ((D n).Nonempty → ∃ i, (D n ∩ P b i).Nonempty) := by
    by_cases h : (D n).Nonempty
    · obtain ⟨b, grow, hit⟩ := step a (D n) (hD.isOpen (Set.mem_range_self _)) h
      exact ⟨b, grow, fun _ ↦ hit⟩
    · exact ⟨a, fun _ ↦ Subset.rfl, fun hd ↦ (h hd).elim⟩
  choose lift grow hit using choices
  let s : ℕ → M := Nat.rec start (fun n a ↦ lift a n)
  have hs (n : ℕ) : s (n+1) = lift (s n) n := rfl
  have monoP (i : L) : Monotone (fun n ↦ P (s n) i) := by
    apply monotone_nat_of_le_succ
    intro n
    exact grow (s n) n i
  refine ⟨fun i ↦ ⋃ n, P (s n) i, fun i ↦ isOpen_iUnion (fun n ↦ op (s n) i), ?_, ?_⟩
  · apply dense_iff_inter_open.mpr
    intro U ou hu
    obtain ⟨_, ⟨n,rfl⟩, hn, sub⟩ := hD.exists_nonempty_subset hu ou
    obtain ⟨i, x, hxD, hxP⟩ := hit (s n) n hn
    exact ⟨x, sub hxD, Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨n+1, hs n ▸ hxP⟩⟩⟩
  · intro i x hx y hy
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hy
    exact indep (s (max n m)) i x (monoP i (le_max_left n m) hn)
      y (monoP i (le_max_right n m) hm)

/-- The plane interface expected by a downstream no-open-dense obstruction. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

def HasOpenDenseFive : Prop := ∃ O : Fin 5 → Set Plane,
  (∀ i, IsOpen (O i)) ∧ Dense (⋃ i, O i) ∧ ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1

theorem planeInterface {M : Type*} (P : M → Fin 5 → Set Plane) (start : M)
    (op : ∀ m i, IsOpen (P m i))
    (indep : ∀ m i, ∀ x ∈ P m i, ∀ y ∈ P m i, dist x y ≠ 1)
    (step : ∀ m D, IsOpen D → D.Nonempty → ∃ m',
      (∀ i, P m i ⊆ P m' i) ∧ ∃ i, (D ∩ P m' i).Nonempty) : HasOpenDenseFive :=
  denseOpensOfStep (fun x y ↦ dist x y = 1) P start op indep step

#print axioms denseOpensOfStep
#print axioms planeInterface

end BPmin
