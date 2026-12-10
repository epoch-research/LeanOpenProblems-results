import Mathlib

/-!
# A robust induced core of a finite vertex set

We use ordered interedges throughout: the internal count of a vertex set is
thus twice its undirected edge count. The ambient vertex type need not be finite.
-/

namespace Erdos184.Router

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The ordered edge count from `A` to `B` is the sum of the degrees into `B`. -/
theorem card_interedges_eq_sum (A B : Finset V) :
    (G.interedges A B).card = ∑ v ∈ A, (B.filter (G.Adj v)).card := by
  simp only [G.interedges_def, Finset.card_filter, Finset.sum_product]

/-- A uniform lower bound on degrees into `B` gives a lower bound on the cut count. -/
theorem card_mul_le_card_interedges_of_degree {A B : Finset V} {d : ℕ}
    (hd : ∀ v ∈ A, d ≤ (B.filter (G.Adj v)).card) :
    A.card * d ≤ (G.interedges A B).card := by
  rw [card_interedges_eq_sum]
  simpa using Finset.sum_le_sum hd

/-- Reversing all ordered edges exchanges the sides of the cut. -/
theorem card_interedges_comm (A B : Finset V) :
    (G.interedges A B).card = (G.interedges B A).card := by
  have := G.symm
  exact Rel.card_interedges_comm A B


/-- The filter degree used here agrees with the ordinary degree in the induced graph. -/
theorem degree_induce_finset (S : Finset V) (v : S) :
    (G.induce (S : Set V)).degree v = (S.filter (G.Adj v)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  change (S.attach.filter fun w : S ↦ G.Adj v w).card = _
  rw [Finset.filter_attach, Finset.card_map, Finset.card_attach]

/-- Conversion between ordered internal counts and ordinary induced edge counts. -/
theorem card_interedges_self_eq_twice_card_edges (S : Finset V) :
    (G.interedges S S).card = 2 * (G.induce (S : Set V)).edgeFinset.card := by
  rw [card_interedges_eq_sum, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  change _ = ∑ v ∈ S.attach, (G.induce (S : Set V)).degree v
  simp_rw [degree_induce_finset]
  exact (Finset.sum_attach S (fun v ↦ (S.filter (G.Adj v)).card)).symm

variable [DecidableEq V]

theorem card_interedges_union_left {A B : Finset V} (h : Disjoint A B) (T : Finset V) :
    (G.interedges (A ∪ B) T).card = (G.interedges A T).card + (G.interedges B T).card := by
  simp only [card_interedges_eq_sum, Finset.sum_union h]

theorem card_interedges_union_right (T : Finset V) {A B : Finset V} (h : Disjoint A B) :
    (G.interedges T (A ∪ B)).card = (G.interedges T A).card + (G.interedges T B).card := by
  rw [card_interedges_comm G T (A ∪ B), card_interedges_union_left G h,
    card_interedges_comm G A T, card_interedges_comm G B T]

/-- Splitting the internal count leaves two copies of the crossing count. -/
theorem card_interedges_cut {A B : Finset V} (h : Disjoint A B) :
    (G.interedges (A ∪ B) (A ∪ B)).card =
      (G.interedges A A).card + (G.interedges B B).card + 2 * (G.interedges A B).card := by
  rw [card_interedges_union_left G h, card_interedges_union_right G A h,
    card_interedges_union_right G B h, card_interedges_comm G B A]
  omega

/-- Erasing a vertex subtracts twice its internal degree from the ordered count. -/
theorem card_interedges_erase {S : Finset V} {v : V} (hv : v ∈ S) :
    (G.interedges S S).card =
      (G.interedges (S.erase v) (S.erase v)).card + 2 * (S.filter (G.Adj v)).card := by
  have h := card_interedges_cut G (A := {v}) (B := S.erase v)
    (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _))
  rw [Finset.singleton_union, Finset.insert_erase hv, card_interedges_eq_sum G {v} {v},
    card_interedges_eq_sum G {v} (S.erase v)] at h
  simpa [Finset.filter_erase, Finset.filter_singleton, G.irrefl] using h

omit [DecidableEq V] in
/-- Pick a smallest subset with a specified property. -/
private theorem exists_min_card_subset {Z : Finset V} {Q : Finset V → Prop} (hZ : Q Z) :
    ∃ P ⊆ Z, Q P ∧ ∀ S ⊆ Z, Q S → P.card ≤ S.card := by
  classical
  let F := Z.powerset.filter Q
  have memF (S : Finset V) : S ∈ F ↔ S ⊆ Z ∧ Q S := by simp [F]
  obtain ⟨P, hP, hmin⟩ := F.exists_min_image Finset.card ⟨Z, (memF Z).2 ⟨by rfl, hZ⟩⟩
  exact ⟨P, ((memF P).1 hP).1, ((memF P).1 hP).2,
    fun S hSZ hS ↦ hmin S ((memF S).2 ⟨hSZ, hS⟩)⟩

/-- An average degree strictly greater than `2*d` yields a nonempty induced
core of minimum degree strictly greater than `d`. -/
theorem exists_min_degree_core_of_lt {Z : Finset V} {d : ℕ}
    (hd : 2 * d * Z.card < (G.interedges Z Z).card) :
    ∃ P ⊆ Z, P.Nonempty ∧ ∀ v ∈ P, d < (P.filter (G.Adj v)).card := by
  obtain ⟨P, hPZ, hP, hmin⟩ := exists_min_card_subset
    (Q := fun S ↦ 2 * d * S.card < (G.interedges S S).card) hd
  refine ⟨P, hPZ, Finset.nonempty_iff_ne_empty.mpr ?_, ?_⟩
  · rintro rfl
    simp at hP
  · intro v hv
    have hbad : (G.interedges (P.erase v) (P.erase v)).card ≤ 2 * d * (P.erase v).card := by
      by_contra! h
      exact (Finset.card_erase_lt_of_mem hv).not_ge (hmin _ ((Finset.erase_subset _ _).trans hPZ) h)
    rw [← Finset.card_erase_add_one hv, Nat.mul_add, Nat.mul_one, card_interedges_erase G hv] at hP
    omega

/-- Non-strict version of the average-to-minimum degree bound. -/
theorem exists_min_degree_core {Z : Finset V} {d : ℕ} (hZ : Z.Nonempty)
    (hd : 2 * d * Z.card ≤ (G.interedges Z Z).card) :
    ∃ P ⊆ Z, P.Nonempty ∧ ∀ v ∈ P, d ≤ (P.filter (G.Adj v)).card := by
  cases d with
  | zero => exact ⟨Z, by rfl, hZ, fun _ _ ↦ Nat.zero_le _⟩
  | succ d =>
    exact exists_min_degree_core_of_lt G ((Nat.mul_lt_mul_of_pos_right
      (by omega : 2 * d < 2 * (d + 1)) hZ.card_pos).trans_le hd)

/-- Inside a nonempty set of minimum degree at least `32*k`, there is a nonempty
induced core of minimum degree `> 8*k` in which every cut with both sides of
size at least `2*k` has more than `8*k*k` crossing edges. -/
theorem exists_robust_core {Z : Finset V} {k : ℕ} (hk : 0 < k) (hZ : Z.Nonempty)
    (hdeg : ∀ v ∈ Z, 32 * k ≤ (Z.filter (G.Adj v)).card) :
    ∃ P ⊆ Z, P.Nonempty ∧ (∀ v ∈ P, 8 * k < (P.filter (G.Adj v)).card) ∧
      ∀ A B : Finset V, Disjoint A B → A ∪ B = P → 2 * k ≤ A.card → 2 * k ≤ B.card →
        8 * k * k < (G.interedges A B).card := by
  -- With ordered edges the density test is `16*k*(|S| - k) < internal(S)`.
  -- Move the offset to the right to avoid truncated subtraction throughout.
  let good (S : Finset V) : Prop := 2 * k ≤ S.card ∧
    16 * k * S.card < (G.interedges S S).card + 16 * (k * k)
  have hZsize := (hdeg hZ.choose hZ.choose_spec).trans (Finset.card_filter_le ..)
  have hZmass := card_mul_le_card_interedges_of_degree G hdeg
  have hgZ : good Z := by
    refine ⟨by omega, ?_⟩
    calc
      16 * k * Z.card ≤ 32 * k * Z.card := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (G.interedges Z Z).card := by simpa [Nat.mul_comm Z.card] using hZmass
      _ < _ := Nat.lt_add_of_pos_right (by positivity)
  obtain ⟨P, hPZ, ⟨hsize, hmass⟩, hmin⟩ := exists_min_card_subset (Q := good) hgZ
  have hlarge : 2 * k < P.card := by
    by_contra! h
    have heq : P.card = 2 * k := by omega
    have hub := G.card_interedges_le_mul P P
    rw [heq] at hmass hub
    nlinarith only [hub, hmass, Nat.zero_le (k * k)]
  -- Every smaller, size-eligible subset fails the strict density test.
  have small {S : Finset V} (hSP : S ⊆ P) (hlt : S.card < P.card) (hs : 2 * k ≤ S.card) :
      (G.interedges S S).card + 16 * (k * k) ≤ 16 * k * S.card :=
    le_of_not_gt fun h ↦ hlt.not_ge (hmin S (hSP.trans hPZ) ⟨hs, h⟩)
  refine ⟨P, hPZ, Finset.card_pos.mp (by omega), ?_, ?_⟩
  · intro v hv
    have hc := Finset.card_erase_add_one hv
    have he := small (Finset.erase_subset v P) (by omega) (by omega)
    rw [← hc, Nat.mul_add, Nat.mul_one, card_interedges_erase G hv] at hmass
    omega
  · intro A B hd hu hA hB
    have hc : A.card + B.card = P.card :=
      (Finset.card_union_of_disjoint hd).symm.trans (congrArg Finset.card hu)
    have ha := small (S := A) (hu ▸ Finset.subset_union_left) (by omega) hA
    have hb := small (S := B) (hu ▸ Finset.subset_union_right) (by omega) hB
    have hcut := card_interedges_cut G hd
    rw [hu] at hcut
    rw [← hc, Nat.mul_add, hcut] at hmass
    rw [Nat.mul_assoc]
    omega

end Erdos184.Router
