import Submission.RoutePack
import Submission.ColorSpec

/-! # Routing demands across all clusters and palette halves -/

namespace Erdos184.Dense

/-- The packing budget for one router suffices even if it receives every demand. -/
private theorem route_budget {n q k : ℕ} (hq : 10 ^ 8 ≤ q) (h2 : n ≤ 2 * q ^ 100)
    (hk : k ≤ 2 * q ^ 4) : (q ^ 10 + 2 + 1) * (2 * n * k) ≤ q ^ 62 * q ^ 58 := by
  have hq16 : 16 ≤ q := le_trans (by decide : 16 ≤ 10 ^ 8) hq
  have hq10 : q ≤ q ^ 10 := Nat.le_self_pow (by decide) q
  have hq6 : q ≤ q ^ 6 := Nat.le_self_pow (by decide) q
  calc
    _ ≤ (2 * q ^ 10) * (2 * (2 * q ^ 100) * (2 * q ^ 4)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) hk)
    _ = 16 * q ^ 114 := by ring
    _ ≤ q ^ 6 * q ^ 114 := Nat.mul_le_mul_right _ (hq16.trans hq6)
    _ = q ^ 62 * q ^ 58 := by ring

/-- Restricting the demand indices cannot increase any terminal load. -/
private theorem terminalLoad_subtype_le {W J : Type*} [Fintype J] (x y : J → W)
    (P : J → Prop) [Fintype (Subtype P)] (v : W) :
    terminalLoad (fun i : Subtype P => x i.val) (fun i : Subtype P => y i.val) v ≤
      terminalLoad x y v := by
  classical
  unfold terminalLoad
  apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩

/-- A common edge identifies the cluster and half of its router. -/
private theorem key_of_common_edge {W K : Type*} [Fintype W] {A : SimpleGraph W}
    {cl : W → K} {c : W → Palette} {k k' : K} {t t' : Bool} :
    ∀ e ∈ (router A (cell cl k) c t).edgeSet, e ∈ (router A (cell cl k') c t').edgeSet →
      k = k' ∧ t = t' := by
  rw [Sym2.forall]
  intro u v h h'
  rw [SimpleGraph.mem_edgeSet] at h h'
  exact ⟨(mem_cell.mp h.2.1).symm.trans (mem_cell.mp h'.2.1), h.2.2.2.1.symm.trans h'.2.2.2.1⟩

open scoped Classical in
/-- Route all demands as pairwise edge-disjoint paths in their prescribed routers. -/
theorem route_all {W K J : Type*} [Fintype W] [Fintype K] [Fintype J]
    (A : SimpleGraph W) (cl : W → K) (c : W → Palette) (n q : ℕ)
    (hq : 10 ^ 8 ≤ q) (h2 : n ≤ 2 * q ^ 100) (hk : Fintype.card K ≤ 2 * q ^ 4)
    (hrouter : ∀ k b, RobustRouter (router A (cell cl k) c b)
      ((cell cl k).filter (fun v => (c v).1 = b)) (q ^ 10 + 2) (q ^ 58) (2 * (q ^ 62 + q ^ 42)))
    (x y : J → W) (κ : J → K) (b : J → Bool)
    (hxκ : ∀ i, cl (x i) = κ i) (hyκ : ∀ i, cl (y i) = κ i)
    (hxb : ∀ i, (c (x i)).1 = b i) (hyb : ∀ i, (c (y i)).1 = b i)
    (hj : Fintype.card J ≤ 2 * n * Fintype.card K) (hload : ∀ v, terminalLoad x y v ≤ q ^ 42) :
    ∃ p : ∀ i, (router A (cell cl (κ i)) c (b i)).Walk (x i) (y i),
      (∀ i, (p i).IsPath) ∧ Pairwise (fun i j => Disjoint (p i).edges.toFinset (p j).edges.toFinset) := by
  classical
  let I (k : K) (t : Bool) := {i : J // κ i = k ∧ b i = t}
  have packed (k : K) (t : Bool) : ∃ paths : ∀ i : I k t,
      (router A (cell cl k) c t).Walk (x i.val) (y i.val),
      (∀ i, (paths i).IsPath ∧ (paths i).length ≤ q ^ 10 + 2) ∧
      ∀ i j, i ≠ j → Disjoint (paths i).edges.toFinset (paths j).edges.toFinset := by
    apply pack_of_robustRouter _ ((cell cl k).filter fun v => (c v).1 = t) _ _ _
      (q ^ 62) (q ^ 58) (q ^ 42)
    · intro i
      exact Finset.mem_filter.mpr ⟨mem_cell.mpr ((hxκ i.val).trans i.property.1),
        (hxb i.val).trans i.property.2⟩
    · intro i
      exact Finset.mem_filter.mpr ⟨mem_cell.mpr ((hyκ i.val).trans i.property.1),
        (hyb i.val).trans i.property.2⟩
    · intro v
      exact (terminalLoad_subtype_le x y _ v).trans (hload v)
    · have hqpos : 0 < q := lt_of_lt_of_le (by decide : 0 < 10 ^ 8) hq
      exact pow_pos hqpos _
    · have hI : Fintype.card (I k t) ≤ Fintype.card J :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      exact (Nat.mul_le_mul_left _ (hI.trans hj)).trans (route_budget hq h2 hk)
    · exact hrouter k t
  choose paths hp hd using packed
  let p (i : J) := paths (κ i) (b i) ⟨i, rfl, rfl⟩
  refine ⟨p, fun i => (hp (κ i) (b i) ⟨i, rfl, rfl⟩).1, ?_⟩
  intro i j hij
  by_cases h : κ i = κ j ∧ b i = b j
  · -- Express both paths in the same fiber to apply its packing certificate.
    have edges_eq (k : K) (t : Bool) (hj' : κ j = k ∧ b j = t) :
        (p j).edges = (paths k t ⟨j, hj'⟩).edges := by
      rcases hj' with ⟨rfl, rfl⟩
      rfl
    rw [edges_eq (κ i) (b i) ⟨h.1.symm, h.2.symm⟩]
    exact hd (κ i) (b i) ⟨i, rfl, rfl⟩ ⟨j, h.1.symm, h.2.symm⟩
      (fun e => hij (congrArg Subtype.val e))
  · exact Finset.disjoint_left.mpr fun e hi hj' => h (key_of_common_edge e
      ((p i).edges_subset_edgeSet (List.mem_toFinset.mp hi))
      ((p j).edges_subset_edgeSet (List.mem_toFinset.mp hj')))

end Erdos184.Dense
