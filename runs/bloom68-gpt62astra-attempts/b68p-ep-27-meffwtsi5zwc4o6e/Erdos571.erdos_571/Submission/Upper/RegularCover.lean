import Submission.Upper.Goals
import Mathlib.Combinatorics.SimpleGraph.Regularity.Equitabilise

/-! # Covering the edges incident with a small vertex set

Partition all vertices into `M` nearly equal parts. Adjoining the small
set to each part covers every edge that touches the set. One such
extension therefore accounts for at least the average cost.
-/
namespace TuranLift.RegularProof
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Some extension of `A` has size at most `3n/M` and contains at least
`1/M` of the edges not surviving on the complement of `A`. -/
theorem small_extension (A : Finset V) {M : ℕ} (hM : 0 < M) (hn : M ≤ Fintype.card V)
    (hA : A.card * M ≤ Fintype.card V) :
    ∃ T : Finset V, T.card * M ≤ 3 * Fintype.card V ∧
      G.edgeFinset.card ≤ (G.induce (↑Aᶜ : Set V)).edgeFinset.card + M * (G.induce (T : Set V)).edgeFinset.card := by
  obtain ⟨P, hP, hPM⟩ := Finpartition.exists_equipartition_card_eq (univ : Finset V) hM.ne' (by simpa using hn)
  let E (S : Finset V) := G.edgeFinset.filter fun e => e.toFinset ⊆ S
  let B (p : Finset V) := E (A ∪ p)
  have cover : G.edgeFinset ⊆ E Aᶜ ∪ P.parts.biUnion B := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      intro he
      by_cases hx : x ∈ A
      · obtain ⟨p, hp, hy⟩ := P.exists_mem (mem_univ y)
        exact mem_union_right _ (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨he, by
          simp [Sym2.toFinset_mk_eq, insert_subset_iff, hx, hy]⟩⟩)
      by_cases hy : y ∈ A
      · obtain ⟨p, hp, hx'⟩ := P.exists_mem (mem_univ x)
        exact mem_union_right _ (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨he, by
          simp [Sym2.toFinset_mk_eq, insert_subset_iff, hx', hy]⟩⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨he, by simp [Sym2.toFinset_mk_eq, insert_subset_iff, hx, hy]⟩)
  have hne : P.parts.Nonempty := card_pos.mp (hPM ▸ hM)
  obtain ⟨p, hp, hmax⟩ := P.parts.exists_max_image (fun p => (B p).card) hne
  have hsz : p.card ≤ Fintype.card V / M + 1 := by
    simpa only [card_univ, hPM] using hP.card_part_le_average_add_one hp
  refine ⟨A ∪ p, ?_, ?_⟩
  · calc
      _ ≤ (A.card + p.card) * M := Nat.mul_le_mul_right _ (card_union_le ..)
      _ = A.card * M + p.card * M := Nat.add_mul ..
      _ ≤ Fintype.card V + (Fintype.card V / M + 1) * M := Nat.add_le_add hA (Nat.mul_le_mul_right _ hsz)
      _ ≤ 3 * Fintype.card V := by rw [Nat.add_one_mul]; have := Nat.div_mul_le_self (Fintype.card V) M; omega
  · have hu := P.parts.card_biUnion_le_card_mul B (B p).card hmax
    rw [hPM] at hu
    have hcount : G.edgeFinset.card ≤ (E Aᶜ).card + M * (B p).card :=
      (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left hu _))
    simpa only [B, E, G.card_filter_edgeFinset_toFinset_subset] using hcount

/-- The degree sum bounds how many vertices can exceed the cutoff. -/
theorem high_card {M d : ℕ} (hd : 0 < d) (he : G.edgeFinset.card ≤ 4 * Fintype.card V * d) :
    (univ.filter (fun v => (8*M)*d < G.degree v)).card * M ≤ Fintype.card V := by
  let A := univ.filter (fun v => (8*M)*d < G.degree v)
  have hsum : A.card * ((8*M)*d) ≤ 2 * G.edgeFinset.card := calc
    _ = ∑ _v ∈ A, (8*M)*d := by simp
    _ ≤ ∑ v ∈ A, G.degree v := sum_le_sum fun _ hv => (mem_filter.mp hv).2.le
    _ ≤ ∑ v, G.degree v := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = _ := G.sum_degrees_eq_twice_card_edges
  have h : (A.card * M) * (8*d) ≤ Fintype.card V * (8*d) := calc
    _ = A.card * ((8*M)*d) := by ring
    _ ≤ 2 * G.edgeFinset.card := hsum
    _ ≤ 2 * (4 * Fintype.card V * d) := Nat.mul_le_mul_left _ he
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right h (by positivity)

end TuranLift.RegularProof
