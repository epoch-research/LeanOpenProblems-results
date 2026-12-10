import Submission.TriplePay
import Submission.PathClosure

/-! # Paying the inner region of a shell

Partition the edges within `C \ U`, keeping the ambient vertex type. Each
partition path requests a return path in its own batch. Closing the paths
pays for exactly the inner edges and the edges used by that schedule.
-/

namespace EG8

universe u

open EGJobs EGPackGlue EGPaths EGShell Finset

open scoped Classical in
/-- The inner part needs at most `4 * d.C.card` paths in total, with at most
eight terminal incidences per vertex, one job per batch, and empty masks. -/
theorem inner_part {V : Type u} [Fintype V] (G : SimpleGraph V)
    (d : EGPackGlue.Index V) (hUC : d.U ⊆ d.C) :
    ∃ (I : Type u) (_ : Fintype I) (k : ℕ) (pi : Part G d d.inner I I k),
      k ≤ 4 * d.C.card ∧ EGJobs.Limits pi.jobs (4 * d.C.card) 8 1 0 ∧
        pi.jobs.Compatible ∧ pi.jobs.Inside (d.C : Set V) := by
  classical
  let A := d.C \ d.U
  let H := slab G A
  have hA : H.support ⊆ A := support_slab G A
  have hblock : H.support ⊆ (d.C : Set V) \ (d.U : Set V) :=
    fun _ hv ↦ Finset.mem_sdiff.mp (hA hv)
  obtain ⟨I, inst, P, hload, hcount⟩ := bounded_paths_supported H A hA
  have hsize : A.card + d.U.card = d.C.card := card_sdiff_add_card_eq_card hUC
  have hcard : Fintype.card I ≤ 4 * d.C.card := by omega
  let jobs : Family V I I := ⟨P.dst, P.src, id, fun _ ↦ ∅⟩
  let pi : Part G d d.inner I I (Fintype.card I) := {
    jobs := jobs
    pay s := by
      refine ⟨of_inner d s.path (reserve_le G d.C d.U) (slab_adj G A) ?_⟩
      exact P.close_paths_in_block d.C d.U d.U s.path hblock (Finset.Subset.refl _)
        (fun _ _ h ↦ (reserve_adj.mp h).2.2.2) s.isPath
        (fun i x hx hd hs ↦ ((s.uses i x hx).resolve_left hd).resolve_left hs) s.disjEdges }
  refine ⟨I, inst, Fintype.card I, pi, hcard, ?_, ?_, ?_⟩
  · refine ⟨hcard, ?_, ?_, fun _ ↦ by simp [pi, jobs]⟩
    · intro v
      simp only [pi, jobs, Family.load, Finset.sum_add_distrib, ← Finset.card_filter]
      exact add_le_add (hload v).2 (hload v).1
    · intro j
      simp [pi, jobs, Family.batchCard]
  · intro i j hne heq
    exact (hne heq).elim
  · intro i
    exact ⟨(hblock (P.support_subset i (P.path i).end_mem_support)).1,
      (hblock (P.support_subset i (P.path i).start_mem_support)).1,
      Finset.notMem_empty _, Finset.notMem_empty _⟩

end EG8
