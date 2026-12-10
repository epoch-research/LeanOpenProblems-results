import Submission.Graph.ExpanderBatches
import Submission.Graph.ExpanderClose

/-! # Splicing all three path batches against a shared reserve -/

namespace CyclePartition.Expander

open Finset Routes

/-- One global call to the bank router. `F` is the portion outside the reserve.
At the end only the occupied edges `U` of the reserve have been consumed. -/
theorem route_outside {Q : Vertices} {F R : Edges} {W : Finset Vertices} {D : ℝ}
    {k L T : ℕ} (hon : On Q F) (hd : Disjoint F R) (B : Fin 3 → Vertices)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (hh : ∀ i, Hits W (B i) D)
    (router : BankRouter Q R W L) (hk : 0 < k) (hsize : 6*Q.card ≤ k*k) (hT : 0 < T)
    (room : 2*((2*T+4*k : ℕ):ℝ) + ((6*Q.card*L/T : ℕ):ℝ) < D) :
    ∃ U ⊆ R, Bound (F ∪ U) (30*Q.card) := by
  obtain ⟨ws,hw,hr,hl⟩ := bank_wires hon B hB hh
  obtain ⟨H,J,hcover,he⟩ := trim_family hw hk (hl.trans hsize)
  let ss := ws.map (Wire.trim H J)
  let qs := ss.map (Segment.req R Q)
  have ready (p) (hp : p ∈ ss) : Segment.Ready Q W D p := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
    exact (hr w hw).trim H J
  have hlen : ss.length ≤ 6*Q.card := by simpa [ss] using hl
  have hqs : qs.length ≤ 6*Q.card := by simpa [qs] using hlen
  have hdiv : ((qs.length*L/T : ℕ) : ℝ) ≤ ((6*Q.card*L/T : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.div_le_div_right (Nat.mul_le_mul_right L hqs))
  obtain ⟨ps,hps⟩ := route_many_banks qs hT (he Q R) (L := L) (by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hh,hn,hv⟩ := ready p hp
    have hx := hv p.x (by simp [Segment.verts])
    have hy := hv p.y (by simp [Segment.verts])
    refine ⟨Q,p.bank,∅,W,D,router,hh,by simp [Segment.req], (mem_sdiff.mp hy).1,
      (mem_sdiff.mp hx).1, ?_, ?_⟩
    · intro heq
      change p.y = p.x at heq
      exact (List.nodup_cons.mp hn).1 (by simp [heq])
    · simp only [card_empty, Nat.cast_zero, add_zero]; linarith only [room,hdiv])
  obtain ⟨U,hU,hu⟩ := close_batch hps (fun p hp => ⟨(ready p hp).2.1,
    fun v hv => (mem_sdiff.mp ((ready p hp).2.2 v hv)).2⟩) hcover.disj (hd.mono_left hcover.sub)
  let A := gather Segment.edges ss
  have hA : A ⊆ F := hcover.sub
  have hsep : Disjoint (F \ A) (A ∪ U) := disjoint_union_right.mpr
    ⟨disjoint_sdiff.symm, hd.mono sdiff_subset hU⟩
  have hb := sparse_bound_union hsep (sparse_bound_edges _) hu
  have heq : F \ A ∪ (A ∪ U) = F ∪ U := by rw [← union_assoc, sdiff_union_of_subset hA]
  rw [heq] at hb
  refine ⟨U,hU,sparse_bound_mono hb ?_⟩
  have hmiss : (F \ A).card ≤ 12*Q.card + 2*ws.length := hcover.miss
  omega

end CyclePartition.Expander
