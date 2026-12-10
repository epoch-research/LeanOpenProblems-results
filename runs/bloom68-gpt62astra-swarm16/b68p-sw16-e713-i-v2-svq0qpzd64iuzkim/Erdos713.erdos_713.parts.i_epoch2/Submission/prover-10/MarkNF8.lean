import Submission.MarkLift8
import Submission.MarkNF
import Submission.DenseCore13
import Submission.ClusterPetals13
/-! # Every non-Fano configuration in a rounded quotient lifts to the robust marked graph. -/
namespace Erdos713.MarkLift
open Erdos713.Mark Finset SimpleGraph
open scoped Classical
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000 in
theorem nf_portCap : PortCap nfEnds := by
  unfold PortCap
  decide

private theorem end_adj : ∀ i : NFI, E713.NF.Adj (nfEnds i false) (nfEnds i true) := by decide
private theorem has_neighbor : ∀u : Fin 15, ∃v, E713.NF.Adj u v := by decide
private theorem core_card : Fintype.card (Core (Fin 15) NFI) = 162 := by decide
private theorem center_card : Fintype.card (Center (Fin 15) NFI) = 103 := by decide

private theorem pageBound (d : ℕ) : Fintype.card (Slot (Fin 15) NFI d) ≤ 103*(2*d+1) := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∑ _ : Center (Fin 15) NFI, (2*d+1) := by
      refine sum_le_sum fun c _ ↦ ?_
      cases c <;> simp only [pages] <;> omega
    _ = _ := by simp [center_card]

/-- A quotient of an arbitrary host avoiding the marked graph avoids the *ordinary*
non-Fano configuration, even if its cluster blocks are only dense (not complete).
The allowed number of holes per retained block is `10⁻¹² d²`. -/
theorem quotient_nf_free {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : SimpleGraph W) [DecidableRel Q.Adj]
    (S : W → Finset V) (hS : Pairwise fun i j ↦ Disjoint (S i) (S j))
    {d : ℕ} (hd : 10^6 ≤ d) (hsize : ∀w, 99*d ≤ 100 * #(S w))
    (hdense : ∀x y, Q.Adj x y → 10^12 * (∑ v ∈ S x, #((S y).filter fun w ↦ ¬G.Adj v w)) ≤ d^2)
    (hmin : ∀ w, Q.degree w = 0 ∨ 200 ≤ Q.degree w)
    (hcodeg : ∀ i, ∀u ∈ S i, ∀v ∈ S i, u ≠ v →
      1000*(d+1) ≤ Fintype.card (G.commonNeighbors u v)) (hh : (MarkNF d).Free G) :
    E713.NF.Free Q := by
  classical
  rintro ⟨nf⟩
  let a : Fin 15 ↪ W := ⟨nf,nf.injective⟩
  have he (i : NFI) : Q.Adj (a (nfEnds i false)) (a (nfEnds i true)) := nf.toHom.map_adj (end_adj i)
  have hg (u : Fin 15) : Fintype.card (Fin 15) + Fintype.card (Center (Fin 15) NFI) ≤ Q.degree (a u) := by
    obtain ⟨v,hv⟩ := has_neighbor u
    have hne : Q.degree (a u) ≠ 0 := ((nf.toHom.map_adj hv).degree_pos_left).ne'
    have h := (hmin (a u)).resolve_left hne
    simp only [Fintype.card_fin,center_card]
    omega
  obtain ⟨sat,hsat,hdisj⟩ := ClusterSlots.satellites Q a (owner nfEnds) hg
  let lam := loc nfEnds a sat
  let R := coreGraph nfEnds
  obtain ⟨f,hf,hadj⟩ := ClusterLift.embed_core_98 G R S lam d (by norm_num at *; assumption)
    (by simpa only [core_card] using (show 162 ≤ 1000 by decide)) (fun i ↦ hsize (lam i))
    (fun i j hij ↦ hdense _ _ (core_locs a sat he hsat hij))
  have hload (p : Slot (Fin 15) NFI d) :
      Fintype.card {q : Slot (Fin 15) NFI d // lam (store d q) = lam (store d p)} +
        Fintype.card (Core (Fin 15) NFI) ≤ #((S (lam (store d p))).filter (G.Adj (f (opp d p)))) := by
    have h := (hadj _ _ (store_adj (ends:=nfEnds) d p).symm).2
    have h' := stores_le nf_portCap a sat hdisj (d:=d) (by omega) (lam (store d p))
    rw [Fintype.card_subtype,core_card]
    change #{q : Slot (Fin 15) NFI d | lam (store d q) = lam (store d p)} ≤ allot d at h'
    unfold allot at h'
    omega
  have hcod (i) (u) (hu : u ∈ S i) (v) (hv : v ∈ S i) (hn : u ≠ v) :
      Fintype.card (Core (Fin 15) NFI) + 2 * Fintype.card (Slot (Fin 15) NFI d) ≤
        Fintype.card (G.commonNeighbors u v) := by
    have := pageBound d
    have := hcodeg i u hu v hv hn
    rw [core_card]
    omega
  obtain ⟨e, hfix, hup⟩ := ClusterLift.embed_petals G S hS f lam hf (store d) (opp d) hload hcod
  let b : Slot (Fin 15) NFI d × Bool ↪ V := Function.Embedding.inr.trans e
  apply hh
  refine ⟨assemble d f b ?_ (fun h ↦ (hadj _ _ h).1) ?_⟩
  · intro i j hij
    exact Sum.inl_ne_inr <| e.injective <| (hfix i).trans hij
  · intro p
    obtain ⟨_,h1,h2,h3⟩ := hup p
    exact ⟨h2,h3.symm,h1.symm⟩

end Erdos713.MarkLift
#print axioms Erdos713.MarkLift.quotient_nf_free
