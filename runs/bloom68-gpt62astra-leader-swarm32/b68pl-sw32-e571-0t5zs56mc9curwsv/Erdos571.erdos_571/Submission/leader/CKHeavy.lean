import Submission.CKPivotGrid
import Submission.CKHeavyWindows
import Submission.CKForceGrid

/-! The heavy-path bound in almost-regular hosts for anchored subdivisions. -/

namespace Erdos571.CK
open Finset SimpleGraph
open scoped Classical
universe u v

/-- If the anchored subdivision has no model in the host, any large family of endpoint-rich
paths of length `j` has some high-multiplicity suffix of length `j-1`. -/
theorem heavy_sparse {U : Type u} [Fintype U] (H : SimpleGraph U) (c : U → Bool)
    (l j K C L : ℕ) (hj : 2 ≤ j) (hjl : j ≤ l+1) (hK : 0 < K) (hC : 0 < C) (hL : 0 < L) :
    ∃ M d0 : ℕ, ∀ {V : Type v} [Fintype V] [Nonempty V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (d : ℕ), d0 ≤ d → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) →
      G.IsBipartite → (¬ Nonempty (AnchorModel H c l G)) → ∀ Bad : Finset (Word V j),
      Bad ⊆ seqPaths G j →
      (∀ x y, (between (windows Bad (j-1)) x y).card ≤ L) →
      (∀ p ∈ Bad, ∀ F : Finset V, F.card ≤ M →
        ∃ q ∈ between (seqPaths G j) (p 0) (p (Fin.last j)), Disjoint (inner q) F) →
      C*Bad.card ≤ Fintype.card V*d^j := by
  classical
  let J := K^(j-1)
  let t := Fintype.card U+1
  let B := J*PivotGrid.loss K J (C*L) t
  obtain ⟨M, _, hM⟩ := force_of_grid H c l j B hj hjl
  refine ⟨M,max 1 (PivotGrid.minD K J (C*L) t), ?_⟩
  intro V _ _ G _ d hd hdeg _ hn Bad hBad hlight hor
  by_contra! hmany
  have hd1 : 0 < d := by omega
  have hsize : PivotGrid.minD K J (C*L) t ≤ d := (le_max_right _ _).trans hd
  have hj1 : 0 < j := by omega
  let s := d^(j-1)
  have hs : 0 < s := pow_pos hd1 _
  have hJ : 0 < J := pow_pos hK _
  let A (v : V) := G.neighborFinset v
  let R (v : V) := layer G v (j-1)
  let P (x y : V) : Prop := ∀ F : Finset V, F.card ≤ M →
    ∃ q ∈ between (seqPaths G j) x y, Disjoint (inner q) F
  have hA (v : V) : d ≤ (A v).card ∧ (A v).card ≤ K*d := by
    simpa only [A,G.card_neighborFinset_eq_degree] using hdeg v
  have hR (v : V) : (R v).card ≤ J*s := by
    simpa only [R, J, s, mul_pow] using card_layer_le (G:=G) (D:=K*d) (fun v ↦ by convert! (hdeg v).2) v (j-1)
  have hcount : Fintype.card V*(d*s) ≤ C*Bad.card := by
    simpa only [s,← pow_succ', show j-1+1 = j by omega] using hmany.le
  obtain ⟨v, X, hX, ht, Y, _, hYn, hYcard, hXY⟩ :=
    PivotGrid.grid_of_many Bad (fun p ↦ p (pivotIndex hj1)) (fun p ↦ p 0) (fun p ↦ p (Fin.last j))
      A R P d s K J C L t hd1 hs hK hJ hC hL hsize hA hR hcount
      (fun w hw ↦ (show w 0 ∈ G.neighborFinset (w (pivotIndex hj1)) from
        (G.mem_neighborFinset _ _).mpr (pivot_adj w (mem_seqPaths.mp (hBad hw)) hj1)))
      (fun w hw ↦ suffix_layer_of_isSeqPath w (mem_seqPaths.mp (hBad hw)) hj1)
      hor (fun a x _ y _ ↦ by
        simpa only [and_left_comm] using (triple_card_le hj1 Bad x a y).trans (hlight a y))
  apply hn
  apply hM G v X Y ht.ge (fun a ha ↦ (G.mem_neighborFinset _ _).mp (hX ha)) hYn _ hXY
  intro a _
  exact (hR a).trans (by simpa only [B,mul_assoc] using Nat.mul_le_mul_left J hYcard)

end Erdos571.CK
