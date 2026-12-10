import Submission.Trident.Fan
import Submission.Trident.TrimHereditary
import Submission.Trident.TrimJensen
import Submission.Trident.TriIndex

/-!
# Unrestricted ordinary upper cap for trident fans

* `rough_extremalNumber` holds for **every** fan and every order.
* `trim_sequence_of_rough` takes just a hereditary `RoughBound` and `BoundedExcess`.
* `fan_trim_sequence` and `fan_isolate_littleO` eliminate both hypotheses for capped fans.
* `fan_limsup_edgeRatio` bounds the original normalized twice edge count by `√k`.
* `tri_isolate_littleO`, `tri_limsup_twice_edges` and `tri_limsup_twice_extremal` are the
  concrete `k=25` statements. Only the edited graph is asserted to have small excess.
-/

namespace Trident.Trim
open SimpleGraph Filter Asymptotics
open scoped Topology

/-- Jensen and the generic hereditary bridge in one statement. -/
theorem limsup_edgeRatio_of_rough {W : Type*} {H : SimpleGraph W} {C : ℝ} {k : ℕ}
    (hC : 0 < C) (hr : RoughBound H C) (hb : BoundedExcess H k)
    (N : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (N i))) (hN : Tendsto N atTop atTop)
    (hg : ∀ i, H.Free (G i)) : limsup (fun i => edgeRatio (G i)) atTop ≤ Real.sqrt k := by
  obtain ⟨K,_,hl,he⟩ := trim_sequence_of_rough hC hr hb N G hN hg
  exact limsup_edgeRatio_of_edits G (fun i => degreeTrim (G i) (K i)) hN (fun _ => degreeTrim_le ..) hl he

open Classical in
/-- Same-label, ordinary graph version in mathlib's little-o notation. -/
theorem fan_isolate_littleO {r b p k : ℕ} (T : Fan r b p) (hc : T.Capped k)
    (N : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (N i))) (hN : Tendsto N atTop atTop)
    (hg : ∀ i, T.graph.Free (G i)) :
    ∃ A : ∀ i, Finset (Fin (N i)),
      ((fun i => (((G i).edgeFinset.card - (isolate (G i) (A i)).edgeFinset.card : ℕ) : ℝ))
        =o[atTop] (fun i => (N i:ℝ)^(3/2:ℝ))) ∧
      ((fun i => (excess k (isolate (G i) (A i)):ℝ)) =o[atTop] (fun i => (N i:ℝ)^2)) := by
  obtain ⟨K,_,hl,he⟩ := fan_trim_sequence T hc N G hN hg
  refine ⟨fun i => high (G i) (K i),isLittleO_of_tendsto' ?_ ?_,isLittleO_of_tendsto' ?_ ?_⟩
  · filter_upwards [hN.eventually_gt_atTop 0] with i hi
    have hp : (0:ℝ) < N i := Nat.cast_pos.mpr hi
    exact fun h => ((ne_of_gt (Real.rpow_pos_of_pos hp (3/2:ℝ))) h).elim
  · simp only [degreeTrim,lossRatio,edgeScale,Fintype.card_fin] at hl
    apply hl.congr
    intro i
    congr 4
  · filter_upwards [hN.eventually_gt_atTop 0] with i hi
    have hp : (0:ℝ) < N i := Nat.cast_pos.mpr hi
    exact fun h => ((ne_of_gt (sq_pos_of_pos hp)) h).elim
  · simpa only [degreeTrim,excessRatio,Fintype.card_fin] using he

open Classical in
/-- In particular the 2,561-vertex trident has the claimed unrestricted structural cap. -/
theorem tri_isolate_littleO (N : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (N i)))
    (hN : Tendsto N atTop atTop) (hg : ∀ i, tri.graph.Free (G i)) :
    ∃ A : ∀ i, Finset (Fin (N i)),
      ((fun i => (((G i).edgeFinset.card - (isolate (G i) (A i)).edgeFinset.card : ℕ) : ℝ))
        =o[atTop] (fun i => (N i:ℝ)^(3/2:ℝ))) ∧
      ((fun i => (excess 25 (isolate (G i) (A i)):ℝ)) =o[atTop] (fun i => (N i:ℝ)^2)) :=
  fan_isolate_littleO tri tri_capped N G hN hg

open Classical in
/-- Literal normalized edge-count formulation, on the *untrimmed* 25-trident-free graphs. -/
theorem tri_limsup_twice_edges (N : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (N i)))
    (hN : Tendsto N atTop atTop) (hg : ∀ i, tri.graph.Free (G i)) :
    limsup (fun i => 2*((G i).edgeFinset.card:ℝ)/(N i:ℝ)^(3/2:ℝ)) atTop ≤ 5 := by
  have h := fan_limsup_edgeRatio G tri tri_capped hN hg
  simpa only [edgeRatio,edgeScale,Fintype.card_fin,Nat.cast_ofNat,show Real.sqrt 25 = 5 by norm_num] using h

/-- Extremal-number form for any capped fan with an edge. -/
theorem fan_limsup_twice_extremal {r b p k : ℕ} (T : Fan r b p) (hc : T.Capped k)
    (hne : T.graph ≠ ⊥) :
    limsup (fun n : ℕ => 2*(extremalNumber n T.graph : ℝ)/(n:ℝ)^(3/2:ℝ)) atTop ≤ Real.sqrt k := by
  classical
  have hmax (n : ℕ) : ∃ G : SimpleGraph (Fin n), T.graph.Free G ∧ G.edgeFinset.card = extremalNumber n T.graph := by
    obtain ⟨G,dg,hg⟩ := exists_isExtremal_free (V := Fin n) hne
    have h := isExtremal_free_iff.mp hg
    refine ⟨G,h.1,?_⟩
    rw [Fintype.card_fin] at h
    convert! h.2 using 2
    ext e; simp
  choose G hg he using hmax
  have h := fan_limsup_edgeRatio (N := id) G T hc tendsto_id hg
  simpa only [edgeRatio,edgeScale,Fintype.card_fin,id_eq,he] using h

/-- Ordinary unrestricted extremal cap; the edge-count (not doubled) coefficient is `5/2`. -/
theorem tri_limsup_twice_extremal :
    limsup (fun n : ℕ => 2*(extremalNumber n tri.graph : ℝ)/(n:ℝ)^(3/2:ℝ)) atTop ≤ 5 := by
  have hne : tri.graph ≠ ⊥ := by
    intro h
    have ha : tri.graph.Adj (.inl (.inl (tri.owner 0))) (.inr (.inl 0)) := rfl
    rw [h] at ha; exact ha
  simpa only [Nat.cast_ofNat,show Real.sqrt 25 = 5 by norm_num] using fan_limsup_twice_extremal tri tri_capped hne

end Trident.Trim
