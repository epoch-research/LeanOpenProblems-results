import Submission.DenseRanks
import Submission.Reservoir
import Submission.DenseArith
import Submission.LayeredConnector

/-! # A robust common reservoir in a partition into large-cut blocks -/
namespace Erdos184Aux
open SimpleGraph Finset Erdos184Prep
open scoped Classical

/-- Preserve enough predecessors in each block for bounded-length paths while
leaving all but a very small number of vertices outside the reservoir. -/
theorem dense_reservoir {V K : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (f : V → K) (H : Finset V) (q : ℕ) (hs : DenseScale (Fintype.card V) q)
    (hhigh : ∀ v ∈ H, 2 * q^96 + q^75 ≤ (G.neighborFinset v ∩ univ.filter (fun w ↦ f w = f v)).card)
    (hcut : ∀ i : K, ∀ A ⊆ univ.filter (fun w ↦ f w = i), q^96 ≤ A.card →
      q^96 ≤ ((univ.filter (fun w ↦ f w = i)) \ A).card →
      2 * Fintype.card V * q^75 ≤ (G.interedges A ((univ.filter (fun w ↦ f w = i)) \ A)).card) :
    ∃ U : Finset V, U.card ≤ q^99 ∧ HasReservoir G f (H \ U) U (q^69) (q^135) (q^27) := by
  classical
  have hq := hs.ge_fivehundred
  have hqpos : 0 < q := by omega
  let L := q^26 + 1
  have hL : Fintype.card V < L * q^75 := hs.layer_iterations.1
  let h := searchRanks_of_large_cuts G f H (q^96) (q^75) L hL (fun x hx ↦ by
    exact le_trans (by omega : q^96 + q^75 ≤ 2*q^96+q^75) (hhigh x hx)) hcut
  obtain ⟨U, g, hU, hsub⟩ : ∃ U : Finset V, ∃ h' : SearchRanks G f H (q^70) L,
      U.card ≤ q^99 ∧ ∀ x, h'.T x ⊆ U := by
    refine h.thin ((Nat.pow_le_pow_right hqpos (by decide : 75 ≤ 100)).trans hs.2.1) (fun F hF ↦ ?_)
    have hI : Fintype.card (Bool × V × V) ≤ q^400 := calc
      _ = 2 * (Fintype.card V * Fintype.card V) := by simp
      _ ≤ q * (q^101 * q^101) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hs.2.2 hs.2.2)
      _ = q^203 := by rw [← pow_add, ← pow_succ']
      _ ≤ q^400 := Nat.pow_le_pow_right hqpos (by decide)
    obtain ⟨U, hc, hf⟩ := exists_reservoir_scale F hq hs.2.1 hs.2.2 hI
      (fun i ↦ (Nat.pow_le_pow_right hqpos (by decide : 74 ≤ 75)).trans (hF i))
    exact ⟨U, hc, fun i ↦ by simpa only [Finset.inter_comm] using hf i⟩
  refine ⟨U, hU, fun {x y} hx hy hxy W F hw hf hFU ↦ ?_⟩
  obtain ⟨hxH, hxU⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hyH, hyU⟩ := Finset.mem_sdiff.mp hy
  have hB := hs.forbidden_card_budget hw hf
  have hq70 : 0 < q^70 := pow_pos hqpos _
  obtain ⟨p, hp, hlen, hsup, hed⟩ := layered_connector G (x := x) (y := y) (g.T x) W F (g.r x) L
    (q^70-1) (q^67) (fun e he hxe ↦ hxU (hFU e he x hxe)) (fun e he hye ↦ hyU (hFU e he y hye))
    (g.bound x hxH) (g.root x hxH) (fun z hz hh ↦ by have hp' := g.pred x hxH z hz hh; omega)
    (by
      apply lt_of_lt_of_le (by omega : q^70 - 1 < q^70)
      exact g.target x hxH y hyH hxy) (pow_pos hqpos _) (by omega)
  refine ⟨p, hp, hlen.trans hs.layer_iterations.2, ?_, ?_, ?_⟩
  · intro v hv h1 h2
    have hm := ((hsup v hv).resolve_left h1).resolve_left h2
    have hwm := Finset.mem_sdiff.mp hm
    exact ⟨hsub _ hwm.1, hwm.2⟩
  · intro e he
    obtain ⟨v, hv, hve⟩ := (hed e he).2
    exact ⟨v, hve, hsub _ (Finset.mem_sdiff.mp hv).1⟩
  · apply Finset.disjoint_left.mpr
    intro e he hF
    exact (hed e (by simpa only [List.mem_toFinset] using he)).1 hF

end Erdos184Aux
