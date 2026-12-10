import Submission.Measure
import Submission.Branches

/-!
# Rooted dart bound for all finite forests

The score for a tree rooted at `u`, with an external neighbor `v` reserved, is
the prefix loss in the remaining vertices. Adding a parent costs at most one
pivotal cut per order, per vertex. Branches combine by disjoint gluing.
-/

namespace Erdos548.RankBound
open Finset SimpleGraph Erdos548.Measure Erdos548.Branches
variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype W]

def ground (u v : W) := (univ.erase u).erase v

def eSum (G : SimpleGraph W) [DecidableRel G.Adj] (f : W → W → ℕ) :=
  ∑ u, ∑ v ∈ G.neighborFinset u, f u v

noncomputable def score (G : SimpleGraph W) [DecidableRel G.Adj] (P : W → Finset W → Prop) :=
  eSum G (fun u v ↦ mass (ground u v) (miss (P u)))

variable (G : SimpleGraph W) [DecidableRel G.Adj]

omit [DecidableEq W] in
lemma eSum_mono {f g : W → W → ℕ} (h : ∀ u v, G.Adj u v → f u v ≤ g u v) :
    eSum G f ≤ eSum G g := sum_le_sum fun u _ ↦ sum_le_sum fun v hv ↦ h _ _ ((G.mem_neighborFinset u v).mp hv)

omit [DecidableEq W] in
lemma eSum_add (f g : W → W → ℕ) : eSum G (fun u v ↦ f u v + g u v) = eSum G f + eSum G g := by
  simp [eSum, sum_add_distrib]

omit [DecidableEq W] in
lemma eSum_symm (f : W → W → ℕ) : eSum G (fun u v ↦ f v u) = eSum G f := by
  classical
  simp only [eSum, G.neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by split_ifs with ha hb <;> grind [SimpleGraph.adj_comm]

/-- Adding a single parent costs at most one cut per host vertex and order of its complement. -/
lemma score_plant {p b : W → Finset W → Prop}
    (hmono : ∀ u s t, s ⊆ t → p u s → p u t)
    (h : ∀ u v, G.Adj u v → ∀ S ⊆ ground u v, b v S → p u (insert v S)) :
    score G p ≤ score G b + Fintype.card W * (Fintype.card W - 1).factorial := by
  classical
  let fee (u v : W) := mass (ground u v) (piv (p u) v)
  have hsplit (u v : W) (huv : G.Adj u v) :
      mass (ground u v) (miss (p u)) ≤ mass (ground v u) (miss (b v)) + fee u v := by
    rw [show ground v u = ground u v from erase_right_comm]
    dsimp only [fee]
    rw [← mass_add]; apply mass_mono
    intro s hs; by_cases hb : b v s
    · simp only [piv, miss, hb, h u v huv s hs hb, if_true, tsub_zero, zero_add]
      rfl
    · simp only [miss, hb, if_false]; split <;> omega
  have hfee (u : W) : (∑ v ∈ G.neighborFinset u, fee u v) ≤ (Fintype.card W - 1).factorial := by
    have hh : G.neighborFinset u ⊆ univ.erase u := by
      intro v hv; exact mem_erase.mpr ⟨((G.mem_neighborFinset u v).mp hv).ne.symm, mem_univ _⟩
    calc
      _ ≤ ∑ v ∈ univ.erase u, fee u v := sum_le_sum_of_subset hh
      _ ≤ _ := by simpa only [fee, ground, card_erase_of_mem (mem_univ u), card_univ] using
                    mass_piv (univ.erase u) (p u) (hmono u)
  calc
    score G p ≤ eSum G (fun u v ↦ mass (ground v u) (miss (b v)) + fee u v) := eSum_mono G hsplit
    _ = score G b + eSum G fee := by rw [eSum_add, eSum_symm G (fun u v ↦ mass (ground u v) (miss (b u)))]; rfl
    _ ≤ _ := by
      apply Nat.add_le_add_left
      calc eSum G fee ≤ ∑ _ : W, (Fintype.card W - 1).factorial := sum_le_sum fun u _ ↦ hfee u
           _ = _ := by simp

/-- Main rooted-copy loss estimate. -/
lemma score_bound (T : SimpleGraph V) (hT : T.IsAcyclic) (U : Finset V) (r : V) (hr : r ∈ U) :
    score G (Fits T G U r) ≤ (U.card - 1) * (Fintype.card W * (Fintype.card W - 1).factorial) := by
  classical
  let c := Fintype.card W * (Fintype.card W - 1).factorial
  refine Branches.induction T hT (fun U r ↦ score G (Fits T G U r) ≤ (U.card - 1) * c) ?_ ?_ ?_ U r hr
  · intro r; have hzero (u v : W) : mass (ground u v) (miss (Fits T G {r} r u)) = 0 :=
      mass_present fun s _ ↦ Fits.single T G r u s
    simp [score, eSum, hzero]
  · intro B r s hr hs hsole ih
    have hbnd := score_plant G (p := Fits T G (insert r B) r) (b := Fits T G B s)
      (fun _ _ _ hst h ↦ h.mono hst) (fun u v huv S hS hb ↦ Fits.plant hr hs hsole huv
        (fun hu ↦ notMem_erase _ _ ((mem_erase.mp (hS hu)).2)) hb)
    change score G (Fits T G (insert r B) r) ≤ score G (Fits T G B s) + c at hbnd
    calc
      _ ≤ _ := hbnd
      _ ≤ (B.card - 1) * c + c := Nat.add_le_add_right ih c
      _ = _ := by have hpos := card_pos.mpr ⟨s,hs⟩; rw [card_insert_of_notMem hr, ← Nat.succ_mul]; congr 1; omega
  · intro A B r hrA hrB hcap hcross ia ib
    calc
      score G (Fits T G (A ∪ B) r) ≤ eSum G (fun u v ↦ mass (ground u v) (miss (Fits T G A r u)) +
          mass (ground u v) (miss (Fits T G B r u))) := by
        apply eSum_mono
        intro u v _
        apply mass_merge
        intro s _ a ha hA hB
        have hg := Fits.merge hrA hrB hcap hcross (Finset.disjoint_sdiff : Disjoint a (s \ a)) hA hB
        simpa only [Finset.union_sdiff_of_subset ha] using hg
      _ = score G (Fits T G A r) + score G (Fits T G B r) := eSum_add G _ _
      _ ≤ (A.card-1)*c + (B.card-1)*c := Nat.add_le_add ia ib
      _ = _ := by
        rw [← Nat.add_mul]; congr 1
        have hc := card_union_add_card_inter A B
        rw [hcap, card_singleton] at hc
        have := card_pos.mpr ⟨r,hrA⟩
        have := card_pos.mpr ⟨r,hrB⟩
        omega

end Erdos548.RankBound
