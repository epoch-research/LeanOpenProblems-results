import Submission.EG.Interface
import Submission.EG.CleanupEdges
import Submission.EG.CleanupPotential

/-!
# Cleanup of a buffer at fixed ambient scale

Only edges in the recursive child graphs are revisited. On a weak cut its
thin edges go straight to the heap; on a robust support we pay for the peel
and recurse on its smaller remainder. In particular, neither operation ever
needs a vertex partition of the partial cover: its pieces are glued along
**disjoint edge sets**.
-/

namespace EG.Cleanup
open Finset

private theorem account_graph {n b s : ℕ} (hb : 8*lg n ≤ b) (peel : PeelAt n b s) (V : Vs) :
    ∀ {E : Ed}, V.card ≤ n → On V E →
      Accounted (lg n) E (1000*potential n V.card) (s*potential n V.card) := by
  classical
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    intro E hV hon
    have recur {W : Vs} {F : Ed} (hW : W ⊆ V) (hlt : W.card < V.card) (hF : On W F) :
        Accounted (lg n) F (1000*potential n W.card) (s*potential n W.card) :=
      ih W (Finset.ssubset_iff_subset_ne.mpr ⟨hW,fun e => hlt.ne (congrArg card e)⟩)
        ((card_le_card hW).trans hV) hF
    by_cases h0 : V.card = 0
    · have hempty : E = ∅ := eq_empty_iff_forall_notMem.mpr fun e => by
        induction e using Sym2.inductionOn with | _ x y =>
        intro hxy
        exact (card_pos.mpr ⟨x,(hon x y hxy).1⟩).ne' h0
      subst E
      exact (Accounted.heap (lg n) ∅).mono (Nat.zero_le _) (by simp)
    by_cases hr : Robust V E b s
    · obtain ⟨W,hW,R,hR,honR,cover,save⟩ := peel hV hon hr
      have a := (Accounted.of_cover (lg n) cover).union (recur hW (by omega) honR) sdiff_disjoint
      rw [sdiff_union_of_subset hR, zero_add] at a
      exact a.mono (peel_estimate save) (Nat.mul_le_mul_left s (potential_mono n (card_le_card hW)))
    · simp only [Robust, not_forall, not_le] at hr
      obtain ⟨S,hS,_,half,Z,hZ,small,thin⟩ := hr
      have hleft : (S ∪ Z).card = S.card + Z.card := card_union_of_disjoint
        (disjoint_left.mpr fun _ hz hz' => (mem_sdiff.mp (hZ hz')).2 hz)
      obtain ⟨ltA,ltB,drop⟩ := split_estimate hV half ((Nat.mul_le_mul_right _ hb).trans_lt small)
        (card_sdiff_add_card_eq_card hS)
      rw [← hleft] at ltA drop
      obtain ⟨F,G,dis,split,hF,hG⟩ := split_edges (S := S) (Z := Z) hon
      have a := recur (union_subset hS (hZ.trans sdiff_subset)) ltA hF
      have both := a.union (recur sdiff_subset ltB hG) dis
      rw [split] at both
      let T := cross E S (V \ (S ∪ Z))
      have hT : T ⊆ E := filter_subset ..
      have heap := (Accounted.heap (lg n) T).mono le_rfl thin.le
      have allEdges := heap.union both disjoint_sdiff
      rw [union_sdiff_of_subset hT, zero_add] at allEdges
      apply allEdges.mono
      · rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (by omega)
      · simpa only [Nat.mul_add, add_assoc, add_comm, add_left_comm] using Nat.mul_le_mul_left s drop

/-- A fixed-scale bound before rounding up to the constants of `CleanAt`.
The hypothesis on `b` controls the cost of the duplicated separator. -/
theorem exists_cleanup {n b s : ℕ} (hb : 8*lg n ≤ b) (peel : PeelAt n b s)
    {V : Vs} {E : Ed} (hn : V.card ≤ n) (hon : On V E) :
    ∃ R ⊆ E, Covers (E \ R) (5000*V.card) ∧ R.card ≤ 5*s*lg n*V.card := by
  obtain ⟨R,hR,c,cover,hc,hr⟩ := account_graph hb peel V hn hon
  have hpot := potential_le hn
  refine ⟨R,hR,cover.mono ?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left (c := lg n) _ (by simp [lg])
    calc
      _ ≤ 1000*(5*lg n*V.card) := hc.trans (Nat.mul_le_mul_left 1000 hpot)
      _ = _ := by ring
  · calc
      _ ≤ s*(5*lg n*V.card) := hr.trans (Nat.mul_le_mul_left s hpot)
      _ = _ := by ring

/-- The peeling premise at the protected-patch denominator suffices, for
any width `s` and every ambient order. -/
theorem cleanAt_of_peelAt {n s : ℕ} (peel : PeelAt n (8*betaDen n) s) : CleanAt n s := by
  have hb : 8*lg n ≤ 8*betaDen n := Nat.mul_le_mul_left 8 (Nat.le_self_pow (by decide : 12 ≠ 0) _)
  intro V E hn hon
  obtain ⟨R,hR,cover,hr⟩ := exists_cleanup hb peel hn hon
  refine ⟨R,hR,cover.mono (by omega),hr.trans ?_⟩
  gcongr; decide

/-- Buffer cleanup at the boundary width in the interface. -/
theorem eventually_cleanAt : ∀ᶠ n : ℕ in Filter.atTop,
    PeelAt n (8*betaDen n) (cleanWidth n) → CleanAt n (cleanWidth n) :=
  Filter.Eventually.of_forall fun _ => cleanAt_of_peelAt

end EG.Cleanup
