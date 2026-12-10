import Submission.ActivePaths

/-!
# Stabilizing the starting shore of the least active length

Rich paths in a subgraph stay rich in a supergraph, but clean paths do not
necessarily stay clean. Before lifting an abundant one-shore family, delete all
paths meeting a newly rich proper window in the larger graph. Inactivity there
makes this loss small, with cutoffs independent of the final whole-path amplitude.
-/
namespace Erdos571.SP
open SimpleGraph Finset Filter

/-- Regard the same labelled path as a path in a larger graph. -/
def Path.incl {V : Type*} {G H : SimpleGraph V} {j : ℕ} (h : G ≤ H) : Path G j ↪ Path H j where
  toFun p := ⟨p.val, fun i => h (p.property i)⟩
  inj' _ _ he := Subtype.ext (congrArg (fun p : Path H j => p.val) he)

/-- Richness is preserved by adding edges and decreasing the avoidance budget. -/
theorem Rich.incl {V : Type*} {G H : SimpleGraph V} {j A B : ℕ} {x y : V}
    (h : Rich G j B x y) (hh : G ≤ H) (hA : A ≤ B) : Rich H j A x y := by
  intro T hT
  obtain ⟨p,hs,hf,hf'⟩ := h T (hT.trans hA)
  exact ⟨Path.incl hh p,hs,hf,hf'⟩

/-- Lift a cleaned abundant one-shore family through an arbitrary restriction.
In the larger graphs one must choose new shorter cutoffs and clean again. -/
theorem CleanSubseq.lift_startsOn {S : HostSeq} (F : S.Step) {j : ℕ}
    (P : CleanSubseq F.out j) {b : Bool} (hs : P.StartsOn b) (hb : S.Bounded)
    (hshort : ∀ l ∈ Ico 2 j, S.Inactive l) : ∃ Q : CleanSubseq S j, Q.StartsOn b := by
  classical
  choose a ha using fun l : Ico 2 j => inactive_iff_richPaths.mp (hshort l l.property) (cleanBudget j P.C)
  let A (l : ℕ) := if hl : l ∈ Ico 2 j then a ⟨l,hl⟩ else 0
  have hcut : ∀ᶠ i in atTop, ∀ l ∈ Ico 2 j, cleanBudget j P.C * (richPaths (S.G i) l (A l)).card ≤ S.n i * S.D i ^ l := by
    refine (eventually_all_finset _).mpr (fun l hl => ?_)
    exact (ha ⟨l,hl⟩).mono fun i hi => by simpa only [A,dif_pos hl] using hi.le
  let u := F.index ∘ P.σ
  have hu : StrictMono u := F.strict.comp P.strict
  obtain ⟨s,hstrict,hclean⟩ := extraction_of_eventually_atTop (hu.tendsto_atTop.eventually hcut)
  let P' (i : ℕ) := (P.P i).map (Path.incl (F.le (P.σ i)))
  let Q : CleanSubseq S j := {
    σ := u ∘ s, strict := hu.comp hstrict, A := A, C := 2*P.C, C_pos := Nat.mul_pos (by decide) P.C_pos
    P n := (P' (s n)).filter (fun p => ¬ HasRichProperSubpath (S.G (u (s n))) A p)
    mass n := clean_mass_of_small_windows (bounded_iff_maxDegree.mp hb _) A _ (by
      change _ ≤ P.C * (P' (s n)).card
      rw [show (P' (s n)).card = (P.P (s n)).card from card_map _]
      exact P.mass (s n)) (hclean n)
    clean _ _ h := (mem_filter.mp h).2
    rich n p h := by
      obtain ⟨q,hq,rfl⟩ := mem_map.mp (mem_filter.mp h).1
      exact (P.rich _ q hq).incl (F.le _) hstrict.le_apply }
  refine ⟨Q, fun n p hp => ?_⟩
  obtain ⟨q,hq,rfl⟩ := mem_map.mp (mem_filter.mp hp).1
  exact hs _ q hq

/-- Below one dense refinement there is a single usable shore, independent of
all later dense restrictions, cutoffs and script heights. This does not assert
uniform costs for extractions made in different edge sets. -/
theorem exists_persistent_shore {S : HostSeq} {j : ℕ} (hd : S.Dense) (hb : S.Bounded)
    (least : ∀ F : S.Ref, F.out.Active j ∧ ∀ i ∈ Ico 2 j, F.out.Inactive i) :
    ∃ F : S.Ref, ∃ b : Bool, ∀ T : F.out.Ref, ∃ P : CleanSubseq T.out j, P.StartsOn b := by
  classical
  by_cases hall : ∀ F : S.Ref, ∃ P : CleanSubseq F.out j, P.StartsOn false
  · exact ⟨HostSeq.Ref.id S hd,false,hall⟩
  push Not at hall
  obtain ⟨F,hF⟩ := hall
  refine ⟨F,true, fun T => ?_⟩
  obtain ⟨ha,hi⟩ := least (F.comp T)
  obtain ⟨P⟩ := exists_clean_subseq ((F.comp T).val.bounded hb) ha hi
  obtain ⟨b,Q,hs,_⟩ := P.exists_shore
  cases b with
  | true => exact ⟨Q,hs⟩
  | false =>
    obtain ⟨P',hp⟩ := Q.lift_startsOn T.val hs (F.val.bounded hb) (least F).2
    exact (hF P' hp).elim
end Erdos571.SP
