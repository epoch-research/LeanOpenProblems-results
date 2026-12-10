import Submission.PortLift

/-! Greedy conflict selection, deletion of lifted cycles, and the bounded singleton tail. -/
namespace EG.Port
open Finset OrderTools
variable {V : Type*} [DecidableEq V]

/-- Each greedy choice removes at most `(D+1)*D` indices, including itself. -/
theorem select_disjoint {D : ℕ} (T : Finset (Segment V)) (hs : ∀ i ∈ T, i.vs.length ≤ D+1)
    (hl : ∀ v, (T.filter (fun i => v ∈ i.vs)).card ≤ D) :
    ∃ J ⊆ T, VSeparate J ∧ T.card ≤ (D+1)*D*J.card := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · exact ⟨∅,Subset.rfl,by simp [VSeparate],by simp⟩
    let N := i.vs.toFinset.biUnion (fun v => T.filter (fun j => v ∈ j.vs))
    have hN : N ⊆ T := biUnion_subset_iff_forall_subset.mpr (fun _ _ => filter_subset ..)
    have hit {j : Segment V} (hj : j ∈ T) {v : V} (hv : v ∈ i.vs) (hv' : v ∈ j.vs) : j ∈ N :=
      mem_biUnion.mpr ⟨v,List.mem_toFinset.mpr hv,mem_filter.mpr ⟨hj,hv'⟩⟩
    have ha : i.a ∈ i.vs := by simp [Segment.vs]
    have hiN := hit hi ha ha
    have hsize : N.card ≤ (D+1)*D := calc
      _ ≤ ∑ v ∈ i.vs.toFinset, (T.filter (fun j => v ∈ j.vs)).card := card_biUnion_le
      _ ≤ ∑ _v ∈ i.vs.toFinset, D := sum_le_sum (fun v _ => hl v)
      _ = i.vs.toFinset.card*D := by simp
      _ ≤ (D+1)*D := Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (hs i hi))
    obtain ⟨J,hJ,hv,hc⟩ := ih (T\N) (sdiff_ssubset hN ⟨i,hiN⟩)
      (fun j hj => hs j (mem_sdiff.mp hj).1)
      (fun v => (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hl v))
    have clean (j : Segment V) (hj : j ∈ J) : i.vs.Disjoint j.vs := by
      obtain ⟨hjt,hn⟩ := mem_sdiff.mp (hJ hj)
      exact List.disjoint_left.mpr (fun {_} h h' => hn (hit hjt h h'))
    have hn : i ∉ J := fun hm => (mem_sdiff.mp (hJ hm)).2 hiN
    refine ⟨insert i J,insert_subset hi (hJ.trans sdiff_subset),?_,?_⟩
    · intro j hj k hk hne
      rcases mem_insert.mp hj with hji|hj₀
      · subst j; exact clean _ ((mem_insert.mp hk).resolve_left (Ne.symm hne))
      rcases mem_insert.mp hk with hki|hk₀
      · subst k; exact (clean _ hj₀).symm
      · exact hv _ hj₀ _ hk₀ hne
    · rw [card_insert_of_notMem hn,Nat.mul_succ]
      have := card_sdiff_add_card_eq_card hN; omega

/-- Pay a whole augmented pool. One unit is charged to each cycle deletion, and only
when the residual index set is small do we spend singleton edges. -/
theorem pack {D : ℕ} (H : Finset V) (s : Ports V) (T : Finset (Segment V))
    (hn : ∀ i ∈ T, i.vs.Nodup) (hs : ∀ i ∈ T, i.vs.length ≤ D+1)
    (hl : ∀ v, (T.filter (fun i => v ∈ i.vs)).card ≤ D)
    (ha : ∀ i ∈ T, ∀ v ∈ i.vs, v ∉ H) (hh : ∀ i ∈ T, ∀ v ∈ i.ends, s i v ∈ H)
    (hd : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (i.full s) (j.full s)) :
    Pay (T.biUnion (Segment.full s)) (T.card + (D+2)^3 * H.card) := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases small : T.card ≤ (D+1)*D*H.card
    · have hsize (i : Segment V) (hi : i ∈ T) : (i.full s).card ≤ D+2 := by
        rw [Segment.full_eq]; apply (card_ed _).trans
        have h := hs i hi; simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel]; omega
      have cost : (T.biUnion (Segment.full s)).card ≤ (D+2)*T.card :=
        card_biUnion_le.trans ((sum_le_sum (fun i hi => hsize i hi)).trans_eq (by simp [Nat.mul_comm]))
      apply (Pay.singles _).mono
      calc
        _ ≤ (D+2)*((D+1)*D*H.card) := cost.trans (Nat.mul_le_mul_left _ small)
        _ = ((D+2)*(D+1)*D) * H.card := by ring
        _ ≤ (D+2)^3 * H.card := Nat.mul_le_mul_right _ (by nlinarith)
        _ ≤ _ := by omega
    obtain ⟨J,hJ,hv,hc⟩ := select_disjoint T hs hl
    have hj : H.card < J.card := lt_of_not_ge (fun h => small (hc.trans (Nat.mul_le_mul_left _ h)))
    obtain ⟨B,hB,hne,cy⟩ := lift_circuit H s J (fun i hi => hn i (hJ hi)) hv
      (fun i hi => ha i (hJ hi)) (fun i hi => hh i (hJ hi)) hj
    have hBT := hB.trans hJ
    have hrec := ih (T\B) (sdiff_ssubset hBT hne) (fun i hi => hn i (mem_sdiff.mp hi).1)
      (fun i hi => hs i (mem_sdiff.mp hi).1)
      (fun v => (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hl v))
      (fun i hi => ha i (mem_sdiff.mp hi).1) (fun i hi => hh i (mem_sdiff.mp hi).1)
      (fun i hi j hj => hd i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1)
    have dis : Disjoint (B.biUnion (Segment.full s)) ((T\B).biUnion (Segment.full s)) := by
      apply (disjoint_biUnion_left ..).mpr; intro i hi; apply (disjoint_biUnion_right ..).mpr; intro j hj
      exact hd i (hBT hi) j (mem_sdiff.mp hj).1 (fun he => (mem_sdiff.mp hj).2 (he ▸ hi))
    have eqn : B.biUnion (Segment.full s) ∪ (T\B).biUnion (Segment.full s) = T.biUnion (Segment.full s) := by
      rw [← union_biUnion,union_sdiff_of_subset hBT]
    exact eqn ▸ ((Pay.cycle cy).add hrec dis).mono (by have := card_lt_card (sdiff_ssubset hBT hne); omega)

end EG.Port
