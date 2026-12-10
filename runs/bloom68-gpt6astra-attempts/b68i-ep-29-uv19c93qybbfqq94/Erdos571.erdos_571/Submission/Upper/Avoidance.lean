import Submission.Upper.RichWalks

/-!
# Deleting a bounded vertex set without changing the vertex type

`avoidGraph G Z` isolates `Z` and retains precisely the other edges. Thus all
threshold sets for the avoidance argument are computed in the deleted graph,
as required by the audit. The quantitative loss is proved from the actual
finite walk families.
-/

namespace Erdos571.Upper

open Finset Function SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- Delete every edge incident to a forbidden vertex. -/
def avoidGraph (G : SimpleGraph V) (Z : Finset V) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ v ∉ Z ∧ w ∉ Z
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (Z : Finset V) :
    DecidableRel (avoidGraph G Z).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

omit [DecidableEq V] in
theorem avoidGraph_le (G : SimpleGraph V) (Z : Finset V) : avoidGraph G Z ≤ G :=
  fun _ _ h => h.1

variable [Fintype V]
variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Threshold sets are monotone under adding graph edges. -/
theorem rich_mono (hGH : G ≤ H) (Y : Finset V) (M a : ℕ) :
    rich G Y M a ⊆ rich H Y M a := by
  induction a with
  | zero => exact subset_rfl
  | succ a ih =>
    intro v hv
    rw [mem_rich_succ] at hv ⊢
    apply hv.trans
    apply card_le_card
    intro w hw
    rcases mem_filter.mp hw with ⟨hw, hr⟩
    exact mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr
      (hGH ((G.mem_neighborFinset _ _).mp hw)), ih hr⟩

/-- A positive threshold in the deleted graph cannot contain a forbidden vertex. -/
theorem not_mem_of_mem_rich_avoid (Y Z : Finset V) (M a : ℕ) (hM : 0 < M)
    (v : V) (hv : v ∈ rich (avoidGraph G Z) Y M (a + 1)) : v ∉ Z := by
  have hc := (mem_rich_succ (avoidGraph G Z) Y M a v).mp hv
  obtain ⟨w, hw⟩ := card_pos.mp (hM.trans_le hc)
  exact ((avoidGraph G Z).mem_neighborFinset _ _).mp (mem_filter.mp hw).1 |>.2.1

/-- Deleting vertices does not increase any degree. -/
theorem degree_avoid_le (Z : Finset V) (v : V) : (avoidGraph G Z).degree v ≤ G.degree v :=
  (avoidGraph G Z).degree_le_of_le (avoidGraph_le G Z)

namespace FWalk

/-- A walk avoiding every forbidden vertex is a walk in the deleted graph. -/
def toAvoid {k : ℕ} (p : FWalk G k) (Z : Finset V) (hp : ∀ i, p.val i ∉ Z) :
    FWalk (avoidGraph G Z) k :=
  ⟨p.val, fun i => ⟨p.property i, hp i.castSucc, hp i.succ⟩⟩

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
@[simp] theorem start_toAvoid {k : ℕ} (p : FWalk G k) (Z : Finset V)
    (hp : ∀ i, p.val i ∉ Z) : (p.toAvoid Z hp).start = p.start := rfl

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
@[simp] theorem finish_toAvoid {k : ℕ} (p : FWalk G k) (Z : Finset V)
    (hp : ∀ i, p.val i ∉ Z) : (p.toAvoid Z hp).finish = p.finish := rfl

/-- At most `|Z| (k+1) Δ^k` terminal walks disappear on deleting `Z`. The
estimate is additive, so it remains meaningful at maximum degree zero. -/
theorem countTo_le_bad_add_avoid (Y Z : Finset V) (Δ : ℕ)
    (hΔ : ∀ v, G.degree v ≤ Δ) (k : ℕ) (v : V) (hv : v ∉ Z) :
    countTo G Y (k + 1) v ≤ Z.card * (k + 1) * Δ ^ k +
      countTo (avoidGraph G Z) Y (k + 1) v := by
  classical
  let A := {p : From G (k + 1) v // p.val.finish ∈ Y}
  let P : A → Prop := fun p => ∀ i, p.val.val.val i ∉ Z
  let bad : {p : A // ¬ P p} →
      {p : From G (k + 1) v // ∃ i, p.val.val i ∈ Z} := fun p =>
    ⟨p.val.val, by simpa only [P, not_forall, not_not] using p.property⟩
  have hbadinj : Injective bad := by
    intro p q hpq
    have he : p.val.val = q.val.val :=
      congrArg (fun r : {p : From G (k + 1) v // ∃ i, p.val.val i ∈ Z} => r.val) hpq
    exact Subtype.ext (Subtype.ext he)
  have hbad : Fintype.card {p : A // ¬ P p} ≤ Z.card * (k + 1) * Δ ^ k :=
    (Fintype.card_le_of_injective bad hbadinj).trans (card_hit_le Δ hΔ k v Z hv)
  let good : {p : A // P p} →
      {p : From (avoidGraph G Z) (k + 1) v // p.val.finish ∈ Y} := fun p =>
    ⟨⟨p.val.val.val.toAvoid Z p.property, p.val.val.property⟩, p.val.property⟩
  have hgoodinj : Injective good := by
    intro p q hpq
    have he : p.val.val.val.val = q.val.val.val.val :=
      congrArg (fun r : {p : From (avoidGraph G Z) (k + 1) v // p.val.finish ∈ Y} =>
        r.val.val.val) hpq
    exact Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext he)))
  have hgood : Fintype.card {p : A // P p} ≤ countTo (avoidGraph G Z) Y (k + 1) v :=
    Fintype.card_le_of_injective good hgoodinj
  have hc := card_subtype_add_compl P
  change Fintype.card A ≤ _
  omega

/-- Partition terminal walks by the actual terminal vertex. -/
theorem countTo_eq_sum_singletons (Y : Finset V) (k : ℕ) (v : V) :
    countTo G Y k v = ∑ y ∈ Y, countTo G {y} k v := by
  classical
  simp only [countTo, Fintype.card_subtype, mem_singleton]
  exact (sum_card_fiberwise_eq_card_filter univ Y (fun p : From G k v => p.val.finish)).symm

/-- Uniform bundles to distinct terminals add without any overcount. -/
theorem mul_card_le_countTo (Y : Finset V) (Q k : ℕ) (v : V)
    (hQ : ∀ y ∈ Y, Q ≤ countTo G {y} k v) :
    Q * Y.card ≤ countTo G Y k v := by
  rw [countTo_eq_sum_singletons]
  calc
    Q * Y.card = ∑ _y ∈ Y, Q := by simp [mul_comm]
    _ ≤ _ := sum_le_sum hQ

theorem countTo_mono {Y Y' : Finset V} (hY : Y ⊆ Y') (k : ℕ) (v : V) :
    countTo G Y k v ≤ countTo G Y' k v :=
  Fintype.card_subtype_mono _ _ (fun _ hp => hY hp)

end FWalk

namespace FPath

/-- The number of injective, oriented length-`k` paths with these endpoints. -/
noncomputable def countBetween (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (v w : V) : ℕ :=
  Fintype.card {p : From G k v // p.val.val.finish = w}

/-- Distinct injective paths give distinct walks with the same endpoint. -/
theorem countBetween_le_walk (k : ℕ) (v w : V) :
    countBetween G k v w ≤ FWalk.countTo G {w} k v := by
  classical
  let f : {p : From G k v // p.val.val.finish = w} →
      {p : FWalk.From G k v // p.val.finish ∈ ({w} : Finset V)} := fun p =>
    ⟨⟨p.val.val.val, p.val.property⟩, by simpa using p.property⟩
  apply Fintype.card_le_of_injective f
  intro p q hpq
  have he : p.val.val.val = q.val.val.val :=
    congrArg (fun r : {p : FWalk.From G k v // p.val.finish ∈ ({w} : Finset V)} =>
      r.val.val) hpq
  exact Subtype.ext (Subtype.ext (Subtype.ext he))

end FPath
end Erdos571.Upper
