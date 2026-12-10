import Submission.Proof.CoreCycleBounds
import Submission.Proof.CoreColoring

/-! Finite chronological C6/C8 failure counts, derived from actual charged
physical graphs, finite private-blocker sampling, and the kernel R124 bounds. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace SquareCore
open Finset SimpleGraph Balance713
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

def records (L : List (Event V)) : Finset (GeoRecord V) :=
  L.foldr (fun e acc => match e with
    | .inl _ => acc
    | .inr r => insert r acc) ∅

@[simp] theorem records_node (i : Node V) (L : List (Event V)) :
    records (.inl i :: L) = records L := by simp only [records,List.foldr_cons]
@[simp] theorem records_geo (r : GeoRecord V) (L : List (Event V)) :
    records (.inr r :: L) = insert r (records L) := by simp only [records,List.foldr_cons]

@[simp] theorem mem_records (r : GeoRecord V) (L : List (Event V)) :
    r ∈ records L ↔ Sum.inr r ∈ L := by
  induction L with
  | nil => simp [records]
  | cons e L ih => cases e <;> simp only [records_node,records_geo,mem_insert,List.mem_cons,Sum.inr.injEq,Sum.inr_ne_inl,false_or,ih]

namespace Run
variable {G B : SimpleGraph V} {w : SquareWeight G} {α : ℝ} {f : ℕ}
    {A C : Finset (SquareKey V)} {L : List (Event V)}

theorem record_facts (run : Run w B α f A C L) {r : GeoRecord V} (hr : Sum.inr r ∈ L) :
    r.blocker.card ≤ f ∧ r.anchor ∉ r.blocker ∧ r.partner ∉ r.blocker ∧ r.root ∉ r.blocker := by
  induction run with
  | nil => simp at hr
  | node _ _ _ ih => exact ih ((List.mem_cons.mp hr).resolve_left (by simp))
  | geo r' test tail ih =>
    rcases List.mem_cons.mp hr with he | hm
    · cases he
      exact ⟨test.2.1,test.2.2.1,test.2.2.2.1,test.2.2.2.2.1⟩
    · exact ih hm

theorem record_key_injective (run : Run w B α f A C L) {r s : GeoRecord V}
    (hr : Sum.inr r ∈ L) (hs : Sum.inr s ∈ L) (he : r.node = s.node) : r = s := by
  have hh := List.inj_on_of_nodup_map run.keys_nodup hr hs he
  exact Sum.inr.inj hh

theorem geoLedger_eq_sum (run : Run w B α f A C L) :
    geoLedger w L = ∑ r ∈ records L, w.q s(r.anchor,r.partner) r.root := by
  induction run with
  | nil => simp [records,geoLedger]
  | node i test tail ih => simpa only [records_node,geoLedger_node] using ih
  | @geo A C L r test tail ih =>
    have hr : r ∉ records L := by
      intro hr
      exact tail.zero_start_no_key (node_zero_after_cut w A r.node) (.inr r)
        ((mem_records r L).mp hr) rfl
    simp only [records_geo,geoLedger_geo,sum_insert hr,ih]

end Run

/-- Constant-256 shore bound; the root shore has exponent 3/4 for C8. -/
def cycleCost (eight : Bool) (N M : ℝ) : ℝ :=
  256 * ((if eight then N^(3/4:ℝ)*M^(1/2:ℝ) else (N*M)^(2/3:ℝ)) + N + M)

namespace Run
variable {G B : SimpleGraph V} {w : SquareWeight G} {α : ℝ} {f : ℕ}
    {A C : Finset (SquareKey V)} {L : List (Event V)}

/-- A full finite bound for ONE anchor, ONE recorded length and ONE independent
root color class. C is an actual set of geometrically charged triples from the
run, not a hypothetical family of failed edges. -/
theorem failure_class_bound (run : Run w B α f A C L)
    (D : Finset (GeoRecord V)) (a : V) (eight : Bool) (U W : Finset V)
    (hD : ∀ r ∈ D, Sum.inr r ∈ L)
    (ha : ∀ r ∈ D, r.anchor = a)
    (hlen : ∀ r ∈ D, r.length = if eight then 8 else 6)
    (hU : ∀ r ∈ D, r.root ∈ U) (hW : ∀ r ∈ D, r.partner ∈ W)
    (hind : ∀ x ∈ U, ∀ y ∈ U, ¬ B.Adj x y) :
    (D.card : ℝ) ≤ Sampling.Q f * cycleCost eight U.card W.card := by
  let keep (s : V → Sampling.Tag f) (r : GeoRecord V) : Prop :=
    r ∈ D ∧ Sampling.Keep f r.root r.partner r.blocker s
  let R (s : V → Sampling.Tag f) : Finset V := univ.filter (fun x => s x = 0)
  let US (s : V → Sampling.Tag f) := U.filter (fun x => s x = 0)
  let WS (s : V → Sampling.Tag f) := W.filter (fun x => s x = 1)
  have h01 : (0 : Sampling.Tag f) ≠ 1 := by simp [Sampling.Tag]
  have hparts (s : V → Sampling.Tag f) :
      (chargedGraph L (keep s) (R s)).IsBipartiteWith (US s) (WS s) := by
    refine ⟨?_,?_⟩
    · apply Set.disjoint_left.mpr
      intro x hx hy
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      exact h01 (hx'.symm.trans hy')
    · intro x y hxy
      rcases hxy with h | h
      · obtain ⟨r,hr,hk,rfl,rfl⟩ := h.2.2
        exact Or.inl ⟨mem_filter.mpr ⟨hU r hk.1,hk.2.1⟩,
          mem_filter.mpr ⟨hW r hk.1,hk.2.2.1⟩⟩
      · obtain ⟨r,hr,hk,rfl,rfl⟩ := h.2.2
        exact Or.inr ⟨mem_filter.mpr ⟨hW r hk.1,hk.2.2.1⟩,
          mem_filter.mpr ⟨hU r hk.1,hk.2.1⟩⟩
  have hfree (s : V → Sampling.Tag f) :
      ¬Nonempty (Copy (cycleGraph (if eight then 8 else 6)) (chargedGraph L (keep s) (R s))) := by
    apply run.retained_cycle_free (keep s) (R s) a (if eight then 8 else 6)
    · cases eight <;> simp
    · intro r hr; exact ha r hr.1
    · intro r hr; exact hlen r hr.1
    · intro r hr
      exact ⟨mem_filter.mpr ⟨mem_univ _,hr.2.1⟩,by
        intro hm
        exact h01 ((mem_filter.mp hm).2.symm.trans hr.2.2.1)⟩
    · intro r t hr ht
      constructor
      · intro hm
        exact (hr.2.2.2 _ hm).1 ht.2.1
      · intro hm
        exact (hr.2.2.2 _ hm).2 ht.2.2.1
    · intro r t hr ht
      exact hind _ (hU r hr.1) _ (hU t ht.1)
  have hbound (s : V → Sampling.Tag f) :
      ((chargedGraph L (keep s) (R s)).edgeFinset.card : ℝ) ≤ cycleCost eight U.card W.card := by
    have hUS : ((US s).card : ℝ) ≤ U.card := by exact_mod_cast card_filter_le U _
    have hWS : ((WS s).card : ℝ) ≤ W.card := by exact_mod_cast card_filter_le W _
    cases eight with
    | false =>
      have h := CycleBounds.c6_bound (chargedGraph L (keep s) (R s)) (US s) (WS s) (hparts s) (hfree s)
      refine h.trans ?_
      unfold cycleCost
      simp only [Bool.false_eq_true,if_false]
      gcongr
    | true =>
      have h := CycleBounds.c8_bound (chargedGraph L (keep s) (R s)) (US s) (WS s) (hparts s) (hfree s)
      refine h.trans ?_
      unfold cycleCost
      simp only [if_true]
      gcongr
  have hcount (s : V → Sampling.Tag f) :
      ((D.filter (fun r => Sampling.Keep f r.root r.partner r.blocker s)).card : ℝ) ≤
        ((chargedGraph L (keep s) (R s)).edgeFinset.card : ℝ) := by
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun r : GeoRecord V => s(r.root,r.partner))
    · intro r hr
      have hh := mem_filter.mp hr
      apply mem_edgeFinset.mpr
      exact Or.inl ⟨mem_filter.mpr ⟨mem_univ _,hh.2.1⟩,
        (by intro hm; exact h01 ((mem_filter.mp hm).2.symm.trans hh.2.2.1)),
        r,hD r hh.1,hh,rfl,rfl⟩
    · intro r hr t ht he
      have hr' := mem_filter.mp hr
      have ht' := mem_filter.mp ht
      rcases Sym2.eq_iff.mp he with ⟨hroot,hpartner⟩ | ⟨hroot,hpartner⟩
      · apply run.record_key_injective (hD r hr'.1) (hD t ht'.1)
        simp only [GeoRecord.node,ha r hr'.1,ha t ht'.1,hroot,hpartner]
      · have heq : (0 : Sampling.Tag f) = 1 := by
          calc
            0 = s r.root := hr'.2.1.symm
            _ = s t.partner := congrArg s hroot
            _ = 1 := ht'.2.2.1
        exact (h01 heq).elim
  have hsample := Sampling.simultaneous_lower_bound (ι := D) f
    (fun r => r.val.root) (fun r => r.val.partner) (fun r => r.val.blocker)
    (fun r => by
      have hw := Actual.positive_q_actual _ (run.charge_current (hD r.val r.property))
      have h := (isWedge_mk G r.val.anchor r.val.partner r.val.root).mp hw
      exact h.2.2.ne.symm)
    (fun r => (run.record_facts (hD r.val r.property)).2.2.2)
    (fun r => (run.record_facts (hD r.val r.property)).2.2.1)
    (fun r => (run.record_facts (hD r.val r.property)).1)
  have hsel (s : V → Sampling.Tag f) :
      (∑ r : D, if Sampling.Keep f r.val.root r.val.partner r.val.blocker s then (1:ℝ) else 0) =
      ((D.filter (fun r => Sampling.Keep f r.root r.partner r.blocker s)).card : ℝ) := by
    rw [sum_coe_sort D (fun r => if Sampling.Keep f r.root r.partner r.blocker s then (1:ℝ) else 0)]
    exact sum_boole _ D
  have havg : (D.card : ℝ) / Sampling.Q f ≤ cycleCost eight U.card W.card := by
    calc
      _ ≤ ∑ s : V → Sampling.Tag f, Sampling.density f s *
          ((D.filter (fun r => Sampling.Keep f r.root r.partner r.blocker s)).card : ℝ) := by
        simpa only [Fintype.card_coe, hsel] using hsample
      _ ≤ ∑ s : V → Sampling.Tag f, Sampling.density f s * cycleCost eight U.card W.card := by
        apply sum_le_sum
        intro s _
        exact mul_le_mul_of_nonneg_left ((hcount s).trans (hbound s)) (Sampling.density_nonneg f s)
      _ = _ := by rw [← sum_mul,Sampling.total_density,one_mul]
  have hQ : 0 < Sampling.Q f := by unfold Sampling.Q; positivity
  have hh := (div_le_iff₀ hQ).mp havg
  simpa only [mul_comm] using hh

end Run
end
end SquareCore
