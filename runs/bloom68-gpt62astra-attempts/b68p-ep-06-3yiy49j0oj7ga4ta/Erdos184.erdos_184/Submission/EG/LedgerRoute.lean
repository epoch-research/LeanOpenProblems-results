import Submission.EG.LedgerBudget
import Submission.EG.Router

/-! # Extending a partial routing one position at a time -/
namespace EG.Ledger

structure Entry (N : ℕ) (U : Finset ℕ) (R : Edges ℕ) (col : ℕ → Fin 3) (j : Key) (l : List ℕ) : Prop where
  fits : (ask j).Fits U col l
  short : (l.length : ℝ) ≤ pw N 70
  reserve : pathEdges l ⊆ R
  noEnds : Disjoint (inner j l) (ends j.1)

/-- Separate edges globally, and interiors additionally within each task. -/
def Compatible (j : Key) (l : List ℕ) (k : Key) (m : List ℕ) : Prop :=
  Disjoint (pathEdges l) (pathEdges m) ∧ (j.1 = k.1 → Disjoint (inner j l) (inner k m))

private theorem Compatible.symm {j k : Key} {l m : List ℕ} (h : Compatible j l k m) : Compatible k m j l :=
  ⟨h.1.symm, fun heq => (h.2 heq.symm).symm⟩

structure Routed (N : ℕ) (U : Finset ℕ) (R : Edges ℕ) (col : ℕ → Fin 3) (S : Finset Key) (p : Paths) : Prop where
  entry : ∀ j ∈ S, Entry N U R col j (p j)
  pair : (S : Set Key).Pairwise fun j k => Compatible j (p j) k (p k)
  count : ∀ x ∈ U, uses S p x ≤ cap N

variable {N : ℕ} {U : Finset ℕ} {R : Edges ℕ} {col : ℕ → Fin 3}

/-- The router needs distinct endpoints. For equal endpoints the one-vertex
path meets the very same specification, including freshness of its edges. -/
private theorem choose_one (hm : Margins N) (hr : ColoredRouter N U R col) (j : Key)
    (he : (ask j).src ∈ U ∧ (ask j).dst ∈ U) {W : Finset ℕ} {F : Edges ℕ} (ha : (ask j).avoid ⊆ W)
    (hw : (W.card : ℝ) ≤ (N : ℝ)^(91/100 : ℝ)) (hf : F ⊆ R)
    (hd : ∀ x ∈ U, ((adjIn F x U).card : ℝ) ≤ (N : ℝ)^(90/100 : ℝ)) :
    ∃ l : List ℕ, (ask j).Fits U col l ∧ (l.length : ℝ) ≤ pw N 70 ∧ pathEdges l ⊆ R \ F ∧ Disjoint (inner j l) W := by
  by_cases h : (ask j).src = (ask j).dst
  · refine ⟨[(ask j).src], ⟨by simp, rfl, congrArg some h, ?_, ?_⟩, ?_, by simp [pathEdges], ?_⟩
    · exact Finset.singleton_subset_iff.mpr he.1
    · intro x hx hn; exact (hn (List.mem_singleton.mp hx)).elim
    · simpa only [List.length_singleton, Nat.cast_one] using hm.one_le_length
    · refine Finset.disjoint_left.mpr fun {x} hx => ?_
      obtain ⟨hm, hn, _⟩ := mem_inner.mp hx
      exact (hn (List.mem_singleton.mp hm)).elim
  · obtain ⟨l, hn, hh, ht, hin, hed, hlen, hg⟩ := hr _ he.1 _ he.2 h (ask j).color W hw F hf hd
    refine ⟨l, ⟨hn, hh, ht, hin, ?_⟩, ?_, hed, ?_⟩
    · intro x hx hs ht
      obtain ⟨hc, hnot⟩ := hg x hx hs ht
      exact ⟨hc, fun hav => hnot (ha hav)⟩
    · rwa [show pw N 70 = (N : ℝ)^(7/100 : ℝ) by norm_num [pw]]
    · refine Finset.disjoint_left.mpr fun {x} hx => ?_
      obtain ⟨hl, hs, ht⟩ := mem_inner.mp hx
      exact (hg x hl hs ht).2

private theorem extend {S : Finset Key} {p : Paths} (hp : Routed N U R col S p) {j : Key} (hj : j ∉ S)
    (l : List ℕ) (hfit : (ask j).Fits U col l) (hlen : (l.length : ℝ) ≤ pw N 70)
    (hed : pathEdges l ⊆ R \ spent S p) (hw : Disjoint (inner j l) (forbidden N U S p j)) :
    ∃ q, Routed N U R col (insert j S) q := by
  have hSat : saturated U (cap N) S p ⊆ forbidden N U S p j := fun _ h => mem_forbidden.mpr (.inr (.inl h))
  have hEnds : ends j.1 ⊆ forbidden N U S p j := fun _ h => mem_forbidden.mpr (.inr (.inr (.inl h)))
  have hOld : old S p j.1 ⊆ forbidden N U S p j := fun _ h => mem_forbidden.mpr (.inr (.inr (.inr h)))
  have newEntry : Entry N U R col j l := ⟨hfit, hlen, hed.trans Finset.sdiff_subset, hw.mono_right hEnds⟩
  have newPair (k : Key) (hk : k ∈ S) : Compatible j l k (p k) := by
    have hke : pathEdges (p k) ⊆ spent S p := Finset.subset_biUnion_of_mem (fun i => pathEdges (p i)) hk
    refine ⟨Finset.disjoint_sdiff.symm.mono hed hke, ?_⟩
    intro htask
    have hki : inner k (p k) ⊆ old S p j.1 := Finset.subset_biUnion_of_mem (fun i => inner i (p i)) (Finset.mem_filter.mpr ⟨hk, htask.symm⟩)
    exact hw.mono_right (hki.trans hOld)
  let q : Paths := Function.update p j l
  have qj : q j = l := Function.update_self ..
  have qk {k : Key} (hk : k ∈ S) : q k = p k := Function.update_of_ne (fun h : k = j => hj (h ▸ hk)) _ _
  refine ⟨q, ?_, ?_, ?_⟩
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · rwa [qj]
    · rw [qk hk]; exact hp.entry k hk
  · rw [Finset.coe_insert]
    apply Set.Pairwise.insert
    · intro k hk m hm hkm
      rw [qk hk, qk hm]; exact hp.pair hk hm hkm
    · intro k hk _
      rw [qj, qk hk]; exact ⟨newPair k hk, (newPair k hk).symm⟩
  · intro x hx
    have hold : uses S q x = uses S p x := Finset.sum_congr rfl fun k hk => by rw [qk hk]
    unfold uses
    rw [Finset.sum_insert hj, qj]
    change (if x ∈ inner j l then 1 else 0) + uses S q x ≤ cap N
    rw [hold]
    by_cases hi : x ∈ inner j l
    · have hlt : uses S p x < cap N := lt_of_not_ge fun hc =>
        Finset.disjoint_left.mp hw hi (hSat (Finset.mem_filter.mpr ⟨hx, hc⟩))
      rw [if_pos hi]; omega
    · simpa only [hi, if_false, zero_add] using hp.count x hx

/-- Induct on the set of positions to be routed, always using the full plan's
load and the full task's endpoint set, even for an early prefix. -/
theorem route_all {D : Finset Task} (hm : Margins N) (hr : ColoredRouter N U R col)
    (plan : LocalPlan D U col) (hb : Budget N D) : ∃ p, Routed N U R col (jobs D) p := by
  have go (S : Finset Key) : S ⊆ jobs D → ∃ p, Routed N U R col S p := by
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ => [], by simp, by simp, by simp [uses]⟩
    | @insert j S hj ih =>
      intro h
      obtain ⟨hjD, hS⟩ := Finset.insert_subset_iff.mp h
      obtain ⟨p, hp⟩ := ih hS
      have he := plan.ends j.1 (mem_jobs.mp hjD) (ask j) (j.1.req.get_mem j.2)
      have hl (k : Key) (hk : k ∈ S) := (hp.entry k hk).short
      have hd := spent_degree_lt hm hb hS (fun k hk => (hp.entry k hk).fits.1) hp.count
      have hf : spent S p ⊆ R := Finset.biUnion_subset_iff_forall_subset.mpr fun k hk => (hp.entry k hk).reserve
      obtain ⟨l, hfit, hlen, hed, hw⟩ := choose_one hm hr j he (fun _ h => mem_forbidden.mpr (.inl h))
        (forbidden_lt hm hb hS j hjD hl).le hf (fun x hx => (hd x hx).le)
      exact extend hp hj l hfit hlen hed hw
  exact go _ (by rfl)

end EG.Ledger
