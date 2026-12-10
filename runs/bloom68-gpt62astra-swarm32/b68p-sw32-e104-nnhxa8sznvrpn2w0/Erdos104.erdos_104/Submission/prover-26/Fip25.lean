import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic

/-! Dense countable rows of finite windows contain infinitely many distinct rows
whose every fixed finite prefix has linearly many common true neighbors on the
original window ultrafilter. The density denominator may depend on the prefix. -/
namespace Erdos104.Fip25
open Filter
noncomputable section

variable {I R B : Type*}

open scoped Classical in
/-- A union lower bound in a form which never divides by the window size. -/
theorem sum_card_le (s : Finset I) (A : I → Finset B) (L M : ℕ)
    (pair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → L * (A i ∩ A j).card ≤ M) :
    L * ∑ i ∈ s, (A i).card ≤ L * (s.biUnion A).card + s.card ^ 2 * M := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hprev := ih (fun a ha b hb => pair a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))
    have hcap : L * (A i ∩ s.biUnion A).card ≤ s.card * M := by
      calc
        _ ≤ L * ∑ j ∈ s, (A i ∩ A j).card := by
          rw [Finset.inter_biUnion]; exact Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ j ∈ s, L * (A i ∩ A j).card := Finset.mul_sum ..
        _ ≤ ∑ _j ∈ s, M := Finset.sum_le_sum fun j hj =>
          pair i (Finset.mem_insert_self ..) j (Finset.mem_insert_of_mem hj) (fun h => hi (h ▸ hj))
        _ = _ := by simp
    have hcard := Finset.card_union_add_card_inter (A i) (s.biUnion A)
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hi, Finset.sum_insert hi]
    calc
      _ ≤ L * ((A i).card + (s.biUnion A).card) + s.card ^ 2 * M := by simp only [Nat.mul_add]; omega
      _ = L * (A i ∪ s.biUnion A).card + L * (A i ∩ s.biUnion A).card + s.card ^ 2 * M := by rw [← hcard]; ring
      _ ≤ _ := by nlinarith only [hcap, Nat.zero_le (s.card * M), Nat.zero_le M]

/-- A locally finite symmetric graph on an infinite family has independent finite
sets of arbitrary size. The relation need not be irreflexive. -/
theorem independent_sample {T : Set I} (inf : T.Infinite) (rel : I → I → Prop)
    (sym : ∀ i j, rel i j → rel j i) (hf : ∀ i ∈ T, {j ∈ T | rel i j}.Finite)
    (n : ℕ) : ∃ s : Finset I, (s : Set I) ⊆ T ∧ s.card = n ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬rel i j := by
  classical
  induction n with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs, hcard, hn⟩ := ih
    have hfin : (⋃ i ∈ (s : Set I), {j ∈ T | rel i j}).Finite :=
      s.finite_toSet.biUnion (fun i hi => hf i (hs hi))
    obtain ⟨a, ha, haF⟩ := inf.exists_notMem_finite (s.finite_toSet.union hfin)
    have hnot : a ∉ s := fun h => haF (Or.inl h)
    have hn' (j : I) (hj : j ∈ s) : ¬rel j a := fun h =>
      haF (Or.inr (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hj, ha, h⟩⟩))
    refine ⟨insert a s, ?_, by simp [hnot,hcard], ?_⟩
    · simpa using Set.insert_subset ha hs
    · intro i hi j hj hne
      rcases Finset.mem_insert.mp hi with hia | hist <;> rcases Finset.mem_insert.mp hj with hja | hjst
      · exact False.elim (hne (hia.trans hja.symm))
      · subst i; exact fun h => hn' _ hjst (sym _ _ h)
      · subst j; exact hn' _ hist
      · exact hn _ hist _ hjst hne

open scoped Classical in
/-- One step of the extraction: one row has infinitely many other rows with
large intersection, keeping the denominator *uniform* across those rows. -/
theorem popular {U : Ultrafilter R} {N : R → ℕ} {W K : ℕ} {T : Set I}
    {B0 : R → Finset B} {A : I → R → Finset B} (inf : T.Infinite)
    (pos : ∀ᶠ r in U, 0 < N r) (window : ∀ᶠ r in U, (B0 r).card ≤ W * N r)
    (sub : ∀ i ∈ T, ∀ᶠ r in U, A i r ⊆ B0 r)
    (low : ∀ i ∈ T, ∀ᶠ r in U, N r ≤ K * (A i r).card) :
    ∃ i ∈ T, ∃ L : ℕ, {j ∈ T | j ≠ i ∧ ∀ᶠ r in U, N r ≤ L * (A i r ∩ A j r).card}.Infinite := by
  let n := K*W+1
  let L := K*n^2+1
  let rel (i j : I) := ∀ᶠ r in U, N r ≤ L*(A i r ∩ A j r).card
  have sym (i j : I) (h : rel i j) : rel j i := by simpa [rel, Finset.inter_comm] using h
  suffices H : ∃ i ∈ T, {j ∈ T | rel i j}.Infinite by
    obtain ⟨i,hi,H⟩ := H
    refine ⟨i,hi,L, (H.sdiff (Set.finite_singleton i)).mono ?_⟩
    intro j hj
    exact ⟨hj.1.1, hj.2, hj.1.2⟩
  by_contra! hf
  obtain ⟨s, hs, hcard, hpair⟩ := independent_sample inf rel sym hf n
  have hw : ∀ᶠ r in U, ∀ i ∈ s, A i r ⊆ B0 r := s.eventually_all.2 fun i hi => sub i (hs hi)
  have hd : ∀ᶠ r in U, ∀ i ∈ s, N r ≤ K*(A i r).card := s.eventually_all.2 fun i hi => low i (hs hi)
  have hp : ∀ᶠ r in U, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → L*(A i r ∩ A j r).card ≤ N r := by
    apply s.eventually_all.2
    intro i hi
    apply s.eventually_all.2
    intro j hj
    by_cases h : i = j
    · exact .of_forall fun _ hn => (hn h).elim
    filter_upwards [Ultrafilter.eventually_not.2 (hpair i hi j hj h)] with r hnot
    exact fun _ => Nat.le_of_lt (Nat.lt_of_not_ge hnot)
  obtain ⟨r, hN, hB, hw, hd, hp⟩ := (pos.and (window.and (hw.and (hd.and hp)))).exists
  have htotal : n * N r ≤ K * ∑ i ∈ s, (A i r).card := by
    simpa [← Finset.mul_sum, hcard] using Finset.sum_le_sum hd
  have hbound := sum_card_le s (fun i => A i r) L (N r) hp
  rw [hcard] at hbound
  have hUcard := (Finset.card_le_card (Finset.biUnion_subset.mpr hw)).trans hB
  have hsmall : L * n ≤ K * (L * W + n ^ 2) := by
    apply Nat.le_of_mul_le_mul_right _ hN
    calc
      L*n*N r = L*(n*N r) := Nat.mul_assoc ..
      _ ≤ L*(K * ∑ i ∈ s, (A i r).card) := Nat.mul_le_mul_left _ htotal
      _ = K*(L * ∑ i ∈ s, (A i r).card) := by ring
      _ ≤ K*(L*(s.biUnion (fun i => A i r)).card + n^2*N r) := Nat.mul_le_mul_left _ hbound
      _ ≤ K*(L*(W*N r) + n^2*N r) := by gcongr
      _ = _ := by ring
  have hbig : K*(L*W+n^2) < L*n := by
    dsimp [n,L]; ring_nf; omega
  exact hbig.not_ge hsmall

open scoped Classical in
/-- State after fixing a finite prefix. `win` has been restricted to the true
neighbors of this prefix. There are still infinitely many candidate rows with
one common lower denominator in the restricted window. -/
private structure Camp (U : Ultrafilter R) (N : R → ℕ) (W : ℕ) (P : I → R × B → Prop) where
  win : R → Finset B
  pool : Set I
  inf : pool.Infinite
  upper : ∀ᶠ r in U, (win r).card ≤ W*N r
  lower : ∃ K : ℕ, ∀ i ∈ pool, ∀ᶠ r in U, N r ≤ K*((win r).filter fun b => P i (r,b)).card

open scoped Classical in
private theorem Camp.progress {U : Ultrafilter R} {N : R → ℕ} {W : ℕ} {P : I → R × B → Prop}
    (pos : ∀ᶠ r in U, 0 < N r) (C : Camp U N W P) :
    ∃ (i : I) (D : Camp U N W P), i ∈ C.pool ∧ D.pool ⊆ C.pool ∧ i ∉ D.pool ∧
      ∀ r, D.win r = (C.win r).filter (fun b => P i (r,b)) := by
  let A (i : I) (r : R) := (C.win r).filter fun b => P i (r,b)
  obtain ⟨K,hK⟩ := C.lower
  obtain ⟨i, hi, L, hf⟩ := popular (A := A) C.inf pos C.upper
    (fun _ _ => .of_forall (fun _ => Finset.filter_subset ..)) hK
  let T := {j ∈ C.pool | j ≠ i ∧ ∀ᶠ r in U, N r ≤ L*(A i r ∩ A j r).card}
  have hA (r : R) (j : I) : (A i r ∩ A j r) = (A i r).filter (fun b => P j (r,b)) := by
    ext b; simp [A, and_assoc, and_left_comm]
  let D : Camp U N W P :=
    { win := A i, pool := T, inf := hf
      upper := C.upper.mono (fun r h => (Finset.card_le_card (Finset.filter_subset ..)).trans h)
      lower := ⟨L, fun j hj => (hj.2.2).mono (fun r h => hA r j ▸ h)⟩ }
  exact ⟨i,D,hi,(fun _ h => h.1),(fun h => h.2.1 rfl),(fun _ => rfl)⟩

open scoped Classical in
/-- Infinite intersections in the row direction, growing windows in the other.
Uniformly dense here means each fixed row eventually has `N/K` actual neighbors
in its own right; the exceptional windows can differ for every row. -/
theorem dense_prefixes {U : Ultrafilter R} {N : R → ℕ} {W K : ℕ} (T : Set I)
    (B0 : R → Finset B) (P : I → R × B → Prop) (inf : T.Infinite)
    (pos : ∀ᶠ r in U, 0 < N r) (upper : ∀ᶠ r in U, (B0 r).card ≤ W * N r)
    (lower : ∀ i ∈ T, ∀ᶠ r in U, N r ≤ K * ((B0 r).filter fun b => P i (r,b)).card) :
    ∃ f : ℕ ↪ I, (∀ n, f n ∈ T) ∧ ∀ k, ∃ d : ℕ, ∀ᶠ r in U,
      N r ≤ d * ((B0 r).filter fun b => ∀ j < k, P (f j) (r,b)).card := by
  let start : Camp U N W P := ⟨B0, T, inf, upper, K, lower⟩
  choose pick step hp hs he hw using Camp.progress pos (P := P) (W := W)
  let camps : ℕ → Camp U N W P := Nat.rec start (fun _ C => step C)
  have zero : camps 0 = start := rfl
  have succ (n) : camps (n+1) = step (camps n) := rfl
  let f (n : ℕ) := pick (camps n)
  have hm : Antitone (fun n => (camps n).pool) := antitone_nat_of_succ_le fun n => hs (camps n)
  have good (n : ℕ) : f n ∈ (camps n).pool := hp _
  have sep {n m : ℕ} (hlt : n < m) : f m ≠ f n := by
    intro h
    have hmem := hm (show n+1 ≤ m from hlt) (good m)
    exact he _ (h ▸ hmem)
  have inj : Function.Injective f := by
    intro n m h
    rcases lt_trichotomy n m with hlt | heq | hgt
    · exact (sep hlt h.symm).elim
    · exact heq
    · exact (sep hgt h).elim
  refine ⟨⟨f, inj⟩,(fun n => hm (Nat.zero_le n) (good n)), ?_⟩
  intro k
  change ∃ d : ℕ, ∀ᶠ r in U, N r ≤ d * ((B0 r).filter fun b => ∀ j < k, P (f j) (r,b)).card
  have win (n : ℕ) (r : R) : (camps n).win r = (B0 r).filter fun b => ∀ j < n, P (f j) (r,b) := by
    induction n with
    | zero => change B0 r = _; simp
    | succ n ih =>
      rw [succ, hw, ih]
      ext b
      simp only [Finset.mem_filter, Nat.forall_lt_succ_right, f, and_assoc]
  obtain ⟨d, hd⟩ := (camps k).lower
  refine ⟨d, (hd _ (good k)).mono fun r hr => ?_⟩
  apply hr.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  exact (Finset.filter_subset ..).trans (win k r ▸ Finset.Subset.refl _)

open scoped Classical in
/-- The cardinal prefix statement directly in window/test notation. -/
theorem exists_prefix_many {U : Ultrafilter R} {N : R → ℕ} {W K : ℕ} (T : Set I)
    (B0 : R → Finset B) (P : I → R × B → Prop) (inf : T.Infinite)
    (grow : Tendsto N U atTop) (upper : ∀ᶠ r in U, (B0 r).card ≤ W * N r)
    (lower : ∀ i ∈ T, ∀ᶠ r in U, N r ≤ K * ((B0 r).filter fun b => P i (r,b)).card) :
    ∃ f : ℕ ↪ I, (∀ n, f n ∈ T) ∧ ∀ k m : ℕ, ∀ᶠ r in U,
      m < ((B0 r).filter fun b => ∀ j < k, P (f j) (r,b)).card := by
  obtain ⟨f, hT, hf⟩ := dense_prefixes T B0 P inf (grow.eventually_ge_atTop 1) upper lower
  refine ⟨f,hT,fun k m => ?_⟩
  obtain ⟨d,hd⟩ := hf k
  filter_upwards [hd,grow.eventually_gt_atTop (d*m)] with r hr hn
  by_contra! h
  exact hn.not_ge (hr.trans (Nat.mul_le_mul_left _ h))

end
end Erdos104.Fip25
