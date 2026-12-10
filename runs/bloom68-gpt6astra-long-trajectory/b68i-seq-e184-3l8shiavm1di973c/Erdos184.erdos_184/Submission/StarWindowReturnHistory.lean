import Submission.StarWindowReturnKernel
import Submission.StarWindowAtomRequests

/-!
# Original request counts control EVERY actual earlier-choice history

The previous outgoing target table is built from the literal finite historyPrefix,
not supplied as a freshness oracle. Its cardinality plus the current request
is at most the complete original request count. Thus the actual normalized
history kernel always has the audited `4/k` envelope on the prescribed run.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowReturn
open StarWindowAtom StarWindowFiniteKernel
variable {V H : Type*} [Fintype V] [DecidableEq V] [DecidableEq H]
variable {n : ℕ}

/-- All earlier outgoing targets from the SAME original port. -/
def priorTargets (origin : Fin n → V) (t : Fin n) (h : History V t.val) : Finset V :=
  (Finset.univ.filter fun j : Fin t.val => origin ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩ = origin t).image h

/-- Current request included, so the previous outgoing count is at most `r-1`.
This bound is true even at impossible histories (duplicate past targets only
make its left side smaller). -/
lemma priorTargets_count (origin : Fin n → V) (t : Fin n) (h : History V t.val) :
    (priorTargets origin t h).card + 1 ≤
      (Finset.univ.filter fun j : Fin n => origin j = origin t).card := by
  let D := Finset.univ.filter fun j : Fin n => origin j = origin t
  let B := Finset.univ.filter fun j : Fin t.val => origin ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩ = origin t
  let inc : Fin t.val → Fin n := fun j => ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩
  have hi : Function.Injective inc := by intro i j hij; exact Fin.ext (congrArg (fun k : Fin n => k.val) hij)
  have hsub : B.image inc ⊆ D.erase t := by
    intro j hj
    obtain ⟨i, hiB, rfl⟩ := Finset.mem_image.mp hj
    apply Finset.mem_erase.mpr
    refine ⟨?_, ?_⟩
    · intro he
      have hv := congrArg Fin.val he
      dsimp [inc] at hv
      omega
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hiB).2⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective B hi, Finset.card_erase_of_mem (by simp [D])] at hc
  have hb : (priorTargets origin t h).card ≤ B.card := Finset.card_image_le
  have hD : 0 < D.card := Finset.card_pos.mpr ⟨t, by simp [D]⟩
  change _ + 1 ≤ D.card
  omega

variable (G : SimpleGraph V) (A S : Finset V) (home : V → Option H)

/-- The actual finite history kernel, with an explicit off-run fallback. -/
def normalScheduleKernel (origin otherPort : Fin n → V)
    (firstEndpoint : (t : Fin n) → History V t.val → Option V) (fallback : V) :
    (t : ℕ) → History V t → FiniteLaw.Distribution V := fun t h =>
  if ht : t < n then normalKernel G A home S (priorTargets origin ⟨t, ht⟩ h)
    (origin ⟨t, ht⟩) (otherPort ⟨t, ht⟩) (firstEndpoint ⟨t, ht⟩ h)
  else FiniteLaw.Distribution.pointMass fallback

/-- Every preceding-choice history, not just a mean row, has `k/4` choices. -/
lemma schedule_availability (origin otherPort : Fin n → V)
    (firstEndpoint : (t : Fin n) → History V t.val → Option V)
    (hgood : ∀ t, ¬StarWindowBernoulli.bad (externalAnchors G A home (origin t)).card
      (selectedCount S (externalAnchors G A home (origin t))))
    (hcount : ∀ x, (Finset.univ.filter fun j : Fin n => origin j = x).card ≤
      selectedCount S (externalAnchors G A home x))
    (t : Fin n) (h : History V t.val) :
    ((externalAnchors G A home (origin t)).card : ℝ) / 4 ≤
      (available (normalRow G A home (origin t)) S (priorTargets origin t h)
        (otherPort t) (firstEndpoint t h)).card :=
  normal_availability G A home S (priorTargets origin t h) (origin t) (otherPort t) (firstEndpoint t h)
    (hgood t) ((priorTargets_count origin t h).trans (hcount (origin t)))

lemma schedule_kernel_bound (origin otherPort : Fin n → V)
    (firstEndpoint : (t : Fin n) → History V t.val → Option V) (fallback : V)
    (hgood : ∀ t, ¬StarWindowBernoulli.bad (externalAnchors G A home (origin t)).card
      (selectedCount S (externalAnchors G A home (origin t))))
    (hcount : ∀ x, (Finset.univ.filter fun j : Fin n => origin j = x).card ≤
      selectedCount S (externalAnchors G A home x))
    (t : Fin n) (h : History V t.val) (y : V) :
    (normalScheduleKernel G A S home origin otherPort firstEndpoint fallback t.val h).weight y ≤
      4 / (externalAnchors G A home (origin t)).card := by
  rw [normalScheduleKernel, dif_pos t.isLt]
  exact normalKernel_bound G A home S (priorTargets origin t h) (origin t) (otherPort t) y
    (firstEndpoint t h) (hgood t) ((priorTargets_count origin t h).trans (hcount (origin t)))

lemma schedule_kernel_support (origin otherPort : Fin n → V)
    (firstEndpoint : (t : Fin n) → History V t.val → Option V) (fallback : V)
    (hgood : ∀ t, ¬StarWindowBernoulli.bad (externalAnchors G A home (origin t)).card
      (selectedCount S (externalAnchors G A home (origin t))))
    (hcount : ∀ x, (Finset.univ.filter fun j : Fin n => origin j = x).card ≤
      selectedCount S (externalAnchors G A home x))
    (t : Fin n) (h : History V t.val) (y : V)
    (hy : 0 < (normalScheduleKernel G A S home origin otherPort firstEndpoint fallback t.val h).weight y) :
    y ∈ available (normalRow G A home (origin t)) S (priorTargets origin t h)
      (otherPort t) (firstEndpoint t h) := by
  rw [normalScheduleKernel, dif_pos t.isLt] at hy
  exact normalKernel_support G A S home (priorTargets origin t h) (origin t) (otherPort t) y
    (firstEndpoint t h) (hgood t) ((priorTargets_count origin t h).trans (hcount (origin t))) hy

/-- The roster's raw count premise can be discharged by the exact original
atom ownership theorem, for ANY injectively enumerated retained request list. -/
lemma roster_count_of_original_requests (P : Partition G S) (D : Finset P.Request)
    (enum : Fin n → D) (hinj : Function.Injective enum)
    (hrow : ∀ j ∈ D, P.requestSource j ∈ externalAnchors G A home (P.requestPort j)) (x : V) :
    (Finset.univ.filter fun t => P.requestPort (enum t).val = x).card ≤
      selectedCount S (externalAnchors G A home x) := by
  apply le_trans _ (P.requestCount_le_selected D (externalAnchors G A home) hrow x)
  apply Finset.card_le_card_of_injOn (fun t => (enum t).val)
  · intro t ht
    exact Finset.mem_filter.mpr ⟨(enum t).property, (Finset.mem_filter.mp ht).2⟩
  · intro i _ j _ hij
    exact hinj (Subtype.ext hij)

/-- Literal restriction of a complete finite choice history. -/
def historyPrefix {m : ℕ} (h : History V m) (t : ℕ) (ht : t ≤ m) : History V t :=
  fun j => h ⟨j.val, Nat.lt_of_lt_of_le j.isLt ht⟩

lemma history_prefix_positive (K : (t : ℕ) → History V t → FiniteLaw.Distribution V)
    (m : ℕ) (h : History V m) (hh : 0 < (historyLaw K m).weight h)
    (t : ℕ) (ht : t ≤ m) : 0 < (historyLaw K t).weight (historyPrefix h t ht) := by
  induction m generalizing t with
  | zero =>
    have he : t = 0 := by omega
    subst t
    convert hh using 1
    congr 1
  | succ m ih =>
    by_cases he : t = m + 1
    · subst t
      convert hh using 1
      congr 1
    · have htm : t ≤ m := by omega
      have hp := (historyLaw_pos_init K m h hh).1
      convert ih (Fin.init h) hp t htm using 1
      congr 1

lemma history_choice_positive (K : (t : ℕ) → History V t → FiniteLaw.Distribution V)
    (m : ℕ) (h : History V m) (hh : 0 < (historyLaw K m).weight h) (i : Fin m) :
    0 < (K i.val (historyPrefix h i.val i.isLt.le)).weight (h i) := by
  have hi : i.val + 1 ≤ m := i.isLt
  have hp := history_prefix_positive K m h hh (i.val + 1) hi
  have hc := (historyLaw_pos_init K i.val (historyPrefix h (i.val + 1) hi) hp).2
  convert hc using 1
  congr 2

/-- Every positive complete history uses only the actual available rows. -/
lemma schedule_history_available (origin otherPort : Fin n → V)
    (firstEndpoint : (t : Fin n) → History V t.val → Option V) (fallback : V)
    (hgood : ∀ t, ¬StarWindowBernoulli.bad (externalAnchors G A home (origin t)).card
      (selectedCount S (externalAnchors G A home (origin t))))
    (hcount : ∀ x, (Finset.univ.filter fun j : Fin n => origin j = x).card ≤
      selectedCount S (externalAnchors G A home x))
    (h : History V n)
    (hh : 0 < (historyLaw (normalScheduleKernel G A S home origin otherPort firstEndpoint fallback) n).weight h)
    (i : Fin n) :
    h i ∈ available (normalRow G A home (origin i)) S
      (priorTargets origin i (historyPrefix h i.val i.isLt.le)) (otherPort i)
      (firstEndpoint i (historyPrefix h i.val i.isLt.le)) := by
  apply schedule_kernel_support G A S home origin otherPort firstEndpoint fallback hgood hcount
  exact history_choice_positive _ n h hh i

/-- Complete physical freshness for the actual constructed history law. All
incoming reverse collisions are ruled out by the frozen orientation. -/
theorem schedule_history_edges_injective (origin otherPort : Fin n → V)
    (firstEndpoint : (t : Fin n) → History V t.val → Option V) (fallback : V)
    (hgood : ∀ t, ¬StarWindowBernoulli.bad (externalAnchors G A home (origin t)).card
      (selectedCount S (externalAnchors G A home (origin t))))
    (hcount : ∀ x, (Finset.univ.filter fun j : Fin n => origin j = x).card ≤
      selectedCount S (externalAnchors G A home x))
    (h : History V n)
    (hh : 0 < (historyLaw (normalScheduleKernel G A S home origin otherPort firstEndpoint fallback) n).weight h) :
    Function.Injective (fun i => s(origin i, h i)) := by
  have hav := schedule_history_available G A S home origin otherPort firstEndpoint fallback hgood hcount h hh
  have hc (i : Fin n) := (mem_available _ _ _ _ _ _).mp (hav i)
  have aux (i j : Fin n) (hij : i.val < j.val) : s(origin i, h i) ≠ s(origin j, h j) := by
    intro he
    rcases Sym2.eq_iff.mp he with he | he
    · apply (hc j).2.2.1
      apply Finset.mem_image.mpr
      refine ⟨⟨i.val, hij⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact he.1
      · change h i = h j
        exact he.2
    · have hrev : origin i ∈ normalRow G A home (h i) := by
        simpa only [he.1, he.2] using (hc j).1
      exact no_reverse_normal G A home (hc i).1 hrev
  intro i j he
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · exact (aux i j hij he).elim
  · exact Fin.ext hij
  · exact (aux j i hij he.symm).elim

/-- Every newly used history edge avoids selected stars and every reference. -/
theorem schedule_history_geometry (origin otherPort : Fin n → V)
    (firstEndpoint : (t : Fin n) → History V t.val → Option V) (fallback : V)
    (hports : ∀ i, origin i ∉ S)
    (hgood : ∀ t, ¬StarWindowBernoulli.bad (externalAnchors G A home (origin t)).card
      (selectedCount S (externalAnchors G A home (origin t))))
    (hcount : ∀ x, (Finset.univ.filter fun j : Fin n => origin j = x).card ≤
      selectedCount S (externalAnchors G A home x))
    (h : History V n)
    (hh : 0 < (historyLaw (normalScheduleKernel G A S home origin otherPort firstEndpoint fallback) n).weight h)
    (i : Fin n) : G.Adj (origin i) (h i) ∧ h i ∈ A ∧ h i ∉ S ∧
      s(origin i, h i) ∉ originalEdges G S ∧ ¬InternalReferenceEdge home s(origin i, h i) := by
  have ha := schedule_history_available G A S home origin otherPort firstEndpoint fallback hgood hcount h hh i
  have hc := (mem_available _ _ _ _ _ _).mp ha
  have hg := normalRow_geometry G A home hc.1
  refine ⟨hg.1, hg.2.1, hc.2.1, ?_, cross_not_internal hg.2.2⟩
  intro he
  obtain ⟨_, v, hv, he⟩ := (mem_originalEdges G S _).mp he
  have hv' : v = origin i ∨ v = h i := by simpa only [Sym2.mem_iff] using he
  rcases hv' with hv' | hv'
  · exact hports i (hv' ▸ hv)
  · exact hc.2.1 (hv' ▸ hv)

end StarWindowReturn
