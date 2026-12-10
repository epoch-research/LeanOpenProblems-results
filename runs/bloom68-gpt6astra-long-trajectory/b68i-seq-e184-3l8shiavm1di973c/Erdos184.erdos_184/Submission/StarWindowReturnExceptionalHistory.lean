import Submission.StarWindowReturnRoster

/-!
# The actual source-private exceptional history law and paired table

Earlier outgoing exclusions are indexed by (ORIGINAL exceptional port,
SOURCE host). Different source hosts have disjoint anchor targets. Reverse
collisions are impossible because X is disjoint from every anchor. The real
uniform kernel has the audited `2/k` envelope at every history. A complete
paired original-request roster constructs all exceptional literal return
pairs, not independent favorable pair marginals.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowReturn
open StarWindowAtom StarWindowFiniteKernel
variable {V H K : Type*} [Fintype V] [DecidableEq V] [DecidableEq H] [DecidableEq K]
variable {n : ℕ}

/-- Previous targets in the same literal outgoing row key. -/
def priorTargetsBy (key : Fin n → K) (t : Fin n) (h : History V t.val) : Finset V :=
  (Finset.univ.filter fun j : Fin t.val => key ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩ = key t).image h

lemma priorTargetsBy_count (key : Fin n → K) (t : Fin n) (h : History V t.val) :
    (priorTargetsBy key t h).card + 1 ≤ (Finset.univ.filter fun j => key j = key t).card := by
  let D := Finset.univ.filter fun j => key j = key t
  let B := Finset.univ.filter fun j : Fin t.val => key ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩ = key t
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
  have hb : (priorTargetsBy key t h).card ≤ B.card := Finset.card_image_le
  have hD : 0 < D.card := Finset.card_pos.mpr ⟨t, by simp [D]⟩
  change _ + 1 ≤ D.card
  omega

variable (G : SimpleGraph V) (A S : Finset V) (home : V → Option H)

def exceptionalScheduleKernel (host : Fin n → H) (origin : Fin n → V)
    (firstEndpoint : (t : Fin n) → History V t.val → Option V) (fallback : V) :
    (t : ℕ) → History V t → FiniteLaw.Distribution V := fun t h =>
  if ht : t < n then exceptionalKernel (exceptionalRow G A home (host ⟨t, ht⟩) (origin ⟨t, ht⟩)) S
    (priorTargetsBy (fun i => (host i, origin i)) ⟨t, ht⟩ h) (firstEndpoint ⟨t, ht⟩ h) fallback
  else FiniteLaw.Distribution.pointMass fallback

lemma exceptional_schedule_bound (host : Fin n → H) (origin : Fin n → V)
    (firstEndpoint : (t : Fin n) → History V t.val → Option V) (fallback : V)
    (hgood : ∀ i, ¬StarWindowBernoulli.bad (exceptionalRow G A home (host i) (origin i)).card
      (selectedCount S (exceptionalRow G A home (host i) (origin i))))
    (hcount : ∀ j x, (Finset.univ.filter fun i => (host i, origin i) = (j, x)).card ≤
      selectedCount S (exceptionalRow G A home j x)) (i : Fin n) (h : History V i.val) (y : V) :
    (exceptionalScheduleKernel G A S home host origin firstEndpoint fallback i.val h).weight y ≤
      2 / (exceptionalRow G A home (host i) (origin i)).card := by
  rw [exceptionalScheduleKernel, dif_pos i.isLt]
  exact exceptionalKernel_bound _ S _ _ fallback y (hgood i)
    ((priorTargetsBy_count (fun j => (host j, origin j)) i h).trans (hcount (host i) (origin i)))

lemma exceptional_schedule_support (host : Fin n → H) (origin : Fin n → V)
    (firstEndpoint : (t : Fin n) → History V t.val → Option V) (fallback : V)
    (hgood : ∀ i, ¬StarWindowBernoulli.bad (exceptionalRow G A home (host i) (origin i)).card
      (selectedCount S (exceptionalRow G A home (host i) (origin i))))
    (hcount : ∀ j x, (Finset.univ.filter fun i => (host i, origin i) = (j, x)).card ≤
      selectedCount S (exceptionalRow G A home j x)) (i : Fin n) (h : History V i.val) (y : V)
    (hy : 0 < (exceptionalScheduleKernel G A S home host origin firstEndpoint fallback i.val h).weight y) :
    y ∈ exceptionalAvailable (exceptionalRow G A home (host i) (origin i)) S
      (priorTargetsBy (fun j => (host j, origin j)) i h) (firstEndpoint i h) := by
  rw [exceptionalScheduleKernel, dif_pos i.isLt] at hy
  exact exceptionalKernel_support S _ _ _ fallback y (hgood i)
    ((priorTargetsBy_count (fun j => (host j, origin j)) i h).trans (hcount (host i) (origin i))) hy

lemma exceptional_history_available (host : Fin n → H) (origin : Fin n → V)
    (firstEndpoint : (t : Fin n) → History V t.val → Option V) (fallback : V)
    (hgood : ∀ i, ¬StarWindowBernoulli.bad (exceptionalRow G A home (host i) (origin i)).card
      (selectedCount S (exceptionalRow G A home (host i) (origin i))))
    (hcount : ∀ j x, (Finset.univ.filter fun i => (host i, origin i) = (j, x)).card ≤
      selectedCount S (exceptionalRow G A home j x)) (h : History V n)
    (hh : 0 < (historyLaw (exceptionalScheduleKernel G A S home host origin firstEndpoint fallback) n).weight h)
    (i : Fin n) : h i ∈ exceptionalAvailable (exceptionalRow G A home (host i) (origin i)) S
      (priorTargetsBy (fun j => (host j, origin j)) i (historyPrefix h i.val i.isLt.le))
      (firstEndpoint i (historyPrefix h i.val i.isLt.le)) :=
  exceptional_schedule_support G A S home host origin firstEndpoint fallback hgood hcount i _ _
    (history_choice_positive _ n h hh i)

/-- Same-source outgoing exclusions, disjoint source-host targets, and X/A
separation together rule out EVERY physical exceptional edge collision. -/
theorem exceptional_history_edges_injective (X : Finset V) (hXA : Disjoint X A)
    (host : Fin n → H) (origin : Fin n → V)
    (firstEndpoint : (t : Fin n) → History V t.val → Option V) (fallback : V)
    (hports : ∀ i, origin i ∈ X)
    (hgood : ∀ i, ¬StarWindowBernoulli.bad (exceptionalRow G A home (host i) (origin i)).card
      (selectedCount S (exceptionalRow G A home (host i) (origin i))))
    (hcount : ∀ j x, (Finset.univ.filter fun i => (host i, origin i) = (j, x)).card ≤
      selectedCount S (exceptionalRow G A home j x)) (h : History V n)
    (hh : 0 < (historyLaw (exceptionalScheduleKernel G A S home host origin firstEndpoint fallback) n).weight h) :
    Function.Injective (fun i => s(origin i, h i)) := by
  have hav := exceptional_history_available G A S home host origin firstEndpoint fallback hgood hcount h hh
  have hc (i : Fin n) := (mem_exceptionalAvailable _ _ _ _ _).mp (hav i)
  have hg (i : Fin n) := (mem_exceptionalRow G A home _ _ _).mp (hc i).1
  have aux (i j : Fin n) (hij : i.val < j.val) : s(origin i, h i) ≠ s(origin j, h j) := by
    intro he
    rcases Sym2.eq_iff.mp he with he | he
    · have hh : host i = host j := Option.some.inj ((hg i).2.2.symm.trans (he.2.symm ▸ (hg j).2.2))
      apply (hc j).2.2.1
      apply Finset.mem_image.mpr
      refine ⟨⟨i.val, hij⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext hh he.1⟩
      · change h i = h j
        exact he.2
    · exact Finset.disjoint_left.mp hXA (hports i) (he.1.symm ▸ (hg j).2.1)
  intro i j he
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · exact (aux i j hij he).elim
  · exact Fin.ext hij
  · exact (aux j i hij he.symm).elim

variable (X : Finset V)
variable (B : Atomization G S (retainedCross G S X home) (reservationRow G S X home) (spokeClass X home))
variable (D : Finset B.partition.atoms) (src : D → H)

def exceptionalRosterKernel (fallback : V) := exceptionalScheduleKernel G A S home
  (fun i => src (Roster.enumeration D i).1) (Roster.origin D) (Roster.firstEndpoint D) fallback

lemma exceptional_sources_same {a : Shape V} (hk : kind G S X home a = .exceptional) (b : Bool) :
    a.source b = a.source false := by
  have ht := (exceptional_geometry G S X home hk).1
  cases a with
  | one x v y => rfl
  | two x v w y => simp [Shape.tau] at ht

lemma exceptional_roster_rows (hSA : S ⊆ A)
    (hkind : ∀ a ∈ D, kind G S X home a.val = .exceptional)
    (hsrc : ∀ a : D, home (a.val.val.source false) = some (src a)) (i : Fin (Roster.size D)) :
    Roster.source D i ∈ exceptionalRow G A home (src (Roster.enumeration D i).1) (Roster.origin D i) := by
  let e := Roster.enumeration D i
  have hg := B.partition.request_geometry (e.1.val, e.2)
  refine (mem_exceptionalRow G A home _ _ _).mpr ⟨hg.1, hSA hg.2.2.1, ?_⟩
  change home (e.1.val.val.source e.2) = some (src e.1)
  rw [exceptional_sources_same G S home X (hkind e.1.val e.1.property) e.2]
  exact hsrc e.1

lemma exceptional_roster_count (hSA : S ⊆ A)
    (hkind : ∀ a ∈ D, kind G S X home a.val = .exceptional)
    (hsrc : ∀ a : D, home (a.val.val.source false) = some (src a)) (j : H) (x : V) :
    (Finset.univ.filter fun i => (src (Roster.enumeration D i).1, Roster.origin D i) = (j, x)).card ≤
      selectedCount S (exceptionalRow G A home j x) := by
  apply Finset.card_le_card_of_injOn (Roster.source D)
  · intro i hi
    have hh := (Finset.mem_filter.mp hi).2
    have hr := exceptional_roster_rows G A S home X B D src hSA hkind hsrc i
    have hs := (B.partition.request_geometry (Roster.request D i)).2.2.1
    exact Finset.mem_inter.mpr ⟨by simpa only [(Prod.mk.inj hh).1, (Prod.mk.inj hh).2] using hr, hs⟩
  · intro i hi k hk he
    apply Roster.request_injective D
    apply B.partition.requestEdge_injective
    have ho : Roster.origin D i = Roster.origin D k :=
      (congrArg Prod.snd (Finset.mem_filter.mp hi).2).trans (congrArg Prod.snd (Finset.mem_filter.mp hk).2).symm
    change s(Roster.origin D i, Roster.source D i) = s(Roster.origin D k, Roster.source D k)
    rw [ho, he]

lemma exceptional_roster_available (hSA : S ⊆ A)
    (hkind : ∀ a ∈ D, kind G S X home a.val = .exceptional)
    (hsrc : ∀ a : D, home (a.val.val.source false) = some (src a))
    (hgood : ∀ a : D, ∀ b, ¬StarWindowBernoulli.bad (exceptionalRow G A home (src a) (a.val.val.port b)).card
      (selectedCount S (exceptionalRow G A home (src a) (a.val.val.port b))))
    (fallback : V) (h : History V (Roster.size D))
    (hh : 0 < (historyLaw (exceptionalRosterKernel G A S home X B D src fallback) (Roster.size D)).weight h)
    (i : Fin (Roster.size D)) : h i ∈ exceptionalAvailable
      (exceptionalRow G A home (src (Roster.enumeration D i).1) (Roster.origin D i)) S
      (priorTargetsBy (fun j => (src (Roster.enumeration D j).1, Roster.origin D j)) i (historyPrefix h i.val i.isLt.le))
      (Roster.firstEndpoint D i (historyPrefix h i.val i.isLt.le)) := by
  apply exceptional_history_available G A S home _ (Roster.origin D) (Roster.firstEndpoint D) fallback
  · intro j
    exact hgood (Roster.enumeration D j).1 (Roster.enumeration D j).2
  · exact exceptional_roster_count G A S home X B D src hSA hkind hsrc
  · exact hh

/-- Source-private complete paired table, with actual source-host targets. -/
def exceptionalRosterPair (hXA : Disjoint X A) (hSA : S ⊆ A)
    (hkind : ∀ a ∈ D, kind G S X home a.val = .exceptional)
    (hsrc : ∀ a : D, home (a.val.val.source false) = some (src a))
    (hgood : ∀ a : D, ∀ b, ¬StarWindowBernoulli.bad (exceptionalRow G A home (src a) (a.val.val.port b)).card
      (selectedCount S (exceptionalRow G A home (src a) (a.val.val.port b))))
    (fallback : V) (h : History V (Roster.size D))
    (hh : 0 < (historyLaw (exceptionalRosterKernel G A S home X B D src fallback) (Roster.size D)).weight h) (a : D) :
    ReturnPair G S home a.val.val := by
  have hav := exceptional_roster_available G A S home X B D src hSA hkind hsrc hgood fallback h hh
  have hl := (mem_exceptionalAvailable _ _ _ _ _).mp (hav (Roster.position D a false))
  have hr := (mem_exceptionalAvailable _ _ _ _ _).mp (hav (Roster.position D a true))
  have hlC : h (Roster.position D a false) ∈ exceptionalRow G A home (src a) a.val.val.left := by
    simpa [Shape.port] using hl.1
  have hrC : h (Roster.position D a true) ∈ exceptionalRow G A home (src a) a.val.val.right := by
    simpa [Shape.port] using hr.1
  have hx := (exceptional_geometry G S X home (hkind a.val a.property)).2
  have hXL : a.val.val.left ∈ X := (hx false).1
  have hXR : a.val.val.right ∈ X := (hx true).1
  have hcrossL : home a.val.val.left ≠ some (src a) := by simpa only [Shape.port, Bool.false_eq_true, if_false, hsrc a] using (hx false).2
  have hcrossR : home a.val.val.right ≠ some (src a) := by
    simpa only [Shape.port, if_true, exceptional_sources_same G S home X (hkind a.val a.property) true, hsrc a] using (hx true).2
  exact ⟨h (Roster.position D a false), h (Roster.position D a true),
    ((mem_exceptionalRow G A home _ _ _).mp hlC).1, ((mem_exceptionalRow G A home _ _ _).mp hrC).1,
    hl.2.1, hr.2.1, exceptional_not_old_port G A X home hXA hlC hXR,
    exceptional_not_old_port G A X home hXA hrC hXL,
    Roster.targets_distinct D h (fun i => ((mem_exceptionalAvailable _ _ _ _ _).mp (hav i)).2.2.2) a,
    exceptional_cross G A home hcrossL hlC, exceptional_cross G A home hcrossR hrC⟩

lemma exceptionalRosterPair_rows (hXA : Disjoint X A) (hSA : S ⊆ A)
    (hkind : ∀ a ∈ D, kind G S X home a.val = .exceptional)
    (hsrc : ∀ a : D, home (a.val.val.source false) = some (src a))
    (hgood : ∀ a : D, ∀ b, ¬StarWindowBernoulli.bad (exceptionalRow G A home (src a) (a.val.val.port b)).card
      (selectedCount S (exceptionalRow G A home (src a) (a.val.val.port b))))
    (fallback : V) (h : History V (Roster.size D))
    (hh : 0 < (historyLaw (exceptionalRosterKernel G A S home X B D src fallback) (Roster.size D)).weight h) (a : D) :
    (exceptionalRosterPair G A S home X B D src hXA hSA hkind hsrc hgood fallback h hh a).left ∈
      exceptionalRow G A home (src a) a.val.val.left ∧
    (exceptionalRosterPair G A S home X B D src hXA hSA hkind hsrc hgood fallback h hh a).right ∈
      exceptionalRow G A home (src a) a.val.val.right := by
  have hav := exceptional_roster_available G A S home X B D src hSA hkind hsrc hgood fallback h hh
  exact ⟨by simpa [exceptionalRosterPair, Shape.port] using ((mem_exceptionalAvailable _ _ _ _ _).mp (hav (Roster.position D a false))).1,
    by simpa [exceptionalRosterPair, Shape.port] using ((mem_exceptionalAvailable _ _ _ _ _).mp (hav (Roster.position D a true))).1⟩

/-- Exact global ownership of every fresh exceptional return edge. -/
theorem exceptional_roster_edges_injective (hXA : Disjoint X A) (hSA : S ⊆ A)
    (hkind : ∀ a ∈ D, kind G S X home a.val = .exceptional)
    (hsrc : ∀ a : D, home (a.val.val.source false) = some (src a))
    (hgood : ∀ a : D, ∀ b, ¬StarWindowBernoulli.bad (exceptionalRow G A home (src a) (a.val.val.port b)).card
      (selectedCount S (exceptionalRow G A home (src a) (a.val.val.port b))))
    (fallback : V) (h : History V (Roster.size D))
    (hh : 0 < (historyLaw (exceptionalRosterKernel G A S home X B D src fallback) (Roster.size D)).weight h) :
    Function.Injective (fun i => s(Roster.origin D i, h i)) := by
  apply exceptional_history_edges_injective G A S home X hXA _ (Roster.origin D) (Roster.firstEndpoint D) fallback
  · intro i
    exact ((exceptional_geometry G S X home (hkind (Roster.enumeration D i).1.val (Roster.enumeration D i).1.property)).2
      (Roster.enumeration D i).2).1
  · intro i
    exact hgood (Roster.enumeration D i).1 (Roster.enumeration D i).2
  · exact exceptional_roster_count G A S home X B D src hSA hkind hsrc
  · exact hh
end StarWindowReturn
