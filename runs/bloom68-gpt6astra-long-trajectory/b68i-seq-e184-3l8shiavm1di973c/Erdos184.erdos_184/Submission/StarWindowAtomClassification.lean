import Submission.StarWindowAtomRequests
import Submission.StarWindowReturnRows

/-!
# The complete original-atom classification and normal bad-port debt

The classes are read from the constructed ORIGINAL atom, before returns.
Both ports of every normal atom are external nonexceptional ports. In a
retained selected--selected atom this follows from the actual cross-only
reservation table, not merely from its middle edge. Normal omissions are
whole atoms, and their pointwise weighted debt is the input proved needed by
`StarWindowBernoulli.normal_debt`.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowAtom
variable {V H : Type*} [Fintype V] [DecidableEq V] [DecidableEq H]
variable (G : SimpleGraph V) (S X : Finset V) (home : V → Option H)

lemma one_kind_normal (x v y : V) : kind G S X home (.one x v y) = .normal ↔
    home x ≠ home v ∧ x ∉ X ∧ home y ≠ home v ∧ y ∉ X := by
  by_cases hx : home x = home v <;> by_cases hy : home y = home v <;>
    by_cases hxX : x ∈ X <;> by_cases hyX : y ∈ X <;>
    simp [kind, spokeClass, hx, hy, hxX, hyX]

lemma one_kind_exceptional (x v y : V) : kind G S X home (.one x v y) = .exceptional ↔
    home x ≠ home v ∧ x ∈ X ∧ home y ≠ home v ∧ y ∈ X := by
  by_cases hx : home x = home v <;> by_cases hy : home y = home v <;>
    by_cases hxX : x ∈ X <;> by_cases hyX : y ∈ X <;>
    simp [kind, spokeClass, hx, hy, hxX, hyX]

lemma one_kind_internal (x v y : V) : kind G S X home (.one x v y) = .internal ↔
    home x = home v ∧ home y = home v := by
  by_cases hx : home x = home v <;> by_cases hy : home y = home v <;>
    by_cases hxX : x ∈ X <;> by_cases hyX : y ∈ X <;>
    simp [kind, spokeClass, hx, hy, hxX, hyX]

lemma two_kind_normal (x v w y : V) : kind G S X home (.two x v w y) = .normal ↔
    home v ≠ home w ∧ retainedCross G S X home v w = true := by
  by_cases hh : home v = home w <;> cases hc : retainedCross G S X home v w <;> simp [kind, hh, hc]

lemma two_kind_deferred (x v w y : V) : kind G S X home (.two x v w y) = .deferredCross ↔
    home v ≠ home w ∧ retainedCross G S X home v w = false := by
  by_cases hh : home v = home w <;> cases hc : retainedCross G S X home v w <;> simp [kind, hh, hc]

variable (B : Atomization G S (retainedCross G S X home) (reservationRow G S X home) (spokeClass X home))

/-- Both normal ports are really external and outside `X`. -/
lemma constructed_normal_ports {a : Shape V} (ha : a ∈ B.partition.atoms)
    (hk : kind G S X home a = .normal) (b : Bool) :
    a.port b ∉ X ∧ home (a.port b) ≠ home (a.source b) := by
  change a ∈ B.reservations.longAtoms ∪ B.reservations.shortAtoms B.pairs at ha
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
    have hk' := (two_kind_normal G S X home _ _ _ _).mp hk
    obtain ⟨hv, hw, hadj⟩ := oriented_mem hd
    have hleft := retained_reservation_is_cross G S X home B.reservations hv
      ((mem_selectedNeighbors G S _ _).mpr ⟨hadj, hw⟩) hk'.2
    have hc : retainedCross G S X home d.2 d.1 = true := by rw [retainedCross_symm]; exact hk'.2
    have hright := retained_reservation_is_cross G S X home B.reservations hw
      ((mem_selectedNeighbors G S _ _).mpr ⟨hadj.symm, hv⟩) hc
    cases b <;> simp only [Reservations.longAtom, Shape.port, Shape.source, Shape.left, Shape.right,
      Bool.false_eq_true, if_false, if_true]
    · exact ⟨hleft.2, hleft.1⟩
    · exact ⟨hright.2, hright.1⟩
  · obtain ⟨v, p, hp, rfl⟩ := (B.reservations.mem_shortAtoms B.pairs a).mp ha
    have hk' := (one_kind_normal G S X home p.1 v.val p.2).mp hk
    cases b <;> simp only [Shape.port, Shape.source, Shape.left, Shape.right,
      Bool.false_eq_true, if_false, if_true]
    · exact ⟨hk'.2.1, hk'.1⟩
    · exact ⟨hk'.2.2.2, hk'.2.2.1⟩

/-- Failed selected--selected cross atoms have BOTH internal reserved spokes. -/
lemma constructed_deferred_internal {a : Shape V} (ha : a ∈ B.partition.atoms)
    (hk : kind G S X home a = .deferredCross) (b : Bool) :
    home (a.port b) = home (a.source b) := by
  change a ∈ B.reservations.longAtoms ∪ B.reservations.shortAtoms B.pairs at ha
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
    have hk' := (two_kind_deferred G S X home _ _ _ _).mp hk
    obtain ⟨hv, hw, hadj⟩ := oriented_mem hd
    have hleft := failed_reservation_is_internal G S X home B.reservations hv
      ((mem_selectedNeighbors G S _ _).mpr ⟨hadj, hw⟩) hk'.2
    have hc : retainedCross G S X home d.2 d.1 = false := by rw [retainedCross_symm]; exact hk'.2
    have hright := failed_reservation_is_internal G S X home B.reservations hw
      ((mem_selectedNeighbors G S _ _).mpr ⟨hadj.symm, hv⟩) hc
    cases b <;> assumption
  · obtain ⟨v, p, hp, rfl⟩ := (B.reservations.mem_shortAtoms B.pairs a).mp ha
    simp only [kind] at hk
    split_ifs at hk <;> cases hk

/-- All original normal port requests, before the random bad-row filter. -/
def normalRequests : Finset B.partition.Request :=
  Finset.univ.filter fun j => kind G S X home j.1.val = .normal

lemma normal_request_rows (A : Finset V) (hSA : S ⊆ A) {j : B.partition.Request}
    (hj : j ∈ normalRequests G S X home B) :
    B.partition.requestSource j ∈ StarWindowReturn.externalAnchors G A home (B.partition.requestPort j) := by
  have hg := B.partition.request_geometry j
  have hc := constructed_normal_ports G S X home B j.1.property (Finset.mem_filter.mp hj).2 j.2
  exact (StarWindowReturn.mem_externalAnchors G A home _ _).mpr ⟨hg.1, hSA hg.2.2.1, Ne.symm hc.2⟩

/-- The complete computed normal bad-port omission class. -/
def omittedNormal (A : Finset V) : Finset B.partition.atoms := Finset.univ.filter fun a =>
  kind G S X home a.val = .normal ∧
    (StarWindowBernoulli.bad (StarWindowReturn.externalAnchors G A home a.val.left).card
      (selectedCount S (StarWindowReturn.externalAnchors G A home a.val.left)) ∨
     StarWindowBernoulli.bad (StarWindowReturn.externalAnchors G A home a.val.right).card
      (selectedCount S (StarWindowReturn.externalAnchors G A home a.val.right)))

/-- Pointwise physical normal debt, ready for the proved `64*p*N` expectation
adapter. It includes normal ports INSIDE retained cores as well as halos. -/
theorem normal_debt_pointwise (A : Finset V) (hSA : S ⊆ A) :
    (B.partition.debt (omittedNormal G S X home B A) : ℝ) ≤
      2 * ∑ x, (selectedCount S (StarWindowReturn.externalAnchors G A home x) : ℝ) *
        if StarWindowBernoulli.bad (StarWindowReturn.externalAnchors G A home x).card
          (selectedCount S (StarWindowReturn.externalAnchors G A home x)) then 1 else 0 := by
  apply B.partition.normal_omission_debt _ (normalRequests G S X home B) _
    (fun j hj => normal_request_rows G S X home B A hSA hj)
  intro a ha
  obtain ⟨_, hk, hb | hb⟩ := Finset.mem_filter.mp ha
  · refine ⟨false, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · simp [normalRequests, hk]
    · simpa only [Partition.requestPort, Shape.port, Bool.false_eq_true, if_false] using hb
  · refine ⟨true, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · simp [normalRequests, hk]
    · simpa only [Partition.requestPort, Shape.port, if_true] using hb

/-- Exceptional atoms really have weight ONE and two external `X` ports. -/
lemma exceptional_geometry {a : Shape V} (hk : kind G S X home a = .exceptional) :
    a.tau = 1 ∧ ∀ b, a.port b ∈ X ∧ home (a.port b) ≠ home (a.source b) := by
  cases a with
  | one x v y =>
    have hg := (one_kind_exceptional G S X home x v y).mp hk
    refine ⟨rfl, ?_⟩
    intro b
    cases b <;> simp only [Shape.port, Shape.source, Shape.left, Shape.right,
      Bool.false_eq_true, if_false, if_true]
    · exact ⟨hg.2.1, hg.1⟩
    · exact ⟨hg.2.2.2, hg.2.2.1⟩
  | two x v w y =>
    simp only [kind] at hk
    split_ifs at hk <;> cases hk

end StarWindowAtom
