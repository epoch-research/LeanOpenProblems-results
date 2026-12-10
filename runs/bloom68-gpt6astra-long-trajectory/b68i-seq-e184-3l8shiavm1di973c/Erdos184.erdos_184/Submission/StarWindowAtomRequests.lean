import Submission.StarWindowAtomPreparation
import Submission.StarWindowBernoulliDebt

/-!
# Physical original-port requests and pointwise bad-row debt

Each request owns its literal original port--selected-source edge. Exact atom
ownership and distinct ports make that edge map injective. Thus arbitrary
sample-dependent pairing/omissions cannot increase a port's request count
beyond its raw selected row. The debt lemmas below supply the POINTWISE input
of the already proved Bernoulli expectation adapters; requests are not
postulated independent.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowAtom
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {S : Finset V}

namespace Shape
def port (a : Shape V) (b : Bool) : V := if b then a.right else a.left

def source : Shape V → Bool → V
  | .one _ v _, _ => v
  | .two _ v w _, b => if b then w else v

lemma request_geometry (a : Shape V) (ha : a.Valid G S) (b : Bool) :
    G.Adj (a.port b) (a.source b) ∧ a.port b ∉ S ∧ a.source b ∈ S ∧
      s(a.port b, a.source b) ∈ a.edges := by
  cases a with
  | one x v y =>
    obtain ⟨hxv, hvy, hx, hv, hy, _⟩ := ha
    cases b <;> simp only [port, source, left, right, Bool.false_eq_true, if_false, if_true]
    · exact ⟨hxv, hx, hv, by simp [edges, edgeList]⟩
    · exact ⟨hvy.symm, hy, hv, by simp [edges, edgeList, Sym2.eq_swap]⟩
  | two x v w y =>
    obtain ⟨hxv, hvw, hwy, hx, hv, hw, hy, _⟩ := ha
    cases b <;> simp only [port, source, left, right, Bool.false_eq_true, if_false, if_true]
    · exact ⟨hxv, hx, hv, by simp [edges, edgeList]⟩
    · exact ⟨hwy.symm, hy, hw, by simp [edges, edgeList, Sym2.eq_swap]⟩

lemma port_injective (a : Shape V) (ha : a.Valid G S) : Function.Injective a.port := by
  have hne : a.left ≠ a.right := by
    cases a with
    | one x v y => exact ha.2.2.2.2.2
    | two x v w y => exact ha.2.2.2.2.2.2.2
  intro b c he
  cases b <;> cases c <;> simp_all [port]
end Shape

namespace Partition
variable (P : Partition G S)
abbrev Request := P.atoms × Bool

def requestPort (j : P.Request) : V := j.1.val.port j.2
def requestSource (j : P.Request) : V := j.1.val.source j.2
def requestEdge (j : P.Request) : Sym2 V := s(P.requestPort j, P.requestSource j)

lemma request_geometry (j : P.Request) :
    G.Adj (P.requestPort j) (P.requestSource j) ∧ P.requestPort j ∉ S ∧ P.requestSource j ∈ S ∧
      P.requestEdge j ∈ j.1.val.edges := j.1.val.request_geometry (P.valid _ j.1.property) j.2

/-- No two port occurrences can own the same ORIGINAL edge. -/
theorem requestEdge_injective : Function.Injective P.requestEdge := by
  intro j k he
  have hj := P.request_geometry j
  have hk := P.request_geometry k
  have ha : j.1 = k.1 := by
    apply Subtype.ext
    by_contra hn
    exact Finset.disjoint_left.mp (P.disjoint j.1.property k.1.property hn) hj.2.2.2 (he.symm ▸ hk.2.2.2)
  have hp : P.requestPort j = P.requestPort k := by
    have hh : s(P.requestSource j, P.requestPort j) = s(P.requestSource k, P.requestPort k) := by
      simpa only [requestEdge, Sym2.eq_swap] using he
    exact ((spoke_eq_iff hj.2.2.1 hk.2.2.1 hj.2.1 hk.2.1).mp hh).2
  apply Prod.ext ha
  apply k.1.val.port_injective (P.valid _ k.1.property)
  simpa only [requestPort, ha] using hp

/-- A concrete roster of any subset of original port requests. -/
def requestCount (D : Finset P.Request) (x : V) : ℕ :=
  (D.filter fun j => P.requestPort j = x).card

/-- Raw row bound follows from finite edge ownership, even after arbitrary
pairing and omissions depending on the entire original sample. -/
theorem requestCount_le_selected (D : Finset P.Request) (rows : V → Finset V)
    (hrow : ∀ j ∈ D, P.requestSource j ∈ rows (P.requestPort j)) (x : V) :
    P.requestCount D x ≤ (rows x ∩ S).card := by
  apply Finset.card_le_card_of_injOn P.requestSource
  · intro j hj
    obtain ⟨hjD, hjx⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_inter.mpr ⟨hjx ▸ hrow j hjD, (P.request_geometry j).2.2.1⟩
  · intro j hj k hk hsrc
    apply P.requestEdge_injective
    have hport : P.requestPort j = P.requestPort k :=
      (Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm
    simp only [requestEdge, hport, hsrc]

/-- Actual row debts, with exactly the audited strict bad-row predicate. -/
def badPortRequests (D : Finset P.Request) (rows : V → Finset V) : Finset P.Request :=
  D.filter fun j => StarWindowBernoulli.bad (rows (P.requestPort j)).card
    (selectedCount S (rows (P.requestPort j)))

lemma badPortRequests_bound (D : Finset P.Request) (rows : V → Finset V)
    (hrow : ∀ j ∈ D, P.requestSource j ∈ rows (P.requestPort j)) :
    ((P.badPortRequests D rows).card : ℝ) ≤
      ∑ x, (selectedCount S (rows x) : ℝ) *
        if StarWindowBernoulli.bad (rows x).card (selectedCount S (rows x)) then 1 else 0 := by
  have hc := Finset.card_eq_sum_card_fiberwise
    (f := P.requestPort) (s := P.badPortRequests D rows) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  rw [hc, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases hb : StarWindowBernoulli.bad (rows x).card (selectedCount S (rows x))
  · have he : ((P.badPortRequests D rows).filter fun j => P.requestPort j = x) =
        D.filter (fun j => P.requestPort j = x) := by
      ext j; simp only [badPortRequests, Finset.mem_filter]; constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · intro h; exact ⟨⟨h.1, h.2.symm ▸ hb⟩, h.2⟩
    rw [he, if_pos hb, mul_one]
    exact_mod_cast P.requestCount_le_selected D rows hrow x
  · have he : ((P.badPortRequests D rows).filter fun j => P.requestPort j = x) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hjD, hjx⟩ := Finset.mem_filter.mp hj
      have hjb := (Finset.mem_filter.mp hjD).2
      exact hb (hjx ▸ hjb)
    rw [he, Finset.card_empty, Nat.cast_zero, if_neg hb, mul_zero]

/-- Every omitted atom charges ONE of its actual bad port edges. The atom
weight is bounded separately, so a two-selected atom is never half-omitted. -/
theorem omitted_port_debt (D : Finset P.atoms) (requests : Finset P.Request) (rows : V → Finset V)
    (hrow : ∀ j ∈ requests, P.requestSource j ∈ rows (P.requestPort j))
    (w : ℕ) (hweight : ∀ a ∈ D, a.val.tau ≤ w)
    (hbad : ∀ a ∈ D, ∃ b, (a, b) ∈ P.badPortRequests requests rows) :
    (P.debt D : ℝ) ≤ w * ∑ x, (selectedCount S (rows x) : ℝ) *
      if StarWindowBernoulli.bad (rows x).card (selectedCount S (rows x)) then 1 else 0 := by
  have hchoice : ∀ a : D, ∃ j : P.badPortRequests requests rows, j.val.1 = a.val := by
    intro a
    obtain ⟨b, hb⟩ := hbad a.val a.property
    exact ⟨⟨(a.val, b), hb⟩, rfl⟩
  choose f hf using hchoice
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    rw [← hf a, ← hf b, hab]
  have hcard : D.card ≤ (P.badPortRequests requests rows).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj
  have hdebt : P.debt D ≤ w * D.card := by
    calc _ ≤ ∑ _a ∈ D, w := Finset.sum_le_sum hweight
         _ = _ := by simp [Nat.mul_comm]
  have hdebtR : (P.debt D : ℝ) ≤ w * (P.badPortRequests requests rows).card := by
    exact_mod_cast hdebt.trans (Nat.mul_le_mul_left w hcard)
  exact hdebtR.trans (mul_le_mul_of_nonneg_left (P.badPortRequests_bound requests rows hrow) (Nat.cast_nonneg w))

/-- Normal ports use weight at most TWO. This is P's required pointwise input. -/
lemma normal_omission_debt (D : Finset P.atoms) (requests : Finset P.Request) (rows : V → Finset V)
    (hrow : ∀ j ∈ requests, P.requestSource j ∈ rows (P.requestPort j))
    (hbad : ∀ a ∈ D, ∃ b, (a, b) ∈ P.badPortRequests requests rows) :
    (P.debt D : ℝ) ≤ 2 * ∑ x, (selectedCount S (rows x) : ℝ) *
      if StarWindowBernoulli.bad (rows x).card (selectedCount S (rows x)) then 1 else 0 := by
  simpa using P.omitted_port_debt D requests rows hrow 2
    (fun a _ => a.val.tau_bounds.2) hbad
end Partition
end StarWindowAtom
