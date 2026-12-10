import Submission.StarWindowAtomClassification
import Submission.StarWindowReturnExceptional

/-!
# Pointwise failed-cross and exceptional omission debts

The charging maps use literal ORIGINAL edges inside whole omitted atoms.
Their injectivity is proved from the finite physical partition. Cross failures
charge a selected bad CENTER and cost two selected interiors. Exceptional
failures charge a (port in X, SOURCE host) row and cost one. These are precisely
the pointwise inputs to Owner P's proved expectation theorems.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowAtom
variable {V K H : Type*} [Fintype V] [DecidableEq V] [DecidableEq K]
variable {G : SimpleGraph V} {S : Finset V}

/-- Actual selected incidences of fixed bad rows, indexed by their original key. -/
def badIncidences (keys : Finset K) (rows : K → Finset V) (S : Finset V) : Finset (K × V) :=
  (keys ×ˢ S).filter fun d => d.2 ∈ rows d.1 ∧ StarWindowBernoulli.bad (rows d.1).card (selectedCount S (rows d.1))

@[simp] lemma mem_badIncidences (keys : Finset K) (rows : K → Finset V) (S : Finset V) (d : K × V) :
    d ∈ badIncidences keys rows S ↔ d.1 ∈ keys ∧ d.2 ∈ S ∧ d.2 ∈ rows d.1 ∧
      StarWindowBernoulli.bad (rows d.1).card (selectedCount S (rows d.1)) := by
  simp [badIncidences, and_assoc]

lemma badIncidences_card (keys : Finset K) (rows : K → Finset V) (S : Finset V) :
    (badIncidences keys rows S).card = ∑ k ∈ keys,
      if StarWindowBernoulli.bad (rows k).card (selectedCount S (rows k)) then selectedCount S (rows k) else 0 := by
  rw [badIncidences, Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hb : StarWindowBernoulli.bad (rows k).card (selectedCount S (rows k))
  · simp only [hb, and_true, if_true, Finset.sum_boole]
    unfold selectedCount
    have hf : (S.filter fun v => v ∈ rows k) = rows k ∩ S := by ext v; simp [and_comm]
    exact congrArg Finset.card hf
  · simp [hb]

lemma badIncidences_card_real (keys : Finset K) (rows : K → Finset V) (S : Finset V) :
    ((badIncidences keys rows S).card : ℝ) = ∑ k ∈ keys,
      (selectedCount S (rows k) : ℝ) *
        if StarWindowBernoulli.bad (rows k).card (selectedCount S (rows k)) then 1 else 0 := by
  rw [badIncidences_card, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro k hk
  split_ifs <;> simp

namespace Partition
variable (P : Partition G S)

/-- A finite original-edge charging map. Ownership, not probabilistic
independence or a routing assertion, proves that distinct atoms have distinct charges. -/
lemma edge_charge_card (D : Finset P.atoms) (keys : Finset K) (edge : K → Sym2 V)
    (hcharge : ∀ a ∈ D, ∃ k ∈ keys, edge k ∈ a.val.edges) : D.card ≤ keys.card := by
  have hc : ∀ a : D, ∃ k : keys, edge k.val ∈ a.val.val.edges := by
    intro a
    obtain ⟨k, hk, he⟩ := hcharge a.val a.property
    exact ⟨⟨k, hk⟩, he⟩
  choose f hf using hc
  have hinj : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    apply Subtype.ext
    by_contra hab
    exact Finset.disjoint_left.mp (P.disjoint a.val.property b.val.property hab)
      (hf a) (he.symm ▸ hf b)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj

lemma debt_le_card_mul (D : Finset P.atoms) (w : ℕ) (hw : ∀ a ∈ D, a.val.tau ≤ w) :
    P.debt D ≤ w * D.card := by
  calc _ ≤ ∑ _a ∈ D, w := Finset.sum_le_sum hw
       _ = _ := by simp [Nat.mul_comm]
end Partition

variable (G : SimpleGraph V) (S X : Finset V) [DecidableEq H] (home : V → Option H)
variable (P : Partition G S)

/-- All failed selected--selected cross atoms, with their internal reservations. -/
def omittedCross : Finset P.atoms := Finset.univ.filter fun a => kind G S X home a.val = .deferredCross

/-- The physical `2 * sum_(v selected) r_v 1_bad` domination. The extra
selected CENTER indicator is retained for the `64*p^2*N` expectation. -/
theorem cross_debt_pointwise (hXS : Disjoint X S) :
    (P.debt (omittedCross G S X home P) : ℝ) ≤
      2 * ∑ v ∈ S, (selectedCount S (crossRow G X home v) : ℝ) *
        if StarWindowBernoulli.bad (crossRow G X home v).card
          (selectedCount S (crossRow G X home v)) then 1 else 0 := by
  let D := omittedCross G S X home P
  let K := badIncidences S (crossRow G X home) S
  have hc : D.card ≤ K.card := by
    apply P.edge_charge_card D K (fun d => s(d.1, d.2))
    intro a ha
    have hk := (Finset.mem_filter.mp ha).2
    have hv := P.valid a.val a.property
    cases he : a.val with
    | one x v y =>
      rw [he] at hk
      simp only [kind] at hk
      split_ifs at hk
    | two x v w y =>
      rw [he] at hv hk
      obtain ⟨_, hvw, _, _, hvS, hwS, _, _⟩ := hv
      have hd := (two_kind_deferred G S X home x v w y).mp hk
      have hfail : StarWindowBernoulli.bad (crossRow G X home v).card (selectedCount S (crossRow G X home v)) ∨
          StarWindowBernoulli.bad (crossRow G X home w).card (selectedCount S (crossRow G X home w)) := by
        by_contra hn
        have hn' := not_or.mp hn
        have ht := (retainedCross_true G S X home v w).mpr ⟨hd.1, hn'.1, hn'.2⟩
        rw [hd.2] at ht
        cases ht
      rcases hfail with hfail | hfail
      · refine ⟨(v, w), ?_, ?_⟩
        · exact (mem_badIncidences S (crossRow G X home) S _).mpr ⟨hvS, hwS,
            (mem_crossRow G X home v w).mpr ⟨hvw, Ne.symm hd.1, fun hwX => Finset.disjoint_left.mp hXS hwX hwS⟩, hfail⟩
        · simp [Shape.edges, Shape.edgeList]
      · refine ⟨(w, v), ?_, ?_⟩
        · exact (mem_badIncidences S (crossRow G X home) S _).mpr ⟨hwS, hvS,
            (mem_crossRow G X home w v).mpr ⟨hvw.symm, hd.1, fun hvX => Finset.disjoint_left.mp hXS hvX hvS⟩, hfail⟩
        · simp [Shape.edges, Shape.edgeList, Sym2.eq_swap]
  have hd := P.debt_le_card_mul D 2 (fun a _ => a.val.tau_bounds.2)
  have hb : (P.debt D : ℝ) ≤ 2 * (K.card : ℝ) := by exact_mod_cast hd.trans (Nat.mul_le_mul_left 2 hc)
  change (P.debt D : ℝ) ≤ 2 * ((badIncidences S (crossRow G X home) S).card : ℝ) at hb
  rw [badIncidences_card_real] at hb
  exact hb

/-- Source-host row tests for pure exceptional atoms, keeping the host index. -/
def omittedExceptional (A : Finset V) : Finset P.atoms := Finset.univ.filter fun a =>
  kind G S X home a.val = .exceptional ∧ ∃ i,
    home (a.val.source false) = some i ∧
      (StarWindowBernoulli.bad (StarWindowReturn.exceptionalRow G A home i a.val.left).card
        (selectedCount S (StarWindowReturn.exceptionalRow G A home i a.val.left)) ∨
       StarWindowBernoulli.bad (StarWindowReturn.exceptionalRow G A home i a.val.right).card
        (selectedCount S (StarWindowReturn.exceptionalRow G A home i a.val.right)))

/-- Physical exceptional debt with the EXACT index type `X × source hosts`.
No global number of helpers or palettes is charged at every source host. -/
theorem exceptional_debt_pointwise [Fintype H] (A : Finset V) (hSA : S ⊆ A) :
    (P.debt (omittedExceptional G S X home P A) : ℝ) ≤
      ∑ k : X × H, (selectedCount S (StarWindowReturn.exceptionalRow G A home k.2 k.1.val) : ℝ) *
        if StarWindowBernoulli.bad (StarWindowReturn.exceptionalRow G A home k.2 k.1.val).card
          (selectedCount S (StarWindowReturn.exceptionalRow G A home k.2 k.1.val)) then 1 else 0 := by
  let D := omittedExceptional G S X home P A
  let rows : X × H → Finset V := fun k => StarWindowReturn.exceptionalRow G A home k.2 k.1.val
  let K := badIncidences Finset.univ rows S
  have hc : D.card ≤ K.card := by
    apply P.edge_charge_card D K (fun d => s(d.1.1.val, d.2))
    intro a ha
    obtain ⟨_, hk, i, hi, hbad⟩ := Finset.mem_filter.mp ha
    have hv := P.valid a.val a.property
    cases he : a.val with
    | two x v w y =>
      rw [he] at hk
      simp only [kind] at hk
      split_ifs at hk
    | one x v y =>
      rw [he] at hv hk hi hbad
      obtain ⟨hxv, hvy, _, hvS, _, _⟩ := hv
      have hg := (one_kind_exceptional G S X home x v y).mp hk
      change home v = some i at hi
      rcases hbad with hb | hb
      · refine ⟨((⟨x, hg.2.1⟩, i), v), ?_, ?_⟩
        · apply (mem_badIncidences Finset.univ rows S _).mpr
          refine ⟨Finset.mem_univ _, hvS, ?_, hb⟩
          exact (StarWindowReturn.mem_exceptionalRow G A home i x v).mpr ⟨hxv, hSA hvS, hi⟩
        · simp [Shape.edges, Shape.edgeList]
      · refine ⟨((⟨y, hg.2.2.2⟩, i), v), ?_, ?_⟩
        · apply (mem_badIncidences Finset.univ rows S _).mpr
          refine ⟨Finset.mem_univ _, hvS, ?_, hb⟩
          exact (StarWindowReturn.mem_exceptionalRow G A home i y v).mpr ⟨hvy.symm, hSA hvS, hi⟩
        · simp [Shape.edges, Shape.edgeList, Sym2.eq_swap]
  have hd := P.debt_le_card_mul D 1 (by
    intro a ha
    have hk := (Finset.mem_filter.mp ha).2.1
    exact (exceptional_geometry G S X home hk).1.le)
  have hb : (P.debt D : ℝ) ≤ (K.card : ℝ) := by exact_mod_cast (by simpa using hd.trans (Nat.mul_le_mul_left 1 hc))
  change (P.debt D : ℝ) ≤ ((badIncidences Finset.univ rows S).card : ℝ) at hb
  rw [badIncidences_card_real] at hb
  exact hb

end StarWindowAtom
