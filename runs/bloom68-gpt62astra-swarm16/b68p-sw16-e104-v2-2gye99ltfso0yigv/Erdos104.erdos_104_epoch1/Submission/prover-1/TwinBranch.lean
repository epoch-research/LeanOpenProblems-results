import Submission.TwinBranchPullback

/-! # Plane partition: TwinBranch -/
noncomputable section
open Erdos104.TwinPlane MvPolynomial Set
open scoped BigOperators
namespace Erdos104.TwinBranch
section ActualRows
open TwinRows
def SplitReal (p : Pt ℂ) : Prop := p.2 = star p.1
@[simp] theorem splitReal_splitPt (a : Plane) : SplitReal (splitPt a) := rfl
theorem cartesian_star_iff (a b c c' q r : Plane) :
    Star (splitPt a) (splitPt b) (splitPt c) (splitPt c') (splitPt q) (splitPt r) ↔
      D a q = 1 ∧ D b q = 1 ∧ D c q = 1 ∧ D a r = 1 ∧ D b r = 1 ∧ D c' r = 1 ∧
        ∀ i, q i + r i = a i + b i := by
  have h (u v : Plane) : d (splitPt u) (splitPt v) = 1 ↔ D v u = 1 := by simp
  constructor
  · intro hs
    have he := splitPt_injective ((splitPt_add q r).trans (hs.opp.trans (splitPt_add a b).symm))
    exact ⟨(h ..).mp hs.qa,(h ..).mp hs.qb,(h ..).mp hs.qc,
      (h ..).mp hs.ra,(h ..).mp hs.rb,(h ..).mp hs.rc,congrFun he⟩
  · rintro ⟨qa,qb,qc,ra,rb,rc,ho⟩
    exact ⟨(h ..).mpr qa,(h ..).mpr qb,(h ..).mpr qc,(h ..).mpr ra,(h ..).mpr rb,(h ..).mpr rc,
      (splitPt_add q r).symm.trans ((congrArg splitPt (funext ho)).trans (splitPt_add a b))⟩
end ActualRows
variable {I J : Type*}
section OnWords
variable (c c' : Plane) (k : Branch) (PA : I → PlanePoly) (PB : J → PlanePoly)
local notation "Q" => master c c' k PA PB
theorem inverse_on_matching_words (b : Plane) : ∃ pre : Finset Plane, pre.card ≤ 4 ∧
    ∀ w : MasterIdx I J → SignType, accept c c' w →
      ∀ z, word (obs Q) z = w → g c c' k z = b → z ∈ pre := by
  obtain ⟨pre,hcard,hpre⟩ := inverse_four c c' b
  exact ⟨pre,hcard,fun w hw z he =>
    hpre k z ((accept_correct c c' k PA PB z).mp (by rw [he]; exact hw))⟩
private theorem word_eq_in_cell {H : Type*} {P : H → PlanePoly} {a z : Plane}
    (hz : z ∈ cell (obs P) a) : word (obs P) z = word (obs P) a :=
  (connectedComponentIn_subset {y | word (obs P) y = word (obs P) a} a) hz
theorem master_cell_subset (a : Plane) : cell (obs Q) a ⊆ cell (obs PA) a := by
  apply isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_cell (obs Q) a)
  intro z hz
  exact (master_congr c c' k PA PB (word_eq_in_cell hz)).2.1
theorem continuousOn_master_cell {a : Plane} (ha : Admitted c c' k a) :
    ContinuousOn (g c c' k) (cell (obs Q) a) := by
  refine (continuousOn_admitted c c' k).mono ?_
  intro z hz
  exact (master_congr c c' k PA PB (word_eq_in_cell hz)).1.mpr ha
end OnWords
def menu (c c' : Plane) (PA : I → PlanePoly) (PB : J → PlanePoly)
    (u : Branch × MasterIdx I J) : PlanePoly := master c c' u.1 PA PB u.2
section Visits
variable [Fintype I] [Fintype J] {U V : Type*} [DecidableEq U] [DecidableEq V]
variable {A B : Finset Plane} {PA : I → PlanePoly} {PB : J → PlanePoly} {L : Plane → U} {R : Plane → V}
theorem visits_master (MA : Unary A PA L) (MB : Unary B PB R) (S : Finset Plane) (F : PlanePoly)
    (c c' : Plane) (k : Branch) (sa : S ⊆ A) (sb : ∀ a ∈ S, g c c' k a ∈ B)
    (ha : ∀ a ∈ S, Admitted c c' k a)
    (reg : ∀ a ∈ S, ∀ z ∈ cell (obs PA) a, eval z F = 0 ∧ eval z (pderiv 1 F) ≠ 0) :
    (S.image (fun a => (L a,R (g c c' k a)))).card ≤
      (8 * (∑ j, (master c c' k PA PB j).totalDegree) + 9)^2 + 2*(MA.cuts.card + 4*MB.cuts.card) := by
  apply TwinPlane.product_visits MA MB S (master c c' k PA PB) F (g c c' k) 4 sa sb
  · intro a hs z hz; exact reg a hs z (master_cell_subset c c' k PA PB a hz)
  · exact fun a hs => continuousOn_master_cell c c' k PA PB (ha a hs)
  · intro a _ z hz; exact (master_congr c c' k PA PB (word_eq_in_cell hz)).2.1
  · intro a _ z hz; exact (master_congr c c' k PA PB (word_eq_in_cell hz)).2.2.1
  · intro b _
    obtain ⟨pre,hcard,hpre⟩ := inverse_on_matching_words c c' k PA PB b
    exact ⟨pre,hcard,fun a hs z hz => hpre _ ((accept_correct ..).mpr (ha a hs)) z (word_eq_in_cell hz)⟩
end Visits
end Erdos104.TwinBranch
