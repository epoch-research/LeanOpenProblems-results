import Submission.Proof.VelocityReflectReal

/-! # Boolean formulas of real polynomial zero tests -/
namespace Audit104.VelocityReflect.Format
noncomputable section
open Finset
open scoped Classical

inductive Formula where
  | yes
  | atom (p : RP)
  | not (f : Formula)
  | and (f g : Formula)

def Formula.Holds : Formula → Row → Prop
  | .yes, _ => True
  | .atom p, r => MvPolynomial.eval (coords r) p = 0
  | .not f, r => ¬ f.Holds r
  | .and f g, r => f.Holds r ∧ g.Holds r

def Formula.atoms : Formula → ℕ
  | .yes => 0
  | .atom _ => 1
  | .not f => f.atoms
  | .and f g => f.atoms + g.atoms

def Formula.deg : Formula → ℕ
  | .yes => 0
  | .atom p => p.totalDegree
  | .not f => f.deg
  | .and f g => max f.deg g.deg

/-- A syntactic certificate, not a hypothesis about semialgebraic complexity. -/
def Presents (k d : ℕ) (p : Row → Prop) : Prop :=
  ∃ f : Formula, f.atoms ≤ k ∧ f.deg ≤ d ∧ ∀ r, f.Holds r ↔ p r

namespace Presents
variable {j k d e : ℕ} {p q : Row → Prop}

theorem widen (h : Presents k d p) (hk : k ≤ j) (hd : d ≤ e) : Presents j e p :=
  let ⟨f,hf,hg,H⟩ := h; ⟨f,hf.trans hk,hg.trans hd,H⟩

theorem congr (h : Presents k d p) (hp : ∀ r, p r ↔ q r) : Presents k d q :=
  let ⟨f,hf,hg,H⟩ := h; ⟨f,hf,hg,fun r ↦ (H r).trans (hp r)⟩

theorem yes (d : ℕ) : Presents 0 d (fun _ ↦ True) := ⟨.yes,le_rfl,Nat.zero_le _,fun _ ↦ Iff.rfl⟩

theorem neg (h : Presents k d p) : Presents k d (fun r ↦ ¬ p r) :=
  let ⟨f,hf,hg,H⟩ := h; ⟨.not f,hf,hg,fun r ↦ not_congr (H r)⟩

theorem both (h : Presents k d p) (h' : Presents j d q) : Presents (k+j) d (fun r ↦ p r ∧ q r) :=
  let ⟨f,hf,hg,H⟩ := h; let ⟨g,hf',hg',H'⟩ := h'
  ⟨.and f g,Nat.add_le_add hf hf',max_le hg hg',fun r ↦ and_congr (H r) (H' r)⟩

theorem either (h : Presents k d p) (h' : Presents j d q) : Presents (k+j) d (fun r ↦ p r ∨ q r) :=
  (h.neg.both h'.neg).neg.congr (fun r ↦ by tauto)

theorem all {ι : Type*} (t : Finset ι) (p : ι → Row → Prop) (h : ∀ i ∈ t, Presents k d (p i)) :
    Presents (t.card*k) d (fun r ↦ ∀ i ∈ t, p i r) := by
  induction t using Finset.induction_on with
  | empty => simpa using yes d
  | insert i t hi ih =>
    rw [forall_mem_insert] at h
    simpa only [forall_mem_insert,card_insert_of_notMem hi,add_mul,one_mul,Nat.add_comm k] using h.1.both (ih h.2)

theorem any {ι : Type*} (t : Finset ι) (p : ι → Row → Prop) (h : ∀ i ∈ t, Presents k d (p i)) :
    Presents (t.card*k) d (fun r ↦ ∃ i ∈ t, p i r) :=
  (all t (fun i r ↦ ¬p i r) (fun i hi ↦ (h i hi).neg)).neg.congr (fun r ↦ by push Not; rfl)

theorem eq_zero {f : Row → ℝ} (h : RealDeg d f) : Presents 1 d (fun r ↦ f r = 0) := by
  obtain ⟨F,hd,he⟩ := h; exact ⟨.atom F,le_rfl,hd,fun r ↦ by change _ = 0 ↔ _; rw [he]⟩

theorem real_eq {f g : Row → ℝ} (h : RealDeg d f) (h' : RealDeg d g) : Presents 1 d (fun r ↦ f r = g r) :=
  (eq_zero (h.sub h')).congr fun _ ↦ sub_eq_zero

theorem complex_eq {f g : Row → ℂ} (h : CDeg d f) (h' : CDeg d g) : Presents 2 d (fun r ↦ f r = g r) :=
  ((real_eq h.re h'.re).both (real_eq h.im h'.im)).congr fun _ ↦ Complex.ext_iff.symm

end Presents
end
end Audit104.VelocityReflect.Format
