import Submission.TerminalSpill

/-! # A canonical strict node recipe on each actual mark subset

At a height separation only a common B,C label class matters. At a
full parabolic chart the children are the exact tangent key fibers. -/
namespace Erdos104.TangentNode
open Finset PolarIntersection StrictSpokes FixedSpokes MacroSlopes ShearWindows ShearDirections
open ParabolicScale ParabolicChart ParabolicFiber TangentTight
attribute [local instance] Classical.decEq Classical.propDecidable
variable {I A B C F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v:Valuation F Γ)
variable (P:Family I A B C F)

/-- Reference center and pole always come from one original mark. -/
def Attains (E:Finset I) (t:I) (μ:F) :=
  ∃e∈E,v (P.z e-P.z t)=v μ ∨ v (offset true (P.bz t) (P.z t) (P.bz e))=v μ ∨
       v (offset false (P.bz t) (P.z t) (P.cz e))=v μ

/-- A height-class fiber, expressed in the native true marks. -/
noncomputable def diagonal {T:Type*} (f:I→T) (E:Finset I) (t:I) := E.filter fun i ↦ f i=f t

def Shared {U:Type*} (E:Finset I) (f:I→U) := ∀i∈E,∀j∈E,(P.b i=P.b j ∨ P.c i=P.c j) → f i=f j

def Split {U:Type*} (E:Finset I) (f:I→U) := ∃i∈E,∃j∈E,f i≠f j

lemma diagonal_strict {U:Type*} {E:Finset I} {f:I→U} (h:Split E f) (t:I) : diagonal f E t ⊂ E := by
  classical
  obtain ⟨i,hi,j,hj,ne⟩ := h
  refine (ssubset_iff_subset_ne).mpr ⟨filter_subset ..,fun eq ↦ ne ?_⟩
  have i' : i∈diagonal f E t := by rw [eq]; exact hi
  have j' : j∈diagonal f E t := by rw [eq]; exact hj
  exact (mem_filter.mp i').2.trans (mem_filter.mp j').2.symm

lemma chart_strict {E:Finset I} {t u:I} {γ μ:F} (ht:t∈E) (hw:Attains v P E t μ)
    (D:Chart v P E (P.z t) (P.bz t) γ μ) (tan:Tangent v P (P.bz t) (P.z t) μ u) : cell v P (P.bz t) (P.z t) γ μ E u ⊂ E := by
  refine (ssubset_iff_subset_ne).mpr ⟨filter_subset ..,fun eq ↦ (lt_irrefl (v μ)) ?_⟩
  have h := TangentTight.child v P D u tan; rw [eq] at h
  exact below v P h ht hw

/-- Exact strict child relation. It is fine to allow ANY strict shared
height-class cut, not only the particular canonical class found by the
producer. Every path in this wider relation still obeys the one-exit laws. -/
inductive Step : Finset I→Finset I→Prop where
 | height {E M} : M ⊂ E → (∀e∈E,Persists P.b M e ∨ Persists P.c M e → e∈M) → Step E M
 | tangent {E t u γ μ} : t∈E → Attains v P E t μ → u∈E → Chart v P E (P.z t) (P.bz t) γ μ →
      Tangent v P (P.bz t) (P.z t) μ u → Step E (cell v P (P.bz t) (P.z t) γ μ E u)

lemma Step.strict {E M:Finset I} (h:Step v P E M) : M ⊂ E := by
  cases h with
  | height h _ => exact h
  | tangent ht w _ chg tan => exact chart_strict v P ht w chg tan

lemma diagonal_step {U:Type*} {E:Finset I} {f:I→U} (split:Split E f) (shared:Shared P E f) (t:I) : Step v P E (diagonal f E t) := by
  apply Step.height (diagonal_strict split t)
  intro e he pin; apply mem_filter.mpr; refine ⟨he,?_⟩
  rcases pin with ⟨j,hj,hb⟩|⟨j,hj,hc⟩
  · exact (shared _ he _ (mem_filter.mp hj).1 (Or.inl hb)).trans (mem_filter.mp hj).2
  · exact (shared _ he _ (mem_filter.mp hj).1 (Or.inr hc)).trans (mem_filter.mp hj).2

/-- The recipe uses only the original finite `E` and marked functions.
The sole type of the diagonal identifier is a quotient of the mark type I,
so no unspecified higher universe enters. -/
theorem produce (E:Finset I) (r o y:F) (hu:v (r-o)=1) (marks:∀e∈E,Opp v P r o y e) (inj:Set.InjOn P.q (E:Set I)) :
    E.card=(E.image P.b).card ∨
    (∃R:Setoid I,∃f:I→Quotient R,Split E f ∧ Shared P E f ∧ ∀t∈E,Step v P E (diagonal f E t)) ∨
    (∃t∈E, ∃μ γ:F, Attains v P E t μ ∧ ∃D:Chart v P E (P.z t) (P.bz t) γ μ,
      ∀e∈E,Tangent v P (P.bz t) (P.z t) μ e → Step v P E (cell v P (P.bz t) (P.z t) γ μ E e)) := by
  classical
  by_cases non:E.Nonempty
  · obtain ⟨t,ht⟩ := non
    rcases scale_or_sparse v P E t ht r o y hu marks inj with s|⟨μ,S,wit⟩
    · exact Or.inl s
    let f (e:I) := Quotient.mk (heights v P (P.bz t) μ) e
    have shared : Shared P E f := fun i hi j hj eq ↦ Quotient.sound (same_height v P S hi hj (marks i hi).hb (marks i hi).hc (marks j hj).hb (marks j hj).hc eq)
    by_cases split:Split E f
    · exact Or.inr (Or.inl ⟨_,f,split,shared,fun z _ ↦ diagonal_step v P split shared z⟩)
    · have H : ∀e∈E,(heights v P (P.bz t) μ).r e t := fun i hi ↦ Quotient.exact (show f i=f t from not_not.mp fun ne ↦ split ⟨i,hi,t,ht,ne⟩)
      let γ := rawY (P.bz t) (P.q t)
      obtain ⟨C⟩ := chart v P E (P.z t) (P.bz t) γ μ r o y S (heights_at v P H) marks
      exact Or.inr (Or.inr ⟨t,ht,μ,γ,wit,C,fun e he tan ↦ Step.tangent ht wit he C tan⟩)
  · exact Or.inl (by simp [not_nonempty_iff_eq_empty.mp non])

end Erdos104.TangentNode
