import Submission.NativePolarDefect
import Submission.PolarQuota

/-! # A genuine opposite-pole family with uniform, hereditary input quotas

All type-valued and geometric data are bundled *after* the common cutoff
functions. A theorem uniform over this type can be applied to a chosen
mask and frame without interchanging the two asymptotic quantifiers. -/
noncomputable section
open scoped Classical
namespace Erdos104.OppSource
open Finset FixedSpokes ParabolicScale ParabolicChart TangentNode YieldQuota StarLock StrictSpokes
universe i a b c f g

structure Datum (k:ℕ) (tV tG:ℕ→ℕ) (tS:ℕ→ℕ→ℕ) where
  I : Type i
  A : Type a
  B : Type b
  C : Type c
  F : Type f
  Γ : Type g
  [fld : Field F]
  [vg : LinearOrderedCommGroupWithZero Γ]
  [alg : IsAlgClosed F]
  v : Valuation F Γ
  [char : CharZero (Residue v)]
  P : Family I A B C F
  root : Finset I
  r : F
  o : F
  y : F
  unit : v (r-o)=1
  marks : ∀e∈root, Opp v P r o y e
  qinj : Set.InjOn P.q (root:Set I)
  capAB : Cap root P.a P.b k
  capBC : Cap root P.b P.c k
  capCA : Cap root P.c P.a k
  budget : Budget v root P.a P.b P.c tV tG
  scalar : ∀T j U,U⊆root → (∃ξ:A→Residue v, Nonempty (PolarScores.ScalarRoster U P.b P.c P.a ξ T)) →
    ∀n:ℕ,tS T j≤n → PolarScores.width U P.b P.c P.a≤n → j*U.card≤n^2

attribute [instance] Datum.fld Datum.vg Datum.alg Datum.char
namespace Datum
variable {k:ℕ} {tV tG:ℕ→ℕ} {tS:ℕ→ℕ→ℕ} (D:Datum.{i,a,b,c,f,g} k tV tG tS)

abbrev width (M:Finset D.I) := TagLock.width M D.P.a D.P.b D.P.c

/-- Full nontangent defect in any genuine chart on a submask of the selected root. -/
theorem defect {M:Finset D.I} (sub:M⊆D.root) {o s γ μ:D.F} (L:Chart D.v D.P M o s γ μ) (j:ℕ)
    (hn:PolarDefect.threshold j k tV tS≤D.width M) :
    j*(M.filter fun e ↦ ¬ParabolicFiber.Tangent D.v D.P s o μ e).card≤(D.width M)^2 := by
  apply ParabolicSidon.defect D.v D.P L k j (D.width M) tV tG tS (D.budget.restrict D.v sub)
    (fun e he ↦ D.marks e (sub he)) (D.qinj.mono (coe_subset.mpr sub)) _ hn le_rfl
    (cap_subset sub D.capAB) (cap_subset sub (SamePivot.cap_swap D.capBC)) (cap_subset sub (SamePivot.cap_swap D.capCA))
  intro T q U hU hR m hN hw
  exact D.scalar T q U (hU.trans sub) ⟨L.ξ,hR⟩ m hN (by simpa only [PolarScores.width,max_left_comm,max_assoc,max_comm] using hw)

/-- Only actual original marks are ever placed in children. The scored branch
keeps a full-parent defect quota, rather than assuming all marks tangent. -/
theorem choices {M:Finset D.I} (sub:M⊆D.root) (j:ℕ) (hn:PolarDefect.threshold j k tV tS≤D.width M) :
    M.card≤D.width M ∨
    (∃R:Setoid D.I,∃u:D.I→Quotient R, (∀e∈M,∀f∈M,D.P.b e=D.P.b f→u e=u f) ∧
      (∀e∈M,∀f∈M,D.P.c e=D.P.c f→u e=u f) ∧ ∀e∈M,Step D.v D.P M (M.filter (fun i ↦ u i=u e))) ∨
    (∃L:ParabolicCells.Scores (Residue D.v) D.A D.B D.C D.I,
       L.M=M ∧ L.a=D.P.a ∧ L.b=D.P.b ∧ L.c=D.P.c ∧
       j*(M.filter fun e ↦ ¬L.Tangent e).card≤(D.width M)^2 ∧ ∀e∈M,L.Tangent e→Step D.v D.P M (L.cell e)) := by
  rcases produce D.v D.P M D.r D.o D.y D.unit (fun e he ↦ D.marks e (sub he)) (D.qinj.mono (coe_subset.mpr sub)) with
    small|⟨R,u,-,share,all⟩|⟨t,ht,μ,γ,wit,L,all⟩
  · exact Or.inl (small.trans_le ((le_max_left ..).trans (le_max_right ..)))
  · refine Or.inr (Or.inl ⟨R,u,fun e he f hf h ↦ share e he f hf (Or.inl h),fun e he f hf h ↦ share e he f hf (Or.inr h),?_⟩)
    intro e he; convert all e he using 1; ext i; simp only [diagonal,mem_filter]
  · refine Or.inr (Or.inr ⟨ParabolicSidon.scores D.v D.P L,rfl,rfl,rfl,rfl,?_,?_⟩)
    · refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (D.defect sub L j hn)
      intro e he; exact mem_filter.mpr (mem_filter.mp he)
    · intro e he h; rw [ParabolicSidon.cells_eq]; exact all e he h

/-- All three cyclic caps in exactly the endpoint row convention. -/
theorem caps {M:Finset D.I} (sub:M⊆D.root) : RunExits.PairCap M D.P.a D.P.b k ∧
    RunExits.PairCap M D.P.b D.P.c k ∧ RunExits.PairCap M D.P.c D.P.a k :=
  ⟨cap_subset sub D.capAB, cap_subset sub D.capBC, cap_subset sub D.capCA⟩

theorem strict {M U:Finset D.I} (step : Step D.v D.P M U) : U ⊂ M := step.strict D.v D.P

/-- A single threshold for every chosen subroot and for every length of a true run. -/
theorem exceptions (hk:0<k) (j:ℕ) {M U:Finset D.I} (sub:M⊆D.root)
    (N:PolarQuota.spillSize k (2*j) tV tG≤D.width M) (reach:TangentRun.Reach D.v D.P M U) :
    j*(RunExits.exceptional M U D.P.a D.P.b D.P.c).card≤(D.width M)^2 :=
  PolarQuota.exceptional D.v D.P M U reach D.r D.o D.y D.unit (fun e he ↦ D.marks e (sub he))
    (D.qinj.mono (coe_subset.mpr sub)) hk tV tG (D.budget.restrict D.v sub) N le_rfl
    (cap_subset sub D.capAB) (cap_subset sub (SamePivot.cap_swap D.capBC)) (cap_subset sub (SamePivot.cap_swap D.capCA))

end Datum
end Erdos104.OppSource
