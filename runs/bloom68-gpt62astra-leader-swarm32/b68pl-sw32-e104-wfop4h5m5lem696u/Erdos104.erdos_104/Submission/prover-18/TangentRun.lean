import Submission.TangentNode

/-! # Whole-run persistent and departing poles on actual strict child chains

A terminal tight region is re-used for ALL early one-site departures:
no factor proportional to the number of tangent or height steps. -/
namespace Erdos104.TangentRun
open Finset PolarIntersection StrictSpokes FixedSpokes MacroSlopes ShearWindows ShearDirections
open ParabolicScale ParabolicChart ParabolicFiber TangentTight TangentNode PreparedAlternative StarLock
attribute [local instance] Classical.decEq Classical.propDecidable
variable {I A B C F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v:Valuation F Γ)
variable (P:Family I A B C F)

abbrev Reach := Relation.ReflTransGen (Step v P)

lemma pin_up {K:Type*} {g:I→K} {S T:Finset I} {e:I} (inc:S⊆T) (h:Persists g S e) : Persists g T e := by
  obtain ⟨j,hj,eq⟩ := h; exact ⟨j,inc hj,eq⟩

/-- A run either never separated a sole departing pole or has one single
terminal scale satisfying all the simultaneous geometric & hereditary bounds. -/
structure Run (E T:Finset I) : Prop where
  sub : T⊆E
  noA : ∀e∈E,Persists P.b T e → Persists P.c T e → e∈T
  last : (∀e∈E,Persists P.a T e → (Persists P.b T e ∨ Persists P.c T e) → e∈T) ∨
    ∃D:Γ, 0<D ∧ D≤1 ∧ Tight v P T D ∧
      ∀e∈E,e∉T → Persists P.a T e →
        (Persists P.c T e → ∀j∈T,D≤v (P.bz e-P.bz j)) ∧ (Persists P.b T e → ∀j∈T,D≤v (P.cz e-P.cz j))

lemma extend_height {E T M:Finset I} (H:Run v P E T) (sub:M⊂T)
    (pins:∀e∈T,Persists P.b M e ∨ Persists P.c M e → e∈M) : Run v P E M := by
  have inc : M⊆T := sub.subset
  refine ⟨inc.trans H.sub,fun e he hb hc ↦ pins _ (H.noA e he (pin_up inc hb) (pin_up inc hc)) (Or.inl hb),?_⟩
  rcases H.last with keep|⟨D,h0,hd,W,gap⟩
  · left; intro e he ha hp
    exact pins _ (keep e he (pin_up inc ha) (hp.imp (pin_up inc) (pin_up inc))) hp
  · right; refine ⟨D,h0,hd,W.mono v P inc,?_⟩
    intro e he lose ha
    constructor
    · intro hc j hj; exact (gap e he (fun het ↦ lose (pins _ het (Or.inr hc))) (pin_up inc ha)).1 (pin_up inc hc) _ (inc hj)
    · intro hb j hj; exact (gap e he (fun het ↦ lose (pins _ het (Or.inl hb))) (pin_up inc ha)).2 (pin_up inc hb) _ (inc hj)

lemma extend_tangent [NeZero (2:Residue v)] {E T:Finset I} (H:Run v P E T) {t u:I} (ht:t∈T) (hu:u∈T)
    {μ γ:F} (hw:Attains v P T t μ) (D:Chart v P T (P.z t) (P.bz t) γ μ) (tan:Tangent v P (P.bz t) (P.z t) μ u) :
    Run v P E (cell v P (P.bz t) (P.z t) γ μ T u) := by
  let M := cell v P (P.bz t) (P.z t) γ μ T u
  have inc : M⊆T := filter_subset ..
  refine ⟨inc.trans H.sub,fun e he hb hc ↦ no_a_exit v P D (H.noA e he (pin_up inc hb) (pin_up inc hc)) hu tan hb hc,
    Or.inr ⟨v μ,v.pos_iff.mpr D.sz.nonzero,D.sz.small.le,child v P D u tan,?_⟩⟩
  intro e he lost ha
  by_cases old:e∈T
  · exact ⟨fun hc j hj ↦ (only_b v P D old hu lost ha hc j hj).ge,fun hb j hj ↦ (only_c v P D old hu lost ha hb j hj).ge⟩
  · rcases H.last with keep|⟨D',h0,hd,W,gap⟩
    · exact ⟨fun hc ↦ (old (keep e he (pin_up inc ha) (Or.inr (pin_up inc hc)))).elim,
        fun hb ↦ (old (keep e he (pin_up inc ha) (Or.inl (pin_up inc hb)))).elim⟩
    · have shrink := (below v P W ht hw).le
      have G := gap e he old (pin_up inc ha)
      exact ⟨fun hc j hj ↦ shrink.trans (G.1 (pin_up inc hc) j (inc hj)),fun hb j hj ↦ shrink.trans (G.2 (pin_up inc hb) j (inc hj))⟩

theorem whole [NeZero (2:Residue v)] {E T:Finset I} (h:Reach v P E T) : Run v P E T := by
  induction h with
  | refl => exact ⟨Subset.rfl,fun _ h _ _ ↦ h,Or.inl (fun _ h _ _ ↦ h)⟩
  | tail h step ih => cases step with
    | height s pin => exact extend_height v P ih s pin
    | tangent ht w hu C tan => exact extend_tangent v P ih ht hu w C tan

/-- One-exit sets need not be enumerated by first-failure times. The union
is filtered directly by original root marks and their surviving role labels. -/
noncomputable def spillB (E T:Finset I) := E.filter fun e ↦ e∉T ∧ Persists P.a T e ∧ Persists P.c T e
noncomputable def spillC (E T:Finset I) := E.filter fun e ↦ e∉T ∧ Persists P.a T e ∧ Persists P.b T e

theorem yieldB [IsAlgClosed F] [NeZero (2:Residue v)] [Fintype A] [Fintype B] [Fintype C]
    (E T:Finset I) (H:Reach v P E T) (r o y:F) (hu:v (r-o)=1) (marks:∀e∈E,Opp v P r o y e)
    (inj:Set.InjOn P.q (E:Set I)) {k J n:ℕ} (hk:0<k) (hJ:0<J) (hn:8*k*J≤n) (den:n^2≤J*(spillB P E T).card)
    (ha:Fintype.card A≤n) (hb:Fintype.card B≤n) (hc:Fintype.card C≤n)
    (ab:Cap E P.a P.b k) (cb:Cap E P.c P.b k) (ac:Cap E P.a P.c k) (cut:ℕ) :
    Yield v (yieldCost k J) n cut (spillB P E T) P.a P.b P.c := by
  have run := whole v P H
  have hn0 := (show 0<8*k*J by positivity).trans_le hn
  obtain ⟨u,hu'⟩ := SamePivot.dnonempty hn0 den
  obtain ⟨uE,forget,au,cu⟩ := mem_filter.mp hu'
  rcases run.last with keep|⟨D,-,hd,W,gap⟩
  · exact (forget (keep u uE au (Or.inr cu))).elim
  obtain ⟨t,ht,-⟩ := cu
  exact TerminalSpill.entire v P E T (spillB P E T) run.sub (filter_subset ..) D W t ht hd r o y hu marks
    (fun _ h ↦ (mem_filter.mp h).2.2) (fun e h ↦ let m:=mem_filter.mp h; (gap e m.1 m.2.1 m.2.2.1).1 m.2.2.2 t ht)
    hk hJ hn den ha hb hc ab cb ac inj cut

theorem yieldC [IsAlgClosed F] [NeZero (2:Residue v)] [Fintype A] [Fintype B] [Fintype C]
    (E T:Finset I) (H:Reach v P E T) (r o y:F) (hu:v (r-o)=1) (marks:∀e∈E,Opp v P r o y e)
    (inj:Set.InjOn P.q (E:Set I)) {k J n:ℕ} (hk:0<k) (hJ:0<J) (hn:8*k*J≤n) (den:n^2≤J*(spillC P E T).card)
    (ha:Fintype.card A≤n) (hb:Fintype.card B≤n) (hc:Fintype.card C≤n)
    (ab:Cap E P.a P.b k) (cb:Cap E P.c P.b k) (ac:Cap E P.a P.c k) (cut:ℕ) :
    Yield v (yieldCost k J) n cut (spillC P E T) P.a P.b P.c := by
  have run := whole v P H
  have hn0 := (show 0<8*k*J by positivity).trans_le hn
  obtain ⟨u,hu'⟩ := SamePivot.dnonempty hn0 den
  obtain ⟨uE,forget,au,bu⟩ := mem_filter.mp hu'
  rcases run.last with keep|⟨D,-,hd,W,gap⟩
  · exact (forget (keep u uE au (Or.inl bu))).elim
  obtain ⟨t,ht,-⟩ := bu
  exact (TerminalSpill.entire v P.flip E T (spillC P E T) run.sub (filter_subset ..) D (W.flip v P) t ht hd (2*o-r) o y (TerminalSpill.opp_unit v hu) (fun e he ↦ (marks e he).flip v P)
    (fun _ h ↦ (mem_filter.mp h).2.2) (fun e h ↦ let m:=mem_filter.mp h; (gap e m.1 m.2.1 m.2.2.1).2 m.2.2.2 t ht)
    hk hJ hn den ha hc hb ac (SamePivot.cap_swap cb) ab inj cut).swap v

end Erdos104.TangentRun
