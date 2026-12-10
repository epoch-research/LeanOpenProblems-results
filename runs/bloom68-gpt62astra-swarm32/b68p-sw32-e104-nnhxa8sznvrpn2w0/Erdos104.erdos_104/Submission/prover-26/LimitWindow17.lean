import Submission.FiniteCode17Input

/-! # Local rules in a weak limit of uniformly rooted finite rank squares

Every atom-level finite prescription can be witnessed at arbitrarily late stages of the
approximating sequence. In particular, the planar diagram is realized exactly in the
hyperreals at *every* point of the support of the limit. -/

open MeasureTheory Filter Set Topology TopologicalSpace
open scoped ENNReal

namespace Erdos104.Stationary

lemma clopen_bit (u : Grid) (k : Key) (b : Bool) : IsClopen {x : Code | x u k = b} :=
  (isClopen_discrete ({b} : Set Bool)).preimage ((continuous_apply k).comp (continuous_apply u))

lemma clopen_marked (u : Grid) : IsClopen {x : Code | Marked x u} := clopen_bit ..
lemma clopen_active (s : Slot) : IsClopen {x : Code | Active x s} := clopen_bit ..
lemma clopen_same (s t : Slot) : IsClopen {x : Code | Same x s t} := clopen_bit ..
lemma clopen_next (s t : Slot) : IsClopen {x : Code | Next x s t} := clopen_bit ..

lemma clopen_and {X : Type*} [TopologicalSpace X] {P Q : X → Prop}
    (hP : IsClopen {x | P x}) (hQ : IsClopen {x | Q x}) : IsClopen {x | P x ∧ Q x} := hP.inter hQ
lemma clopen_ifthen {X : Type*} [TopologicalSpace X] {P Q : X → Prop}
    (hP : IsClopen {x | P x}) (hQ : IsClopen {x | Q x}) : IsClopen {x | P x → Q x} := by
  have he : {x | P x → Q x} = {x | P x}ᶜ ∪ {x | Q x} := by ext x; simp [imp_iff_not_or]
  exact he ▸ hP.compl.union hQ

lemma clopen_agreement (x : Code) (B : Finset (Grid × Key)) :
    IsClopen {y | RankDiagram.AgreesOn B y x} := by
  have he : {y | RankDiagram.AgreesOn B y x} = ⋂ b ∈ B, {y : Code | y b.1 b.2 = x b.1 b.2} := by
    ext y; simp [RankDiagram.AgreesOn]
  rw [he]
  exact isClopen_biInter_finset (fun _ _ => clopen_bit ..)

lemma tendsto_clopen_emeasure {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X] {μs : ℕ → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X} (hμ : Tendsto μs atTop (𝓝 μ)) {S : Set X} (hS : IsClopen S) :
    Tendsto (fun n => (μs n : Measure X) S) atTop (𝓝 ((μ : Measure X) S)) :=
  ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ (by simp [hS])

lemma empirical_emeasure_zero {ι X : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]
    (f : ι → X) {S : Set X} (hm : MeasurableSet S) (h : ∀ i, f i ∉ S) : (empirical f : Measure X) S = 0 := by
  let : IsEmpty {a // f a ∈ S} := ⟨fun a => h a.val a.property⟩
  rw [empirical_apply f hm, Nat.card_of_isEmpty]
  simp

/-- A positive open cylinder under a weak limit of finite empirical laws has actual finite
witnesses arbitrarily far along the sequence. -/
theorem support_hit {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Nonempty (ι n)]
    (Xn : ∀ n, ι n → Code) {μ : ProbabilityMeasure Code}
    (hμ : Tendsto (fun n => empirical (Xn n)) atTop (𝓝 μ)) {x : Code} (hx : x ∈ (μ : Measure Code).support)
    {S : Set Code} (hS : IsOpen S) (hxS : x ∈ S) (N : ℕ) : ∃ n ≥ N, ∃ r, Xn n r ∈ S := by
  by_contra! hh
  have hpos := (Measure.mem_support_iff_forall _).1 hx S (hS.mem_nhds hxS)
  have H := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hS
  have hz : (fun n => (empirical (Xn n) : Measure Code) S) =ᶠ[atTop] fun _ => 0 :=
    (eventually_ge_atTop N).mono fun n hn => empirical_emeasure_zero _ hS.measurableSet (hh n hn)
  rw [liminf_congr hz, liminf_const] at H
  exact hpos.not_ge H

/-- All finite bit patterns of this configuration are realized, including all negative bits. -/
theorem approximates_of_mem_support {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Nonempty (ι n)]
    (Xn : ∀ n, ι n → Code) {μ : ProbabilityMeasure Code}
    (hμ : Tendsto (fun n => empirical (Xn n)) atTop (𝓝 μ)) {x : Code} (hx : x ∈ (μ : Measure Code).support) :
    RankDiagram.Approximates Xn x := fun B N =>
  support_hit Xn hμ hx (clopen_agreement x B).isOpen (fun _ _ => rfl) N

/-- A universally satisfied finite-stage closed local rule is valid at *every* support point. -/
theorem closed_local {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Nonempty (ι n)]
    (Xn : ∀ n, ι n → Code) {μ : ProbabilityMeasure Code}
    (hμ : Tendsto (fun n => empirical (Xn n)) atTop (𝓝 μ)) {x : Code} (hx : x ∈ (μ : Measure Code).support)
    {S : Set Code} (hS : IsClosed S) (hvalid : ∀ᶠ n in atTop, ∀ r, Xn n r ∈ S) : x ∈ S := by
  by_contra hx'
  obtain ⟨N,hN⟩ := eventually_atTop.mp hvalid
  obtain ⟨n,hn,r,hr⟩ := support_hit Xn hμ hx hS.isOpen_compl hx' N
  exact hr (hN n hn r)

structure LocalRules (x : Code) : Prop where
  endpoints : ∀ a b, Next x a b → Active x a ∧ Active x b ∧ Same x a b
  singleOut : ∀ a b b', Next x a b → Next x a b' → b = b'
  singleIn : ∀ a a' b, Next x a b → Next x a' b → a = a'

private theorem clopen_const {P : Prop} : IsClopen {_x : Code | P} := by
  by_cases h : P <;> simp [h, isClopen_univ, isClopen_empty]

/-- Closed pointwise consistency properties: unique partial matching, staying on a true label. -/
theorem localRules_of_mem_support {m : ℕ → ℕ} [∀ n, NeZero (m n)] (A : ∀ n, FiniteArray (m n))
    {μ : ProbabilityMeasure Code} (hμ : Tendsto (fun n => (A n).law) atTop (𝓝 μ)) {x : Code}
    (hx : x ∈ (μ : Measure Code).support) : LocalRules x := by
  refine ⟨fun a b => ?_, fun a b c => ?_, fun a b c => ?_⟩
  · exact closed_local (fun n => (A n).code) hμ hx (clopen_ifthen (clopen_next a b)
      (clopen_and (clopen_active _) (clopen_and (clopen_active _) (clopen_same _ _)))).isClosed
      (.of_forall fun n _ => (A n).next_endpoints)
  · apply closed_local (fun n => (A n).code) hμ hx (clopen_ifthen (clopen_next a b)
      (clopen_ifthen (clopen_next a c) (clopen_const (P := b=c)))).isClosed
    exact .of_forall fun n _ hb hc => ((A n).existsUnique_succ ((A n).next_endpoints hb).1).unique hb hc
  · apply closed_local (fun n => (A n).code) hμ hx (clopen_ifthen (clopen_next a c)
      (clopen_ifthen (clopen_next b c) (clopen_const (P := a=b)))).isClosed
    exact .of_forall fun n _ ha hb => ((A n).existsUnique_pred ((A n).next_endpoints ha).2.1).unique ha hb

theorem exactDiagram_of_mem_support {m : ℕ → ℕ} [∀ n, NeZero (m n)] (A : ∀ n, FiniteArray (m n))
    (hm : Tendsto m atTop atTop) (hgeom : ∀ P, ∀ᶠ n in atTop, (A n).Geometry P)
    {μ : ProbabilityMeasure Code} (hμ : Tendsto (fun n => (A n).law) atTop (𝓝 μ)) {x : Code}
    (hx : x ∈ (μ : Measure Code).support) :
    ∃ q p, RankDiagram.Realizes (K := Hyperreal) x q p :=
  RankDiagram.compact_of_samples (sample := fun n => (A n).code) (approximates_of_mem_support _ hμ hx)
    (FiniteArray.sampleWindows A hm hgeom)

end Erdos104.Stationary
