import Submission.LimitEdges17

/-! # A stationary law of exact aperiodic marked rank tracks

The input is a sequence of genuinely finite certified rank arrays, with growing side,
positive density and bounded total variation. Every asserted property of each sample,
including the hyperreal realization, concerns the same full-plane code. -/

open MeasureTheory Filter Set Topology TopologicalSpace
open scoped ENNReal

namespace Erdos104.Stationary

lemma move_cancel (t : Grid) : Function.Injective (move t) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ he
  change (a+t,i) = (b+t,j) at he
  obtain ⟨hf,hi⟩ := Prod.mk.inj he
  exact Prod.ext (add_right_cancel hf) hi

@[simp] lemma move_neg (t : Grid) (a : Slot) : move t (move (-t) a) = a := by simp [move]

lemma nextPath_shift (t : Grid) (x : Code) (n : ℕ) (a b : Slot) :
    NextPath (shift t x) n a b ↔ NextPath x n (move t a) (move t b) := by
  induction n generalizing a b with
  | zero => exact (move_cancel t).eq_iff.symm
  | succ n ih =>
    simp only [NextPath, next_shift, ih]
    constructor
    · rintro ⟨c,h1,h2⟩; exact ⟨move t c,h1,h2⟩
    · rintro ⟨d,h1,h2⟩; refine ⟨move (-t) d, by simpa using h1, by simpa using h2⟩

lemma shortReturn_shift (t : Grid) (x : Code) (k : ℕ) (a : Slot) :
    ShortReturn (shift t x) k a ↔ ShortReturn x k (move t a) := by simp only [ShortReturn,nextPath_shift]

lemma open_nextPath (n : ℕ) (a b : Slot) : IsOpen {x : Code | NextPath x n a b} := by
  induction n generalizing a with
  | zero => by_cases h : a=b <;> simp [NextPath,h]
  | succ n ih =>
    simp only [NextPath, ofPred_exists, ofPred_and]
    exact isOpen_iUnion fun c => (clopen_next a c).isOpen.inter (ih c)

lemma open_shortReturn (k : ℕ) (a : Slot) : IsOpen {x : Code | ShortReturn x k a} := by
  simp only [ShortReturn, ofPred_exists, ofPred_and]
  apply isOpen_iUnion; intro t
  have he : IsOpen {_x : Code | t ∈ Finset.Icc 1 k} := by by_cases h : t ∈ Finset.Icc 1 k <;> simp [h]
  exact he.inter (open_nextPath t a a)

/-- All finite directed cycles disappear. Their presence is an *open* property even though
there is no a priori bound on the length or on the physical size of the jumps. -/
theorem ae_aperiodic_origin {m : ℕ → ℕ} [∀ n, NeZero (m n)] (A : ∀ n, FiniteArray (m n))
    (hm : Tendsto m atTop atTop) {C : ℕ}
    (hc : ∀ k, ∀ᶠ n in atTop, ((A n).law : Measure Code) {x | ∃ i, ShortReturn x k (0,i)} ≤ (C*k : ℕ)/(m n : ℝ≥0∞))
    {μ : ProbabilityMeasure Code} (hμ : Tendsto (fun n => (A n).law) atTop (𝓝 μ)) :
    ∀ᵐ x ∂(μ : Measure Code), ∀ k i, ¬ShortReturn x k (0,i) := by
  apply ae_all_iff.2; intro k
  rw [ae_iff]; push Not
  apply le_antisymm _ zero_le
  let U := {x : Code | ∃ i, ShortReturn x k (0,i)}
  have ho : IsOpen U := by
    simp only [U,ofPred_exists]; exact isOpen_iUnion (fun i => open_shortReturn k (0,i))
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ ho).trans
  apply (liminf_le_liminf (hc k)).trans
  have H : Tendsto (fun n => ((C*k : ℕ):ℝ≥0∞) / m n) atTop (𝓝 (((C*k : ℕ):ℝ≥0∞) / ∞)) :=
    ENNReal.Tendsto.const_div (ENNReal.tendsto_nat_nhds_top.comp hm) (Or.inr (ENNReal.natCast_ne_top (C*k)))
  exact H.liminf_eq.le.trans_eq ENNReal.div_top

lemma ae_all_shifts {μ : Measure Code} (hs : ∀ u, MeasurePreserving (shift u) μ μ) {P : Code → Prop}
    (h : ∀ᵐ x ∂μ, P x) : ∀ᵐ x ∂μ, ∀ u, P (shift u x) :=
  ae_all_iff.2 fun u => (hs u).quasiMeasurePreserving.ae h

lemma ae_aperiodic {μ : Measure Code} (hs : ∀ u, MeasurePreserving (shift u) μ μ)
    (h : ∀ᵐ x ∂μ, ∀ k i, ¬ShortReturn x k (0,i)) : ∀ᵐ x ∂μ, ∀ a k, ¬ShortReturn x k a := by
  filter_upwards [ae_all_shifts hs h] with x hx
  rintro ⟨u,i⟩ k
  simpa only [shortReturn_shift,move,zero_add] using hx u k i

lemma ae_all_adjacent {μ : Measure Code} (hs : ∀ u, MeasurePreserving (shift u) μ μ)
    (h : ∀ rev i, ∀ᵐ x ∂μ, Marked x 0 → ∃ b, directed rev x i b) :
    ∀ᵐ x ∂μ, ∀ a, Active x a → (∃ b, Next x a b) ∧ ∃ b, Next x b a := by
  have hall := ae_all_shifts hs (ae_all_iff.2 fun rev => ae_all_iff.2 (h rev))
  filter_upwards [hall] with x hx
  rintro ⟨u,i⟩ ha
  change Marked x u at ha
  have hm : Marked (shift u x) 0 := by simpa only [marked_shift,zero_add] using (ha : Marked x u)
  obtain ⟨b,hb⟩ := hx u false i hm
  obtain ⟨c,hc⟩ := hx u true i hm
  have hb' : Next (shift u x) (0,i) b := hb
  have hc' : Next (shift u x) c (0,i) := hc
  exact ⟨⟨move u b, by simpa only [next_shift,move,zero_add] using hb'⟩,
    ⟨move u c, by simpa only [next_shift,move,zero_add] using hc'⟩⟩

/-- Full pointwise geometric sample. The successor may change roles, but not true labels.
There can be several bi-infinite successor orbits on the very same true label. -/
structure ValidCode (x : Code) : Prop where
  matching : Palm.Rank.SlotMatching x
  same_of_next : ∀ a b, Next x a b → Same x a b
  aperiodic : ∀ a k, ¬ShortReturn x k a
  diagram : ∃ q p, RankDiagram.Realizes (K := Hyperreal) x q p

lemma validCode_of {x : Code} (hlocal : LocalRules x) (hdir : ∀ a, Active x a →
    (∃ b, Next x a b) ∧ ∃ b, Next x b a) (hcyc : ∀ a k, ¬ShortReturn x k a)
    (hgeom : ∃ q p, RankDiagram.Realizes (K := Hyperreal) x q p) : ValidCode x := by
  refine ⟨⟨?_,?_,?_⟩,fun _ _ hh => (hlocal.endpoints _ _ hh).2.2,hcyc,hgeom⟩
  · intro a b hn
    obtain ⟨ha,hb,hs⟩ := hlocal.endpoints _ _ hn
    refine ⟨ha,hb,?_⟩
    rintro he
    obtain ⟨q,p,hh⟩ := hgeom
    have hp := (hh.slot_eq_iff ha hb).2 hs
    have hab : a = b := by
      rcases a with ⟨u,i⟩; rcases b with ⟨v,j⟩
      dsimp only at he; subst v
      exact Prod.ext rfl (hh.role_injective ha hp)
    exact hcyc a 1 ⟨1,by simp,b,hn,hab.symm⟩
  · intro a ha; obtain ⟨b,hb⟩ := (hdir a ha).1
    exact ⟨b,hb,fun c hc => hlocal.singleOut _ _ _ hc hb⟩
  · intro b hb; obtain ⟨a,ha⟩ := (hdir b hb).2
    exact ⟨a,ha,fun c hc => hlocal.singleIn _ _ _ hc ha⟩

/-- Limit law with quantitative marked density and first moment. -/
structure RankLaw (μ : ProbabilityMeasure Code) (d D : ℕ) : Prop where
  stationary : ∀ u : Grid, MeasurePreserving (shift u) (μ : Measure Code) μ
  density : 1 ≤ (d : ℝ≥0∞) * (μ : Measure Code) {x | Marked x 0}
  cost : Palm.Rank.jumpCost (μ : Measure Code) ≤ D
  valid : ∀ᵐ x ∂(μ : Measure Code), ValidCode x

lemma RankLaw.marked_pos {μ : ProbabilityMeasure Code} {d D : ℕ} (h : RankLaw μ d D) :
    0 < (μ : Measure Code) {x | Marked x 0} := by
  apply pos_iff_ne_zero.2; intro hn
  simpa [hn] using h.density

lemma marked_finite_lower {m d : ℕ} [NeZero m] (A : FiniteArray m) (h : m^2 ≤ d*A.occupied.card) :
    1 ≤ (d : ℝ≥0∞) * (A.law : Measure Code) {x | Marked x 0} := by
  rw [A.marked_mass, ← mul_div_assoc]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by simp [NeZero.ne m])) (Or.inl (by simp))).2
  simp only [one_mul]
  exact_mod_cast h

theorem rankLaw_of_tendsto {m : ℕ → ℕ} [∀ n, NeZero (m n)] (A : ∀ n, FiniteArray (m n))
    (hm : Tendsto m atTop atTop) {d C D : ℕ} (hden : ∀ᶠ n in atTop, m n ^ 2 ≤ d * (A n).occupied.card)
    (hcert : ∀ P, ∀ᶠ n in atTop, (A n).Certified P C D)
    {μ : ProbabilityMeasure Code} (hμ : Tendsto (fun n => (A n).law) atTop (𝓝 μ)) : RankLaw μ d D := by
  have hs (u : Grid) := measurePreserving_limit hμ (continuous_shift u) (fun n => (A n).law_invariant u)
  have hcost := (hcert ∅).mono fun n h => h.jumpCost_le
  refine ⟨hs,?_,jumpCost_le_of_tendsto hμ hcost,?_⟩
  · apply ge_of_tendsto (ENNReal.Tendsto.const_mul (a := (d : ℝ≥0∞)) (tendsto_clopen_emeasure hμ (clopen_marked 0))
      (Or.inr (by simp)))
    exact hden.mono fun n => marked_finite_lower (A n)
  · have hac := ae_all_adjacent hs (ae_has_adjacent_zero A hμ hcost)
    have hnc := ae_aperiodic hs (ae_aperiodic_origin A hm (fun k => (hcert ∅).mono fun n h => h.shortReturn_le k) hμ)
    filter_upwards [Measure.support_mem_ae (μ := (μ : Measure Code)),hac,hnc] with x hx hdir hcyc
    exact validCode_of (localRules_of_mem_support _ hμ hx) hdir hcyc
      (exactDiagram_of_mem_support A hm (fun P => (hcert P).mono fun _ h => h.geometry) hμ hx)

/-- **Finite arrays → stationary exact marked-track law.** No sampling of labels, independence
of placements, or a measurable choice of the hyperreal coordinate maps is assumed. -/
theorem exists_rankLaw {m : ℕ → ℕ} [∀ n, NeZero (m n)] (A : ∀ n, FiniteArray (m n))
    (hm : Tendsto m atTop atTop) {d C D : ℕ} (hden : ∀ᶠ n in atTop, m n ^ 2 ≤ d * (A n).occupied.card)
    (hcert : ∀ P, ∀ᶠ n in atTop, (A n).Certified P C D) : ∃ μ : ProbabilityMeasure Code, RankLaw μ d D := by
  obtain ⟨μ,φ,hφ,hμ⟩ := CompactSpace.tendsto_subseq (fun n => (A n).law)
  exact ⟨μ,rankLaw_of_tendsto (m := fun k => m (φ k)) (fun k => A (φ k)) (hm.comp hφ.tendsto_atTop)
    (hφ.tendsto_atTop.eventually hden) (fun P => hφ.tendsto_atTop.eventually (hcert P)) hμ⟩

end Erdos104.Stationary
