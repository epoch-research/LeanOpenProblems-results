import Submission.RankAngle104

/-! # Positive uniform drift mask from the raw successors of an ordered rank array

No choice of global strand names, shift-covariant representatives, or equivariant versions
of conditional expectations is needed. The actual velocity at each token is a measurable
function of its forward trace. A true-label name augmented by this velocity can be used
in the strip pair count even if one geometric label has several successor orbits.
-/
namespace Erdos104.RawRank
open ParallelDrift RankParallel MeasureTheory Filter Topology

abbrev Token := Cell × Fin 3

def move (p : Cell) (t : Token) : Token := (t.1 + p,t.2)

/-- A successor can be extended by the identity at unoccupied sites. -/
structure Raw where
  active : Set Cell
  step : Token → Token

def Raw.future (d : Raw) (t : Token) (n : ℕ) : Cell := (d.step^[n] t).1

/-- An explicit canonical velocity version, measurable for measurable successor codes.
It is used only on the almost-sure set of existing drifts. -/
noncomputable def Raw.rate (d : Raw) (t : Token) : ℝ × ℝ :=
  (limsup (fun n : ℕ => ((d.future t n).1 - t.1.1 : ℝ)/n) atTop,
   limsup (fun n : ℕ => ((d.future t n).2 - t.1.2 : ℝ)/n) atTop)

theorem Raw.rate_eq {d : Raw} {t : Token} {v : ℝ × ℝ} (h : Drifts (d.future t) t.1 v) : d.rate t = v :=
  Prod.ext h.1.limsup_eq h.2.limsup_eq

theorem coord_rebase {f : ℕ → ℝ} {v o : ℝ} (h : Tendsto (fun n : ℕ => (f n - o)/n) atTop (𝓝 v)) (m : ℕ) :
    Tendsto (fun n : ℕ => (f (n+m) - f m)/n) atTop (𝓝 v) := by
  have ha := h.comp (tendsto_add_atTop_nat m)
  have hb := (tendsto_natCast_div_add_atTop (m:ℝ)).inv₀ one_ne_zero
  have hc := tendsto_natCast_atTop_atTop.const_div_atTop (o-f m)
  have h' := (ha.mul hb).add hc
  simp only [inv_one,mul_one,add_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hnm : (n:ℝ)+m ≠ 0 := by positivity
  simp only [Function.comp_apply,Nat.cast_add,inv_div]
  field_simp
  ring

theorem Raw.drifts_iter {d : Raw} {t : Token} {v : ℝ × ℝ} (h : Drifts (d.future t) t.1 v) (m : ℕ) :
    Drifts (d.future (d.step^[m] t)) (d.step^[m] t).1 v := by
  simpa only [ParallelDrift.Drifts,Raw.future,← Function.iterate_add_apply] using
    And.intro (coord_rebase h.1 m) (coord_rebase h.2 m)

/-- Conditions on actual true primary labels in a sample. The names need not be measurable.
There are no nontrivial successor cycles at occupied tokens; names need not distinguish
separate successor orbits. -/
structure Certified {ι : Type*} (d : Raw) (name : Token → ι) (co : ℕ) : Prop where
  on_step : ∀ t, t.1 ∈ d.active → (d.step t).1 ∈ d.active
  step_label : ∀ t, t.1 ∈ d.active → name (d.step t) = name t
  distinct : ∀ q ∈ d.active, Function.Injective (fun i => name (q,i))
  no_cycle : ∀ t, t.1 ∈ d.active → ∀ n : ℕ, 0 < n → d.step^[n] t ≠ t
  pair_le : ∀ s : Finset Cell, ∀ i j : Fin 3, i ≠ j → ∀ u v,
    (∀ q ∈ s, q ∈ d.active ∧ name (q,i) = u ∧ name (q,j) = v) → s.card ≤ co

theorem Certified.iter_on_label {ι : Type*} {d : Raw} {name : Token → ι} {co : ℕ} (h : Certified d name co)
    {t : Token} (ht : t.1 ∈ d.active) (n : ℕ) :
    (d.step^[n] t).1 ∈ d.active ∧ name (d.step^[n] t) = name t := by
  induction n with
  | zero => exact ⟨ht,rfl⟩
  | succ n ih => rw [Function.iterate_succ_apply']; exact ⟨h.on_step _ ih.1,(h.step_label _ ih.1).trans ih.2⟩

theorem Certified.future_inj {ι : Type*} {d : Raw} {name : Token → ι} {co : ℕ} (h : Certified d name co)
    {t : Token} (ht : t.1 ∈ d.active) : Function.Injective (d.future t) := by
  intro n m he
  have hn := h.iter_on_label ht n
  have hm := h.iter_on_label ht m
  change (d.step^[n] t).1 = (d.step^[m] t).1 at he
  have hh : d.step^[n] t = d.step^[m] t := by
    apply Prod.ext he
    apply h.distinct _ hm.1
    change name ((d.step^[m] t).1,(d.step^[n] t).2) = name (d.step^[m] t)
    rw [← he]; simpa only [Prod.mk.eta] using hn.2.trans hm.2.symm
  have hl {n m : ℕ} (hlt : n < m) (he : d.step^[n] t = d.step^[m] t) : False := by
    have hf := h.no_cycle _ (h.iter_on_label ht n).1 (m-n) (by omega)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le] at hf
    exact hf he.symm
  exact le_antisymm (le_of_not_gt fun hgt => hl hgt hh.symm) (le_of_not_gt fun hlt => hl hlt hh)

/-- A synthetic strand label that has both bounded true-pair codegree and a
well-defined velocity, independently of the chosen naming of true circles. -/
noncomputable def Raw.sample {ι : Type*} (d : Raw) (name : Token → ι) : Sample (ι × (ℝ × ℝ)) where
  active q := q ∈ d.active
  label q i := (name (q,i),d.rate (q,i))
  future q i := d.future (q,i)
  velocity := Prod.snd

theorem Certified.valid {ι : Type*} {d : Raw} {name : Token → ι} {co : ℕ} (h : Certified d name co)
    (hd : ∀ t, t.1 ∈ d.active → ∃ v, Drifts (d.future t) t.1 v) : (d.sample name).Valid co where
  pair_le s i j hij u v hs := h.pair_le s i j hij u.1 v.1 (fun q hq =>
    ⟨(hs q hq).1,congrArg Prod.fst (hs q hq).2.1,congrArg Prod.fst (hs q hq).2.2⟩)
  future_inj _ ha _ := h.future_inj ha
  future_on q ha i n := by
    let t : Token := (q,i)
    obtain ⟨v,hv⟩ := hd t ha
    refine ⟨(d.step^[n] t).2,Prod.ext (h.iter_on_label (t := t) ha n).2 ?_⟩
    exact (d.rate_eq (d.drifts_iter hv n)).trans (d.rate_eq hv).symm

/-- Literal covariance of raw successors, rather than of any label names. -/
structure Rebase (a b : Raw) (p : Cell) : Prop where
  active : (0:Cell) ∈ a.active ↔ p ∈ b.active
  step : ∀ t, move p (a.step t) = b.step (move p t)

theorem Rebase.future {a b : Raw} {p : Cell} (h : Rebase a b p) (t : Token) (n : ℕ) :
    a.future t n + p = b.future (move p t) n := by
  exact congrArg Prod.fst ((Function.Semiconj.iterate_right h.step n) t)

theorem Rebase.rate {a b : Raw} {p : Cell} (h : Rebase a b p) (t : Token) : a.rate t = b.rate (move p t) := by
  unfold Raw.rate; simp_rw [← h.future t]
  simp [move]

theorem Rebase.sameFrame {ι : Type*} {a b : Raw} {p : Cell} (h : Rebase a b p) (u v : Token → ι) :
    SameFrame (a.sample u) (b.sample v) p := by
  refine ⟨h.active,fun i => ?_,fun i n => ?_⟩
  · convert h.rate (0,i) using 1 <;> simp [Raw.sample,Sample.vel,move]
  · simpa [Raw.sample,move] using h.future (0,i) n

/-- Convergence transports without the choice of versions of invariant sigma-fields. -/
theorem Rebase.drifts {a b : Raw} {p : Cell} (h : Rebase a b p) {t : Token} {v : ℝ × ℝ}
    (hd : Drifts (a.future t) t.1 v) : Drifts (b.future (move p t)) (move p t).1 v := by
  unfold Drifts; simp_rw [← h.future t]
  simpa [Drifts,move] using hd

/-- Countable switching for iterating a sample-dependent successor. -/
theorem measurable_select {Ω I X : Type*} [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace X]
    [Countable I] [MeasurableSingletonClass I] {f : Ω → I} {g : I → Ω → X}
    (hf : Measurable f) (hg : ∀ i, Measurable (g i)) : Measurable fun ω => g (f ω) ω := by
  intro s hs
  have he : (fun ω => g (f ω) ω) ⁻¹' s = ⋃ i, f ⁻¹' {i} ∩ (g i) ⁻¹' s := by ext; simp
  rw [he]
  exact MeasurableSet.iUnion fun i => (hf (measurableSet_singleton i)).inter (hg i hs)

structure RawObservable {Ω : Type*} [MeasurableSpace Ω] (D : Ω → Raw) : Prop where
  active : ∀ q, MeasurableSet {ω | q ∈ (D ω).active}
  step : ∀ t, Measurable (fun ω => (D ω).step t)

theorem RawObservable.iterate {Ω : Type*} [MeasurableSpace Ω] {D : Ω → Raw}
    (h : RawObservable D) (n : ℕ) (t : Token) : Measurable fun ω => (D ω).step^[n] t := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => simpa [Function.iterate_succ_apply'] using measurable_select ih h.step

theorem RawObservable.future {Ω : Type*} [MeasurableSpace Ω] {D : Ω → Raw}
    (h : RawObservable D) (t : Token) (n : ℕ) : Measurable fun ω => (D ω).future t n :=
  measurable_fst.comp (h.iterate n t)

theorem RawObservable.rate {Ω : Type*} [MeasurableSpace Ω] {D : Ω → Raw}
    (h : RawObservable D) (t : Token) : Measurable fun ω => (D ω).rate t := by
  unfold Raw.rate; apply Measurable.prodMk <;> apply Measurable.limsup <;> intro n
  all_goals have := h.future t n; fun_prop

theorem RawObservable.sample {Ω ι : Type*} [MeasurableSpace Ω] {D : Ω → Raw}
    (h : RawObservable D) (name : Ω → Token → ι) : Observable (fun ω => (D ω).sample (name ω)) where
  active := h.active
  future q i := h.future (q,i)
  vel q i := h.rate (q,i)

/-- From raw rank successors: almost surely convergent forward displacements on occupied
root slots yield one positive-mass, uniformly transverse, uniformly speed-bounded mask.
Only one-step successors and occupation are measured and re-rooted. -/
theorem uniform_cut {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω → Raw) (ho : RawObservable D) (T : Cell → Ω → Ω)
    (ht : ∀ p, MeasurePreserving (T p) μ μ) (hs : ∀ p, ∀ᵐ ω ∂μ, Rebase (D (T p ω)) (D ω) p)
    (name : Ω → Token → ι) {co : ℕ} (hv : ∀ᵐ ω ∂μ, Certified (D ω) (name ω) co)
    (hg : ∀ᵐ ω ∂μ, (0:Cell) ∈ (D ω).active → ∀ i : Fin 3, ∃ v, Drifts ((D ω).future (0,i)) 0 v)
    (ha : 0 < μ {ω | (0:Cell) ∈ (D ω).active}) :
    ∃ N : ℕ, 2 ≤ N ∧ 0 < μ {ω | (0:Cell) ∈ (D ω).active ∧ Cut N (fun i => (D ω).rate (0,i))} := by
  have hall : ∀ᵐ ω ∂μ, ∀ t : Token, t.1 ∈ (D ω).active → ∃ v, Drifts ((D ω).future t) t.1 v := by
    apply ae_all_iff.mpr; rintro ⟨p,i⟩
    filter_upwards [hs p,(ht p).quasiMeasurePreserving.tendsto_ae hg] with ω h1 h2
    intro hp
    obtain ⟨v,hv'⟩ := h2 (h1.active.mpr hp) i
    exact ⟨v,by simpa [move] using h1.drifts (t := (0,i)) hv'⟩
  apply uniform_cut_of_sample μ (fun ω => (D ω).sample (name ω)) (ho.sample name) T ht
    (fun p => (hs p).mono fun ω h => h.sameFrame _ _) (by filter_upwards [hv,hall] with ω h h'; exact h.valid h') _ ha
  filter_upwards [hg] with ω h
  intro hp i; obtain ⟨v,hv'⟩ := h hp i
  change Drifts ((D ω).future (0,i)) 0 ((D ω).rate (0,i))
  rwa [(D ω).rate_eq (t := (0,i)) hv']

end Erdos104.RawRank
