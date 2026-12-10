import Submission.SparseTail

/-! # Far-pair probability from sparse context incidence

For a deterministic bipartite incidence graph, retain vertices using independent
raw activations. The expected total number of active edges and the largest
conditional expected degree give a uniform bound for each target sum. This is
the finite probabilistic bridge from deterministic graph estimates to `FarSlab`.
-/

open Finset Function Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Erdos66.FarProb

variable {Ω I U V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The active edges are the candidate edges whose two vertices are activated. -/
noncomputable def hits [Fintype U] [Fintype V] (A : I → Set Ω) (f : U → I) (g : V → I)
    (E : U → V → Prop) (ω : Ω) : ℕ := by
  classical exact (univ.filter (fun e : U × V => E e.1 e.2 ∧ ω ∈ A (f e.1) ∧ ω ∈ A (g e.2))).card

private lemma intersection_reindex {α : Type*} [Fintype α]
    (A : I → Set Ω) (q : I → ℝ≥0∞)
    (hm : ∀ s : Finset I, μ (⋂ i ∈ s, A i) ≤ ∏ i ∈ s, q i) (f : α → I) (hf : Injective f) :
    μ (⋂ a, A (f a)) ≤ ∏ a, q (f a) := by
  classical
  simpa [Finset.set_biInter_finset_image, prod_image hf.injOn] using hm (univ.image f)

set_option backward.isDefEq.respectTransparency false in
open scoped Classical in
/-- A family of deterministic candidate edges with independent vertex activations.
`J` (joint) costs include activation of both endpoints, but a star centered at
a fixed endpoint requires only independent activations on the opposite side. -/
theorem many_hits [Fintype U] [Fintype V] (A : I → Set Ω) (q : I → ℝ≥0∞)
    (hm : ∀ s : Finset I, μ (⋂ i ∈ s, A i) ≤ ∏ i ∈ s, q i)
    (f : U → I) (g : V → I) (hf : Injective f) (hg : Injective g) (hfg : ∀ u v, f u ≠ g v)
    (E : U → V → Prop) (r : ℕ) (hr : 0 < r) :
    μ {ω | 2*r*r ≤ hits A f g E ω} ≤
      (∑ e : U × V, if E e.1 e.2 then q (f e.1) * q (g e.2) else 0)^r +
      (∑ u, (∑ v, if E u v then q (g v) else 0)^r) +
      ∑ v, (∑ u, if E u v then q (f u) else 0)^r := by
  classical
  let event (u : U) (v : V) : Set Ω := {ω | E u v ∧ ω ∈ A (f u) ∧ ω ∈ A (g v)}
  change μ {ω | 2*r*r ≤ (univ.filter fun z : U × V => ω ∈ event z.1 z.2).card} ≤ _
  convert! Sparse.measure_many_edges μ event r hr
    (fun u v => if E u v then q (f u)*q (g v) else 0)
    (fun u v => if E u v then q (g v) else 0) (fun u v => if E u v then q (f u) else 0) ?_ ?_ ?_ using 1
  · congr!
  · intro a b ha hb
    by_cases he : ∀ i, E (a i) (b i)
    · simp only [he, if_true]
      let k := Sum.elim (f ∘ a) (g ∘ b)
      have hk : Injective k := by
        rintro (x|x) (y|y) eq
        · exact congrArg Sum.inl (ha (hf eq))
        · exact (hfg (a x) (b y) eq).elim
        · exact (hfg (a y) (b x) eq.symm).elim
        · exact congrArg Sum.inr (hb (hg eq))
      refine (measure_mono (?_ : (⋂ i, event (a i) (b i)) ⊆ ⋂ j, A (k j))).trans ?_
      · intro ω h
        refine mem_iInter.mpr ?_
        rintro (x|x)
        · exact (mem_iInter.mp h x).2.1
        · exact (mem_iInter.mp h x).2.2
      · refine (intersection_reindex A q hm k hk).trans ?_
        simp [k, Fintype.prod_sum_type, prod_mul_distrib]
    · obtain ⟨i,hi⟩ := not_forall.mp he
      have hzero : (⋂ j, event (a j) (b j)) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω h
        exact hi (mem_iInter.mp h i).1
      simp [hzero]
  · intro u b hb
    by_cases he : ∀ i, E u (b i)
    · simp only [he, if_true]
      refine (measure_mono (?_ : (⋂ i, event u (b i)) ⊆ ⋂ j, A ((g ∘ b) j))).trans
        (intersection_reindex A q hm _ (hg.comp hb))
      intro ω h
      exact mem_iInter.mpr fun i => (mem_iInter.mp h i).2.2
    · obtain ⟨i,hi⟩ := not_forall.mp he
      have hzero : (⋂ j, event u (b j)) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω h
        exact hi (mem_iInter.mp h i).1
      simp [hzero]
  · intro v a ha
    by_cases he : ∀ i, E (a i) v
    · simp only [he, if_true]
      refine (measure_mono (?_ : (⋂ i, event (a i) v) ⊆ ⋂ j, A ((f ∘ a) j))).trans
        (intersection_reindex A q hm _ (hf.comp ha))
      intro ω h
      exact mem_iInter.mpr fun i => (mem_iInter.mp h i).2.1
    · obtain ⟨i,hi⟩ := not_forall.mp he
      have hzero : (⋂ j, event (a j) v) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω h
        exact hi (mem_iInter.mp h i).1
      simp [hzero]

open scoped Classical in
/-- A real-valued interface for the sparse geometric estimates. If every
row, every column, and the full graph have costs at most `exp (-c)`, then
the probability at rank `r` is at most `(1+|U|+|V|) exp(-c r)`. -/
theorem many_hits_exp [Fintype U] [Fintype V] (A : I → Set Ω) (q : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hm : ∀ s : Finset I, μ (⋂ i ∈ s, A i) ≤ ∏ i ∈ s, ENNReal.ofReal (q i))
    (f : U → I) (g : V → I) (hf : Injective f) (hg : Injective g) (hfg : ∀ u v, f u ≠ g v)
    (E : U → V → Prop) (c : ℝ)
    (hJ : (∑ e : U × V, if E e.1 e.2 then q (f e.1) * q (g e.2) else 0) ≤ Real.exp (-c))
    (hU : ∀ u, (∑ v, if E u v then q (g v) else 0) ≤ Real.exp (-c))
    (hV : ∀ v, (∑ u, if E u v then q (f u) else 0) ≤ Real.exp (-c))
    (r : ℕ) (hr : 0 < r) :
    μ {ω | 2*r*r ≤ hits A f g E ω} ≤
      ENNReal.ofReal ((1 + ((Fintype.card U : ℝ) + Fintype.card V)) * Real.exp (-c*r)) := by
  classical
  let l := ENNReal.ofReal (Real.exp (-c))
  let eQ := fun i => ENNReal.ofReal (q i)
  have ju : (∑ e : U × V, if E e.1 e.2 then eQ (f e.1) * eQ (g e.2) else 0) ≤ l := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hJ)
    rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => ite_nonneg (mul_nonneg (hq _) (hq _)) le_rfl)]
    apply sum_le_sum
    intro e _
    by_cases he : E e.1 e.2 <;> simp [eQ,he,ENNReal.ofReal_mul (hq _)]
  have ru (u : U) : (∑ v, if E u v then eQ (g v) else 0) ≤ l := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hU u))
    rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => ite_nonneg (hq _) le_rfl)]
    exact sum_le_sum (fun v _ => by by_cases he : E u v <;> simp [eQ,he])
  have cv (v : V) : (∑ u, if E u v then eQ (f u) else 0) ≤ l := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hV v))
    rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => ite_nonneg (hq _) le_rfl)]
    exact sum_le_sum (fun u _ => by by_cases he : E u v <;> simp [eQ,he])
  refine (many_hits A eQ hm f g hf hg hfg E r hr).trans ?_
  calc
    _ ≤ l^r + (∑ _ : U, l^r) + ∑ _ : V, l^r := by gcongr <;> first | exact ju | exact ru _ | exact cv _
    _ = _ := by
      have hl : l^r = ENNReal.ofReal (Real.exp (-c*r)) := by
        dsimp [l]
        rw [mul_comm, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_nonneg _)]
      rw [hl]
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (1+((Fintype.card U : ℝ)+Fintype.card V)))]
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      simp [add_mul, add_assoc]

end Erdos66.FarProb
