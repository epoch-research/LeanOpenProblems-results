import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic

/-! Finite incidence estimates for a single global collection of independent key selectors.
No assumptions on cardinality of the ambient key type. Parallel edges are allowed. -/
open MeasureTheory ProbabilityTheory Finset Set
open scoped BigOperators ProbabilityTheory unitInterval
noncomputable section
namespace Erdos66.Seam
variable {V E Ω : Type*}

def law (p : V → I) : Measure (V → Bool) :=
  Measure.infinitePi (fun v ↦ bernoulliMeasure true false (p v))
instance (p : V → I) : IsProbabilityMeasure (law p) := by unfold law; infer_instance

def hit (s : Finset V) : Set (V → Bool) := (↑s : Set V).pi (fun _ ↦ {true})
@[simp] theorem mem_hit {s : Finset V} {ω : V → Bool} : ω ∈ hit s ↔ ∀ v ∈ s, ω v = true := by
  simp [hit, Set.mem_pi]
theorem measurableSet_hit (s : Finset V) : MeasurableSet (hit s) :=
  MeasurableSet.pi s.countable_toSet fun _ _ ↦ measurableSet_singleton _
theorem law_hit (p : V → I) (s : Finset V) :
    law p (hit s) = ∏ v ∈ s, (unitInterval.toNNReal (p v) : ENNReal) := by
  classical
  unfold law hit
  rw [Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)]
  apply prod_congr rfl
  intro v hv
  exact bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by simp)
theorem prob_hit (p : V → I) (s : Finset V) :
    (law p).real (hit s) = ∏ v ∈ s, (p v : ℝ) := by
  rw [measureReal_def, law_hit, ENNReal.toReal_prod]; simp

theorem indep_hits (p : V → I) (s : E → Finset V)
    (hd : Pairwise (fun i j ↦ Disjoint (s i) (s j))) : iIndepSet (hit ∘ s) (law p) := by
  classical
  apply (iIndepSet_iff_meas_biInter (fun i ↦ measurableSet_hit (s i))).2
  intro q
  have h : (⋂ i ∈ q, hit (s i)) = hit (q.biUnion s) := by
    ext x; simp; grind
  rw [h, law_hit, prod_biUnion (fun _ _ _ _ hne ↦ hd hne)]
  simp [law_hit]

def cnt {Ω : Type*} (q : Finset E) (A : E → Set Ω) : Ω → ℝ :=
  ∑ i ∈ q, (A i).indicator (fun _ ↦ (1 : ℝ))
@[simp] theorem cnt_apply (q : Finset E) (A : E → Set Ω) (ω : Ω) :
    cnt q A ω = ∑ i ∈ q, (A i).indicator (fun _ ↦ (1 : ℝ)) ω := by simp [cnt]
private theorem exp_ind (A : Set Ω) (t : ℝ) :
    (fun x ↦ Real.exp (t * A.indicator (fun _ ↦ (1 : ℝ)) x)) =
    (fun x ↦ 1 + A.indicator (fun _ ↦ Real.exp t - 1) x) := by
  funext x; by_cases hx : x ∈ A <;> simp [hx]
variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
private theorem exp_ind_int {A : Set Ω} (hA : MeasurableSet A) (t : ℝ) :
    Integrable (fun x ↦ Real.exp (t * A.indicator (fun _ ↦ (1 : ℝ)) x)) P := by
  rw [exp_ind]
  exact (integrable_const (1 : ℝ)).add ((integrable_const _).indicator hA)
theorem mgf_indicator_eq {A : Set Ω} (hA : MeasurableSet A) (t : ℝ) :
    mgf (A.indicator fun _ ↦ (1 : ℝ)) P t = 1 + P.real A * (Real.exp t - 1) := by
  unfold mgf
  rw [exp_ind, integral_add (integrable_const _) ((integrable_const _).indicator hA),
    integral_indicator hA, integral_const, setIntegral_const]
  simp

theorem mgf_cnt_le {A : E → Set Ω} (hm : ∀ i, MeasurableSet (A i)) (hi : iIndepSet A P)
    (q : Finset E) (t : ℝ) : mgf (cnt q A) P t ≤
      Real.exp ((Real.exp t - 1) * ∑ i ∈ q, P.real (A i)) := by
  unfold cnt
  rw [hi.iIndepFun_indicator.mgf_sum (fun i ↦ measurable_const.indicator (hm i)),
    Finset.mul_sum, Real.exp_sum]
  refine prod_le_prod (fun _ _ ↦ mgf_nonneg) (fun i _ ↦ ?_)
  rw [mgf_indicator_eq (hm i), add_comm, mul_comm (P.real (A i))]
  exact Real.add_one_le_exp _
private theorem exp_cnt_int {A : E → Set Ω} (hm : ∀ i, MeasurableSet (A i)) (hi : iIndepSet A P)
    (q : Finset E) (t : ℝ) : Integrable (fun ω ↦ Real.exp (t * cnt q A ω)) P :=
  hi.iIndepFun_indicator.integrable_exp_mul_sum (fun i ↦ measurable_const.indicator (hm i))
    (fun i _ ↦ exp_ind_int (hm i) t)
theorem prob_cnt_ge {A : E → Set Ω} (hm : ∀ i, MeasurableSet (A i)) (hi : iIndepSet A P)
    (q : Finset E) (z t : ℝ) (ht : 0 ≤ t) :
    P.real {ω | z ≤ cnt q A ω} ≤ Real.exp (-t*z + (Real.exp t - 1) * ∑ i ∈ q, P.real (A i)) := by
  rw [Real.exp_add]
  exact (measure_ge_le_exp_mul_mgf z ht (exp_cnt_int hm hi q t)).trans
    (mul_le_mul_of_nonneg_left (mgf_cnt_le hm hi q t) (Real.exp_nonneg _))
theorem prob_cnt_le {A : E → Set Ω} (hm : ∀ i, MeasurableSet (A i)) (hi : iIndepSet A P)
    (q : Finset E) (z t : ℝ) (ht : t ≤ 0) :
    P.real {ω | cnt q A ω ≤ z} ≤ Real.exp (-t*z + (Real.exp t - 1) * ∑ i ∈ q, P.real (A i)) := by
  rw [Real.exp_add]
  exact (measure_le_le_exp_mul_mgf z ht (exp_cnt_int hm hi q t)).trans
    (mul_le_mul_of_nonneg_left (mgf_cnt_le hm hi q t) (Real.exp_nonneg _))

def mass (p : V → I) (s : E → Finset V) (q : Finset E) : ℝ :=
  ∑ e ∈ q, ∏ v ∈ s e, (p v : ℝ)
lemma mass_nonneg (p : V → I) (s : E → Finset V) (q : Finset E) : 0 ≤ mass p s q :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun v _ ↦ (p v).2.1
lemma mass_mono (p : V → I) (s : E → Finset V) {u q : Finset E} (h : u ⊆ q) :
    mass p s u ≤ mass p s q :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ Finset.prod_nonneg fun v _ ↦ (p v).2.1
lemma indep_hits_on (p : V → I) (s : E → Finset V) (q : Finset E)
    (hd : (q : Set E).PairwiseDisjoint s) :
    iIndepSet (fun i : q ↦ hit (s i)) (law p) :=
  indep_hits p (fun i : q ↦ s i) (fun a b h ↦ hd a.2 b.2 (Subtype.coe_ne_coe.mpr h))
omit [MeasurableSpace Ω] in
private theorem cnt_attach (q : Finset E) (A : E → Set Ω) :
    cnt univ (fun i : q ↦ A i) = cnt q A :=
  q.sum_coe_sort (fun i ↦ (A i).indicator (fun _ ↦ (1 : ℝ)))

theorem matching_upper (p : V → I) (s : E → Finset V) (q : Finset E)
    (hd : (q : Set E).PairwiseDisjoint s) (z t : ℝ) (ht : 0 ≤ t) :
    (law p).real {ω | z ≤ cnt q (hit ∘ s) ω} ≤
      Real.exp (-t*z + (Real.exp t - 1) * mass p s q) := by
  have H := prob_cnt_ge (fun i : q ↦ measurableSet_hit (s i)) (indep_hits_on p s q hd)
    univ z t ht
  change (law p).real {ω | z ≤ cnt univ (fun i : q ↦ (hit ∘ s) i) ω} ≤ _ at H
  rw [cnt_attach] at H
  have heq : (∑ i : q, ∏ v ∈ s ↑i, (p v : ℝ)) = mass p s q :=
    q.sum_coe_sort (fun i ↦ ∏ v ∈ s i, (p v : ℝ))
  simpa only [prob_hit, heq] using H

theorem matching_lower (p : V → I) (s : E → Finset V) (q : Finset E)
    (hd : (q : Set E).PairwiseDisjoint s) (z t : ℝ) (ht : t ≤ 0) :
    (law p).real {ω | cnt q (hit ∘ s) ω ≤ z} ≤
      Real.exp (-t*z + (Real.exp t - 1) * mass p s q) := by
  have H := prob_cnt_le (fun i : q ↦ measurableSet_hit (s i)) (indep_hits_on p s q hd)
    univ z t ht
  change (law p).real {ω | cnt univ (fun i : q ↦ (hit ∘ s) i) ω ≤ z} ≤ _ at H
  rw [cnt_attach] at H
  have heq : (∑ i : q, ∏ v ∈ s ↑i, (p v : ℝ)) = mass p s q :=
    q.sum_coe_sort (fun i ↦ ∏ v ∈ s i, (p v : ℝ))
  simpa only [prob_hit, heq] using H

theorem greedy_color (q : Finset E) (R : E → E → Prop) [DecidableRel R]
    (hsymm : ∀ {a b}, R a b → R b a) (J : ℕ)
    (hb : ∀ e ∈ q, (q.filter (R e)).card < J) :
    ∃ col : E → ℕ, (∀ e ∈ q, col e < J) ∧
      ∀ a ∈ q, ∀ b ∈ q, a ≠ b → R a b → col a ≠ col b := by
  classical
  induction q using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp, by simp⟩
  | insert x q hx ih =>
    have hbound (e) (he : e ∈ insert x q) : (q.filter (R e)).card < J :=
      (Finset.card_le_card (filter_subset_filter _ (subset_insert _ _))).trans_lt (hb _ he)
    obtain ⟨c,hc,hproper⟩ := ih (fun e he ↦ hbound e (mem_insert_of_mem he))
    have hcard : ((q.filter (R x)).image c).card < (range J).card := by
      rw [card_range]; exact card_image_le.trans_lt (hbound _ (mem_insert_self ..))
    obtain ⟨k,hk,hfree⟩ := exists_mem_notMem_of_card_lt_card hcard
    have hn (e) (he : e ∈ q) (hxe : R x e) : c e ≠ k := fun heq ↦
      hfree (mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hxe⟩,heq⟩)
    refine ⟨fun e ↦ if e = x then k else c e, ?_, ?_⟩
    · intro e he; by_cases h : e = x
      · simp [h,mem_range.mp hk]
      · simpa [h] using hc _ (mem_of_mem_insert_of_ne he h)
    · intro a ha b hb hab hr
      rcases mem_insert.mp ha with hax | haq
      · subst a
        have hbx : b ≠ x := hab.symm
        simpa [hbx] using (hn _ (mem_of_mem_insert_of_ne hb hbx) hr).symm
      · have hax : a ≠ x := fun h ↦ hx (h ▸ haq)
        rcases mem_insert.mp hb with hbx | hbq
        · subst b; simpa [hax] using hn _ haq (hsymm hr)
        · have hbx : b ≠ x := fun h ↦ hx (h ▸ hbq)
          simpa [hax,hbx] using hproper _ haq _ hbq hab hr

theorem incidence_coloring (s : E → Finset V) (q : Finset E) (D : ℕ) [DecidableEq V]
    (hend : ∀ e ∈ q, (s e).card ≤ 2)
    (hdeg : ∀ v, (q.filter (fun e ↦ v ∈ s e)).card ≤ D) :
    ∃ c : E → ℕ, (∀ e ∈ q, c e < 2*D+1) ∧
      ∀ k, ((q.filter (fun e ↦ c e = k) : Finset E) : Set E).PairwiseDisjoint s := by
  classical
  let R := fun a b ↦ ¬Disjoint (s a) (s b)
  suffices h : ∀ i ∈ q, (q.filter (R i)).card < 2*D+1 by
    obtain ⟨c,hc,hconf⟩ := greedy_color q R (fun hr hd ↦ hr hd.symm) (2*D+1) h
    refine ⟨c,hc,?_⟩
    intro k a ha b hb hne
    change a ∈ q.filter _ at ha; change b ∈ q.filter _ at hb
    rcases mem_filter.mp ha with ⟨ha,hka⟩; rcases mem_filter.mp hb with ⟨hb,hkb⟩
    exact not_not.mp (fun hr ↦ hconf a ha b hb hne hr (hka.trans hkb.symm))
  intro e he
  have hsub : q.filter (R e) ⊆ (s e).biUnion (fun v ↦ q.filter (fun i ↦ v ∈ s i)) := by
    intro i hi
    obtain ⟨hiq,hd⟩ := mem_filter.mp hi
    obtain ⟨v,hve,hvi⟩ := Finset.not_disjoint_iff.mp hd
    exact mem_biUnion.mpr ⟨v,hve,mem_filter.mpr ⟨hiq,hvi⟩⟩
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ s e, (q.filter (fun i ↦ v ∈ s i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ s e, D := sum_le_sum fun v _ ↦ hdeg v
    _ ≤ 2*D := by simpa using Nat.mul_le_mul_right D (hend e he)
    _ < _ := by omega

theorem rare_upper (p : V → I) (s : E → Finset V) (q : Finset E) (D : ℕ) [DecidableEq V]
    (hend : ∀ e ∈ q, (s e).card ≤ 2) (hdeg : ∀ v, (q.filter (fun e ↦ v ∈ s e)).card ≤ D)
    (z : ℝ) :
    (law p).real {ω | z < cnt q (hit ∘ s) ω} ≤ ((2*D+1 : ℕ) : ℝ) *
      Real.exp (-z + (Real.exp ((2*D+1 : ℕ) : ℝ) - 1) * mass p s q) := by
  classical
  let J := 2*D+1
  have hJ : 0 < J := by dsimp [J]; omega
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  obtain ⟨c,hc,hdisj⟩ := incidence_coloring s q D hend hdeg
  let u := fun k ↦ q.filter (fun e ↦ c e = k)
  let S := fun k ↦ {ω | z/(J:ℝ) ≤ cnt (u k) (hit ∘ s) ω}
  change _ ≤ (J:ℝ) * Real.exp (-z + (Real.exp (J:ℝ) - 1)*mass p s q)
  have hsub : {ω | z < cnt q (hit ∘ s) ω} ⊆ ⋃ k ∈ range J, S k := by
    intro ω hω
    have hsm : (∑ k ∈ range J, cnt (u k) (hit ∘ s) ω) = cnt q (hit ∘ s) ω := by
      simp only [cnt_apply, u]
      exact Finset.sum_fiberwise_of_maps_to (fun i hi ↦ mem_range.mpr (hc i hi)) _
    have H : (∑ _k ∈ range J, z/(J:ℝ)) < ∑ k ∈ range J, cnt (u k) (hit ∘ s) ω := by
      rw [hsm, Finset.sum_const, card_range, nsmul_eq_mul]
      have h0 : (J:ℝ)*(z/(J:ℝ)) = z := by field_simp
      rw [h0]; exact hω
    obtain ⟨k,hk,hωk⟩ := Finset.exists_lt_of_sum_lt H
    exact Set.mem_iUnion₂.mpr ⟨k,hk,hωk.le⟩
  have h_each (k) : (law p).real (S k) ≤ Real.exp (-z + (Real.exp (J:ℝ) - 1)*mass p s q) := by
    have H := matching_upper p s (u k) (hdisj k) (z/(J:ℝ)) (J:ℝ) hJr.le
    exact H.trans (Real.exp_le_exp.mpr (by
      have he : 0 ≤ Real.exp (J:ℝ)-1 := sub_nonneg.mpr (Real.one_le_exp hJr.le)
      have hm := mul_le_mul_of_nonneg_left (mass_mono p s (filter_subset _ _ : u k ⊆ q)) he
      have hh : -(J:ℝ)*(z/(J:ℝ)) = -z := by field_simp
      rw [hh]; linarith))
  calc
    _ ≤ _ := measureReal_mono hsub (measure_ne_top (law p) _)
    _ ≤ ∑ k ∈ range J, (law p).real (S k) := measureReal_biUnion_finset_le ..
    _ ≤ ∑ _k ∈ range J, Real.exp (-z + (Real.exp (J:ℝ) - 1) * mass p s q) :=
      sum_le_sum fun k _ ↦ h_each k
    _ = _ := by simp

theorem matching_deviation (p : V → I) (s : E → Finset V) (q : Finset E)
    (hd : (q : Set E).PairwiseDisjoint s) (t a : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (law p).real {ω | mass p s q + a ≤ cnt q (hit ∘ s) ω} ≤
       Real.exp (-t*a + t^2 * mass p s q) ∧
    (law p).real {ω | cnt q (hit ∘ s) ω ≤ mass p s q - a} ≤
       Real.exp (-t*a + t^2 * mass p s q) := by
  set m := mass p s q
  have h1 : Real.exp t - 1 - t ≤ t^2 := (le_abs_self _).trans
    (Real.abs_exp_sub_one_sub_id_le (by rwa [abs_of_nonneg ht]))
  have h2 : Real.exp (-t) - 1 - (-t) ≤ t^2 := by
    have hh := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (x := -t)
      (by rwa [abs_neg, abs_of_nonneg ht]))
    simpa using hh
  have hm : 0 ≤ m := mass_nonneg ..
  constructor
  · refine (matching_upper p s q hd (m+a) t ht).trans (Real.exp_le_exp.mpr ?_)
    have := mul_le_mul_of_nonneg_right h1 hm
    change -t*(m+a)+(Real.exp t-1)*m ≤ -t*a+t^2*m
    linarith
  · refine (matching_lower p s q hd (m-a) (-t) (neg_nonpos.mpr ht)).trans (Real.exp_le_exp.mpr ?_)
    have := mul_le_mul_of_nonneg_right h2 hm
    change -(-t)*(m-a)+(Real.exp (-t)-1)*m ≤ -t*a+t^2*m
    linarith
end Erdos66.Seam
