import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Logic.Function.DependsOn

/-!
# Concentration for finite independent vertex labels

The public combinatorial API uses only finite types, real sums, and predicates.
`Law.pi p` draws one label at each vertex, independently; different vertices can
have different label types and distributions. Use `Law.ofRat` for rational input.

* `Law.exists_of_variance` is the second-moment union criterion; `exists_weightedCounts`
  instantiates it for heterogeneous families of weighted atoms with local tests.
* `Law.mcDiarmid` and `Law.exists_of_boundedDifferences` use a squared-sensitivity budget.
  `weightedCount_tail` derives that budget from arity and maximum incident absolute weight.
* `exists_palette_fraction` handles many overlapping large lists. `Law.prob_any_le` and
  `Law.exists_avoid` can mix palette, tuple and other failure bounds on a single labeling.
* `Examples.indirectTriple_tail` and `Examples.corePalette_lists` instantiate the tuple
  and router estimates, respectively. No graph assumptions enter these lemmas.
-/

noncomputable section

namespace EG184.Label184

open Finset

/-- A finite probability table. Zero-probability labels are permitted. -/
structure Law (α : Type*) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace Law

variable {α : Type*} [Fintype α]

/-- Exact rational label probabilities; there is no uniformity assumption. -/
def ofRat (w : α → ℚ) (h₀ : ∀ x, 0 ≤ w x) (h₁ : ∑ x, w x = 1) : Law α where
  mass x := w x
  nonneg x := by exact_mod_cast h₀ x
  total := by exact_mod_cast h₁

variable (p : Law α)

/-- Expectation, as a finite sum. -/
def mean (F : α → ℝ) : ℝ := ∑ x, p.mass x * F x

open Classical in
/-- Probability of a predicate. -/
def prob (B : α → Prop) : ℝ := p.mean fun x => if B x then 1 else 0

/-- Covariance in the `E[FG] - E[F]E[G]` form. -/
def covariance (F G : α → ℝ) : ℝ := p.mean (fun x => F x * G x) - p.mean F * p.mean G

/-- The second central moment. -/
def variance (F : α → ℝ) : ℝ := p.mean fun x => (F x - p.mean F) ^ 2

@[simp] theorem mean_const (a : ℝ) : p.mean (fun _ => a) = a := by
  simp [mean, ← sum_mul, p.total]

theorem mean_mono {F G : α → ℝ} (h : ∀ x, F x ≤ G x) : p.mean F ≤ p.mean G :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nonneg x)

theorem mean_add (F G : α → ℝ) : p.mean (fun x => F x + G x) = p.mean F + p.mean G := by
  simp [mean, mul_add, sum_add_distrib]

theorem mean_sub (F G : α → ℝ) : p.mean (fun x => F x - G x) = p.mean F - p.mean G := by
  simp [mean, mul_sub, sum_sub_distrib]

theorem mean_mul_const (F : α → ℝ) (a : ℝ) : p.mean (fun x => F x * a) = p.mean F * a := by
  simp [mean, ← mul_assoc, sum_mul]

theorem mean_sum {I : Type*} (s : Finset I) (F : I → α → ℝ) :
    p.mean (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, p.mean (F i) := by
  simp only [mean, mul_sum]; exact sum_comm

private theorem exists_lt_of_mean_lt (F : α → ℝ) {t : ℝ} (h : p.mean F < t) :
    ∃ x, 0 < p.mass x ∧ F x < t := by
  by_contra! H
  apply h.not_ge
  calc
    t = p.mean (fun _ => t) := (p.mean_const _).symm
    _ ≤ p.mean F := by
      apply sum_le_sum; intro x _
      rcases (p.nonneg x).eq_or_lt with hx | hx
      · simp [← hx]
      · exact mul_le_mul_of_nonneg_left (H x hx) hx.le

/-- A normalized finite table has nonempty support. -/
theorem exists_pos : ∃ x, 0 < p.mass x := by
  obtain ⟨x, hx, _⟩ := p.exists_lt_of_mean_lt (fun _ => 0) (t := 1) (by simp)
  exact ⟨x, hx⟩

@[simp] theorem prob_eq_mass (a : α) : p.prob (fun x => x = a) = p.mass a := by
  classical
  simp [prob, mean, mul_ite]

/-- Quantitative union bound; events and lists can overlap arbitrarily. -/
theorem prob_any_le {I : Type*} (s : Finset I) (bad : I → α → Prop) :
    p.prob (fun x => ∃ i ∈ s, bad i x) ≤ ∑ i ∈ s, p.prob (bad i) := by
  classical
  unfold prob; rw [← p.mean_sum]; apply mean_mono; intro x
  split_ifs with h
  · obtain ⟨i, hi, hb⟩ := h
    simpa only [if_pos hb] using single_le_sum (s := s)
      (f := fun j => if bad j x then (1 : ℝ) else 0) (fun _ _ => by positivity) hi
  · exact sum_nonneg fun _ _ => by positivity

/-- Finite union bound, with a witness in the support of the law. The bad
predicates need **not** be independent. Different sorts of tail bounds can be mixed. -/
theorem exists_avoid {I : Type*} (s : Finset I) (bad : I → α → Prop)
    (h : ∑ i ∈ s, p.prob (bad i) < 1) :
    ∃ x, 0 < p.mass x ∧ ∀ i ∈ s, ¬ bad i x := by
  obtain ⟨x, hx, hlt⟩ := p.exists_lt_of_mean_lt _ ((p.prob_any_le s bad).trans_lt h)
  refine ⟨x, hx, fun i hi hb => ?_⟩
  simp only [if_pos (show ∃ j ∈ s, bad j x from ⟨i, hi, hb⟩), lt_self_iff_false] at hlt

/-- Two-sided Chebyshev bound. -/
theorem chebyshev (F : α → ℝ) {t : ℝ} (ht : 0 < t) :
    p.prob (fun x => t ≤ |F x - p.mean F|) ≤ p.variance F / t ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos ht)).2
  unfold prob variance; rw [← mean_mul_const]; apply mean_mono; intro x
  split_ifs with h
  · simpa using sq_le_sq₀ ht.le (abs_nonneg _) |>.2 h
  · simp [sq_nonneg]

/-- Simultaneous second-moment criterion for any finite family of real tests. -/
theorem exists_of_variance {I : Type*} (s : Finset I) (F : I → α → ℝ) (t : I → ℝ)
    (ht : ∀ i ∈ s, 0 < t i) (h : ∑ i ∈ s, p.variance (F i) / (t i) ^ 2 < 1) :
    ∃ x, 0 < p.mass x ∧ ∀ i ∈ s, |F i x - p.mean (F i)| < t i := by
  simpa only [not_le] using p.exists_avoid s (fun i x => t i ≤ |F i x - p.mean (F i)|)
    ((sum_le_sum fun i hi => p.chebyshev (F i) (ht i hi)).trans_lt h)

/-- Bridge to mathlib probability, used only for the one-coordinate Hoeffding lemma. -/
def toPMF : PMF α := PMF.ofFintype (fun x => ENNReal.ofReal (p.mass x)) (by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => p.nonneg x), p.total, ENNReal.ofReal_one])

open MeasureTheory ProbabilityTheory in
theorem integral_toPMF [MeasurableSpace α] [MeasurableSingletonClass α] (F : α → ℝ) :
    ∫ x, F x ∂p.toPMF.toMeasure = p.mean F := by
  simp [PMF.integral_eq_sum, toPMF, mean, ENNReal.toReal_ofReal, p.nonneg]

open MeasureTheory ProbabilityTheory in
theorem variance_toPMF [MeasurableSpace α] [MeasurableSingletonClass α] (F : α → ℝ) :
    ProbabilityTheory.variance F p.toPMF.toMeasure = p.variance F := by
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable, p.integral_toPMF, p.integral_toPMF]; rfl

open MeasureTheory ProbabilityTheory in
private theorem one_coordinate (F : α → ℝ) (d : ℝ) (h : ∀ x y, |F x - F y| ≤ d) :
    p.variance F ≤ d ^ 2 / 4 ∧ ∀ t : ℝ,
      p.mean (fun x => Real.exp (t * (F x - p.mean F))) ≤ Real.exp (d ^ 2 * t ^ 2 / 8) := by
  let _ : MeasurableSpace α := ⊤
  let _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  obtain ⟨x, _⟩ := p.exists_pos
  obtain ⟨m, _, hm⟩ := univ.exists_min_image F ⟨x, mem_univ x⟩
  have hd : 0 ≤ d := by simpa using h m m
  have hmeas : AEMeasurable F p.toPMF.toMeasure := Measurable.of_discrete.aemeasurable
  have hb : ∀ᵐ a ∂p.toPMF.toMeasure, F a ∈ Set.Icc (F m) (F m + d) :=
    ae_of_all _ fun a => ⟨hm a (mem_univ a), by linarith [(abs_le.mp (h a m)).2]⟩
  constructor
  · have H := variance_le_sq_of_bounded hb hmeas
    rw [p.variance_toPMF] at H; linarith
  · intro t
    have H := (hasSubgaussianMGF_of_mem_Icc hmeas hb).mgf_le t
    simp only [mgf, p.integral_toPMF, add_sub_cancel_left, NNReal.coe_pow, NNReal.coe_div,
      NNReal.coe_ofNat, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hd] at H
    convert H using 2; ring

private theorem abs_mean_sub_mean_le (F G : α → ℝ) {d : ℝ} (h : ∀ x, |F x - G x| ≤ d) :
    |p.mean F - p.mean G| ≤ d := by
  rw [← mean_sub, abs_le]
  exact ⟨(p.mean_const (-d)) ▸ p.mean_mono (fun x => (abs_le.mp (h x)).1),
    (p.mean_const d) ▸ p.mean_mono (fun x => (abs_le.mp (h x)).2)⟩

private theorem mean_sq_sub (F : α → ℝ) (a : ℝ) :
    p.mean (fun x => (F x - a) ^ 2) = p.variance F + (p.mean F - a) ^ 2 := by
  have h x : (F x - a)^2 = (F x - p.mean F)^2 +
      ((F x - p.mean F) * (2 * (p.mean F - a)) + (p.mean F - a)^2) := by ring
  simp only [h, mean_add, mean_mul_const, mean_sub, mean_const, sub_self, zero_mul,
    zero_add, variance]

private theorem mean_exp_sub (F : α → ℝ) (a t : ℝ) :
    p.mean (fun x => Real.exp (t * (F x - a))) =
      p.mean (fun x => Real.exp (t * (F x - p.mean F))) * Real.exp (t * (p.mean F - a)) := by
  rw [← mean_mul_const]; congr 1; funext x; rw [← Real.exp_add]; congr 1; ring

end Law

section Differences

variable {V : Type*} {L : V → Type*}

/-- Changing only label `v` changes the statistic by at most `c v`. -/
def BoundedDifferences (F : (∀ v, L v) → ℝ) (c : V → ℝ) : Prop :=
  ∀ v x y, (∀ j, j ≠ v → x j = y j) → |F x - F y| ≤ c v

end Differences

namespace Law

variable {V : Type*} [Fintype V] [DecidableEq V] {L : V → Type*} [∀ v, Fintype (L v)]
variable (p : ∀ v, Law (L v))

/-- The independent labeling law, with mass `∏ v, (p v).mass (x v)` at `x`. -/
def pi : Law (∀ v, L v) where
  mass x := ∏ v, (p v).mass (x v)
  nonneg x := prod_nonneg fun v _ => (p v).nonneg (x v)
  total := by rw [← Fintype.prod_sum]; simp [Law.total]

/-- Independence of single-coordinate functions, in expectation form. -/
theorem mean_prod (f : ∀ v, L v → ℝ) :
    (pi p).mean (fun x => ∏ v, f v (x v)) = ∏ v, (p v).mean (f v) := by
  simp only [mean, pi, ← prod_mul_distrib, Fintype.prod_sum]

/-- Restricting the tests to a finset of coordinates still factorizes. -/
theorem mean_prod_on (s : Finset V) (f : ∀ v, L v → ℝ) :
    (pi p).mean (fun x => ∏ v ∈ s, f v (x v)) = ∏ v ∈ s, (p v).mean (f v) := by
  have h (v : V) : (p v).mean (fun a => if v ∈ s then f v a else 1) =
      if v ∈ s then (p v).mean (f v) else 1 := by split_ifs <;> simp_all
  simpa only [h, Fintype.prod_ite_mem] using mean_prod p (fun v a => if v ∈ s then f v a else 1)

/-- Probability of a cylinder, e.g. three prescribed label palettes on distinct vertices. -/
theorem prob_box (s : Finset V) (Q : ∀ v, L v → Prop) :
    (pi p).prob (fun x => ∀ v ∈ s, Q v (x v)) = ∏ v ∈ s, (p v).prob (Q v) := by
  unfold prob; rw [← mean_prod_on]; congr 1; funext x
  by_cases h : ∀ v ∈ s, Q v (x v)
  · rw [if_pos h]; exact (prod_eq_one fun v hv => if_pos (h v hv)).symm
  · obtain ⟨v, hv, hv'⟩ := not_forall₂.mp h
    rw [if_neg h]; symm; exact prod_eq_zero hv (if_neg hv')

/-- Average the `i`th coordinate, keeping all others fixed. -/
private def resample (i : V) (F : (∀ v, L v) → ℝ) (x : ∀ v, L v) : ℝ :=
  (p i).mean fun a => F (Function.update x i a)

private theorem mean_split (i : V) (F : (∀ v, L v) → ℝ) :
    (pi p).mean F = ∑ z : (j : {j // j ≠ i}) → L j,
      (∏ j : {j // j ≠ i}, (p j).mass (z j)) * (p i).mean (fun a => F ((Equiv.piSplitAt i L).symm (a,z))) := by
  let e := Equiv.piSplitAt i L
  calc
    _ = ∑ z : L i × ((j : {j // j ≠ i}) → L j),
        (p i).mass z.1 * (∏ j : {j // j ≠ i}, (p j).mass (z.2 j)) * F (e.symm z) := by
      apply Fintype.sum_equiv e; intro x
      rw [Equiv.symm_apply_apply]; change (∏ j, (p j).mass (x j)) * F x = _
      rw [Fintype.prod_eq_mul_prod_subtype_ne (fun j => (p j).mass (x j)) i]; rfl
    _ = _ := by
      rw [Fintype.sum_prod_type_right]; apply sum_congr rfl; intro z _
      rw [mean, mul_sum]; apply sum_congr rfl; intro a _; dsimp [e]; ring

private theorem mean_resample (i : V) (F : (∀ v, L v) → ℝ) :
    (pi p).mean F = (pi p).mean (resample p i F) := by
  rw [mean_split p i F, mean_split p i (resample p i F)]
  apply sum_congr rfl; intro z _
  have hup (a b : L i) : Function.update ((Equiv.piSplitAt i L).symm (a,z)) i b =
      (Equiv.piSplitAt i L).symm (b,z) := by
    funext j; by_cases h : j = i
    · subst j; simp [Equiv.piSplitAt_symm_apply]
    · simp [Equiv.piSplitAt_symm_apply, h]
  simp only [resample, hup, mean_const]

omit [Fintype V] in
private theorem dependsOn_resample (i : V) (s : Finset V) (F : (∀ v, L v) → ℝ)
    (hF : DependsOn F (insert i s : Finset V)) : DependsOn (resample p i F) s := by
  intro x y hxy; unfold resample; congr 1; funext a
  apply hF; intro j hj; by_cases h : j = i
  · subst j; simp
  · simp only [Function.update_of_ne h]; exact hxy _ <| (mem_insert.mp hj).resolve_left h

/-- Disjoint supports give zero covariance, without requiring distinct atoms
or independence of the entire family of atom tests. -/
theorem mean_mul_of_disjoint (s t : Finset V) (F G : (∀ v, L v) → ℝ)
    (hF : DependsOn F s) (hG : DependsOn G t) (hd : Disjoint s t) :
    (pi p).mean (fun x => F x * G x) = (pi p).mean F * (pi p).mean G := by
  induction s using Finset.induction_on generalizing F with
  | empty =>
    obtain ⟨x, _⟩ := (pi p).exists_pos
    have h : F = fun _ => F x := funext fun y => hF (by simp)
    rw [h, mean_const]; simp only [mul_comm (F x), mean_mul_const]
  | @insert i s hi ih =>
    obtain ⟨hit, hst⟩ := disjoint_insert_left.mp hd
    have h (x : ∀ v, L v) (a : L i) : G (Function.update x i a) = G x :=
      hG fun j hj => Function.update_of_ne (show j ≠ i from fun he => hit (he ▸ hj)) a x
    rw [mean_resample p i (fun x => F x * G x)]
    change (pi p).mean (fun x => (p i).mean (fun a => F (Function.update x i a) * G (Function.update x i a))) = _
    simp only [h, mean_mul_const]
    exact (ih (resample p i F) (dependsOn_resample p i s F hF) hst).trans (by rw [← mean_resample])

theorem covariance_eq_zero_of_disjoint (s t : Finset V) (F G : (∀ v, L v) → ℝ)
    (hF : DependsOn F s) (hG : DependsOn G t) (hd : Disjoint s t) :
    (pi p).covariance F G = 0 := by
  rw [covariance, mean_mul_of_disjoint p s t F G hF hG hd, sub_self]

/-- Eliminate coordinates one at a time. At each step the conditional range
has length at most `c i`; its variance costs `c i ^ 2 / 4`, and its centered
MGF costs a factor `exp (c i ^ 2 * t ^ 2 / 8)`. -/
private theorem concentration_on (c : V → ℝ) (s : Finset V) (F : (∀ v, L v) → ℝ)
    (hF : DependsOn F s) (hbd : BoundedDifferences F c) :
    (pi p).variance F ≤ (∑ v ∈ s, c v ^ 2) / 4 ∧ ∀ t : ℝ,
      (pi p).mean (fun x => Real.exp (t * (F x - (pi p).mean F))) ≤
        Real.exp ((∑ v ∈ s, c v ^ 2) * t ^ 2 / 8) := by
  induction s using Finset.induction_on generalizing F with
  | empty =>
    obtain ⟨x, _⟩ := (pi p).exists_pos
    have h : F = fun _ => F x := funext fun y => hF (by simp)
    rw [h]; simp [variance]
  | @insert i s hi ih =>
    let f (x : ∀ v, L v) (a : L i) := F (Function.update x i a)
    let G := resample p i F
    have hG : BoundedDifferences G c := by
      intro v x y hxy; apply (p i).abs_mean_sub_mean_le; intro a
      apply hbd v; intro j hj; by_cases h : j = i
      · subst j; simp
      · simp only [Function.update_of_ne h]; exact hxy j hj
    obtain ⟨iv, ie⟩ := ih G (dependsOn_resample p i s F hF) hG
    have he : (pi p).mean F = (pi p).mean G := mean_resample p i F
    have H (x : ∀ v, L v) := (p i).one_coordinate (f x) (c i) (fun a b =>
      hbd i (Function.update x i a) (Function.update x i b) (fun j hj => by simp only [Function.update_of_ne hj]))
    constructor
    · calc
        _ = (pi p).mean (fun x => (p i).mean fun a => (f x a - (pi p).mean F)^2) :=
          mean_resample p i (fun y => (F y - (pi p).mean F)^2)
        _ = (pi p).mean (fun x => (p i).variance (f x) + (G x - (pi p).mean G)^2) := by
          simp only [he, mean_sq_sub]; rfl
        _ ≤ (pi p).mean (fun x => (c i)^2 / 4 + (G x - (pi p).mean G)^2) :=
          (pi p).mean_mono fun x => add_le_add (H x).1 le_rfl
        _ = c i ^ 2 / 4 + (pi p).variance G := by rw [mean_add, mean_const]; rfl
        _ ≤ _ := by rw [sum_insert hi]; linarith
    · intro t
      calc
        _ = (pi p).mean (fun x => (p i).mean fun a => Real.exp (t * (f x a - (pi p).mean F))) :=
          mean_resample p i (fun y => Real.exp (t * (F y - (pi p).mean F)))
        _ = (pi p).mean (fun x => (p i).mean (fun a => Real.exp (t * (f x a - G x))) *
            Real.exp (t * (G x - (pi p).mean G))) := by
          congr 1; funext x; rw [(p i).mean_exp_sub (f x), he]; rfl
        _ ≤ (pi p).mean (fun x => Real.exp (t * (G x - (pi p).mean G)) *
            Real.exp (c i ^ 2 * t ^ 2 / 8)) := by
          apply mean_mono; intro x; rw [mul_comm]; gcongr; exact (H x).2 t
        _ ≤ Real.exp ((∑ v ∈ s, c v ^ 2) * t ^ 2 / 8) * Real.exp (c i ^ 2 * t ^ 2 / 8) := by
          rw [mean_mul_const]; gcongr; exact ie t
        _ = _ := by rw [← Real.exp_add, sum_insert hi]; congr 1; ring

/-- Variance bound for bounded differences on a finite product. -/
theorem variance_pi_le (F : (∀ v, L v) → ℝ) (c : V → ℝ) (hc : BoundedDifferences F c) :
    (pi p).variance F ≤ (∑ v, c v ^ 2) / 4 :=
  (concentration_on p c univ F (by simpa using dependsOn_univ F) hc).1

/-- The centered MGF form of the finite bounded differences inequality (McDiarmid). -/
theorem mgf_pi_le (F : (∀ v, L v) → ℝ) (c : V → ℝ) (hc : BoundedDifferences F c) (t : ℝ) :
    (pi p).mean (fun x => Real.exp (t * (F x - (pi p).mean F))) ≤
      Real.exp ((∑ v, c v ^ 2) * t ^ 2 / 8) :=
  (concentration_on p c univ F (by simpa using dependsOn_univ F) hc).2 t

open MeasureTheory ProbabilityTheory in
/-- Mathlib `HasSubgaussianMGF` bridge; the public tail lemmas do not require
measurable-space instances. -/
theorem hasSubgaussianMGF_pi [MeasurableSpace (∀ v, L v)] [MeasurableSingletonClass (∀ v, L v)]
    (F : (∀ v, L v) → ℝ) (c : V → ℝ) (hc : BoundedDifferences F c) :
    HasSubgaussianMGF (fun x => F x - (pi p).mean F)
      ⟨(∑ v, c v ^ 2) / 4, by positivity⟩ (pi p).toPMF.toMeasure where
  integrable_exp_mul _ := .of_finite
  mgf_le t := by
    rw [mgf, integral_toPMF]
    change _ ≤ Real.exp (((∑ v, c v ^ 2) / 4) * t ^ 2 / 2)
    convert mgf_pi_le p F c hc t using 2; ring

end Law

section Atoms

variable {A V Ω : Type*}

open Classical in
/-- Sum of the weights of all passing atoms. Atoms need not be distinct tuples:
use distinct indices for different occurrences. Weights can even be signed. -/
def weightedCount (atoms : Finset A) (w : A → ℝ) (test : A → Ω → Prop) (x : Ω) : ℝ :=
  ∑ a ∈ atoms, if test a x then w a else 0

open Classical in
/-- Absolute weight incident to `v`, counting a given atom at most once at `v`. -/
def incident (atoms : Finset A) (w : A → ℝ) (support : A → Finset V) (v : V) : ℝ :=
  ∑ a ∈ atoms with v ∈ support a, |w a|

theorem incident_of_nonneg [DecidableEq V] (atoms : Finset A) (w : A → ℝ) (support : A → Finset V)
    (v : V) (hw : ∀ a ∈ atoms, 0 ≤ w a) :
    incident atoms w support v = ∑ a ∈ atoms with v ∈ support a, w a := by
  unfold incident
  apply sum_congr (by ext; simp) (fun a ha => abs_of_nonneg (hw a (mem_filter.mp ha).1))

theorem mean_weightedCount [Fintype Ω] (p : Law Ω) (atoms : Finset A) (w : A → ℝ)
    (test : A → Ω → Prop) :
    p.mean (weightedCount atoms w test) = ∑ a ∈ atoms, w a * p.prob (test a) := by
  unfold weightedCount; rw [p.mean_sum]; apply sum_congr rfl; intro a _
  rw [mul_comm, Law.prob, ← p.mean_mul_const]; congr 1; funext x; split <;> simp_all

variable {L : V → Type*} (atoms : Finset A) (w : A → ℝ) (support : A → Finset V)

/-- For a hub whose label is not tested, simply omit the hub from the support. -/
theorem weightedCount_boundedDifferences (test : A → (∀ v, L v) → Prop)
    (locality : ∀ a ∈ atoms, DependsOn (test a) (support a)) :
    BoundedDifferences (weightedCount atoms w test) (incident atoms w support) := by
  classical
  intro v x y hxy
  unfold weightedCount incident; rw [← sum_sub_distrib, sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
  by_cases hv : v ∈ support a
  · by_cases hx : test a x <;> by_cases hy : test a y <;> simp [hv, hx, hy]
  · have h : test a x = test a y := locality a ha (fun j hj => hxy j (fun he => hv (he ▸ hj)))
    simp [hv, h]

/-- Double count total incidence, then use the maximum load once. -/
theorem sum_incident_sq_le [Fintype V] {k : ℕ} {m : ℝ} (hm : 0 ≤ m)
    (size : ∀ a ∈ atoms, (support a).card ≤ k) (load : ∀ v, incident atoms w support v ≤ m) :
    (∑ v, incident atoms w support v ^ 2) ≤ k * m * ∑ a ∈ atoms, |w a| := by
  have mass : (∑ v, incident atoms w support v) = ∑ a ∈ atoms, (support a).card * |w a| := by
    simp only [incident, sum_filter]; rw [sum_comm]; apply sum_congr rfl; intro a _
    simp
  calc
    _ ≤ ∑ v, incident atoms w support v * m := by
      apply sum_le_sum; intro v _; rw [sq]; gcongr
      · exact sum_nonneg fun a _ => abs_nonneg _
      · exact load v
    _ = (∑ a ∈ atoms, (support a).card * |w a|) * m := by rw [← sum_mul, mass]
    _ ≤ (∑ a ∈ atoms, (k : ℝ) * |w a|) * m := by
      apply mul_le_mul_of_nonneg_right _ hm; apply sum_le_sum; intro a ha
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast size a ha) (abs_nonneg _)
    _ = _ := by rw [← mul_sum]; ring

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (L v)]

/-- Local weighted tests of arity `k` and maximum incident absolute mass `m`.
This is a factor of four stronger than the overlap-counting bound `k*m*W`. -/
theorem variance_weightedCount_le (p : ∀ v, Law (L v)) (test : A → (∀ v, L v) → Prop)
    (locality : ∀ a ∈ atoms, DependsOn (test a) (support a)) {k : ℕ} {m : ℝ} (hm : 0 ≤ m)
    (size : ∀ a ∈ atoms, (support a).card ≤ k) (load : ∀ v, incident atoms w support v ≤ m) :
    (Law.pi p).variance (weightedCount atoms w test) ≤ (k * m * ∑ a ∈ atoms, |w a|) / 4 :=
  (Law.variance_pi_le p _ _ (weightedCount_boundedDifferences atoms w support test locality)).trans
    (by gcongr; exact sum_incident_sq_le atoms w support hm size load)

/-- In particular the requested `3*m*W` bound with ordinary nonnegative weights. -/
theorem variance_triples_le (p : ∀ v, Law (L v)) (test : A → (∀ v, L v) → Prop)
    (hw : ∀ a ∈ atoms, 0 ≤ w a) (locality : ∀ a ∈ atoms, DependsOn (test a) (support a))
    {m : ℝ} (hm : 0 ≤ m) (size : ∀ a ∈ atoms, (support a).card ≤ 3)
    (load : ∀ v, incident atoms w support v ≤ m) :
    (Law.pi p).variance (weightedCount atoms w test) ≤ 3 * m * ∑ a ∈ atoms, w a := by
  have h := variance_weightedCount_le atoms w support p test locality hm size load
  rw [sum_congr rfl (fun a ha => abs_of_nonneg (hw a ha))] at h
  push_cast at h; linarith [mul_nonneg hm (sum_nonneg hw)]

/-- Joint success for a (possibly heterogeneous) family of weighted tuple classes.
No independence between different atoms or between tests is required. -/
theorem exists_weightedCounts {I : Type*} {Atom : I → Type*} (p : ∀ v, Law (L v)) (s : Finset I)
    (atoms : (i : I) → Finset (Atom i)) (w : ∀ i, Atom i → ℝ)
    (support : ∀ i, Atom i → Finset V) (test : ∀ i, Atom i → (∀ v, L v) → Prop)
    (k : I → ℕ) (m t : I → ℝ) (ht : ∀ i ∈ s, 0 < t i) (hm : ∀ i ∈ s, 0 ≤ m i)
    (hloc : ∀ i ∈ s, ∀ a ∈ atoms i, DependsOn (test i a) (support i a))
    (hsize : ∀ i ∈ s, ∀ a ∈ atoms i, (support i a).card ≤ k i)
    (hload : ∀ i ∈ s, ∀ v, incident (atoms i) (w i) (support i) v ≤ m i)
    (budget : ∑ i ∈ s, ((k i * m i * ∑ a ∈ atoms i, |w i a|) / 4) / (t i)^2 < 1) :
    ∃ x, 0 < (Law.pi p).mass x ∧ ∀ i ∈ s,
      |weightedCount (atoms i) (w i) (test i) x - (Law.pi p).mean (weightedCount (atoms i) (w i) (test i))| < t i := by
  apply (Law.pi p).exists_of_variance s _ t ht
  refine lt_of_le_of_lt (sum_le_sum fun i hi => ?_) budget
  exact div_le_div_of_nonneg_right (variance_weightedCount_le _ _ _ p _ (hloc i hi)
    (hm i hi) (hsize i hi) (hload i hi)) (sq_nonneg _)

end Atoms

namespace Law

variable {Ω : Type*} [Fintype Ω]

theorem prob_or_le (p : Law Ω) (B C : Ω → Prop) :
    p.prob (fun x => B x ∨ C x) ≤ p.prob B + p.prob C := by
  unfold prob; rw [← mean_add]; apply mean_mono; intro x
  by_cases hb : B x <;> by_cases hc : C x <;> simp [hb, hc]

/-- Finite Chernoff argument. Use a *budget* `D` for the sum of squared
ranges so that a coarse upper bound can be inserted before optimizing. -/
private theorem tail_of_mgf (p : Law Ω) (X : Ω → ℝ) {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (h : ∀ t : ℝ, p.mean (fun x => Real.exp (t * X x)) ≤ Real.exp (D * t ^ 2 / 8)) :
    p.prob (fun x => ε ≤ X x) ≤ Real.exp (-2 * ε ^ 2 / D) := by
  let t := 4 * ε / D
  have ht : 0 ≤ t := div_nonneg (by positivity) hD
  calc
    _ ≤ p.mean (fun x => Real.exp (t * (X x - ε))) := by
      apply mean_mono; intro x; by_cases hx : ε ≤ X x
      · simpa only [if_pos hx] using Real.one_le_exp (mul_nonneg ht (sub_nonneg.mpr hx))
      · simpa only [if_neg hx] using (Real.exp_pos (t * (X x - ε))).le
    _ = p.mean (fun x => Real.exp (t * X x)) * Real.exp (-(t * ε)) := by
      rw [← mean_mul_const]; congr 1; funext x; rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (D * t^2 / 8) * Real.exp (-(t * ε)) := by gcongr; exact h t
    _ = _ := by
      rw [← Real.exp_add]; congr 1; dsimp [t]; by_cases hz : D = 0
      · simp [hz]
      · field_simp; ring

variable {V : Type*} [Fintype V] [DecidableEq V] {L : V → Type*} [∀ v, Fintype (L v)]
variable (p : ∀ v, Law (L v)) (F : (∀ v, L v) → ℝ) (c : V → ℝ)

private theorem mgf_of_budget (hc : BoundedDifferences F c) {D : ℝ} (hD : (∑ v, c v ^ 2) ≤ D) (t : ℝ) :
    (pi p).mean (fun x => Real.exp (t * (F x - (pi p).mean F))) ≤ Real.exp (D * t ^ 2 / 8) :=
  (mgf_pi_le p F c hc t).trans (by gcongr)

/-- One-sided finite bounded differences, upper tail. At `D = 0` the displayed
exponential is `1` (Lean's division by zero); the statistic is then constant. -/
theorem upperTail_pi_le (hc : BoundedDifferences F c) {D ε : ℝ} (hD : (∑ v, c v ^ 2) ≤ D) (hε : 0 ≤ ε) :
    (pi p).prob (fun x => ε ≤ F x - (pi p).mean F) ≤ Real.exp (-2 * ε ^ 2 / D) :=
  tail_of_mgf _ _ ((sum_nonneg fun _ _ => sq_nonneg _).trans hD) hε (mgf_of_budget p F c hc hD)

/-- One-sided finite bounded differences, lower tail. -/
theorem lowerTail_pi_le (hc : BoundedDifferences F c) {D ε : ℝ} (hD : (∑ v, c v ^ 2) ≤ D) (hε : 0 ≤ ε) :
    (pi p).prob (fun x => ε ≤ (pi p).mean F - F x) ≤ Real.exp (-2 * ε ^ 2 / D) := by
  apply tail_of_mgf _ _ ((sum_nonneg fun _ _ => sq_nonneg _).trans hD) hε
  intro t; simpa only [neg_mul, ← mul_neg, neg_sub, neg_sq] using mgf_of_budget p F c hc hD (-t)

/-- Two-sided **McDiarmid inequality** for arbitrary finite independent label tables. -/
theorem mcDiarmid (hc : BoundedDifferences F c) {D ε : ℝ} (hD : (∑ v, c v ^ 2) ≤ D) (hε : 0 ≤ ε) :
    (pi p).prob (fun x => ε ≤ |F x - (pi p).mean F|) ≤ 2 * Real.exp (-2 * ε ^ 2 / D) := by
  simp only [le_abs, neg_sub, two_mul]
  exact ((pi p).prob_or_le _ _).trans
    (add_le_add (upperTail_pi_le p F c hc hD hε) (lowerTail_pi_le p F c hc hD hε))

/-- Choose labels meeting *all* the tolerances when the sum of the exponential
failure bounds is below one. The `F i` may use the same labels. -/
theorem exists_of_boundedDifferences {I : Type*} (s : Finset I) (F : I → (∀ v, L v) → ℝ)
    (c : I → V → ℝ) (D t : I → ℝ) (hc : ∀ i ∈ s, BoundedDifferences (F i) (c i))
    (hD : ∀ i ∈ s, (∑ v, c i v ^ 2) ≤ D i) (ht : ∀ i ∈ s, 0 ≤ t i)
    (budget : ∑ i ∈ s, 2 * Real.exp (-2 * t i ^ 2 / D i) < 1) :
    ∃ x, 0 < (pi p).mass x ∧ ∀ i ∈ s, |F i x - (pi p).mean (F i)| < t i := by
  simpa only [not_le] using (pi p).exists_avoid s (fun i x => t i ≤ |F i x - (pi p).mean (F i)|)
    ((sum_le_sum fun i hi => mcDiarmid p (F i) (c i) (hc i hi) (hD i hi) (ht i hi)).trans_lt budget)

end Law

section ExponentialCounts

variable {A V : Type*} [Fintype V] [DecidableEq V] {L : V → Type*} [∀ v, Fintype (L v)]
variable (p : ∀ v, Law (L v))

/-- Exponential tail for weighted tuple counts. In a smoothed triple class one
can take `k = 3`, `m = W/b`: a deviation of `δ W` costs `2 exp (-2 δ² b/3)`. -/
theorem weightedCount_tail (atoms : Finset A) (w : A → ℝ) (support : A → Finset V)
    (test : A → (∀ v, L v) → Prop) (locality : ∀ a ∈ atoms, DependsOn (test a) (support a))
    {k : ℕ} {m ε : ℝ} (hm : 0 ≤ m) (size : ∀ a ∈ atoms, (support a).card ≤ k)
    (load : ∀ v, incident atoms w support v ≤ m) (hε : 0 ≤ ε) :
    (Law.pi p).prob (fun x => ε ≤ |weightedCount atoms w test x - (Law.pi p).mean (weightedCount atoms w test)|) ≤
      2 * Real.exp (-2 * ε ^ 2 / (k * m * ∑ a ∈ atoms, |w a|)) :=
  Law.mcDiarmid p _ _ (weightedCount_boundedDifferences atoms w support test locality)
    (sum_incident_sq_le atoms w support hm size load) hε

/-- Exact mean of an inventory specified by one palette
condition per vertex in each atom's support. Empty supports have probability one. -/
theorem mean_weightedBoxes (atoms : Finset A) (w : A → ℝ) (support : A → Finset V)
    (Q : A → ∀ v, L v → Prop) :
    (Law.pi p).mean (weightedCount atoms w (fun a x => ∀ v ∈ support a, Q a v (x v))) =
      ∑ a ∈ atoms, w a * ∏ v ∈ support a, (p v).prob (Q a v) := by
  rw [mean_weightedCount]; simp only [Law.prob_box]

open Classical in
/-- Cardinality of the part of `s` in a given (possibly vertex-dependent) palette. -/
def paletteCount (s : Finset V) (Q : ∀ v, L v → Prop) (x : ∀ v, L v) : ℕ :=
  (s.filter fun v => Q v (x v)).card

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (L v)] in
private theorem palette_as_count (s : Finset V) (Q : ∀ v, L v → Prop) :
    (fun x => (paletteCount s Q x : ℝ)) = weightedCount s (fun _ => 1) (fun v x => Q v (x v)) := by
  funext x; simp [paletteCount, weightedCount, sum_boole]

theorem mean_paletteCount (s : Finset V) (Q : ∀ v, L v → Prop) :
    (Law.pi p).mean (fun x => (paletteCount s Q x : ℝ)) = ∑ v ∈ s, (p v).prob (Q v) := by
  rw [palette_as_count, mean_weightedCount]; apply sum_congr rfl; intro v _
  simpa using Law.prob_box p {v} Q

omit [Fintype V] [∀ v, Fintype (L v)] in
/-- A list count changes by at most one at any listed vertex and is unchanged elsewhere. -/
theorem palette_boundedDifferences (s : Finset V) (Q : ∀ v, L v → Prop) :
    BoundedDifferences (fun x => (paletteCount s Q x : ℝ)) (fun v => if v ∈ s then 1 else 0) := by
  rw [palette_as_count]
  have h := weightedCount_boundedDifferences s (fun _ => 1) (fun v => {v}) (fun v x => Q v (x v))
    (fun v _ x y h => congrArg (Q v) (h v (mem_singleton_self v)))
  intro v x y hxy
  by_cases hv : v ∈ s <;> simpa [incident, filter_eq, hv] using h v x y hxy

/-- Router/predecessor-list lower tail. For palette probability `q` at each of
`d` listed vertices, falling to `qd/2` costs at most `exp (-q² d/2)`. -/
theorem palette_lowerTail (s : Finset V) (Q : ∀ v, L v → Prop) {ε : ℝ} (hε : 0 ≤ ε) :
    (Law.pi p).prob (fun x => ε ≤ (∑ v ∈ s, (p v).prob (Q v)) - paletteCount s Q x) ≤
      Real.exp (-2 * ε ^ 2 / s.card) := by
  have hD : (∑ v : V, (if v ∈ s then (1 : ℝ) else 0)^2) ≤ s.card := by simp [ite_pow]
  simpa only [mean_paletteCount] using Law.lowerTail_pi_le p _ _ (palette_boundedDifferences s Q) hD hε

/-- Choose one labeling good for every list and palette. Index `I` by e.g.
`(root, position, palette)`; the lists may overlap arbitrarily. -/
theorem exists_paletteCounts {I : Type*} (tests : Finset I) (list : I → Finset V)
    (Q : I → ∀ v, L v → Prop) (ε : I → ℝ) (hε : ∀ i ∈ tests, 0 ≤ ε i)
    (budget : ∑ i ∈ tests, Real.exp (-2 * ε i ^ 2 / (list i).card) < 1) :
    ∃ x, 0 < (Law.pi p).mass x ∧ ∀ i ∈ tests,
      (∑ v ∈ list i, (p v).prob (Q i v)) - ε i < paletteCount (list i) (Q i) x := by
  obtain ⟨x, hx, H⟩ := (Law.pi p).exists_avoid tests _
    ((sum_le_sum fun i hi => palette_lowerTail p (list i) (Q i) (hε i hi)).trans_lt budget)
  refine ⟨x, hx, fun i hi => ?_⟩
  have h := lt_of_not_ge (H i hi); linarith

/-- A legible union criterion for many large lists: `#tests * exp (-q²*d/2) < 1`
suffices to retain more than a `q/2` fraction in *each* list of size at least `d`.
Only lower bounds on the single-vertex palette probabilities are needed. -/
theorem exists_palette_fraction {I : Type*} (tests : Finset I) (list : I → Finset V)
    (Q : I → ∀ v, L v → Prop) {q : ℝ} (hq : 0 ≤ q)
    (rates : ∀ i ∈ tests, ∀ v ∈ list i, q ≤ (p v).prob (Q i v))
    (d : ℕ) (large : ∀ i ∈ tests, d ≤ (list i).card)
    (budget : tests.card * Real.exp (-(q ^ 2) * d / 2) < 1) :
    ∃ x, 0 < (Law.pi p).mass x ∧ ∀ i ∈ tests,
      q * (list i).card / 2 < paletteCount (list i) (Q i) x := by
  have cancel (n : ℝ) : -2 * (q * n / 2) ^ 2 / n = -(q ^ 2) * n / 2 := by
    by_cases hn : n = 0
    · simp [hn]
    · field_simp
  obtain ⟨x, hx, H⟩ := exists_paletteCounts p tests list Q (fun i => q * (list i).card / 2)
    (fun i _ => by positivity) (by
      simp only [cancel]; apply lt_of_le_of_lt _ budget
      calc
        _ ≤ ∑ _i ∈ tests, Real.exp (-(q ^ 2) * d / 2) := by
          apply sum_le_sum; intro i hi; apply Real.exp_le_exp.mpr
          have hd : (d : ℝ) ≤ (list i).card := by exact_mod_cast large i hi
          linarith [mul_le_mul_of_nonneg_left hd (sq_nonneg q)]
        _ = _ := by simp)
  refine ⟨x, hx, fun i hi => ?_⟩
  have hr := sum_le_sum (s := list i) (rates i hi)
  simp only [sum_const, nsmul_eq_mul] at hr
  linarith [H i hi]

end ExponentialCounts

namespace Examples

variable {V A I : Type*} [Fintype V] [DecidableEq V]

/-- The five core colors of the application: `0` is active, the four others
are equiprobable. For example, take `a = 1/10^8 : ℚ` and use colors `2,4` as palettes. -/
def coreLaw (a : ℚ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) : Law (Fin 5) :=
  Law.ofRat (fun j => if j = 0 then a else (1-a)/4)
    (fun _ => by split_ifs <;> linarith) (by norm_num [Fin.sum_univ_succ]; ring)

/-- Checked biased-label instantiation of the router bound. A test is any
(root, position, requested color); two tests may use identical predecessor sets. -/
theorem corePalette_lists (a : ℚ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (tests : Finset I) (list : I → Finset V) (color : I → Fin 5)
    (hcolor : ∀ i ∈ tests, color i ≠ 0) (d : ℕ) (large : ∀ i ∈ tests, d ≤ (list i).card)
    (budget : tests.card * Real.exp (-(((1 - (a : ℝ))/4)^2) * d / 2) < 1) :
    ∃ x : V → Fin 5, ∀ i ∈ tests, ((1 - (a : ℝ))/4) * (list i).card / 2 <
      (((list i).filter (fun v => x v = color i)).card : ℝ) := by
  have ha : (a : ℝ) ≤ 1 := by exact_mod_cast ha₁
  obtain ⟨x, _, hx⟩ := exists_palette_fraction (fun _ : V => coreLaw a ha₀ ha₁) tests list
    (fun i _ y => y = color i) (q := (1 - (a : ℝ))/4) (by positivity)
    (fun i hi _ _ => by simp [coreLaw, Law.ofRat, hcolor i hi]) d large budget
  refine ⟨x, fun i hi => ?_⟩
  simpa [paletteCount] using hx i hi

/-- Checked weighted indirect-triple instantiation: left and right pass with
probability `q`, the center with probability `1/2`. Distinctness is needed for
the explicit mean `q² W / 2`, *not* for the local concentration estimate. -/
theorem indirectTriple_tail {L : V → Type*} [∀ v, Fintype (L v)]
    (p : ∀ v, Law (L v)) (atoms : Finset A) (w : A → ℝ) (hw : ∀ a ∈ atoms, 0 ≤ w a)
    (left center right : A → V) (Q : A → ∀ v, L v → Prop)
    (distinct : ∀ a ∈ atoms, left a ≠ center a ∧ left a ≠ right a ∧ center a ≠ right a)
    (q : ℝ) (rates : ∀ a ∈ atoms,
      (p (left a)).prob (Q a (left a)) = q ∧ (p (center a)).prob (Q a (center a)) = 1/2 ∧
      (p (right a)).prob (Q a (right a)) = q)
    {m ε : ℝ} (hm : 0 ≤ m)
    (load : ∀ v, incident atoms w (fun a => {left a, center a, right a}) v ≤ m) (hε : 0 ≤ ε) :
    (Law.pi p).prob (fun x => ε ≤ |weightedCount atoms w
      (fun a y => ∀ v ∈ ({left a, center a, right a} : Finset V), Q a v (y v)) x -
      (q^2 / 2) * ∑ a ∈ atoms, w a|) ≤ 2 * Real.exp (-2 * ε^2 / (3 * m * ∑ a ∈ atoms, w a)) := by
  let s (a : A) : Finset V := {left a, center a, right a}
  let B (a : A) (x : ∀ v, L v) := ∀ v ∈ s a, Q a v (x v)
  have hmean : (Law.pi p).mean (weightedCount atoms w B) = (q^2 / 2) * ∑ a ∈ atoms, w a := by
    rw [mean_weightedBoxes p atoms w s Q, mul_sum]; apply sum_congr rfl; intro a ha
    obtain ⟨h₁,h₂,h₃⟩ := distinct a ha
    obtain ⟨r₁,r₂,r₃⟩ := rates a ha
    simp [s, h₁, h₂, h₃, r₁, r₂, r₃]; ring
  have hloc (a : A) : DependsOn (B a) (s a) := by
    intro x y hxy; apply propext
    exact ⟨fun h v hv => hxy v hv ▸ h v hv, fun h v hv => (hxy v hv).symm ▸ h v hv⟩
  have H := weightedCount_tail p atoms w s B (fun a _ => hloc a) hm (fun _ _ => card_le_three) load hε
  rw [hmean, sum_congr rfl (fun a ha => abs_of_nonneg (hw a ha))] at H
  exact_mod_cast H

end Examples

end EG184.Label184
