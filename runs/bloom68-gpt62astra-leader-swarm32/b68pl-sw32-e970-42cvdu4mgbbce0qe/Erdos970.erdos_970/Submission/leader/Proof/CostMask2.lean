import Submission.Proof.Sample2

/-! Unequal-rate Bernoulli thinning for cost-binned finite sieves. A single random mask detects
either a persistently high or a persistently low bin histogram, even after simultaneously
requiring bounds on its harmonic masses and its total signature cost. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Finset
open Erdos970.SparseMask (hit poly)
namespace Erdos970.CostMask
variable {ι : Type*} [DecidableEq ι]

def wt (h : ι → ℝ) (S : Finset ι) : ℝ := ∏ p∈S, h p

def law (P : Finset ι) (h : ι→ℝ) (S : Finset ι) : ℝ :=
  wt h S * wt (fun p ↦ 1-h p) (P\S)

def avg (P : Finset ι) (h : ι→ℝ) (f : Finset ι→ℝ) : ℝ :=
  ∑ S∈P.powerset, law P h S * f S

open scoped Classical in
noncomputable def pr (P : Finset ι) (h : ι→ℝ) (E : Finset ι→Prop) :=
  avg P h (fun S ↦ if E S then 1 else 0)

lemma cylinder (P d : Finset ι) (h : ι→ℝ) (hd : d⊆P) :
    avg P h (hit d) = wt h d := by
  classical
  let u (i : ι) : ℝ := if i∈d then 0 else 1-h i
  calc
    avg P h (hit d) = ∑ S∈P.powerset, (∏ i∈S, h i) * ∏ i∈P\S, u i := by
      refine sum_congr rfl fun S _ ↦ ?_
      by_cases hs : d ⊆ S
      · rw [show hit d S = 1 by simp [hit,hs],mul_one]
        unfold law wt; congr 1; apply prod_congr rfl; intro i hi
        exact (if_neg fun hh ↦ (mem_sdiff.mp hi).2 (hs hh)).symm
      · obtain ⟨i,hi,hni⟩ := Finset.not_subset.mp hs
        have hz : ∏ j∈P\S,u j = 0 := prod_eq_zero (mem_sdiff.mpr ⟨hd hi,hni⟩) (if_pos hi)
        simp [hit,hs,hz]
    _ = ∏ i∈P,(h i + u i) := (prod_add h u P).symm
    _ = ∏ i∈P, if i∈d then h i else 1 := by
      refine prod_congr rfl fun i _ ↦ ?_; by_cases hi : i∈d <;> simp [u,hi]
    _ = _ := by rw [prod_ite_mem P d h,inter_eq_right.mpr hd]; rfl

lemma avg_const (P : Finset ι) (h : ι→ℝ) (c : ℝ) : avg P h (fun _ ↦ c) = c := by
  have he : (∑ S∈P.powerset, law P h S) = 1 := by simpa [avg,hit,wt] using cylinder P ∅ h (empty_subset _)
  simp [avg,←sum_mul,he]

lemma avg_add (P : Finset ι) (h : ι→ℝ) (f g : Finset ι→ℝ) :
    avg P h (fun S ↦ f S + g S) = avg P h f + avg P h g := by simp [avg,mul_add,sum_add_distrib]

lemma avg_sub (P : Finset ι) (h : ι→ℝ) (f g : Finset ι→ℝ) :
    avg P h (fun S ↦ f S - g S) = avg P h f - avg P h g := by simp [avg,mul_sub,sum_sub_distrib]

lemma avg_times (P : Finset ι) (h : ι→ℝ) (c : ℝ) (f : Finset ι→ℝ) :
    avg P h (fun S ↦ c*f S) = c*avg P h f := by
  simp only [avg,mul_sum]; apply sum_congr rfl; intros; ring

lemma avg_sum {κ : Type*} (P : Finset ι) (h : ι→ℝ) (K : Finset κ) (f : κ→Finset ι→ℝ) :
    avg P h (fun S ↦ ∑ k∈K, f k S) = ∑ k∈K, avg P h (f k) := by
  simp only [avg,mul_sum]; rw [sum_comm]

lemma avg_mono (P : Finset ι) (h : ι→ℝ) (h0 : ∀ p∈P, 0≤h p) (h1 : ∀ p∈P, h p≤1)
    {f g : Finset ι→ℝ} (hfg : ∀ S⊆P, f S≤g S) : avg P h f≤avg P h g := by
  apply sum_le_sum; intro S hS
  apply mul_le_mul_of_nonneg_left (hfg S (mem_powerset.mp hS))
  exact mul_nonneg (prod_nonneg fun i hi ↦ h0 i (mem_powerset.mp hS hi))
    (prod_nonneg fun i hi ↦ sub_nonneg.mpr (h1 i (mem_sdiff.mp hi).1))

/-- Exact histogram mean. Each term consists of a fully sampled, squarefree fixed tuple
of primes; different tuples may overlap with arbitrary multiplicities. -/
theorem poly_mean (P : Finset ι) (h : ι→ℝ) (E : Finset (Finset ι)) (a : Finset ι→ℝ)
    (hE : ∀ d∈E, d⊆P) : avg P h (poly E a) = ∑ d∈E, a d*wt h d := by
  unfold poly; rw [avg_sum]; exact sum_congr rfl fun d hd ↦ (avg_times P h (a d) (hit d)).trans
    (by rw [cylinder P d h (hE d hd)])

/-- Weights may vary by bin, but every tuple in the tested histogram has the same count in
each bin and consequently the same retention probability `g`. -/
theorem histogram (P : Finset ι) (h : ι→ℝ) (E : Finset (Finset ι)) (a : Finset ι→ℝ)
    (hE : ∀ d∈E, d⊆P) {g : ℝ} (hg : ∀ d∈E, wt h d=g) :
    avg P h (poly E a) = g*(∑ d∈E,a d) := by
  rw [poly_mean P h E a hE, mul_sum]; exact sum_congr rfl fun d hd ↦ by rw [hg d hd,mul_comm]

/-- Exact moment generating function for a linear cost in an inhomogeneous thinning. -/
lemma mgf (P : Finset ι) (h f : ι→ℝ) (t : ℝ) :
    avg P h (fun S ↦ Real.exp (t*∑ p∈S,f p)) = ∏ p∈P, (h p * Real.exp (t*f p) + (1-h p)) := by
  rw [prod_add]; apply sum_congr rfl; intro S _
  dsimp only; rw [mul_sum,Real.exp_sum,prod_mul_distrib]; unfold law wt; ring

lemma centered_mgf (P : Finset ι) (h f : ι→ℝ) (h0 : ∀p∈P, 0≤h p) (h1 : ∀p∈P,h p≤1)
    (t : ℝ) (ht : ∀p∈P, |t*f p|≤1) :
    avg P h (fun S ↦ Real.exp (t*((∑ p∈S,f p) - ∑ p∈P,h p*f p))) ≤
      Real.exp (t^2*∑ p∈P, h p*(f p)^2) := by
  let m := ∑ p∈P,h p*f p
  have hx (p : ι) (hp : p∈P) : Real.exp (t*f p) ≤ 1 + t*f p + (t*f p)^2 := by
    have hb := Real.norm_exp_sub_one_sub_id_le (by simpa using ht p hp : ‖t*f p‖≤1)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,sq_abs] at hb
    linarith [(abs_le.mp hb).2]
  have hcalc : ∏ p∈P,(h p*Real.exp (t*f p) + (1-h p)) ≤
      Real.exp (t*m + t^2 * ∑ p∈P,h p*(f p)^2) := by
    calc
      _ ≤ ∏ p∈P, Real.exp (h p*(t*f p+(t*f p)^2)) := by
        apply prod_le_prod (fun p hp ↦ add_nonneg (mul_nonneg (h0 p hp) (Real.exp_nonneg _)) (sub_nonneg.mpr (h1 p hp)))
        intro p hp
        apply le_trans _ (Real.add_one_le_exp _)
        have := mul_le_mul_of_nonneg_left (hx p hp) (h0 p hp); linarith
      _ = _ := by rw [←Real.exp_sum]; dsimp [m]; congr 1; simp only [mul_sum,←sum_add_distrib]; exact sum_congr rfl fun p _ ↦ by ring
  have he (S : Finset ι) : Real.exp (t*((∑ p∈S, f p)-m)) = Real.exp (-t*m)*Real.exp (t*∑ p∈S,f p) := by
    rw [←Real.exp_add]; congr 1; ring
  change avg P h (fun S ↦ Real.exp (t*((∑ p∈S,f p)-m))) ≤ _
  simp_rw [he]; rw [avg_times,mgf]
  exact (mul_le_mul_of_nonneg_left hcalc (Real.exp_nonneg _)).trans_eq <| by rw [←Real.exp_add]; congr 1; ring

omit [DecidableEq ι] in
/-- Exact retention factor for cost-bin patterns, allowing repeated bins. -/
lemma wt_pattern {κ : Type*} [DecidableEq κ] (d : Finset ι) (K : Finset κ)
    (rank : ι→κ) (H : κ→ℝ) (m : κ→ℕ) (hb : ∀p∈d, rank p∈K)
    (hm : ∀ k∈K,(d.filter (fun p ↦ rank p=k)).card = m k) :
    wt (fun p ↦ H (rank p)) d = ∏ k∈K,(H k)^(m k) := by
  unfold wt; rw [←prod_fiberwise_of_maps_to' hb H]
  refine prod_congr rfl fun k hk ↦ ?_; rw [prod_const,hm k hk]

lemma tail (P : Finset ι) (h f : ι→ℝ) (h0 : ∀p∈P, 0≤h p) (h1 : ∀p∈P, h p≤1)
    (t u : ℝ) (ht0 : 0≤t) (ht : ∀p∈P, |t*f p|≤1) :
    Real.exp (t*u) * pr P h (fun S ↦ u≤|(∑ p∈S,f p)-∑ p∈P,h p*f p|) ≤
      2*Real.exp (t^2*∑ p∈P,h p*(f p)^2) := by
  classical
  let X (S : Finset ι) := (∑ p∈S,f p)-∑ p∈P,h p*f p
  unfold pr
  rw [←avg_times]
  calc
    _ ≤ avg P h (fun S ↦ Real.exp (t*X S) + Real.exp ((-t)*X S)) := by
      apply avg_mono P h h0 h1; intro S _; split_ifs with hu
      · rw [mul_one]; change u ≤ |X S| at hu
        have hl := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu ht0)
        by_cases hX : 0≤X S
        · rw [abs_of_nonneg hX] at hl; linarith [Real.exp_pos ((-t)*X S)]
        · rw [abs_of_neg (lt_of_not_ge hX),mul_neg,←neg_mul] at hl; linarith [Real.exp_pos (t*X S)]
      · rw [mul_zero]; positivity
    _ ≤ _ := by
      rw [avg_add]; have hu := centered_mgf P h f h0 h1 t ht
      have hl := centered_mgf P h f h0 h1 (-t) (fun p hp ↦ by simpa using ht p hp)
      rw [neg_sq] at hl; dsimp [X]; linarith

/-- Bernstein bound with an arbitrary baseline `M` at least the mean. This is uniform even
when the bin being sampled is empty or incompletely filled. -/
theorem affordable_cost (P : Finset ι) (h f : ι→ℝ) (h0 : ∀p∈P,0≤h p) (h1 : ∀p∈P,h p≤1)
    {ε c M : ℝ} (he0 : 0≤ε) (he1 : ε≤1) (hc : 0<c) (hf0 : ∀p∈P,0≤f p) (hf1 : ∀p∈P,f p≤c)
    (hm : ∑p∈P,h p*f p ≤ M) :
    pr P h (fun S ↦ ε*M ≤ |(∑p∈S,f p)-∑p∈P,h p*f p|) ≤ 2*Real.exp (-(ε^2)*M/(4*c)) := by
  let V := ∑p∈P,h p*(f p)^2
  let t := ε/(2*c)
  have ht : 0≤t := div_nonneg he0 (by positivity)
  have hp (p : ι) (hpp : p∈P) : |t*f p|≤1 := by
    rw [abs_of_nonneg (mul_nonneg ht (hf0 p hpp))]
    apply (mul_le_mul_of_nonneg_left (hf1 p hpp) ht).trans
    dsimp [t]; rw [div_mul_eq_mul_div]; apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right he1 hc.le]
  have hV : V ≤ c*M := by
    calc
      V ≤ ∑p∈P,c*(h p*f p) := sum_le_sum fun p hpp ↦ by
        rw [sq]; nlinarith [mul_nonneg (h0 p hpp) (mul_nonneg (hf0 p hpp) (sub_nonneg.mpr (hf1 p hpp)))]
      _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left hm hc.le
  have hu := tail P h f h0 h1 t (ε*M) ht hp
  calc
    _ ≤ 2*Real.exp (t^2*V)/Real.exp (t*(ε*M)) := by
      apply (le_div_iff₀ (Real.exp_pos _)).mpr; rw [mul_comm _ (Real.exp (t*(ε*M)))]; exact hu
    _ ≤ _ := by
      rw [mul_div_assoc,←Real.exp_sub]; apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      calc t^2*V-t*(ε*M) ≤ t^2*(c*M)-t*(ε*M) := sub_le_sub_right (mul_le_mul_of_nonneg_left hV (sq_nonneg _)) _
           _ = _ := by dsimp [t]; field_simp; ring

/-- Weighted union bound: detection survives imposing a simultaneous list of requirements on
one mask, paying only their individual tail probabilities. -/
theorem gate {κ : Type*} (P : Finset ι) (h : ι→ℝ) (h0 : ∀p∈P,0≤h p) (h1 : ∀p∈P,h p≤1)
    (E : Finset ι→Prop) (K : Finset κ) (B : κ→Finset ι→Prop) :
    pr P h E ≤ pr P h (fun S ↦ E S ∧ ∀ k∈K, ¬B k S) + ∑ k∈K,pr P h (B k) := by
  classical
  unfold pr; rw [←avg_sum,←avg_add]; apply avg_mono P h h0 h1; intro S _
  have hB0 (k : κ) (_ : k∈K) : (0:ℝ) ≤ if B k S then 1 else 0 := by split <;> norm_num
  by_cases he : E S
  · by_cases hnone : ∀ k∈K, ¬B k S
    · rw [if_pos he,if_pos ⟨he,hnone⟩]; linarith [sum_nonneg hB0]
    · obtain ⟨k,hk,hb⟩ : ∃ k∈K,B k S := by simpa using hnone
      have hl := single_le_sum hB0 hk; simp only [hb,if_true] at hl
      rw [if_pos he,if_neg (fun h ↦ hnone h.2),zero_add]; exact hl
  · simp only [he,false_and,if_false,zero_add]; exact sum_nonneg hB0

lemma high_test (P : Finset ι) (h : ι→ℝ) (f : Finset ι→ℝ) (h0 : ∀p∈P,0≤h p) (h1 : ∀p∈P,h p≤1)
    {a g F : ℝ} (ha : 0≤a) (hF : 0<F) (hmean : g*F ≤ avg P h f) (hcap : ∀S⊆P,f S≤F) :
    g-a ≤ pr P h (fun S ↦ a*F ≤ f S) := by
  classical
  have hcmp : avg P h f ≤ a*F+ F*pr P h (fun S ↦ a*F ≤ f S) := by
    calc
      _ ≤ avg P h (fun S ↦ a*F + F*(if a*F ≤ f S then 1 else 0)) := by
        refine avg_mono P h h0 h1 fun S hS ↦ ?_
        split_ifs with hfa
        · linarith [hcap S hS,mul_nonneg ha hF.le]
        · linarith [lt_of_not_ge hfa]
      _ = _ := by rw [avg_add,avg_const,avg_times]; rfl
  nlinarith

lemma low_test (P : Finset ι) (h : ι→ℝ) (f : Finset ι→ℝ) (h0 : ∀p∈P,0≤h p) (h1 : ∀p∈P,h p≤1)
    {T : ℝ} (hf : ∀S⊆P,0≤f S) :
    T*(1-pr P h (fun S ↦ f S ≤ T)) ≤ avg P h f := by
  classical
  calc
    _ = avg P h (fun S ↦ T*((1:ℝ)-(if f S≤T then 1 else 0))) := by rw [avg_times,avg_sub,avg_const]; rfl
    _ ≤ _ := by
      refine avg_mono P h h0 h1 fun S hS ↦ ?_; split_ifs with hft
      · simp only [sub_self,mul_zero]; exact hf S hS
      · simp only [sub_zero,mul_one]; exact (lt_of_not_ge hft).le

lemma poly_range (E : Finset (Finset ι)) (a : Finset ι→ℝ) (ha : ∀d∈E,0≤a d) (S : Finset ι) :
    0≤poly E a S ∧ poly E a S≤∑ d∈E,a d := by
  unfold poly hit
  exact ⟨sum_nonneg (fun d hd ↦ by split_ifs <;> simp [ha d hd]),
    sum_le_sum (fun d hd ↦ by split_ifs <;> simp [ha d hd])⟩

lemma high_histogram (P : Finset ι) (h : ι→ℝ) (E : Finset (Finset ι)) (a : Finset ι→ℝ)
    (hE : ∀d∈E,d⊆P) (h0 : ∀p∈P,0≤h p) (h1 : ∀p∈P,h p≤1) (ha : ∀d∈E,0≤a d)
    {δ g : ℝ} (hδ : δ≤1) (hg0 : 0≤g) (hg : ∀d∈E,wt h d=g) (hpos : 0<∑ d∈E,a d) :
    δ*g ≤ pr P h (fun S ↦ ((1-δ)*g)*(∑ d∈E,a d) ≤ poly E a S) := by
  have hh := high_test P h (poly E a) h0 h1 (mul_nonneg (sub_nonneg.mpr hδ) hg0) hpos (histogram P h E a hE hg).ge
    (fun S _ ↦ (poly_range E a ha S).2)
  linarith

lemma low_histogram (P : Finset ι) (h : ι→ℝ) (E : Finset (Finset ι)) (a : Finset ι→ℝ)
    (hE : ∀d∈E,d⊆P) (h0 : ∀p∈P,0≤h p) (h1 : ∀p∈P,h p≤1) (ha : ∀d∈E,0≤a d)
    {δ g : ℝ} (hδ : 0<1+δ) (hg0 : 0<g) (hg : ∀d∈E,wt h d=g) :
    δ/(1+δ) ≤ pr P h (fun S ↦ poly E a S ≤ (1+δ)*g*(∑ d∈E,a d)) := by
  by_cases hpos : 0<∑ d∈E,a d
  swap
  · have hzero := le_antisymm (le_of_not_gt hpos) (sum_nonneg ha)
    have ha0 (S : Finset ι) := (poly_range E a ha S).2.trans_eq hzero
    rw [hzero,mul_zero]; unfold pr; simp only [ha0,if_true,avg_const]
    apply (div_le_iff₀ hδ).mpr; linarith
  let T := (1+δ)*g*(∑ d∈E,a d)
  have hh := low_test P h (poly E a) h0 h1 (T:=T) (fun S _ ↦ (poly_range E a ha S).1)
  rw [histogram P h E a hE hg] at hh
  apply (div_le_iff₀ hδ).mpr
  have hgt := mul_pos hg0 hpos
  apply (mul_le_mul_iff_left₀ hgt).mp
  dsimp [T] at hh; linarith only [hh]

/-- End-to-end simultaneous-cost gate, directly usable with `high_histogram` or `low_histogram`.
The event `E` is allowed to test an arbitrary actual row. -/
theorem tested_affordable {κ : Type*} (P : Finset ι) (h : ι→ℝ) (h0 : ∀p∈P,0≤h p) (h1 : ∀p∈P,h p≤1)
    (E : Finset ι→Prop) (K : Finset κ) (f : κ→ι→ℝ) (ε c M : κ→ℝ) {α : ℝ} (he : α≤pr P h E)
    (hε0 : ∀k∈K,0≤ε k) (hε1 : ∀k∈K, ε k≤1) (hc : ∀k∈K, 0<c k)
    (hf0 : ∀k∈K,∀p∈P,0≤f k p) (hf1 : ∀k∈K,∀p∈P,f k p≤c k) (hm : ∀k∈K, (∑p∈P,h p*(f k p)) ≤ M k) :
    α - (∑k∈K, 2*Real.exp (-((ε k)^2)*M k/(4*c k))) ≤
      pr P h (fun S ↦ E S ∧ ∀k∈K, |(∑p∈S,f k p)-∑p∈P,h p*(f k p)| < ε k*M k) := by
  let B (k : κ) (S : Finset ι) := ε k*M k ≤ |(∑p∈S,f k p)-∑p∈P,h p*f k p|
  have hg := gate P h h0 h1 E K B
  have ht : ∑ k∈K,pr P h (B k) ≤ ∑k∈K,2*Real.exp (-((ε k)^2)*M k/(4*c k)) :=
    sum_le_sum fun k hk ↦ affordable_cost P h (f k) h0 h1 (hε0 k hk) (hε1 k hk) (hc k hk) (hf0 k hk) (hf1 k hk) (hm k hk)
  change _ ≤ pr P h (fun S ↦ E S ∧ ∀k∈K, ¬B k S) + _ at hg
  have heq : (fun S ↦ E S ∧ ∀k∈K, ¬B k S) = fun S ↦ E S ∧ ∀k∈K, |(∑p∈S,f k p)-∑p∈P,h p*f k p| < ε k*M k := by
    funext S; simp only [B,not_le]
  rw [heq] at hg; linarith

end Erdos970.CostMask
#print axioms Erdos970.CostMask.affordable_cost
#print axioms Erdos970.CostMask.wt_pattern
#print axioms Erdos970.CostMask.histogram
#print axioms Erdos970.CostMask.high_histogram
#print axioms Erdos970.CostMask.low_histogram
#print axioms Erdos970.CostMask.gate
#print axioms Erdos970.CostMask.tested_affordable
