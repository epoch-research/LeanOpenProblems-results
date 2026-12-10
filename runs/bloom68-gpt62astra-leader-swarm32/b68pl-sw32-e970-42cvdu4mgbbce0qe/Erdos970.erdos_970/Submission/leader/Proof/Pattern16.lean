import FormalConjecturesUtil
import Submission.Proof.FiscF0Aux5

/-!
# Bin-symmetric budgeted Buchstab polynomials

Each term's coefficient depends only on the nonincreasing list of the **costs**
of its selected labels. This is stronger than merely having coefficients of
absolute value at most one: empirical moment errors can be grouped by their
cost patterns *before* taking absolute values. A lower node with inadequate
budget freezes completely, including its constant term; this decision uses
only the last selected cost, not the identity of the last prime.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Pattern16
open Finset

/-- `b=true` is lower, `b=false` is upper. `t` is the cost cutoff of this node. -/
def co (b : Bool) (x t : ℕ) : List ℕ → ℝ
  | [] => if b = true ∧ x < t then 0 else 1
  | u::s => if (b = true ∧ x<t) ∨ x<u then 0 else -co (!b) (x-u) u s

lemma co_frozen (s : List ℕ) (h : x<t) : co true x t s = 0 := by cases s <;> simp [co,h]

lemma co_abs (b : Bool) (x t : ℕ) (s : List ℕ) : |co b x t s| ≤ 1 := by
  induction s generalizing b x t with
  | nil => simp [co]; split_ifs <;> norm_num
  | cons u s ih => rw [co]; split_ifs <;> simp [ih]

lemma co_support (b : Bool) (x t : ℕ) (s : List ℕ) (h : x < s.sum) : co b x t s = 0 := by
  induction s generalizing b x t with
  | nil => simp at h
  | cons u s ih =>
    rw [co]
    split_ifs with hno
    · rfl
    · simp only [List.sum_cons] at h
      rw [ih _ _ _ (by omega), neg_zero]

/-- Evaluation by subsequences of a fixed list of labels. The weights can be
probabilities, truth indicators, or other signed weights for grouping identities. -/
noncomputable def val (c : α → ℕ) (z : α → ℝ) (l : List α) (b : Bool) (x t : ℕ) : ℝ :=
  (l.sublists'.map (fun s ↦ co b x t (s.map c) * (s.map z).prod)).sum

theorem val_frozen (c : α → ℕ) (z : α → ℝ) (l : List α) (h : x<t) :
    val c z l true x t = 0 := by simp [val, co_frozen _ h]

lemma val_nil (c : α → ℕ) (z : α → ℝ) (b : Bool) (x t : ℕ) :
    val c z [] b x t = if b=true ∧ x<t then 0 else 1 := by simp [val, co]

theorem val_cons (c : α → ℕ) (z : α → ℝ) (p : α) (l : List α) (b : Bool) (x t : ℕ) :
    val c z (p::l) b x t = val c z l b x t -
      (if (b=true ∧ x<t) ∨ x<c p then 0 else z p*val c z l (!b) (x-c p) (c p)) := by
  simp only [val, List.sublists'_cons, List.map_append, List.sum_append, List.map_map,
    Function.comp_def, List.map_cons, List.prod_cons, co]
  split_ifs with h
  · simp
  · have he : ∀ s : List α, -co (!b) (x-c p) (c p) (s.map c) * (z p * (s.map z).prod) =
          (-z p) * (co (!b) (x-c p) (c p) (s.map c) * (s.map z).prod) := by intros; ring
    simp_rw [he]
    rw [List.sum_map_mul_left]; ring

/-- Exact pointwise upper and lower sieves. This includes indicator rows and
Euler-product weights, without any model approximation in the construction. -/
theorem sandwich (c : α → ℕ) (z : α → ℝ) (l : List α) (x t : ℕ)
    (hord : l.Pairwise (fun p q ↦ c q ≤ c p)) (ht : ∀ p∈l, c p ≤ t)
    (hz : ∀ p∈l, z p ∈ Set.Icc (0:ℝ) 1) :
    val c z l true x t ≤ (l.map (fun p ↦ 1-z p)).prod ∧
    (l.map (fun p ↦ 1-z p)).prod ≤ val c z l false x t := by
  induction l generalizing x t with
  | nil => simp [val_nil]; split_ifs <;> norm_num
  | cons p l ih =>
    obtain ⟨hc, ho⟩ := List.pairwise_cons.mp hord
    have hp := hz p List.mem_cons_self
    have hz' := fun q (hq : q∈l) ↦ hz q (List.mem_cons_of_mem _ hq)
    have hb := ih x t ho (fun q hq ↦ ht q (List.mem_cons_of_mem _ hq)) hz'
    have hbp := ih (x-c p) (c p) ho hc hz'
    have hp0 := hp.1
    have hp1 := hp.2
    simp only [List.map_cons, List.prod_cons]
    have h0 : 0 ≤ (l.map (fun p ↦ 1-z p)).prod := List.prod_nonneg (fun _ hh ↦ by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hh
      exact sub_nonneg.mpr (hz' q hq).2)
    constructor
    · by_cases ht0 : x<t
      · rw [val_frozen _ _ _ ht0]
        exact mul_nonneg (sub_nonneg.mpr hp1) h0
      · have hc0 : ¬ x<c p := by have := ht p List.mem_cons_self; omega
        simp only [val_cons, ht0, hc0, and_false, or_self, if_false, Bool.not_true]
        nlinarith only [hb.1, mul_le_mul_of_nonneg_left hbp.2 hp0]
    · rw [val_cons]
      by_cases hx : x<c p
      · simp only [hx, or_true, if_true, sub_zero]
        nlinarith only [hb.2, mul_nonneg h0 hp0]
      · simp only [Bool.false_eq_true, false_and, false_or, hx, if_false, Bool.not_false]
        nlinarith only [hb.2, mul_le_mul_of_nonneg_left hbp.1 hp0]


/-- With nonnegative weights of total mass at most one (the `W=w²` shelf has
reciprocal mass tending to `log 2`), the model lower values are nonnegative
and its upper values at most one, even without an optimized model-dependent clamp. -/
theorem model_range (c : α → ℕ) (g : α → ℝ) (l : List α) (x t : ℕ)
    (hord : l.Pairwise (fun p q ↦ c q ≤ c p)) (ht : ∀ p∈l, c p ≤ t)
    (hg : ∀ p∈l, 0 ≤ g p) (hσ : (l.map g).sum ≤ 1) :
    0 ≤ val c g l true x t ∧ val c g l false x t ≤ 1 ∧
      (t≤x → 1-(l.map g).sum ≤ val c g l true x t) := by
  induction l generalizing x t with
  | nil => simp [val_nil]; by_cases h : x<t <;> simp [h]
  | cons p l ih =>
    obtain ⟨hc, ho⟩ := List.pairwise_cons.mp hord
    have hp := hg p List.mem_cons_self
    have hg' := fun q (hq : q∈l) ↦ hg q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.sum_cons] at hσ ⊢
    have hb := ih x t ho (fun q hq ↦ ht q (List.mem_cons_of_mem _ hq)) hg' (by linarith)
    have hbp := ih (x-c p) (c p) ho hc hg' (by linarith)
    have hl (hh : t ≤ x) : 1-(g p+(l.map g).sum) ≤ val c g (p::l) true x t := by
      have hx : ¬x<c p := not_lt.mpr ((ht p List.mem_cons_self).trans hh)
      rw [val_cons, if_neg (by simp [hx, not_lt.mpr hh]), Bool.not_true]
      nlinarith only [hb.2.2 hh, mul_le_mul_of_nonneg_left hbp.2.1 hp]
    refine ⟨?_, ?_, hl⟩
    · by_cases hh : t ≤ x
      · exact (sub_nonneg.mpr hσ).trans (hl hh)
      · rw [val_frozen _ _ _ (lt_of_not_ge hh)]
    · simp only [val_cons, Bool.false_eq_true, false_and, false_or, Bool.not_false]
      by_cases h : x < c p
      · simpa [h] using hb.2.1
      · simpa [h] using (sub_le_self _ (mul_nonneg hp hbp.1)).trans hb.2.1

/-- Recursive width of the model sandwich; this is an actual finite model
polynomial, not an independently postulated envelope. -/
noncomputable def width (c : α → ℕ) (g : α → ℝ) (l : List α) (x t : ℕ) : ℝ :=
  val c g l false x t - val c g l true x t

theorem width_short (c : α → ℕ) (g : α → ℝ) (l : List α) (x t : ℕ)
    (hord : l.Pairwise (fun p q ↦ c q ≤ c p)) (ht : ∀ p∈l, c p ≤ t)
    (hg : ∀ p∈l, 0 ≤ g p) (hσ : (l.map g).sum ≤ 1) : width c g l x t ≤ 1 := by
  have h := model_range c g l x t hord ht hg hσ
  exact (sub_le_self _ h.1).trans h.2.1

/-- In the active domain both expansions use a particular prime, with identical
absolute cost and opposite child. -/
theorem width_cons (c : α → ℕ) (g : α → ℝ) (p : α) (l : List α) (x t : ℕ)
    (ht : t ≤ x) (hp : c p ≤ t) :
    width c g (p::l) x t = width c g l x t + g p*width c g l (x-c p) (c p) := by
  simp [width, val_cons, not_lt.mpr ht, not_lt.mpr (hp.trans ht)]
  ring

/-- Removing early primes from this sum gives the exact integral recursion in
the logarithmic mesh limit. -/
noncomputable def branches (c : α → ℕ) (g : α → ℝ) (x : ℕ) : List α → ℝ
  | [] => 0
  | p::l => g p*width c g l (x-c p) (c p) + branches c g x l

theorem width_branches (c : α → ℕ) (g : α → ℝ) (l : List α) (x t : ℕ)
    (hx : t ≤ x) (hc : ∀p∈l,c p≤t) : width c g l x t = branches c g x l := by
  induction l with
  | nil => simp [width, val_nil, not_lt.mpr hx, branches]
  | cons p l ih =>
    rw [width_cons _ _ _ _ _ _ hx (hc _ List.mem_cons_self), branches,
      ih (fun p hp ↦ hc p (List.mem_cons_of_mem _ hp)), add_comm]

/-- The finite pattern dictionary includes every distinct cost-list once, even
when a bin contains very many primes. Only patterns inside budget are queried. -/
def pats (c : α → ℕ) (l : List α) (x : ℕ) : Finset (List ℕ) :=
  ((l.sublists'.map (List.map c)).toFinset).filter (fun d ↦ d.sum ≤ x)

/-- Integrated moment of a cost pattern. All individual label-weight products
with this bin pattern are added *with their signs* before comparison. -/
noncomputable def hist (c : α → ℕ) (z : α → ℝ) (l : List α) (r : List ℕ) : ℝ :=
  (l.sublists'.map (fun s ↦ if r=s.map c then (s.map z).prod else 0)).sum

private theorem switch (l : List α) (T : Finset β) (f : α → β → ℝ) :
    (l.map (fun s ↦ ∑ r ∈ T, f s r)).sum = ∑ r ∈ T, (l.map (fun s ↦ f s r)).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp [ih, sum_add_distrib]

theorem val_by_patterns (c : α → ℕ) (z : α → ℝ) (l : List α) (b : Bool) (x t : ℕ) :
    val c z l b x t = ∑ r ∈ pats c l x, co b x t r * hist c z l r := by
  let R := pats c l x
  have hrow (s : List α) (hs : s∈l.sublists') :
      co b x t (s.map c)*(s.map z).prod = ∑r∈R, co b x t r *
          (if r=s.map c then (s.map z).prod else 0) := by
    by_cases hx : (s.map c).sum ≤ x
    · have hmem : s.map c ∈ R := mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
          ⟨s,hs,rfl⟩),hx⟩
      simp [mul_ite, hmem]
    · have hmem : s.map c ∉ R := fun he ↦ hx (mem_filter.mp he).2
      simp [mul_ite, hmem, co_support _ _ _ _ (lt_of_not_ge hx)]
  unfold val
  rw [List.map_congr_left hrow, switch]
  apply sum_congr rfl
  intro r _
  exact List.sum_map_mul_left _ _ _

/-- Absolute *pattern-aggregate* error in replacing observed rows by a given
Euler model. The sample weights are not required to be uniform or normalized. -/
noncomputable def err (c : α → ℕ) (l : List α) (x : ℕ) (J : Finset ι) (w : ι → ℝ)
    (z : ι → α → ℝ) (g : α → ℝ) : ℝ :=
  ∑ r ∈ pats c l x, |(∑ i ∈ J, w i * hist c (z i) l r) - (∑ i ∈ J, w i)*hist c g l r|

private theorem val_approx (c : α → ℕ) (l : List α) (b : Bool) (x t : ℕ)
    (J : Finset ι) (w : ι → ℝ) (z : ι → α → ℝ) (g : α → ℝ) :
    |(∑ i ∈ J, w i * val c (z i) l b x t) - (∑ i ∈ J, w i)*val c g l b x t| ≤
      err c l x J w z g := by
  simp_rw [val_by_patterns, mul_sum]
  rw [sum_comm, ← sum_sub_distrib]
  unfold err
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro r _
  have hrow (i : ι) : w i*(co b x t r * hist c (z i) l r) =
        co b x t r * (w i*hist c (z i) l r) := by ring
  simp_rw [hrow, ← mul_sum]
  rw [show (∑ i ∈ J,w i)*(co b x t r*hist c g l r) =
        co b x t r*((∑ i ∈ J,w i)*hist c g l r) by ring, ← mul_sub, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (co_abs ..)

/-- Bin-integrated moment interface to the actual survivor product. This does NOT
ask for the sum of the absolute errors of all individual prime-tuple moments. -/
theorem sampled_pattern_model (c : α → ℕ) (l : List α) (x t : ℕ)
    (J : Finset ι) (w : ι → ℝ) (z : ι → α → ℝ) (g : α → ℝ)
    (hord : l.Pairwise (fun p q ↦ c q ≤ c p)) (ht : ∀p∈l,c p≤t)
    (hw : ∀i∈J, 0≤w i) (hz : ∀i∈J, ∀p∈l,z i p ∈ Set.Icc (0:ℝ) 1) :
    (∑ i∈J,w i)*val c g l true x t - err c l x J w z g ≤
      ∑ i∈J,w i * (l.map (fun p ↦ 1-z i p)).prod ∧
    (∑ i∈J,w i * (l.map (fun p ↦ 1-z i p)).prod) ≤
      (∑ i∈J,w i)*val c g l false x t + err c l x J w z g := by
  constructor
  · have h := (abs_le.mp (val_approx c l true x t J w z g)).1
    refine le_trans (by linarith only [h]) (sum_le_sum (fun i hi ↦
      mul_le_mul_of_nonneg_left (sandwich c (z i) l x t hord ht (hz i hi)).1 (hw i hi)))
  · have h := (abs_le.mp (val_approx c l false x t J w z g)).2
    refine le_trans (sum_le_sum (fun i hi ↦
      mul_le_mul_of_nonneg_left (sandwich c (z i) l x t hord ht (hz i hi)).2 (hw i hi))) ?_
    linarith only [h]

end Erdos970.Pattern16
