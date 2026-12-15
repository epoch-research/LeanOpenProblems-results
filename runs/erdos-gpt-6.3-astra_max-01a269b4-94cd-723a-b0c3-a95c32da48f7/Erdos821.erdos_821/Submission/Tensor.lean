import Submission.Proj
import Submission.Slot

/-! An elementary operator estimate: average over the dropped coordinates *before*
applying the triangle inequality. -/
noncomputable section
namespace E821
open Finset
open scoped ComplexConjugate BigOperators
variable {α κ : Type} [Fintype α]
namespace Law
variable (p : Law α)
lemma ms_add (f g : α → ℂ) : p.ms (fun x => f x + g x) ≤ 2*(p.ms f + p.ms g) := by
  unfold ms
  rw [← p.r_add, ← p.r_mul]
  refine p.mono fun x => ?_
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]
lemma norm_dot_ms (f : α → ℂ) : ‖p.dot f f‖ = p.ms f := by
  rw [dot_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ms_nonneg _ _)]
lemma r_ex (s : Finset κ) (f : α → κ → ℝ) :
    p.r (fun x => 𝔼 i ∈ s, f x i) = 𝔼 i ∈ s, p.r (fun x => f x i) := by
  simp only [r, mul_expect, expect_sum_comm]
lemma ms_ex (s : Finset κ) (f : κ → α → ℂ) :
    p.ms (fun x => 𝔼 i ∈ s, f i x) ≤ 𝔼 i ∈ s, p.ms (f i) := by
  unfold ms
  rw [← r_ex]
  refine p.mono fun x => ?_
  simp only [expect_eq_sum_div_card, norm_div, Complex.norm_natCast, div_pow]
  rcases s.eq_empty_or_nonempty with rfl|hne
  · simp
  have hp : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hne
  rw [div_le_div_iff₀ (by positivity) hp, sq (s.card:ℝ), ← mul_assoc]
  rw [mul_comm _ (s.card:ℝ)] -- commute in RHS if needed
  nlinarith [mul_le_mul_of_nonneg_right (cs_card s (fun i => f i x)) hp.le]
lemma c_ex (s : Finset κ) (f : α → κ → ℂ) :
    p.c (fun x => 𝔼 i ∈ s, f x i) = 𝔼 i ∈ s, p.c (fun x => f x i) := by
  simp only [c, mul_expect, expect_sum_comm]
lemma dot_ex (s : Finset κ) (f : κ → α → ℂ) :
    p.dot (fun x => 𝔼 i ∈ s, f i x) (fun x => 𝔼 i ∈ s, f i x) =
    𝔼 i ∈ s, 𝔼 j ∈ s, p.dot (f i) (f j) := by
  have co (x : α) : conj (𝔼 i ∈ s, f i x) = 𝔼 i ∈ s, conj (f i x) := by
    simp [expect_eq_sum_div_card]
  simp only [dot, co, expect_mul, mul_expect, c_ex]
  rw [expect_comm]
lemma ms_ex_pair (s : Finset κ) (f : κ → α → ℂ) (u v : ℝ)
    (_hu : 0 ≤ u) (hv : 0 ≤ v) (hd : ∀ i ∈ s, p.ms (f i) ≤ u)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖p.dot (f i) (f j)‖ ≤ v) :
    p.ms (fun x => 𝔼 i ∈ s, f i x) ≤ u / s.card + v := by
  classical
  rcases s.eq_empty_or_nonempty with rfl|hne
  · simpa [ms] using hv
  rw [← norm_dot_ms, dot_ex]
  refine (RCLike.norm_expect_le (K:=ℝ)).trans (expect_le hne fun i hi => ?_)
  apply (RCLike.norm_expect_le (K:=ℝ)).trans
  calc
    _ ≤ 𝔼 j ∈ s, ((if i = j then u else 0) + v) := by
      refine expect_le_expect fun j hj => ?_
      split_ifs with h
      · subst j; rw [norm_dot_ms]; exact (hd i hi).trans (le_add_of_nonneg_right hv)
      · rw [zero_add]; exact ho i hi j hj h
    _ = _ := by rw [expect_add_distrib, expect_const hne, expect_eq_sum_div_card]; simp [hi]

lemma ms_weight_sum (s : Finset κ) (w : κ → ℝ) (f : κ → α → ℂ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (u : ℝ) (hf : ∀ i ∈ s, p.ms (f i) ≤ u) :
    p.ms (fun x => ∑ i ∈ s, (w i : ℂ) * f i x) ≤ (∑ i ∈ s, w i)^2 * u := by
  have hn := sum_nonneg hw
  calc
    _ ≤ p.r (fun x => (∑ i ∈ s, w i) * ∑ i ∈ s, w i * ‖f i x‖^2) := by
      apply p.mono
      intro x
      have h := ccs s (fun i => (Real.sqrt (w i):ℂ)) (fun i => (Real.sqrt (w i):ℂ)*f i x)
      have he (i) (hi : i ∈ s) : ((Real.sqrt (w i):ℂ))^2 = (w i:ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (hw i hi)]
      have he' (i) (hi : i ∈ s) : ‖(Real.sqrt (w i):ℂ)‖^2 = w i := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw i hi)]
      rw [sum_congr rfl he'] at h
      refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
      · congr 2; exact sum_congr rfl fun i hi => by rw [← mul_assoc, ← sq, he i hi]
      · congr 1; exact sum_congr rfl fun i hi => by rw [norm_mul, mul_pow, he' i hi]
    _ = (∑ i ∈ s, w i) * ∑ i ∈ s, w i * p.ms (f i) := by rw [r_mul, r_sum]; simp_rw [r_mul]; rfl
    _ ≤ _ := by
      rw [sq, mul_assoc, sum_mul _ _ u]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hf i hi) (hw i hi)) hn
end Law

variable {ι : Type} [Fintype ι] [DecidableEq ι] {l m : ℕ}

lemma slots_ne (ι : Type) [Fintype ι] {l : ℕ} (hl : l ≤ Fintype.card ι) :
    (slots ι l).Nonempty := powersetCard_nonempty.mpr (by rwa [card_univ])
lemma avoid_card (S : Finset ι) (m : ℕ) : (avoid S m).card = (Fintype.card ι - S.card).choose m := by
  rw [avoid, card_powersetCard, card_compl]
lemma avoid_ne (S : Finset ι) {m : ℕ} (hm : S.card + m ≤ Fintype.card ι) :
    (avoid S m).Nonempty := powersetCard_nonempty.mpr (by rw [card_compl]; omega)

namespace Tensor
variable (p : Law α) (M : Finset ι → (ι → α) → ℂ) (L : Finset ι → Finset ι → (ι → α) → ℂ)

def step (l m : ℕ) (f : (ι → α) → ℂ) (x : ι → α) : ℂ :=
  𝔼 T ∈ slots ι l, 𝔼 U ∈ avoid T m,
    ∑ I ∈ U.powerset, (-1 : ℂ)^I.card * M T x * L T I x * (p.iid ι).P (T ∪ I) f x

def rem (f : (ι → α) → ℂ) (I T : Finset ι) (x : ι → α) : ℂ :=
  M T x * (1 - L T I x) * (p.iid ι).P (T ∪ I) f x

lemma projection (hl : 0 < l) (hm : 0 < m) (hc : l+m ≤ Fintype.card ι)
    (hM : ∀ T ∈ slots ι l, ∀ x, ‖M T x‖ ≤ 1) (f : (ι → α) → ℂ) :
    (p.iid ι).ms (fun x => 𝔼 T ∈ slots ι l, 𝔼 U ∈ avoid T m, M T x * (p.iid ι).altP U T f x)
      ≤ (1 / ((l+m).choose l:ℝ)) * (p.iid ι).ms f := by
  calc
    _ ≤ 𝔼 T ∈ slots ι l, 𝔼 U ∈ avoid T m, (p.iid ι).ms ((p.iid ι).altP U T f) := by
      refine (Law.ms_ex _ _ _).trans (expect_le_expect fun T hT => ?_)
      refine (Law.ms_ex _ _ _).trans (expect_le_expect fun U _ => ?_)
      refine Law.mono _ fun x => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hM T hT x)
    _ ≤ _ := by
      unfold Law.iid
      simp_rw [Law.ms_altP, expect_sum_comm]
      conv_rhs => rw [← Law.sum_ms_part, mul_sum]
      refine sum_le_sum fun E _ => ?_
      convert mul_le_mul_of_nonneg_right (expect_slots_disjoint_le E hl hm hc)
        ((Law.pi fun _ : ι => p).ms_nonneg ((Law.pi fun _ : ι => p).part E f)) using 1
      simp_rw [expect_mul, ite_mul, one_mul, zero_mul]

theorem step_bound (hl : 0 < l) (hm : 0 < m) (hc : l+m ≤ Fintype.card ι)
    (hM : ∀ T ∈ slots ι l, ∀ x, ‖M T x‖ ≤ 1)
    (hL : ∀ I : Finset ι, I.card ≤ m → ∀ T ∈ avoid I l, ∀ x, ‖L T I x‖ ≤ 2)
    (f : (ι → α) → ℂ) (η : ℝ) (hη : 0 ≤ η)
    (ho : ∀ I : Finset ι, I.card ≤ m → ∀ T ∈ avoid I l, ∀ S ∈ avoid I l, T ≠ S →
      ‖(p.iid ι).dot (rem p M L f I T) (rem p M L f I S)‖ ≤ η * (p.iid ι).ms f) :
    (p.iid ι).ms (step p M L l m f) ≤
      2 * (1 / ((l+m).choose l:ℝ) + (2:ℝ) ^ (2*m) *
        (9 / ((Fintype.card ι-m).choose l:ℝ) + η)) * (p.iid ι).ms f := by
  let q := p.iid ι
  let G (i : ℕ) (x : ι → α) := 𝔼 I ∈ slots ι i, 𝔼 T ∈ avoid I l,
    -(-1:ℂ)^I.card * rem p M L f I T x
  let F (x : ι → α) := 𝔼 T ∈ slots ι l, 𝔼 U ∈ avoid T m, M T x * q.altP U T f x
  let err := (9 / ((Fintype.card ι-m).choose l:ℝ) + η) * q.ms f
  have he : step p M L l m f = fun x => F x +
      ∑ i ∈ range (m+1), (m.choose i : ℂ) * G i x := by
    funext x
    have he := expect_slots_sum_powerset (fun T I => -(-1:ℂ)^I.card * rem p M L f I T x) hc
    unfold F G step
    rw [← he, ← expect_add_distrib]
    refine expect_congr rfl fun T _ => ?_
    rw [← expect_add_distrib]
    refine expect_congr rfl fun U _ => ?_
    rw [Law.altP_apply, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun I _ => ?_
    unfold rem q
    ring
  have huv (I : Finset ι) (hi : I.card ≤ m) (T : Finset ι) (hT : T ∈ avoid I l) :
      q.ms (rem p M L f I T) ≤ 9 * q.ms f := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Law.ms_P_le (fun _ : ι => p) (T ∪ I) f)
      (show (0:ℝ) ≤ 9 by norm_num))
    change q.ms _ ≤ 9 * q.ms (q.P _ _)
    unfold Law.ms
    rw [← Law.r_mul]
    apply Law.mono
    intro x
    have hx := (norm_sub_le (1:ℂ) (L T I x)).trans (add_le_add (norm_one (α:=ℂ)).le (hL I hi T hT x))
    have hh := hM T (mem_slots.mpr (mem_avoid.mp hT).2) x
    rw [rem, norm_mul, norm_mul, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (pow_le_pow_left₀ (by positivity) (mul_le_mul hh hx (norm_nonneg _) zero_le_one) 2).trans (by norm_num)
  have hG (i) (hi : i ∈ range (m+1)) : q.ms (G i) ≤ err := by
    have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
    refine (q.ms_ex _ _).trans (expect_le (slots_ne ι (by omega)) fun I hI => ?_)
    have hi' : I.card ≤ m := (mem_slots.mp hI).le.trans him
    simp only [← mul_expect]
    have hh : ∀ g, q.ms (fun x => -(-1:ℂ)^I.card * g x) = q.ms g := by
      intro g; simp [Law.ms, norm_pow]
    rw [hh]
    have hn := q.ms_nonneg f
    refine (q.ms_ex_pair (avoid I l) (rem p M L f I) (9 * q.ms f) (η * q.ms f) (by positivity) (by positivity)
      (huv I hi') (ho I hi')).trans ?_
    rw [avoid_card]
    unfold err
    rw [add_mul, mul_div_right_comm]
    gcongr
    · exact_mod_cast Nat.choose_pos (n:=Fintype.card ι-m) (k:=l) (by omega)
  rw [he]
  refine (q.ms_add _ _).trans ?_
  have hG' := q.ms_weight_sum (range (m+1)) (fun i => (m.choose i:ℝ)) G (fun i _ => by positivity) err hG
  simp only [Complex.ofReal_natCast, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
    Nat.cast_ofNat, ← pow_mul, mul_comm m 2] at hG'
  rw [mul_assoc, add_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add (projection p M hl hm hc hM f) hG') zero_le_two
end Tensor
end E821
