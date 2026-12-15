import Submission.Queries

/-!
# A sum-product estimate using adaptively chosen primes

The multiplier set `D` need not consist of S-units. The only restriction
is that the chosen prime valuations, taken together, separate its elements.
-/
open Finset Real
open scoped Pointwise
noncomputable section
namespace Erdos52.Tree

variable {δ : ℝ} {A D : Finset ℤ}

def candidates (A D : Finset ℤ) (y : ℤ) := D.filter fun d ↦ ∃ a ∈ A, d*a=y

lemma cand_mem {x b : ℤ} (hx : x ∈ A) (hb : b ∈ D) : b ∈ candidates A D (b*x) := by
  exact mem_filter.mpr ⟨hb,x,hx,rfl⟩

/-- Changing from input pair coordinates to output and multiplier. -/
lemma cand_sum (hd : ∀ b ∈ D, b ≠ 0) (A : Finset ℤ) (f : ℤ → ℤ → ℝ) :
    ∑ b ∈ D, ∑ x ∈ A, f (b*x) b =
      ∑ y ∈ D*A, ∑ b ∈ candidates A D y, f y b := by
  simp_rw [candidates,sum_filter]
  rw [sum_comm (s := D*A)]
  refine sum_congr rfl fun b hb ↦ ?_
  have h : A.image (b*·) ⊆ D*A := fun y hy ↦ by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_mul.mpr ⟨b,hb,x,hx,rfl⟩
  rw [← sum_subset h (fun y _ hy ↦ if_neg fun he ↦ hy (mem_image.mpr he)),
    sum_image (mul_right_injective₀ (hd b hb)).injOn]
  exact sum_congr rfl fun x hx ↦ (if_pos (show ∃ a ∈ A, b * a = b * x from ⟨x,hx,rfl⟩)).symm

lemma cand_count (hd : ∀ b ∈ D, b ≠ 0) (A : Finset ℤ) :
    ∑ y ∈ D*A, ((candidates A D y).card:ℝ) = D.card*(A.card:ℝ) := by
  simpa using (cand_sum hd A (fun _ _ ↦ 1)).symm

open Erdos52.Probe

def risk (δ : ℝ) (n : ℕ) (q : Probe) (E : Finset ℤ) (A D : Finset ℤ) (y b : ℤ) :=
  total δ n q E (candidates A D y) (D*A) y b

lemma risk_bound (hδ : 0 < δ) (hd : ∀ b ∈ D, b ≠ 0) (n : ℕ) (q : Probe) (E : Finset ℤ)
    (A : Finset ℤ) :
    ∑ b ∈ D, ∑ x ∈ A, risk δ n q E A D (b*x) b ≤
      cap n E * 2^n * ((D*A).card:ℝ)^δ * (D.card * A.card) := by
  rw [cand_sum hd A,← cand_count hd A,mul_sum]
  refine sum_le_sum fun y hy ↦ ?_
  unfold risk
  refine (total_bound hδ hy n q E (candidates A D y)).trans_eq ?_
  ring

lemma risk_ge (hδ : 0 < δ) (n : ℕ) (q : Probe) {E : Finset ℤ} {v : ℤ} (hv : v ∈ E)
    (A D : Finset ℤ) (y b : ℤ) :
    score δ (path n q b) (vector (path n q b) v) (candidates A D y) (D*A) y b ≤ risk δ n q E A D y b :=
  single_le_sum (fun e _ ↦ (score_pos hδ (path n q b) e (candidates A D y) (D*A) y b).le)
    (mem_image_of_mem _ hv)

/-- At least half of one row consists of rich products for which none of the
candidate error vectors predicts the multiplier well. -/
lemma find_row (hδ : 0 < δ) (hd : ∀ b ∈ D, b ≠ 0) (hne : D.Nonempty)
    (n : ℕ) (q : Probe) (E : Finset ℤ) {H K : ℝ} (hh : 0 < H) (hK : 0 ≤ K)
    (he : cap n E * 2^n * ((D*A).card:ℝ)^δ ≤ H/4)
    (hk : (D*A).card*K < D.card * (A.card:ℝ) / 4) :
    ∃ b ∈ D, ∃ F ⊆ A, (A.card:ℝ)/2 < F.card ∧ ∀ x ∈ F,
      K < (candidates A D (b*x)).card ∧ risk δ n q E A D (b*x) b ≤ H := by
  classical
  let thin (y : ℤ) := if ((candidates A D y).card:ℝ) ≤ K then (1:ℝ) else 0
  have ht : (∑ b ∈ D, ∑ x ∈ A, thin (b*x)) < D.card * (A.card:ℝ) / 4 := by
    rw [cand_sum hd A (fun y _ ↦ thin y)]
    refine lt_of_le_of_lt ?_ hk
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun y hy ↦ ?_
    rw [sum_const,nsmul_eq_mul]
    dsimp [thin]; split_ifs with h
    · simpa using h
    · rw [mul_zero]
      exact hK
  have hr : (∑ b ∈ D, ∑ x ∈ A, risk δ n q E A D (b*x) b) ≤
      H/4 * (D.card * (A.card:ℝ)) :=
    (risk_bound hδ hd n q E A).trans (mul_le_mul_of_nonneg_right he (by positivity))
  by_contra! hf
  let pred (b x : ℤ) := K < (candidates A D (b*x)).card ∧ risk δ n q E A D (b*x) b ≤ H
  have hL : ∑ _b ∈ D, H * (A.card:ℝ) / 2 ≤
      ∑ b ∈ D, (H * ∑ x ∈ A, thin (b*x)) + ∑ b ∈ D, ∑ x ∈ A, risk δ n q E A D (b*x) b := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun b hb ↦ ?_
    have hl : ((A.filter (pred b)).card:ℝ) ≤ (A.card:ℝ)/2 := by
      by_contra! h
      obtain ⟨x,hx,hx'⟩ := hf b hb _ (filter_subset (pred b) A) h
      exact hx' (mem_filter.mp hx).2.1 |>.not_ge (mem_filter.mp hx).2.2
    have h₁ : ∑ _x ∈ A, H ≤ (∑ x ∈ A, if pred b x then H else 0) +
        ((H * ∑ x ∈ A, thin (b*x)) + ∑ x ∈ A, risk δ n q E A D (b*x) b) := by
      rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
      refine sum_le_sum fun x hx ↦ ?_
      have hn : 0 ≤ risk δ n q E A D (b*x) b := total_pos hδ ..
      unfold thin
      split_ifs with h₁ h₂ h₃
      · nlinarith
      · linarith
      · linarith
      · linarith [not_le.mp (fun he' ↦ h₁ ⟨lt_of_not_ge h₃,he'⟩)]
    rw [← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h₁
    linarith [mul_le_mul_of_nonneg_right hl hh.le]
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hL
  linarith [mul_lt_mul_of_pos_left ht hh]

def paint (P : List ℕ) (A D : Finset ℤ) (b x : ℤ) :=
  colour P (candidates A D (b*x)) b

theorem paint_bound (hδ : 0 < δ) (P : List ℕ) {b : ℤ} (hb : b ∈ D) {F : Finset ℤ}
    (hf : F ⊆ A) :
    ((F.image (paint P A D b)).card:ℝ) ≤ (1-exp (-δ))⁻¹ ^ P.length * exp (δ*log D.card) := by
  apply colour_card hδ
  intro s hs
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  have he := colour_size P (cand_mem (hf hx) hb)
  exact ⟨he.1,he.2.trans (log_le_log (by exact_mod_cast card_pos.mpr ⟨b,cand_mem (hf hx) hb⟩)
    (by exact_mod_cast card_filter_le D _))⟩

theorem exclude (hδ : 0 < δ) (n : ℕ) (q : Probe)
    (hd : ∀ b ∈ D, b ≠ 0) (hi : Set.InjOn (answers n q) ↑D) (E : Finset ℤ)
    {H K : ℝ} (hs : H^2 ≤ rate δ ^ n * K)
    {b x x' : ℤ} (hb : b ∈ D) (hx : x ∈ A) (hx' : x' ∈ A) (hne : x ≠ x')
    (hk : K < (candidates A D (b*x)).card)
    (hr : risk δ n q E A D (b*x) b ≤ H) (hr' : risk δ n q E A D (b*x') b ≤ H)
    (hc : paint (path n q b) A D b x = paint (path n q b) A D b x') : x-x' ∉ E := by
  intro he
  have hf := pair_single hδ (path n q b) (primes n q b) hne (hd _ hb) (Y := D*A)
    (mem_mul.mpr ⟨b,hb,x,hx,rfl⟩) (mem_mul.mpr ⟨b,hb,x',hx',rfl⟩)
    (cand_mem hx hb) (cand_mem hx' hb)
    (fun a ha h ↦ hi (mem_filter.mp ha).1 hb (follow n q h)) hc
  rw [Probe.length] at hf
  have h₁ := (risk_ge hδ n q he A D (b*x) b).trans hr
  have h₂ := (risk_ge hδ n q he A D (b*x') b).trans hr'
  have ha := hf.trans (mul_le_mul h₁ h₂ (score_pos hδ ..).le ((score_pos hδ ..).le.trans h₁))
  rw [← sq] at ha
  exact (not_lt.mpr (ha.trans hs)) (mul_lt_mul_of_pos_left hk (pow_pos (rate_pos hδ) _))

lemma get_bound (hδ : 0 < δ) (n : ℕ) (q : Probe)
    (hd : ∀ b ∈ D, b ≠ 0) (hne : D.Nonempty) (hi : Set.InjOn (answers n q) ↑D)
    (E : Finset ℤ) {H K : ℝ} (hh : 0 < H) (hK : 0 ≤ K)
    (hs : H^2 ≤ rate δ ^ n * K)
    (he : cap n E * 2^n * ((D*A).card:ℝ)^δ ≤ H/4)
    (hl : ∀ {γ : Type} [DecidableEq γ] (B : Finset ℤ) (c : ℤ → γ), B ⊆ A →
      (A.card:ℝ)^2 / 4 + (A+A).card * (B.image c).card * (2 * exp (δ * log A.card)) <
        B.card * (A.card:ℝ) →
      ∃ x ∈ B, ∃ y ∈ B, c x = c y ∧ x ≠ y ∧ x-y ∈ E) :
    (A.card:ℝ)^2 ≤ 8 * (1-exp (-δ))⁻¹ ^ n * exp (δ * (log D.card + log A.card)) *
      (A+A).card ∨ D.card * (A.card:ℝ) ≤ 4*K*(D*A).card := by
  by_contra! hf
  obtain ⟨b,hb,F,hf',ht,hj⟩ := find_row hδ hd hne n q E hh hK he (by linarith [hf.2])
  have hc := paint_bound hδ (path n q b) hb hf'
  rw [Probe.length] at hc
  have hm : (A.card:ℝ)^2 / 4 + (A+A).card * (F.image (paint (path n q b) A D b)).card *
      (2 * exp (δ*log A.card)) < F.card * (A.card:ℝ) := by
    have hh := hf.1
    rw [mul_add δ,exp_add] at hh
    have hh' := mul_le_mul_of_nonneg_right hc
      (show 0 ≤ ((A+A).card:ℝ)*exp (δ*log A.card) by positivity)
    linarith [mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg (α := ℝ) A.card)]
  obtain ⟨x,hx,y,hy,hc,hne,he⟩ := hl F (paint (path n q b) A D b) hf' hm
  exact exclude hδ n q hd hi E hs hb (hf' hx) (hf' hy) hne (hj x hx).1
    (hj x hx).2 (hj y hy).2 hc he

end Erdos52.Tree

namespace Erdos52
open Erdos52.Tree Erdos52.Probe

/-- A sum-product dichotomy with an exponential dependence on the number of
primes distinguishing the multipliers. In particular, suppose `|A+A|` is at
most `|A|^(2-ε)`, `D` is of polynomial size in `|A|`, and its elements can
be distinguished using `o(log |A|)` valuations. Then `|DA|` is at least
`|D||A|^(1-o(1))`. -/
theorem adaptive {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (q : Probe),
    ∀ A D : Finset ℤ, 1 < A.card → (∀ b ∈ D, b ≠ 0) → Set.InjOn (answers n q) ↑D →
      let Q := C^(n+1) * (D.card * (A.card:ℝ))^δ
      (A.card:ℝ)^2 ≤ Q * (A+A).card ∨ D.card * (A.card:ℝ) ≤ Q * (D*A).card := by
  let η := δ/8
  have hd : 0 < η := by unfold η; positivity
  obtain ⟨c,hc,h⟩ := Probe.criterion hd
  let u := (1-exp (-η))⁻¹
  let v := (2*c)^2 / rate η
  have hu : 0 < u := inv_pos.mpr (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hd)))
  have hr := rate_pos hd
  have hcp : 0 < c := zero_lt_one.trans_le hc
  have hv : 0 < v := by unfold v; positivity
  let C := 4194304 + u + v
  have h₁ : 4194304 ≤ C := by unfold C; linarith
  have h₂ : u ≤ C := by unfold C; linarith
  have h₃ : v ≤ C := by unfold C; linarith
  have h₄ : 1 ≤ C := by linarith
  refine ⟨C,h₄,?_⟩
  intro n q A D ha hD hi
  dsimp only
  rcases D.eq_empty_or_nonempty with rfl|hne
  · right; simp
  obtain ⟨E,he,hl⟩ := h n A ha
  let m := log D.card + log A.card
  have hda : (1:ℝ) ≤ D.card := by exact_mod_cast hne.card_pos
  have haa : (1:ℝ) < A.card := by exact_mod_cast ha
  have hm : log A.card ≤ m := le_add_of_nonneg_left (log_nonneg hda)
  have hm' : 0 < m := (log_pos haa).trans_le hm
  have hM : 0 < D.card * (A.card:ℝ) := mul_pos (zero_lt_one.trans_le hda) (zero_lt_one.trans haa)
  have hpow : ∀ t : ℝ, (D.card * (A.card:ℝ))^t = exp (t*m) := by
    intro t
    rw [rpow_def_of_pos hM,log_mul (zero_lt_one.trans_le hda).ne' (zero_lt_one.trans haa).ne',
      mul_comm _ t]
  let H := 1024 * (2*c)^n * exp (4*η*m)
  let K := 1048576 * v^n * exp (δ*m)
  have hs : H^2 ≤ rate η ^ n * K := by
    unfold H K v
    rw [mul_pow,mul_pow,div_pow,← pow_mul,← pow_mul, mul_comm n 2,
      ← exp_nat_mul,show (↑(2:ℕ):ℝ)*(4*η*m)=δ*m by norm_num; unfold η; ring]
    apply le_of_eq
    field_simp; ring
  have hh : cap n E * 2^n * ((D*A).card:ℝ)^η ≤ H/4 := by
    have hY : ((D*A).card:ℝ)^η ≤ exp (η*m) := by
      rw [← hpow]
      exact rpow_le_rpow (by positivity) (by exact_mod_cast card_mul_le) hd.le
    have hL : exp (3*(η*log A.card)) ≤ exp (3*(η*m)) := by gcongr
    refine le_trans (b := 256 * c^n * exp (3*(η*m)) * 2^n * exp (η*m)) ?_ ?_
    · exact mul_le_mul (mul_le_mul_of_nonneg_right (he.trans
        (mul_le_mul_of_nonneg_left hL (by positivity))) (by positivity)) hY
        (by positivity) (by positivity)
    · unfold H
      rw [show 4*η*m=3*(η*m)+η*m by ring,exp_add,mul_pow (2:ℝ) c]; exact le_of_eq (by ring)
  have hz : 0 < H := by unfold H; positivity
  have hk : 0 ≤ K := by unfold K; positivity
  rw [hpow]
  rcases get_bound hd n q hD hne hi E hz hk hs hh hl with h|h
  · left; refine h.trans ?_
    rw [pow_succ' C]
    change 8 * u ^ n * exp (η*m) * _ ≤ _
    gcongr
    · linarith
    · unfold η; linarith
  · right; refine h.trans ?_
    unfold K
    rw [pow_succ' C,← mul_assoc 4,← mul_assoc 4,show (4:ℝ)*1048576=4194304 by norm_num]
    gcongr

end Erdos52

namespace Erdos52

open Erdos52.Probe

/-- The nonadaptive special case, where all paths use the same list of primes. -/
theorem separated {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ P : List ℕ, (∀ p ∈ P, p.Prime) →
    ∀ A D : Finset ℤ, 1 < A.card → (∀ b ∈ D, b ≠ 0) → Set.InjOn (vector P) ↑D →
      let Q := C^(P.length+1) * (D.card * (A.card:ℝ))^δ
      (A.card:ℝ)^2 ≤ Q * (A+A).card ∨ D.card * (A.card:ℝ) ≤ Q * (D*A).card := by
  obtain ⟨C,hc,h⟩ := adaptive hδ
  refine ⟨C,hc,?_⟩
  intro P hp A D ha hd hi
  have he : ∃ q : Probe, answers P.length q = vector P := by
    clear hi
    induction P with
    | nil => exact ⟨default, rfl⟩
    | cons p P ih =>
      obtain ⟨q,hq⟩ := ih (fun a h ↦ hp a (List.mem_cons_of_mem _ h))
      refine ⟨join p (hp _ List.mem_cons_self) (fun _ ↦ q), ?_⟩
      funext b
      change padicValInt p b :: answers P.length q b = padicValInt p b :: vector P b
      rw [hq]
  obtain ⟨q,hq⟩ := he
  exact h P.length q A D ha hd (hq.symm ▸ hi)

end Erdos52
