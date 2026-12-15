import Submission.Power

/-!
## A separation test for a power law

With an irrational exponent, a band of fixed positive logarithmic width around
the graph of the power law is invisible to bounded-degree polynomial sign tests.
This holds simultaneously for all tests, even with coefficients depending on the
order, provided their nonzero absolute values have sufficiently small spread.
-/

open Filter Asymptotics Topology Finset

namespace Erdos713.Poly

abbrev Index := ℕ × ℕ

noncomputable def weight (α : ℝ) (u : Index) : ℝ := u.1 + α * u.2

noncomputable def term (n m : ℝ) (u : Index) : ℝ := n^u.1 * m^u.2

noncomputable def eval (s : Finset Index) (b : Index → ℝ) (n m : ℝ) : ℝ :=
  ∑ u ∈ s, b u * term n m u

def SameSign (x y : ℝ) : Prop := (x < 0 ↔ y < 0) ∧ (0 < x ↔ 0 < y)

def Small (s : Finset Index) (b : Index → ℝ) (n ε : ℝ) : Prop :=
  ∀ u ∈ s, b u ≠ 0 → n ^ (-ε) ≤ |b u| ∧ |b u| ≤ n ^ ε

variable {α c n m ε : ℝ} {s : Finset Index} {b : Index → ℝ}

lemma weight_injective (hi : α ∉ Set.range ((↑) : ℚ → ℝ)) :
    Function.Injective (weight α) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ he
  change (i:ℝ) + α * j = k + α * l at he
  by_cases h : j = l
  · subst l
    exact Prod.ext (Nat.cast_injective (add_right_cancel he)) rfl
  · exfalso
    apply hi
    refine ⟨((k:ℚ)-i)/(j-l), ?_⟩
    push_cast
    exact (div_eq_iff (sub_ne_zero.mpr (by exact_mod_cast h))).mpr (by linarith)

def Gap (s : Finset Index) (α ε : ℝ) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, weight α u < weight α v →
    weight (α+ε) u + 3*ε < weight (α-ε) v

lemma exists_gap (s : Finset Index) (α : ℝ) : ∃ ε > 0, Gap s α ε := by
  have h : ∀ᶠ ε in 𝓝 (0:ℝ), Gap s α ε := by
    unfold Gap
    apply (eventually_all_finset s).mpr
    intro u _
    apply (eventually_all_finset s).mpr
    intro v _
    by_cases h : weight α u < weight α v
    · have h₁ : ContinuousAt (fun t : ℝ => weight (α+t) u + 3*t) 0 := by
        unfold weight; fun_prop
      have h₂ : ContinuousAt (fun t : ℝ => weight (α-t) v) 0 := by
        unfold weight; fun_prop
      filter_upwards [h₁.eventually_lt h₂ (by simpa using h)] with t ht _ using ht
    · exact .of_forall fun _ he => (h he).elim
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact (he.and (h.filter_mono nhdsWithin_le_nhds)).exists

lemma term_rpow (hn : 0 < n) (x : ℝ) (u : Index) :
    term n (n ^ x) u = n ^ weight x u := by
  rw [weight,term,Real.rpow_add hn,Real.rpow_natCast,Real.rpow_mul_natCast hn.le]

lemma term_lo (hn : 0 < n) {x : ℝ} (hm : n ^ x ≤ m) (u : Index) :
    n ^ weight x u ≤ term n m u := by
  rw [← term_rpow hn]
  unfold term; gcongr

lemma term_hi (hn : 0 < n) (hm : 0 < m) {x : ℝ} (h : m ≤ n ^ x) (u : Index) :
    term n m u ≤ n ^ weight x u := by
  rw [← term_rpow hn]
  unfold term; gcongr

private lemma sign_dominant {x y t : ℝ} (h : |x| < |y| * t) :
    SameSign (y * t + x) y := by
  unfold SameSign
  rcases lt_or_ge y 0 with h'|h'
  · rw [abs_of_neg h',neg_mul,abs_lt] at h
    constructor <;> constructor <;> intro <;> linarith
  · rw [abs_of_nonneg h',abs_lt] at h
    have hp : 0 < y := lt_of_le_of_ne h' (by rintro rfl; simp at h; linarith)
    constructor <;> constructor <;> intro <;> linarith

lemma sign_eval_of_top (hn : 1 < n) (hc : (s.card:ℝ) < n ^ ε)
    (hg : Gap s α ε) (hl : n ^ (α-ε) ≤ m) (hu : m ≤ n ^ (α+ε)) (hs : Small s b n ε)
    {v : Index} (hv : v ∈ s) (hb : b v ≠ 0)
    (hmax : ∀ u ∈ s, u ≠ v → b u ≠ 0 → weight α u < weight α v) :
    SameSign (eval s b n m) (b v) := by
  have hn' : 0 < n := lt_trans zero_lt_one hn
  have hm : 0 < m := (Real.rpow_pos_of_pos hn' _).trans_le hl
  unfold eval
  rw [← add_sum_erase _ _ hv]
  apply sign_dominant
  let x := weight (α-ε) v - 2*ε
  have hbound {u : Index} (h : u ∈ s.erase v) : |b u * term n m u| ≤ n ^ x := by
    obtain ⟨hne,hsu⟩ := mem_erase.mp h
    by_cases he : b u = 0
    · simp only [he,zero_mul,abs_zero]; positivity
    have hs' := (hs u hsu he).2
    have hx := hg u hsu v hv (hmax u hsu hne he)
    rw [abs_mul, abs_of_pos (show 0 < term n m u by unfold term; positivity)]
    apply (mul_le_mul hs' (term_hi hn' hm hu u) (by unfold term; positivity)
      (by positivity)).trans
    rw [← Real.rpow_add hn']
    exact Real.rpow_le_rpow_of_exponent_le hn.le (by unfold x; linarith)
  have hcard : ((s.erase v).card:ℝ) < n^ε :=
    lt_of_le_of_lt (by exact_mod_cast card_le_card (erase_subset v s)) hc
  calc
    _ ≤ ∑ _u ∈ s.erase v, n ^ x :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ h => hbound h)
    _ = (s.erase v).card * n ^ x := by rw [sum_const,nsmul_eq_mul]
    _ < n ^ ε * n ^ x := mul_lt_mul_of_pos_right hcard (by positivity)
    _ = n ^ (-ε) * n ^ weight (α-ε) v := by
      rw [← Real.rpow_add hn',← Real.rpow_add hn']
      congr 1; unfold x; ring
    _ ≤ _ := mul_le_mul (hs v hv hb).1 (term_lo hn' hl v) (by positivity) (abs_nonneg _)

lemma sign_band (hi : α ∉ Set.range ((↑) : ℚ → ℝ)) (hn : 1 < n)
    (hc : (s.card:ℝ) < n ^ ε) (hg : Gap s α ε) (hs : Small s b n ε) {u v : ℝ}
    (hu : u ∈ Set.Icc (n ^ (α-ε)) (n ^ (α+ε)))
    (hv : v ∈ Set.Icc (n ^ (α-ε)) (n ^ (α+ε))) :
    SameSign (eval s b n u) (eval s b n v) := by
  classical
  by_cases hp : ∃ w ∈ s, b w ≠ 0
  · let r := s.filter fun i => b i ≠ 0
    obtain ⟨w,hw,hw'⟩ := hp
    obtain ⟨t,ht,hmax⟩ := exists_max_image r (weight α) ⟨w,mem_filter.mpr ⟨hw,hw'⟩⟩
    obtain ⟨hts,htb⟩ := mem_filter.mp ht
    have hmax' : ∀ i ∈ s, i ≠ t → b i ≠ 0 → weight α i < weight α t := by
      intro i his hit hib
      exact lt_of_le_of_ne (hmax i (mem_filter.mpr ⟨his,hib⟩)) (fun he => hit (weight_injective hi he))
    obtain ⟨l,r⟩ := sign_eval_of_top hn hc hg hu.1 hu.2 hs hts htb hmax'
    obtain ⟨l',r'⟩ := sign_eval_of_top hn hc hg hv.1 hv.2 hs hts htb hmax'
    exact ⟨l.trans l'.symm,r.trans r'.symm⟩
  · push Not at hp
    have he (y : ℝ) : eval s b n y = 0 := sum_eq_zero fun i hi => by rw [hp i hi,zero_mul]
    simp [SameSign,he]

variable {f : ℕ → ℝ}

lemma eventually_in_band (hc : 0 < c) (hε : 0 < ε)
    (hf : Tendsto (fun k : ℕ => f k / (k:ℝ) ^ α) atTop (𝓝 c)) :
    ∀ᶠ k : ℕ in atTop, f k ∈ Set.Icc ((k:ℝ) ^ (α-ε)) ((k:ℝ) ^ (α+ε)) := by
  have hl : Tendsto (fun k : ℕ => (k:ℝ) ^ (α-ε) / (k:ℝ) ^ (α-ε)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [div_self (by positivity)]
  have hl' := tendsto_normalize_at_larger_power (show α-ε < α by linarith) hl
  have hu := tendsto_normalize_at_larger_power (show α < α+ε by linarith) hf
  filter_upwards [hl'.eventually_lt hf hc, hu.eventually_lt_const (show (0:ℝ) < 1 by norm_num),
    eventually_gt_atTop 0] with k h₁ h₂ hk
  rw [div_lt_div_iff_of_pos_right (by positivity)] at h₁
  rw [div_lt_one (by positivity)] at h₂
  exact ⟨h₁.le, h₂.le⟩

/-- An irrational exponent guarantees a fixed band of invisibility for all
polynomial tests on `s`, and the power-law sequence is eventually inside it. -/
theorem invariant (hi : α ∉ Set.range ((↑) : ℚ → ℝ)) (hc : 0 < c)
    (hf : f ~[atTop] (fun k => c * (k:ℝ) ^ α)) (s : Finset Index) :
    ∃ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ b, Small s b k ε →
      ∀ m ∈ Set.Icc ((k:ℝ) ^ (α-ε)) ((k:ℝ) ^ (α+ε)),
        SameSign (eval s b k (f k)) (eval s b k m) := by
  obtain ⟨ε,hε,hg⟩ := exists_gap s α
  have ht := (tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨ε,hε,?_⟩
  filter_upwards [eventually_in_band hc hε (tendsto_normalize hc hf),
    ht.eventually (eventually_gt_atTop (s.card : ℝ)), eventually_gt_atTop 1]
    with k hk hcard h1 b hb m hm
  exact sign_band hi (by exact_mod_cast h1) hcard hg hb hk hm

/-- It suffices to separate the optimum from twice its value by a polynomial
of bounded bidegree and coefficients of arbitrarily small logarithmic height. -/
theorem rational_of_separator (hc : 0 < c)
    (hf : f ~[atTop] (fun k => c * (k:ℝ) ^ α))
    (hs : ∀ ε > 0, ∃ᶠ k : ℕ in atTop, ∃ b, Small s b k ε ∧
      ¬SameSign (eval s b k (f k)) (eval s b k (2 * f k))) :
    α ∈ Set.range ((↑) : ℚ → ℝ) := by
  by_contra hi
  obtain ⟨ε,hε,ht⟩ := invariant hi hc hf s
  have hd : Tendsto (fun k : ℕ => 2 * f k / (k:ℝ) ^ α) atTop (𝓝 (2*c)) := by
    simp_rw [mul_div_assoc]
    exact (tendsto_normalize hc hf).const_mul 2
  have hm := eventually_in_band (f := fun k => 2 * f k) (by positivity) hε hd
  obtain ⟨k, ⟨b,hb,he⟩, hk, hk'⟩ := ((hs ε hε).and_eventually (ht.and hm)).exists
  exact he (hk b hb _ hk')

end Erdos713.Poly
