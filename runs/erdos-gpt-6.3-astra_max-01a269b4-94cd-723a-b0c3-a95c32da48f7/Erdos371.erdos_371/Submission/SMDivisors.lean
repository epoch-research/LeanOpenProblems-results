import Submission.Setup
import Submission.Primes

/-!
# Truncated inclusion-exclusion for smooth numbers

Index squarefree divisors composed of primes above `y` by subsets of the large
prime factors. There are boundedly many subsets when `y ≥ X^a` and `n ≤ X²`.
If `n` has a sufficiently large prime factor at most `y`, none of these divisors
is lost in truncating at `T`.
-/

noncomputable section
namespace ET.SM
open Finset Real

/-- The prime factors above the smoothness threshold. -/
def large (y n : ℕ) := n.primeFactors.filter (y < ·)

/-- Keep only products of distinct primes above `y`, up to `T`. -/
def support (y : ℕ) (T : ℝ) : Finset ℕ :=
  (box 0 T).filter fun d ↦ (∏ p ∈ d.primeFactors, p) = d ∧ ∀ p ∈ d.primeFactors, y < p

def weight (d : ℕ) : ℝ := (-1 : ℝ)^d.primeFactors.card

/-- The uncentered divisor sum. -/
def raw (s : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ := ∑ d ∈ s with d ∣ n, w d

lemma support_spec {y d : ℕ} {T : ℝ} (hd : d ∈ support y T) :
    0 < d ∧ (d:ℝ) ≤ T ∧ (∀ p : ℕ, p.Prime → p ∣ d → y < p) ∧ |weight d| ≤ 1 := by
  obtain ⟨hd, -, hbig⟩ := mem_filter.mp hd
  have hd₀ := pos_of_mem_box hd
  exact ⟨hd₀, ((mem_box le_rfl).mp hd).2,
    fun p hp hpd ↦ hbig p (hp.mem_primeFactors hpd hd₀.ne'), by simp [weight, abs_pow]⟩

lemma support_card (y : ℕ) {T : ℝ} (hT : 0 ≤ T) : ((support y T).card : ℝ) ≤ T := by
  refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
  rw [EP.card_box]
  exact Nat.floor_le hT

lemma large_eq_empty {y n : ℕ} (hy : 1 ≤ y) (hn : 0 < n) :
    large y n = ∅ ↔ n.maxPrimeFac ≤ y := by
  rw [eq_empty_iff_forall_notMem]
  constructor
  · intro h
    by_contra! h'
    have hp := Nat.prime_maxPrimeFac_of_one_lt n ((Nat.one_lt_maxPrimeFac_iff n).mp (hy.trans_lt h'))
    exact h _ (mem_filter.mpr ⟨hp.mem_primeFactors Nat.maxPrimeFac_dvd hn.ne', h'⟩)
  · intro h p hp
    obtain ⟨hp, hpy⟩ := mem_filter.mp hp
    exact hpy.not_ge ((Nat.le_maxPrimeFac hn.ne' (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)).trans h)

lemma raw_eq (y : ℕ) (T : ℝ) {n : ℕ} (hn : 0 < n) :
    raw (support y T) weight n =
      ∑ t ∈ (large y n).powerset with ((∏ p ∈ t, p : ℕ):ℝ) ≤ T, (-1 : ℝ)^t.card := by
  have sub {t : Finset ℕ} (ht : t ∈ (large y n).powerset) : t ⊆ n.primeFactors :=
    (mem_powerset.mp ht).trans (filter_subset _ _)
  have inv {t : Finset ℕ} (ht : t ∈ (large y n).powerset) : (∏ p ∈ t, p).primeFactors = t :=
    Nat.primeFactors_prod fun _ hp ↦ Nat.prime_of_mem_primeFactors (sub ht hp)
  refine sum_bij' (fun d _ ↦ d.primeFactors) (fun t _ ↦ ∏ p ∈ t, p) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro d hd
    obtain ⟨hd, hdn⟩ := mem_filter.mp hd
    obtain ⟨hd, he, hr⟩ := mem_filter.mp hd
    refine mem_filter.mpr ⟨mem_powerset.mpr fun p hp ↦
      mem_filter.mpr ⟨Nat.primeFactors_mono hdn hn.ne' hp, hr p hp⟩, ?_⟩
    rw [he]
    exact ((mem_box le_rfl).mp hd).2
  · intro t ht
    obtain ⟨ht, hT⟩ := mem_filter.mp ht
    have hd : 0 < ∏ p ∈ t, p := prod_pos fun _ hp ↦ Nat.pos_of_mem_primeFactors (sub ht hp)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_box le_rfl).mpr ⟨Nat.cast_pos.mpr hd, hT⟩, ?_⟩,
      (prod_dvd_prod_of_subset _ _ _ (sub ht)).trans n.prod_primeFactors_dvd⟩
    rw [inv ht]
    exact ⟨rfl, fun _ hp ↦ (mem_filter.mp (mem_powerset.mp ht hp)).2⟩
  · exact fun _ hd ↦ (mem_filter.mp (mem_filter.mp hd).1).2.1
  · exact fun _ ht ↦ inv (mem_filter.mp ht).1

/-- A prime factor `p ≤ y` with `n ≤ p*T` makes the truncated sum exact. -/
lemma raw_eq_smooth {y n p : ℕ} {T : ℝ} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n)
    (hpy : p ≤ y) (hT : (n:ℝ) ≤ p*T) : raw (support y T) weight n = smooth y n := by
  have cut (t : Finset ℕ) (ht : t ∈ (large y n).powerset) : ((∏ q ∈ t, q : ℕ):ℝ) ≤ T := by
    have hpt : p ∉ t := fun h ↦ hpy.not_gt (mem_filter.mp (mem_powerset.mp ht h)).2
    have hs : insert p t ⊆ n.primeFactors := insert_subset (hp.mem_primeFactors hpn hn.ne')
      ((mem_powerset.mp ht).trans (filter_subset _ _))
    have hd := Nat.le_of_dvd hn
      ((prod_dvd_prod_of_subset _ _ (fun q ↦ q) hs).trans n.prod_primeFactors_dvd)
    rw [prod_insert hpt] at hd
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hp.pos : (0:ℝ) < p)).mp
    exact le_trans (by exact_mod_cast hd) hT
  rw [raw_eq y T hn, filter_true_of_mem cut, smooth]
  simp only [← large_eq_empty (hp.one_le.trans hpy) hn]
  exact_mod_cast (sum_powerset_neg_one_pow_card (x := large y n))

lemma large_card {a X : ℝ} (ha : 0 < a) (hX : 1 < X) {y n : ℕ} (hy : X^a ≤ y)
    (hn : 0 < n) (hnX : (n:ℝ) ≤ X^2) : (large y n).card ≤ ⌈2 / a⌉₊ := by
  have hX₀ := zero_le_one.trans hX.le
  apply (Nat.cast_le (α := ℝ)).mp
  refine le_trans ?_ (Nat.le_ceil _)
  rw [le_div_iff₀ ha, mul_comm, ← rpow_le_rpow_left_iff hX, rpow_mul_natCast hX₀, rpow_two,
    ← prod_const]
  calc
    _ ≤ ∏ p ∈ large y n, (p:ℝ) := prod_le_prod (fun _ _ ↦ rpow_nonneg hX₀ a) fun _ hp ↦
      hy.trans (Nat.cast_le.mpr (mem_filter.mp hp).2.le)
    _ ≤ (n:ℝ) := by
      rw [← Nat.cast_prod (fun p : ℕ ↦ p)]
      exact Nat.cast_le.mpr (Nat.le_of_dvd hn
        ((prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans n.prod_primeFactors_dvd))
    _ ≤ _ := hnX

def bound (a : ℝ) : ℝ := 2 ^ ⌈2 / a⌉₊

lemma bound_pos (a : ℝ) : 0 < bound a := by unfold bound; positivity

lemma raw_bound {a X : ℝ} (ha : 0 < a) (hX : 1 < X) {y n : ℕ} (hy : X^a ≤ y)
    (hn : 0 < n) (hnX : (n:ℝ) ≤ X^2) (T : ℝ) : |raw (support y T) weight n| ≤ bound a := by
  rw [raw_eq y T hn]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_pow, abs_neg, abs_one, one_pow, sum_const, nsmul_eq_mul, mul_one]
  refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
  rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (large_card ha hX hy hn hnX)

end ET.SM
