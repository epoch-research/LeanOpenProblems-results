import FormalConjecturesUtil

/-!
# Bounds and reductions for the error in the maximum Sidon cardinality

The hypotheses in `of_upper_and_prime_gap` and in `Ruzsa.not_of_gaps` are conditional.
The unconditional estimates here are `Ramp.largest_bound`, `Ramp.fourth_power`
(positive part only), and `Ruzsa.prime_lower` at squares of prime predecessors.
-/

/- ## An integer criterion for the Sidon set error term -/

namespace Erdos30

open Filter Asymptotics

private lemma round_sqrt_error (n a : ℕ) :
    |((a : ℝ) - Real.sqrt n)| ≤ (Nat.dist a n.sqrt : ℝ) + 1 ∧
    (Nat.dist a n.sqrt : ℝ) ≤ |((a : ℝ) - Real.sqrt n)| + 1 := by
  have h₀ : (n.sqrt : ℝ) ≤ Real.sqrt n := by
    have hs : (n.sqrt : ℝ) * n.sqrt ≤ n := by exact_mod_cast Nat.sqrt_le n
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), Real.sqrt_nonneg (n : ℝ)]
  have h₁ : Real.sqrt n < (n.sqrt : ℝ) + 1 := by
    apply (Real.sqrt_lt (by positivity) (by positivity)).2
    rw [pow_two]
    exact_mod_cast Nat.lt_succ_sqrt n
  have hdist : (Nat.dist a n.sqrt : ℝ) = |(a : ℝ) - n.sqrt| := by
    rcases le_total a n.sqrt with h | h
    · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
      ring
    · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  rw [hdist]
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith [le_abs_self ((a : ℝ) - n.sqrt), neg_le_abs ((a : ℝ) - n.sqrt),
      le_abs_self ((a : ℝ) - Real.sqrt n), neg_le_abs ((a : ℝ) - Real.sqrt n)]

/-- Replace all real exponents and all implicit constants by exact natural power tests. -/
theorem integer_error_iff (f : ℕ → ℕ) :
    (∀ ε : ℝ, 0 < ε → (fun n => f n - (n : ℝ).sqrt) =O[atTop] fun n => (n : ℝ)^ε) ↔
    (∀ d : ℕ, 0 < d → ∀ᶠ n in atTop, (Nat.dist (f n) n.sqrt)^d ≤ n) := by
  constructor
  · intro h d hd
    let ε : ℝ := 1 / (2 * d)
    have hp : 0 < ε := by unfold ε; positivity
    obtain ⟨c, hc⟩ := (h ε hp).bound
    have ht : Tendsto (fun n : ℕ => (n : ℝ)^ε) atTop atTop :=
      (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
    filter_upwards [hc, ht.eventually (eventually_ge_atTop (c + 1)),
        eventually_ge_atTop 1] with n hcn ht' hn
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn₀ : (0 : ℝ) < n := by linarith
    simp only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn₀ ε)] at hcn
    have hdist : (Nat.dist (f n) n.sqrt : ℝ) ≤ (n : ℝ)^(ε+ε) := by
      calc
        _ ≤ |((f n : ℝ) - Real.sqrt n)| + 1 := (round_sqrt_error n (f n)).2
        _ ≤ (c + 1) * (n : ℝ)^ε := by
          linarith [Real.one_le_rpow hn₁ hp.le]
        _ ≤ (n : ℝ)^ε * (n : ℝ)^ε := mul_le_mul_of_nonneg_right ht' (by positivity)
        _ = _ := (Real.rpow_add hn₀ ε ε).symm
    have herr := pow_le_pow_left₀ (by positivity) hdist d
    rw [← Real.rpow_mul_natCast hn₀.le, show (ε+ε) * d = 1 by unfold ε; field_simp; ring,
        Real.rpow_one] at herr
    exact_mod_cast herr
  · intro h ε hε
    obtain ⟨d, hd⟩ := exists_nat_one_div_lt hε
    refine isBigO_iff.mpr ⟨2, ?_⟩
    filter_upwards [h (d+1) (by omega), eventually_ge_atTop 1] with n hdn hn
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn₀ : (0 : ℝ) < n := by linarith
    have hdist : (Nat.dist (f n) n.sqrt : ℝ) ≤ (n : ℝ)^ε := by
      apply le_of_pow_le_pow_left₀ (n := d+1) (by omega) (by positivity)
      rw [← Real.rpow_mul_natCast hn₀.le]
      calc
        _ ≤ (n : ℝ) := by exact_mod_cast hdn
        _ = (n : ℝ)^(1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn₁ (by
          rw [Nat.cast_add, Nat.cast_one]; exact ((div_lt_iff₀ (by positivity)).mp hd).le)
    simp only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn₀ ε)]
    linarith [(round_sqrt_error n (f n)).1, Real.one_le_rpow hn₁ hε.le]

/-- It suffices to find arbitrarily large intervals beating the integer upper estimate. -/
theorem not_of_short_rulers (d : ℕ) (hd : 0 < d)
    (witness : ∀ m : ℕ, ∃ (n : ℕ) (A : Finset ℕ), m ≤ n ∧
        A ⊆ Finset.Icc 1 n ∧ IsSidon (A : Set ℕ) ∧ n < (A.card - n.sqrt)^d) :
    ¬ (∀ ε : ℝ, 0 < ε →
      (fun n : ℕ => Finset.maxSidonSubsetCard (Finset.Icc 1 n) - (n : ℝ).sqrt)
        =O[atTop] fun n : ℕ => (n : ℝ)^ε) := by
  intro h
  let f := fun n : ℕ => Finset.maxSidonSubsetCard (Finset.Icc 1 n)
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((integer_error_iff f).mp h d hd)
  obtain ⟨n, A, hn, hsub, hsid, hsize⟩ := witness m
  have hc : A.card ≤ f n := Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hsid⟩)
  have he : A.card - n.sqrt ≤ Nat.dist (f n) n.sqrt := by
    unfold Nat.dist
    omega
  exact hsize.not_ge ((Nat.pow_le_pow_left he d).trans (hm n hn))

end Erdos30

/- ## A finite arithmetic test for counterexamples from Ruzsa's construction -/
namespace Erdos30.Ruzsa

open Filter

variable {p : ℕ}

def row [NeZero p] (g a : ZMod p) (i : ℕ) : ℕ := ((i : ZMod p) - g^i + a).val

def Gap (p b : ℕ) [NeZero p] : Prop := ∃ g a : ZMod p,
  IsPrimitiveRoot g (p-1) ∧ ∀ i < p-1, b ≤ row g a i

variable [Fact p.Prime]

private def mark (g a : ZMod p) (i : ℕ) := i + (p-1) * row g a i

private lemma mark_mod (g a : ZMod p) (i : ℕ) : (mark g a i : ZMod p) = g^i - a := by
  have h : ((p-1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (Nat.Prime.one_lt (Fact.out : p.Prime)).le]
    simp
  rw [mark, Nat.cast_add, Nat.cast_mul, h, row, ZMod.natCast_zmod_val]
  ring

private lemma mark_eq (g a : ZMod p) (hg : IsPrimitiveRoot g (p-1))
    {i j k l : ℕ} (hi : i < p-1) (hj : j < p-1) (hk : k < p-1) (hl : l < p-1)
    (h : mark g a i + mark g a j = mark g a k + mark g a l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have hs : g^i + g^j = g^k + g^l := by
    have e := congrArg (fun n : ℕ => (n : ZMod p)) h
    simp only [Nat.cast_add, mark_mod] at e
    linear_combination e
  have hc : (i+j) % (p-1) = (k+l) % (p-1) := by
    have e := congrArg (fun n : ℕ => n % (p-1)) h
    simpa [mark, add_add_add_comm i ((p-1) * row g a i) j,
      add_add_add_comm k ((p-1) * row g a k) l, ← Nat.mul_add] using e
  have red (n : ℕ) : g ^ (n % (p-1)) = g^n := by
    calc
      _ = g ^ (n % (p-1) + (p-1) * (n / (p-1))) := by
        rw [pow_add, pow_mul, hg.pow_eq_one, one_pow, mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  have hm : g^i * g^j = g^k * g^l := by
    rw [← pow_add, ← pow_add, ← red, ← red (k+l), hc]
  have hz : (g^i - g^k) * (g^i - g^l) = 0 := by
    linear_combination g^i * hs - hm
  rcases mul_eq_zero.mp hz with h₁ | h₁
  · have h₂ := sub_eq_zero.mp h₁
    rw [h₂] at hs
    exact Or.inl ⟨hg.pow_inj hi hk h₂, hg.pow_inj hj hl (add_left_cancel hs)⟩
  · have h₂ := sub_eq_zero.mp h₁
    rw [h₂, add_comm (g^k)] at hs
    exact Or.inr ⟨hg.pow_inj hi hl h₂, hg.pow_inj hj hk (add_left_cancel hs)⟩

theorem ruler {b : ℕ} (hb : Gap p b) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 ((p-1)*(p-b)) ∧ IsSidon (A : Set ℕ) ∧ A.card = p-1 := by
  obtain ⟨g,a,hg,ha⟩ := hb
  have hp := (Fact.out : p.Prime).one_lt
  let f := fun i => mark g a i - (p-1)*b + 1
  have blo (i : ℕ) (hi : i < p-1) : (p-1)*b ≤ mark g a i :=
    (Nat.mul_le_mul_left _ (ha i hi)).trans (Nat.le_add_left _ _)
  have blt : b < p := (ha 0 (by omega)).trans_lt (ZMod.val_lt _)
  refine ⟨(Finset.range (p-1)).image f, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hi
    have hrow : row g a i < p := ZMod.val_lt _
    have hup : mark g a i + 1 ≤ (p-1)*p := by
      unfold mark
      nlinarith [Nat.mul_le_mul_left (p-1) (show row g a i ≤ p-1 by omega)]
    have hdiv : (p-1)*(p-b) + (p-1)*b = (p-1)*p := by
      rw [← Nat.left_distrib, Nat.sub_add_cancel blt.le]
    rw [Finset.mem_Icc]
    dsimp [f]
    have := blo i hi
    omega
  · intro x hx z hz y hy w hw he
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hx hy hz hw
    obtain ⟨i,hi,rfl⟩ := hx
    obtain ⟨j,hj,rfl⟩ := hy
    obtain ⟨k,hk,rfl⟩ := hz
    obtain ⟨l,hl,rfl⟩ := hw
    have eq := mark_eq g a hg hi hj hk hl (by
      dsimp [f] at he
      have := blo i hi; have := blo j hj; have := blo k hk; have := blo l hl; omega)
    rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj he
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    have eq : mark g a i = mark g a j := by
      have := blo i hi; have := blo j hj; dsimp [f] at he; omega
    have ec := congrArg (fun n : ℕ => (n : ZMod p)) eq
    simp only [mark_mod] at ec
    exact hg.pow_inj hi hj (sub_left_inj.mp ec)

lemma gap_one (p : ℕ) [hp : Fact p.Prime] : Gap p 1 := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out] at hg
  let f := fun i : ℕ => (g : ZMod p)^i - i
  have hc : ((Finset.range (p-1)).image f).card < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]
    exact lt_of_le_of_lt Finset.card_image_le (by rw [Finset.card_range]; have := hp.out.one_lt; omega)
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  refine ⟨g,a, IsPrimitiveRoot.coe_units_iff.mpr (hg ▸ IsPrimitiveRoot.orderOf g), ?_⟩
  intro i hi
  by_contra! he
  have h0 : ((i : ZMod p) - (g : ZMod p)^i + a).val = 0 := by
    change row (g : ZMod p) a i = 0
    omega
  have h0' := congrArg (fun n : ℕ => (n : ZMod p)) h0
  simp only [ZMod.natCast_zmod_val, Nat.cast_zero] at h0'
  apply ha
  refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
  unfold f
  linear_combination -h0'

theorem prime_lower (p : ℕ) [Fact p.Prime] :
    p-1 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 ((p-1)^2)) := by
  obtain ⟨A,hA,hs,hc⟩ := ruler (gap_one p)
  rw [sq, ← hc] -- rewrite the required cardinality
  rw [← hc] at hA
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hs⟩)

theorem not_of_gaps (d : ℕ) (hd : 0 < d)
    (h : ∀ m : ℕ, ∃ p b : ℕ, ∃ _hp : Fact p.Prime,
      m < p ∧ Gap p b ∧ p^2 < ((b-1)/2)^d) :
    ¬ (∀ ε : ℝ, 0 < ε →
      (fun n : ℕ => Finset.maxSidonSubsetCard (Finset.Icc 1 n) - (n : ℝ).sqrt)
        =O[atTop] fun n : ℕ => (n : ℝ)^ε) := by
  refine not_of_short_rulers d hd ?_
  intro m
  obtain ⟨p,b,hp,hmp,hb,hdp⟩ := h m
  have hpr := hp.out.one_lt
  have hbp : b < p := by
    obtain ⟨g,a,_,h⟩ := hb
    exact (h 0 (by omega)).trans_lt (ZMod.val_lt _)
  let n := (p-1)*(p-b)
  have hn : m ≤ n := (show m ≤ p-1 by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨A,hsub,hs,hc⟩ := ruler hb
  refine ⟨n,A,hn,hsub,hs,?_⟩
  have hsq : 2*n.sqrt ≤ (p-1)+(p-b) := by
    have h1 : n.sqrt * n.sqrt ≤ (p-1)*(p-b) := Nat.sqrt_le n
    by_contra! hh
    nlinarith [Nat.mul_self_lt_mul_self hh, sq_nonneg ((↑(p-1) : ℤ) - ↑(p-b))]
  have hn' : n ≤ p^2 := (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)).trans (le_of_eq (sq p).symm)
  exact lt_of_le_of_lt hn' (hdp.trans_le (Nat.pow_le_pow_left (by omega) d))

end Erdos30.Ruzsa

namespace Erdos30
open Filter

/-- For monotone functions it is enough to check square arguments. At those arguments
we can put the square root itself, rather than its square, on the right. -/
theorem square_error_iff (f : ℕ → ℕ) (hf : Monotone f) :
    (∀ ε : ℝ, 0 < ε → (fun n => f n - (n : ℝ).sqrt) =O[atTop] fun n => (n : ℝ)^ε) ↔
    (∀ d : ℕ, 0 < d → ∀ᶠ m in atTop, (Nat.dist (f (m*m)) m)^d ≤ m) := by
  rw [integer_error_iff]
  constructor
  · intro h d hd
    obtain ⟨b,hb⟩ := eventually_atTop.mp (h (d*2) (by omega))
    filter_upwards [eventually_ge_atTop b] with m hm
    have ht := hb (m*m) (by nlinarith)
    rw [Nat.sqrt_eq, pow_mul, sq] at ht
    by_contra! hbad
    exact (Nat.mul_self_lt_mul_self hbad).not_ge ht
  · intro h d hd
    obtain ⟨b,hb⟩ := eventually_atTop.mp (h d hd)
    let t : ℕ := b + 2 * 2^d + 1
    filter_upwards [eventually_ge_atTop (t*t)] with n hn
    let m := n.sqrt
    have hl : m*m ≤ n := Nat.sqrt_le n
    have hr : n < (m+1)*(m+1) := Nat.lt_succ_sqrt n
    have htm : t ≤ m := by
      by_contra! he
      have := Nat.mul_self_le_mul_self (show m+1 ≤ t by omega)
      omega
    have hbm : b ≤ m := by unfold t at htm; omega
    have hcm : 2 * 2^d ≤ m := by unfold t at htm; omega
    have hm : 1 ≤ m := by unfold t at htm; omega
    change (Nat.dist (f n) m)^d ≤ n
    by_cases hcase : f n ≤ m
    · have hv : Nat.dist (f n) m ≤ Nat.dist (f (m*m)) m := by
        have := hf hl
        unfold Nat.dist; omega
      exact (Nat.pow_le_pow_left hv d).trans ((hb m hbm).trans (by nlinarith))
    let x := Nat.dist (f ((m+1)*(m+1))) (m+1)
    have hv : Nat.dist (f n) m ≤ x+1 := by
      have := hf hr.le
      unfold x Nat.dist; omega
    by_cases h0 : x = 0
    · rw [h0] at hv
      exact (Nat.pow_le_pow_left hv d).trans (by simp only [zero_add, one_pow]; nlinarith)
    calc
      _ ≤ (2*x)^d := Nat.pow_le_pow_left (by omega) _
      _ = 2^d * x^d := mul_pow _ _ _
      _ ≤ 2^d * (m+1) := Nat.mul_le_mul_left _ (hb _ (by omega : b ≤ m+1))
      _ ≤ m*m := by nlinarith [Nat.mul_le_mul_right m hcm]
      _ ≤ n := hl

lemma largest_mono : Monotone (fun n : ℕ => Finset.maxSidonSubsetCard (Finset.Icc 1 n)) := by
  classical
  intro a b hab
  apply Finset.sup_le
  intro A hA
  obtain ⟨hsub,hs⟩ := Finset.mem_filter.mp hA
  apply Finset.le_sup (f := Finset.card)
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hsub).trans
    (fun _ hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1,(Finset.mem_Icc.mp hx).2.trans hab⟩)),hs⟩

/-- A sufficient pair of integer estimates. The prime hypothesis is only one possible
way of obtaining the lower estimate, not a necessary condition. -/
theorem of_upper_and_prime_gap
    (upper : ∀ d : ℕ, 0 < d → ∀ᶠ m : ℕ in atTop,
      (Finset.maxSidonSubsetCard (Finset.Icc 1 (m*m)) - m)^d ≤ m)
    (prime_gap : ∀ d : ℕ, 0 < d → ∀ᶠ m : ℕ in atTop,
      ∃ p : ℕ, p.Prime ∧ p-1 ≤ m ∧ (m-(p-1))^d ≤ m) :
    ∀ ε : ℝ, 0 < ε →
      (fun n : ℕ => Finset.maxSidonSubsetCard (Finset.Icc 1 n) - (n : ℝ).sqrt)
        =O[atTop] fun n : ℕ => (n : ℝ)^ε := by
  apply (square_error_iff _ largest_mono).mpr
  intro d hd
  filter_upwards [upper d hd, prime_gap d hd] with m hu hp
  obtain ⟨p,hp,hle,hsize⟩ := hp
  let _ : Fact p.Prime := ⟨hp⟩
  have hlo : p-1 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (m*m)) :=
    (Ruzsa.prime_lower p).trans (largest_mono (by rw [sq]; exact Nat.mul_self_le_mul_self hle))
  rcases le_total m (Finset.maxSidonSubsetCard (Finset.Icc 1 (m*m))) with h|h
  · rw [Nat.dist_eq_sub_of_le_right h]; exact hu
  · rw [Nat.dist_eq_sub_of_le h]
    exact (Nat.pow_le_pow_left (Nat.sub_le_sub_left hlo m) d).trans hsize

end Erdos30

/- ## Two opposite weighted counts for integer Sidon sets -/

open Finset
noncomputable section
namespace Erdos30.Ramp

private lemma weighted_pair (J : Finset ℕ) (g f r : ℕ → ℝ) (hg : ∀ x ∈ J, 0 ≤ g x) :
    (∑ x ∈ J, g x * (f x + r x)) ^ 2 ≤
    (2 * ∑ x ∈ J, g x) * ∑ x ∈ J, g x * (f x ^ 2 + r x ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq J (fun x => Real.sqrt (g x))
    (fun x => Real.sqrt (g x) * (f x + r x))
  have left : (∑ x ∈ J, Real.sqrt (g x) * (Real.sqrt (g x) * (f x + r x))) =
      ∑ x ∈ J, g x * (f x + r x) := by
    apply sum_congr rfl
    intro x hx
    rw [← mul_assoc, ← sq, Real.sq_sqrt (hg x hx)]
  have right : (∑ x ∈ J, Real.sqrt (g x) ^ 2) = ∑ x ∈ J, g x :=
    sum_congr rfl fun x hx => Real.sq_sqrt (hg x hx)
  rw [left, right] at h
  refine h.trans ?_
  rw [mul_assoc, mul_left_comm 2]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg hg)
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  rw [mul_pow, Real.sq_sqrt (hg x hx), mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (f x - r x)]) (hg x hx)

private lemma count (A : Finset ℕ) (hA : IsSidon (A : Set ℕ)) (i j : ℕ) :
    (∑ a ∈ A, ∑ b ∈ A, if a+i = b+j then (1:ℝ) else 0) ≤
      1 + if i = j then (A.card : ℝ) else 0 := by
  by_cases hij : i = j
  · simp [hij]
  rw [if_neg hij, add_zero]
  by_cases hp : ∃ a ∈ A, ∃ b ∈ A, a + i = b + j
  · obtain ⟨a, ha, b, hb, hab⟩ := hp
    have unique : ∀ c ∈ A, ∀ d ∈ A, c + i = d + j → c = a ∧ d = b := by
      intro c hc d hd hcd
      have hu := hA c hc a ha b hb d hd (by omega)
      omega
    rw [sum_eq_single_of_mem a ha, sum_eq_single_of_mem b hb, if_pos hab]
    · intro d hd hdb
      rw [if_neg (fun hh => hdb (unique a ha d hd hh).2)]
    · intro c hc hca
      apply sum_eq_zero
      intro d hd
      rw [if_neg (fun hh => hca (unique c hc d hd hh).1)]
  · push Not at hp
    rw [sum_eq_zero]
    · norm_num
    · exact fun a ha => sum_eq_zero fun b hb => if_neg (hp a ha b hb)

private def ramp (t i : ℕ) : ℝ := t - (i : ℝ)

private lemma moment_sums (t : ℕ) :
    (∑ i ∈ range t, ramp t i) = t * ((t:ℝ)+1)/2 ∧
    (∑ i ∈ range t, ramp t i ^ 2) = t * ((t:ℝ)+1)/2 * ((2*t+1)/3) ∧
    (∑ i ∈ range t, ramp t i ^ 3) = (t * ((t:ℝ)+1)/2)^2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hs (i : ℕ) : ramp (t+1) (i+1) = ramp t i := by simp [ramp]
    simp only [sum_range_succ', hs, ih.1, ih.2.1, ih.2.2]
    simp only [ramp, Nat.cast_add,
      Nat.cast_one, Nat.cast_zero]
    constructor
    · ring
    constructor <;> ring

private def layer (A : Finset ℕ) (t : ℕ) (p : ℕ → ℕ) (i x : ℕ) : ℝ :=
  ∑ a ∈ A, if p a + i = x then ramp t i else 0

private def window (A : Finset ℕ) (t : ℕ) (p : ℕ → ℕ) (x : ℕ) : ℝ :=
  ∑ i ∈ range t, layer A t p i x

private lemma one_layer (A : Finset ℕ) (n t : ℕ) (p : ℕ → ℕ)
    (hp : ∀ a ∈ A, p a ≤ n) (i : ℕ) (hi : i ∈ range t) :
    (∑ x ∈ range (n+t), ramp (n+t) x * layer A t p i x) =
    ∑ a ∈ A, ramp (n+t) (p a+i) * ramp t i := by
  simp only [layer, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  have h : p a + i ∈ range (n+t) := mem_range.mpr (Nat.add_lt_add_of_le_of_lt (hp a ha) (mem_range.mp hi))
  rw [sum_ite_eq, if_pos h]

private lemma two_layers (A : Finset ℕ) (n t : ℕ) (p : ℕ → ℕ)
    (hp : ∀ a ∈ A, p a ≤ n) (i j : ℕ) (hi : i ∈ range t) :
    (∑ x ∈ range (n+t), ramp (n+t) x * (layer A t p i x * layer A t p j x)) =
    ∑ a ∈ A, ∑ b ∈ A, if p a + i = p b + j then
      ramp (n+t) (p a+i) * (ramp t i * ramp t j) else 0 := by
  simp only [layer, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  have h : p a + i ∈ range (n+t) := mem_range.mpr (Nat.add_lt_add_of_le_of_lt (hp a ha) (mem_range.mp hi))
  rw [sum_eq_single_of_mem (p a+i) h]
  · simp [eq_comm (a := p b + j), mul_ite]
  · intro x _ hx
    simp [Ne.symm hx]

private lemma first (A : Finset ℕ) (n t : ℕ) (ha : ∀ a ∈ A, a ≤ n) :
    (∑ x ∈ range (n+t), ramp (n+t) x *
      (window A t id x + window A t (n - ·) x)) =
    A.card * (∑ i ∈ range t, ((n:ℝ) * ramp t i + 2 * ramp t i ^ 2)) := by
  simp only [window, ← sum_add_distrib, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp only [mul_add, sum_add_distrib]
  rw [one_layer A n t id ha i hi,
    one_layer A n t (n - ·) (fun _ _ => Nat.sub_le _ _) i hi, ← sum_add_distrib]
  rw [← mul_add, ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro a h
  simp only [id_eq, ramp, Nat.cast_add, Nat.cast_sub (ha a h)]
  ring

private lemma inner (A : Finset ℕ) (n t : ℕ) (ha : ∀ a ∈ A, a ≤ n)
    (hA : IsSidon (A : Set ℕ)) (i j : ℕ) (hi : i ∈ range t) (hj : j ∈ range t) :
    (∑ x ∈ range (n+t), ramp (n+t) x * (layer A t id i x * layer A t id j x +
      layer A t (n - ·) i x * layer A t (n - ·) j x)) ≤
    ((n:ℝ) + ramp t i + ramp t j) * (ramp t i * ramp t j) *
      (1 + if i = j then (A.card:ℝ) else 0) := by
  have wi : 0 ≤ ramp t i := sub_nonneg.mpr (by exact_mod_cast (mem_range.mp hi).le)
  have wj : 0 ≤ ramp t j := sub_nonneg.mpr (by exact_mod_cast (mem_range.mp hj).le)
  apply le_trans _ (mul_le_mul_of_nonneg_left (count A hA i j) (by positivity))
  simp only [mul_add, sum_add_distrib]
  rw [two_layers A n t id ha i j hi,
    two_layers A n t (n - ·) (fun _ _ => Nat.sub_le _ _) i j hi]
  conv_lhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib, mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro a h
  apply sum_congr rfl
  intro b h'
  have a' := ha a h
  have b' := ha b h'
  have he : n-b+i=n-a+j ↔ a+i=b+j := by omega
  simp only [id_eq, he, mul_ite, mul_one, mul_zero]
  split
  · simp only [ramp, Nat.cast_add, Nat.cast_sub b']
    rename_i heq
    have hx : (a:ℝ)+i=(b:ℝ)+j := by exact_mod_cast heq
    have hax : (a:ℝ) = b+j-(i:ℝ) := by linarith
    rw [hax]; ring
  · ring

private lemma sum_weights {ι : Type} [DecidableEq ι] (I : Finset ι) (w : ι → ℝ) (n k : ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, (n + w i + w j) * (w i * w j) * (1 + if i = j then k else 0)) =
    (∑ i ∈ I, w i) * (∑ i ∈ I, (n*w i + 2*w i^2)) +
    k * (∑ i ∈ I, (n*w i^2 + 2*w i^3)) := by
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I,
        (n * w i * w j + w i^2 * w j + w i * w j^2 +
        if i = j then k * (n * w i^2 + 2*w i^3) else 0) := by
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      split
      · subst j; ring
      · ring
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq, ← mul_sum, ← sum_mul]
      rw [sum_congr (s₁ := I) (s₂ := I) (f := fun i => if i ∈ I then
        k * (n * w i^2 + 2 * w i^3) else 0) (g := fun i => k * (n * w i^2 + 2 * w i^3))
        rfl (fun i hi => if_pos hi)]
      simp only [← mul_sum, sum_add_distrib]
      ring

private lemma second (A : Finset ℕ) (n t : ℕ) (ha : ∀ a ∈ A, a ≤ n)
    (hA : IsSidon (A : Set ℕ)) :
    (∑ x ∈ range (n+t), ramp (n+t) x *
      (window A t id x ^ 2 + window A t (n - ·) x ^ 2)) ≤
    (∑ i ∈ range t, ramp t i) * (∑ i ∈ range t, ((n:ℝ)*ramp t i + 2*ramp t i^2)) +
    (A.card:ℝ) * (∑ i ∈ range t, ((n:ℝ)*ramp t i^2 + 2*ramp t i^3)) := by
  rw [← sum_weights]
  conv_lhs =>
    simp only [sq, window, sum_mul_sum, ← sum_add_distrib]
    simp only [mul_sum]
    rw [← sum_comm_cycle]
  exact sum_le_sum fun i hi => sum_le_sum fun j hj => inner A n t ha hA i j hi hj

private def S (t : ℝ) := t * (t+1) / 2
private def T (t : ℝ) := (2*t+1) / 3
private def W (n t : ℝ) := n + 2 * T t
private def Q (n t : ℝ) := n * T t + 2 * S t
private def G (n t : ℝ) := (n+t) * (n+t+1)

private lemma finite_est (A : Finset ℕ) (n t : ℕ) (ha : ∀ a ∈ A, a ≤ n)
    (hA : IsSidon (A : Set ℕ)) :
    (A.card : ℝ)^2 * (S t * W n t)^2 ≤
      G n t * (S t * (S t * W n t) + A.card * (S t * Q n t)) := by
  have hg : ∀ x ∈ range (n+t), 0 ≤ ramp (n+t) x := by
    intro x hx
    exact sub_nonneg.mpr (by exact_mod_cast (mem_range.mp hx).le)
  have h := (weighted_pair _ _ (window A t id) (window A t (n - ·)) hg).trans
    (mul_le_mul_of_nonneg_left (second A n t ha hA) (by have := sum_nonneg hg; positivity))
  have h1 : (∑ i ∈ range t, ((n:ℝ) * ramp t i + 2*ramp t i ^ 2)) = S t * W n t := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, (moment_sums t).1, (moment_sums t).2.1]
    unfold W S T; ring
  have h2 : (∑ i ∈ range t, ((n:ℝ) * ramp t i ^ 2 + 2*ramp t i ^ 3)) = S t * Q n t := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, (moment_sums t).2.1, (moment_sums t).2.2]
    unfold Q S T; ring
  have h3 : (2 * ∑ x ∈ range (n+t), ramp (n+t) x) = G n t := by
    rw [(moment_sums (n+t)).1, Nat.cast_add]; unfold G; ring
  rw [first A n t ha, h1, h2, h3, (moment_sums t).1, mul_pow] at h
  exact h

private lemma simple_est (n t k : ℝ) (ht : 1 ≤ t) (hn : t ≤ n) (hk : 0 ≤ k)
    (h : k^2 * (S t * W n t)^2 ≤
      G n t * (S t * (S t * W n t) + k * (S t * Q n t))) :
    k^2 ≤ n + (T t + (t^2+t)/n) + (4*n/(3*t)+12) * k := by
  have ht' : 0 < t := by linarith
  have hn' : 0 < n := ht'.trans_le hn
  have hs : 0 < S t := by unfold S; positivity
  have hw : 0 < W n t := by unfold W T; positivity
  have hq : 0 < Q n t := by unfold Q T; positivity
  have hg : 0 < G n t := by unfold G; positivity
  let C := T t + (t^2+t)/n
  let R := 4/(3*t) + 2/n
  have hr : 0 < R := by unfold R; positivity
  have hc : C ≤ 3*t := by
    have hc' : (t^2+t)/n ≤ 2*t := by
      rw [div_le_iff₀ hn']
      nlinarith
    unfold C T; linarith
  have hw' : n ≤ W n t := by unfold W T; linarith
  have h1 : G n t / W n t ≤ n+C := by
    rw [div_le_iff₀ hw]
    have he : G n t = n * W n t + n * C := by
      unfold G C W T; field_simp; ring
    have hc' : 0 ≤ C := by unfold C T; positivity
    rw [he, add_mul]
    nlinarith
  have h2 : Q n t / (S t * W n t) ≤ R := by
    rw [div_le_iff₀ (by positivity)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw' hs.le) hr.le)
    have he : R * (S t * n) = n * (T t + 1/3) + 2 * S t := by
      unfold R S T; field_simp; ring
    rw [he]; unfold Q; linarith
  have h3 : G n t / W n t * (Q n t / (S t * W n t)) ≤ 4*n/(3*t)+12 := by
    refine (mul_le_mul (h1.trans (by linarith : n + C ≤ n + 3*t)) h2 (by positivity)
      (by positivity)).trans ?_
    have he : (n + 3*t) * R = 4*n/(3*t) + 6 + 6*t/n := by
      unfold R; field_simp; ring
    rw [he]
    linarith [(div_le_iff₀ hn').mpr (by linarith : 6*t ≤ 6*n)]
  have h4 := (le_div_iff₀ (by positivity : 0 < (S t * W n t)^2)).mpr h
  refine h4.trans ?_
  calc
    _ = G n t / W n t + (G n t / W n t * (Q n t / (S t * W n t))) * k := by
      field_simp
    _ ≤ _ := add_le_add h1 (mul_le_mul_of_nonneg_right h3 hk)

private lemma optimize (u k t : ℝ) (hu : 3 ≤ u) (hk : 0 ≤ k)
    (ht : Real.sqrt 2 * u^3 ≤ t) (ht' : t ≤ Real.sqrt 2 * u^3 + 1)
    (h : k^2 ≤ u^4 + (T t + (t^2+t)/u^4) + (4*u^4/(3*t)+12) * k) :
    k ≤ u^2 + (2 * Real.sqrt 2 / 3) * u + 12 := by
  have hu' : 0 < u := by linarith
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hc : Real.sqrt 2 ≤ 3/2 := by
    rw [Real.sqrt_le_iff]; norm_num
  have hu₁ : 1 ≤ u := by linarith
  have ht₁ : t ≤ 2*u^3 := by
    nlinarith [show 3 ≤ u^3 by nlinarith [pow_le_pow_left₀ (by norm_num) hu 3],
      mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ u^3)]
  have ha : (t^2 + t)/u^4 ≤ 6*u^2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ ht₀.le ht₁ 2, pow_le_pow_right₀ hu₁ (by decide : 3 ≤ 6)]
  have hb : T t + (t^2+t)/u^4 ≤ (2*Real.sqrt 2/3)*u^3 + 7*u^2 := by
    unfold T; nlinarith
  have hd : 4*u^4/(3*t) ≤ (2*Real.sqrt 2/3)*u := by
    rw [div_le_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * Real.sqrt 2 * u)
    nlinarith only [hh, congrArg (fun x : ℝ => x * u^4) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]
  by_contra! bad
  have hm := mul_lt_mul_of_pos_left (show u^2 < k - (2*Real.sqrt 2/3*u+12) by linarith)
    (show 0 < k by linarith [sq_nonneg u, show (0:ℝ) < 2 * Real.sqrt 2 / 3 * u by positivity])
  nlinarith only [hm, h, hb, sq_nonneg u, mul_le_mul_of_nonneg_right hd hk,
    mul_lt_mul_of_pos_right bad (by positivity : 0 < u^2)]

/-- Explicit upper bound obtained by using two oppositely oriented triangular weights. -/
theorem sidon_bound (A : Finset ℕ) (n : ℕ) (hn : 81 ≤ n) (ha : ∀ a ∈ A, a ≤ n)
    (hA : IsSidon (A : Set ℕ)) :
    (A.card : ℝ) ≤ Real.sqrt n + (2*Real.sqrt 2/3) * Real.sqrt (Real.sqrt n) + 12 := by
  let u := Real.sqrt (Real.sqrt n)
  have hu : 3 ≤ u := by
    unfold u
    rw [Real.le_sqrt (by norm_num) (by positivity), Real.le_sqrt (by norm_num) (by positivity)]
    norm_num; exact hn
  have hu2 : u^2 = Real.sqrt n := Real.sq_sqrt (by positivity)
  have hu4 : u^4 = n := by rw [show 4=2*2 by decide, pow_mul, hu2, Real.sq_sqrt (by positivity)]
  let t := ⌈Real.sqrt 2 * u^3⌉₊
  have ht : Real.sqrt 2 * u^3 ≤ (t:ℝ) := Nat.le_ceil _
  have ht' : (t:ℝ) ≤ Real.sqrt 2 * u^3 + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.sqrt 2 * u^3)).le
  have h1 : 1 ≤ (t:ℝ) := by
    have ht₀ : 0 < (t:ℝ) := lt_of_lt_of_le (by positivity) ht
    have htpos : 0 < t := by exact_mod_cast ht₀
    exact_mod_cast Nat.succ_le_iff.mpr htpos
  have h2 : (t:ℝ) ≤ n := by
    rw [← hu4]
    have hc : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    nlinarith only [ht', mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ u^3),
      mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ u^3),
      one_le_pow₀ (by linarith : 1 ≤ u) (n := 3)]
  have h := simple_est n t A.card h1 h2 (by positivity) (finite_est A n t ha hA)
  rw [← hu4] at h
  rw [← hu2, Real.sqrt_sq (by positivity)]
  exact optimize u _ t hu (by positivity) ht ht' h

/-- Specialize the upper bound to the cardinality of a largest Sidon subset. -/
theorem largest_bound {n : ℕ} (hn : 81 ≤ n) :
    (Finset.maxSidonSubsetCard (Finset.Icc 1 n) : ℝ) ≤
    Real.sqrt n + (2*Real.sqrt 2/3) * Real.sqrt (Real.sqrt n) + 12 := by
  unfold Finset.maxSidonSubsetCard
  classical
  generalize heq : ((Finset.Icc 1 n).powerset.filter fun A : Finset ℕ => IsSidon (A : Set ℕ)) = S₀
  by_cases hne : S₀.Nonempty
  · obtain ⟨A, ha, hmax⟩ := exists_mem_eq_sup S₀ hne Finset.card
    rw [hmax]
    rw [← heq, mem_filter, mem_powerset] at ha
    exact sidon_bound _ n hn (fun _ hx => (mem_Icc.mp (ha.1 hx)).2) ha.2
  · rw [not_nonempty_iff_eq_empty.mp hne, sup_empty, Nat.bot_eq_zero, Nat.cast_zero]
    positivity

open Filter

/-- The upper half of the exact error test for exponent 4. -/
theorem fourth_power : ∀ᶠ n : ℕ in atTop,
    (Finset.maxSidonSubsetCard (Finset.Icc 1 n) - n.sqrt)^4 ≤ n := by
  filter_upwards [eventually_ge_atTop (260^4 : ℕ)] with n hn
  let k := Finset.maxSidonSubsetCard (Finset.Icc 1 n)
  have hk : (k:ℝ) ≤ Real.sqrt n + (2*Real.sqrt 2/3) * Real.sqrt (Real.sqrt n) + 12 :=
    largest_bound (by omega)
  by_cases h : n.sqrt ≤ k
  · have hu : 260 ≤ Real.sqrt (Real.sqrt n) := by
      rw [Real.le_sqrt (by norm_num) (by positivity), Real.le_sqrt (by norm_num) (by positivity)]
      norm_num; norm_num at hn; exact hn
    have hc : 2*Real.sqrt 2/3 ≤ 19/20 := by
      have : Real.sqrt 2 ≤ 57/40 := by rw [Real.sqrt_le_iff]; norm_num
      linarith
    have hs : Real.sqrt n < (n.sqrt:ℝ)+1 := by
      apply (Real.sqrt_lt (by positivity) (by positivity)).2
      rw [sq]; exact_mod_cast Nat.lt_succ_sqrt n
    have hd : ((k-n.sqrt:ℕ):ℝ) ≤ Real.sqrt (Real.sqrt n) := by
      rw [Nat.cast_sub h]
      linarith [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ Real.sqrt (Real.sqrt n))]
    have hp := pow_le_pow_left₀ (by positivity) hd 4
    rw [show 4=2*2 by decide, pow_mul (Real.sqrt _), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)] at hp
    exact_mod_cast hp
  · change (k-n.sqrt)^4 ≤ n
    simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)]

end Erdos30.Ramp

namespace Erdos30.Ruzsa

/-- The endpoints of the interval in `prime_lower` cannot both be used:
their difference is a multiple of p, whereas the marks are distinct modulo p. -/
theorem strict_prime_lower (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    p-1 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 ((p-1)^2-1)) := by
  obtain ⟨g,a,hg,ha⟩ := gap_one p
  have inj₀ {i j : ℕ} (hi : i < p-1) (hj : j < p-1)
      (he : (mark g a i : ZMod p) = (mark g a j : ZMod p)) : i = j := by
    rw [mark_mod, mark_mod] at he
    exact hg.pow_inj hi hj (sub_left_inj.mp he)
  have bounds (i : ℕ) (hi : i < p-1) :
      i+(p-1) ≤ mark g a i ∧ mark g a i ≤ (p-1)^2 + (p-2) := by
    have hr : row g a i < p := ZMod.val_lt _
    have hlo := Nat.mul_le_mul_left (p-1) (ha i hi)
    have hup := Nat.mul_le_mul_left (p-1) (show row g a i ≤ p-1 by omega)
    rw [Nat.mul_one] at hlo
    rw [mark, sq]
    omega
  have hcut : ∃ c : ℕ, ∀ i < p-1, c < mark g a i ∧ mark g a i - c ≤ (p-1)^2-1 := by
    by_cases h : mark g a 0 = p-1
    · refine ⟨p-2, ?_⟩
      intro i hi
      have hb := bounds i hi
      have hn : mark g a i ≠ (p-1)^2 + (p-2) := by
        intro he
        have hsum : mark g a i = mark g a 0 + p * (p-2) := by
          rw [he,h]
          have he₁ : p = (p-2)+2 := by omega
          have he₂ : p-1 = (p-2)+1 := by omega
          rw [he₂, show p*(p-2) = ((p-2)+2)*(p-2) from congrArg (· * (p-2)) he₁]
          ring
        have hi0 : i = 0 := inj₀ hi (by omega) (by rw [hsum]; simp)
        rw [hi0] at hsum
        have hpos : 0 < p*(p-2) := Nat.mul_pos (by omega) (by omega)
        omega
      omega
    · refine ⟨p-1, ?_⟩
      intro i hi
      have hb := bounds i hi
      by_cases hi0 : i = 0
      · subst i; omega
      · omega
  obtain ⟨c,hc⟩ := hcut
  let f := fun i => mark g a i - c
  let A := (Finset.range (p-1)).image f
  have hA : A ⊆ Finset.Icc 1 ((p-1)^2-1) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have hb := hc i (Finset.mem_range.mp hi)
    exact Finset.mem_Icc.mpr ⟨by dsimp [f]; omega, hb.2⟩
  have hs : IsSidon (A : Set ℕ) := by
    intro x hx z hz y hy w hw he
    simp only [A, Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hx hy hz hw
    obtain ⟨i,hi,rfl⟩ := hx
    obtain ⟨j,hj,rfl⟩ := hy
    obtain ⟨k,hk,rfl⟩ := hz
    obtain ⟨l,hl,rfl⟩ := hw
    have eq := mark_eq g a hg hi hj hk hl (by
      dsimp [f] at he
      have := hc i hi; have := hc j hj; have := hc k hk; have := hc l hl; omega)
    rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have hn : A.card = p-1 := by
    unfold A
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj he
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    have eq : mark g a i = mark g a j := by
      have := hc i hi; have := hc j hj; dsimp [f] at he; omega
    exact inj₀ hi hj (congrArg (fun n : ℕ => (n : ZMod p)) eq)
  exact hn.ge.trans (Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hs⟩))

end Erdos30.Ruzsa
