import Mathlib

/-!
# A logarithmic mean and a sieve estimate

We use a fixed ultrafilter extending `atTop` to take the limit of harmonic
averages. An additive error bounded independently of the cut-off disappears
under this normalization, both in changing variables along an arithmetic
progression and in counting multiples of primes.
-/

namespace Erdos172.Avg

open Filter Finset Topology

def Bd (f : ℕ → ℝ) := ∃ B : ℝ, ∀ x, |f x| ≤ B

variable {f g : ℕ → ℝ}

namespace LogMean

private noncomputable def S (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ x ∈ Ioc 0 N, f x / x

private noncomputable def D (N : ℕ) : ℝ := ∑ x ∈ Ioc 0 N, (1 : ℝ) / x

private noncomputable def M (f : ℕ → ℝ) (N : ℕ) : ℝ := S f N / D N

private lemma S_split (f : ℕ → ℝ) {k N : ℕ} (hk : k ≤ N) :
    S f N = S f k + ∑ x ∈ Ioc k N, f x / x :=
  (sum_Ioc_consecutive (fun x ↦ f x / x) k.zero_le hk).symm

private lemma S_const (a : ℝ) (N : ℕ) : S (fun _ ↦ a) N = a * D N := by
  simp only [S, D, mul_sum, ← mul_div_assoc, mul_one]

private lemma S_mul (a : ℝ) (f : ℕ → ℝ) (N : ℕ) :
    S (fun x ↦ a * f x) N = a * S f N := by
  simp only [S, mul_sum, mul_div_assoc]

private lemma D_nonneg (N : ℕ) : 0 ≤ D N :=
  sum_nonneg fun _ _ ↦ by positivity

private lemma D_atTop : Tendsto D atTop atTop := by
  refine Real.tendsto_sum_range_one_div_nat_succ_atTop.congr' (.of_forall fun n ↦ ?_)
  rw [D, ← Icc_add_one_left_eq_Ioc, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp [add_comm]

private lemma D_pos : ∀ᶠ N in (hyperfilter ℕ), 0 < D N :=
  (D_atTop.eventually (eventually_gt_atTop 0)).filter_mono Nat.hyperfilter_le_atTop

end LogMean

open LogMean

noncomputable def μ : (ℕ → ℝ) → ℝ := fun f ↦ limUnder (hyperfilter ℕ) (M f)

namespace LogMean

private lemma tendsto_mean (hf : Bd f) : Tendsto (M f) (hyperfilter ℕ) (𝓝 (μ f)) := by
  obtain ⟨B, hB⟩ := hf
  refine tendsto_nhds_limUnder ?_
  have h : Set.Icc (-B) B ∈ Ultrafilter.map (M f) (hyperfilter ℕ) := by
    apply Ultrafilter.mem_map.mpr
    change ∀ᶠ N in (hyperfilter ℕ), M f N ∈ Set.Icc (-B) B
    filter_upwards [D_pos] with N hN
    rw [Set.mem_Icc, ← abs_le, M, abs_div, abs_of_pos hN, div_le_iff₀ hN, ← S_const]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (hB i) (Nat.cast_nonneg i)
  obtain ⟨l, _, hl⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h
  exact ⟨l, hl⟩

/-- Bounded errors in the numerator are immaterial to comparison of means. -/
private lemma mu_le_of_sum_le (hf : Bd f) (hg : Bd g) (C : ℝ)
    (h : ∀ᶠ N in atTop, S f N ≤ S g N + C) : μ f ≤ μ g := by
  have h' := (tendsto_mean hg).add ((D_atTop.const_div_atTop C).mono_left Nat.hyperfilter_le_atTop)
  rw [add_zero] at h'
  apply le_of_tendsto_of_tendsto (tendsto_mean hf) h'
  filter_upwards [h.filter_mono Nat.hyperfilter_le_atTop] with N hN
  change S f N / D N ≤ S g N / D N + C / D N
  rw [← add_div]
  exact div_le_div_of_nonneg_right hN (D_nonneg N)

end LogMean

lemma mu_const (a : ℝ) : μ (fun _ ↦ a) = a := by
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [D_pos] with N hN
  rw [M, S_const, mul_div_cancel_right₀ _ hN.ne']

lemma mu_add (hf : Bd f) (hg : Bd g) : μ (fun x ↦ f x + g x) = μ f + μ g := by
  apply Tendsto.limUnder_eq
  refine ((tendsto_mean hf).add (tendsto_mean hg)).congr' (.of_forall fun N ↦ ?_)
  simp only [M, S, add_div, sum_add_distrib]

lemma mu_mul (a : ℝ) (hf : Bd f) : μ (fun x ↦ a * f x) = a * μ f := by
  apply Tendsto.limUnder_eq
  refine ((tendsto_mean hf).const_mul a).congr' (.of_forall fun N ↦ ?_)
  rw [M, M, S_mul, mul_div_assoc]

lemma mu_mono (hf : Bd f) (hg : Bd g) (h : ∀ᶠ x in Filter.atTop, f x ≤ g x) : μ f ≤ μ g := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  apply mu_le_of_sum_le hf hg (S f k - S g k)
  filter_upwards [eventually_ge_atTop k] with N hN
  rw [S_split f hN, S_split g hN]
  have hle : (∑ x ∈ Ioc k N, f x / x) ≤ ∑ x ∈ Ioc k N, g x / x := by
    refine sum_le_sum fun x hx ↦ div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg x)
    exact hk x (mem_Ioc.mp hx).1.le
  linarith

namespace LogMean

private lemma mu_eq_of_sum_close (hf : Bd f) (hg : Bd g) (C : ℝ)
    (h : ∀ᶠ N in atTop, |S f N - S g N| ≤ C) : μ f = μ g := by
  simp only [abs_sub_le_iff, sub_le_iff_le_add', eventually_and] at h
  exact le_antisymm (mu_le_of_sum_le hf hg C h.1) (mu_le_of_sum_le hg hf C h.2)

private lemma summable_sq : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
  Real.summable_one_div_nat_pow.mpr (by decide)

private noncomputable def residue (f : ℕ → ℝ) (a b y : ℕ) : ℝ :=
  if y % a = b % a then f y else 0

/-- The positive parameters through `N` describe exactly the part of the
residue class in `(b, a*N+b]`. -/
private lemma sum_residue (f : ℕ → ℝ) {a : ℕ} (ha : 0 < a) (b N : ℕ) :
    (∑ x ∈ Ioc 0 N, f (a*x+b) / ↑(a*x+b)) =
      S (residue f a b) (a*N+b) - S (residue f a b) b := by
  rw [S_split _ (Nat.le_add_left b (a*N)), add_sub_cancel_left]
  simp only [residue, ite_div, zero_div, ← sum_filter]
  refine sum_bij (fun x _ ↦ a*x+b) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x hx
    obtain ⟨hpos, hle⟩ := mem_Ioc.mp hx
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.lt_add_of_pos_left (Nat.mul_pos ha hpos),
      Nat.add_le_add_right (Nat.mul_le_mul_left a hle) b⟩, Nat.mul_add_mod_self_left a x b⟩
  · exact fun _ _ _ _ e ↦ Nat.mul_left_cancel ha (Nat.add_right_cancel e)
  · intro y hy
    obtain ⟨hy, hmod⟩ := mem_filter.mp hy
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hy
    obtain ⟨x, hx⟩ := (Nat.modEq_iff_exists_eq_add (n := a) hlo.le).mp hmod.symm
    rw [add_comm] at hx
    subst y
    refine ⟨x, mem_Ioc.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Nat.pos_of_ne_zero fun e ↦ by simp [e] at hlo
    · exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right hhi) ha

/-- The weight discrepancy is bounded by a summable function. -/
private lemma weight_change {B z : ℝ} (hz : |z| ≤ B) {a n : ℕ}
    (ha : 0 < a) (hn : 0 < n) (b : ℕ) :
    |z / n - (a : ℝ) * (z / ↑(a*n+b))| ≤ B * b * (1 / (n : ℝ) ^ 2) := by
  have hle : (n : ℝ) ≤ ↑(a*n+b) :=
    Nat.cast_le.mpr ((Nat.le_mul_of_pos_left n ha).trans (Nat.le_add_right _ _))
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hB := (abs_nonneg z).trans hz
  have e : z / n - (a : ℝ) * (z / ↑(a*n+b)) = z * b / (n * (↑(a*n+b) : ℝ)) := by
    have hd := hn'.trans_le hle
    field_simp
    push_cast
    ring
  rw [e, abs_div, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, Nat.abs_cast,
    ← mul_div_assoc, mul_one]
  apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg _))
    (by positivity)
  rw [sq]
  exact mul_le_mul_of_nonneg_left hle hn'.le

private lemma S_change {B : ℝ} (hf : ∀ x, |f x| ≤ B) {a : ℕ} (ha : 0 < a) (b N : ℕ) :
    |S (fun x ↦ f (a*x+b)) N - (a : ℝ) * (S (residue f a b) (a*N+b) - S (residue f a b) b)| ≤
      B * b * ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := by
  rw [← sum_residue f ha, mul_sum, S, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, B * b * (1 / (n : ℝ) ^ 2) :=
      sum_le_sum fun n hn ↦ weight_change (hf _) ha (mem_Ioc.mp hn).1 b
    _ ≤ _ := by
      rw [← mul_sum]
      have hB := (abs_nonneg _).trans (hf 0)
      exact mul_le_mul_of_nonneg_left
        (summable_sq.sum_le_tsum _ fun _ _ ↦ by positivity) (by positivity)

/-- Moving the cut-off by a bounded factor changes the numerator by `O(1)`. -/
private lemma S_cutoff {B : ℝ} (hf : ∀ x, |f x| ≤ B) {N m C : ℕ}
    (hN : 0 < N) (hm : N ≤ m) (hC : m ≤ C * N) : |S f m - S f N| ≤ (C : ℝ) * B := by
  have hB := (abs_nonneg _).trans (hf 0)
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [S_split f hm, add_sub_cancel_left]
  calc
    _ ≤ ∑ _x ∈ Ioc N m, B / N := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx ↦ ?_)
      rw [abs_div, Nat.abs_cast]
      exact div_le_div₀ hB (hf x) hN' (Nat.cast_le.mpr (mem_Ioc.mp hx).1.le)
    _ = (↑(m-N) : ℝ) * (B / N) := by rw [sum_const, nsmul_eq_mul, Nat.card_Ioc]
    _ ≤ (C : ℝ) * N * (B / N) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (Nat.sub_le m N).trans hC
    _ = _ := by field_simp

end LogMean

lemma mu_affine (hf : Bd f) {a : ℕ} (ha : 0 < a) (b : ℕ) :
    μ (fun x ↦ f (a*x+b)) = a * μ (fun x ↦ if x % a = b % a then f x else 0) := by
  obtain ⟨B, hB⟩ := hf
  let r := residue f a b
  have hr : ∀ x, |r x| ≤ B := by
    intro x
    dsimp [r, residue]
    split
    · exact hB x
    · rw [abs_zero]
      exact (abs_nonneg _).trans (hB 0)
  have hr' : Bd (fun x ↦ (a : ℝ) * r x) := by
    refine ⟨a * B, fun x ↦ ?_⟩
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hr x) (Nat.cast_nonneg _)
  change _ = (a : ℝ) * μ r
  rw [← mu_mul (a : ℝ) ⟨B, hr⟩]
  apply mu_eq_of_sum_close ⟨B, fun x ↦ hB _⟩ hr'
    (B * b * (∑' n : ℕ, 1 / (n : ℝ) ^ 2) + a * (↑(a+b) * B + |S r b|))
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hlo : N ≤ a*N+b := (Nat.le_mul_of_pos_left N ha).trans (Nat.le_add_right _ _)
  have hhi : a*N+b ≤ (a+b)*N := by
    rw [add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hN) _
  rw [S_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add (S_change hB ha b N) ?_)
  rw [← mul_sub, abs_mul, Nat.abs_cast, sub_right_comm]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (S_cutoff hr hN hlo hhi) le_rfl)) (Nat.cast_nonneg _)

noncomputable def tail (a H n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, if H < p ∧ ¬p ∣ a then (p:ℝ)⁻¹ else 0

namespace LogMean

private lemma small_squares {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ, ∀ P : Finset ℕ, (∀ p ∈ P, H < p) →
      ∑ p ∈ P, 1 / (p : ℝ) ^ 2 ≤ ε ^ 2 := by
  obtain ⟨T, hT⟩ := summable_iff_vanishing_norm.mp summable_sq (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨T.sup id, fun P hP ↦ ?_⟩
  have h : Disjoint P T := disjoint_left.mpr fun {p} hp hp' ↦
    (hP p hp).not_ge (le_sup (f := id) hp')
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (hT P h).le)

/-- If `p` and `a` are coprime, each block of length `p` has at most one solution. -/
private lemma quotient_injective {a p : ℕ} (hcop : p.Coprime a) (b : ℕ) (X : Finset ℕ) :
    Set.InjOn (fun x ↦ x / p) ↑(X.filter fun x ↦ p ∣ a*x+b) := by
  intro x hx y hy he
  change x / p = y / p at he
  have hx' : a*x+b ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hx).2
  have hy' : a*y+b ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hy).2
  have hxy : x % p = y % p := Nat.ModEq.cancel_left_of_coprime hcop
    (Nat.ModEq.add_right_cancel' b (hx'.trans hy'.symm))
  calc
    x = x % p + p * (x / p) := (Nat.mod_add_div x p).symm
    _ = y % p + p * (y / p) := by rw [hxy, he]
    _ = y := Nat.mod_add_div y p

private noncomputable def blockWeight (a b q : ℕ) : ℝ :=
  if q = 0 then (a : ℝ) + b else 1 / q

/-- In the initial block use `p ≤ a*x+b ≤ (a+b)*x`. -/
private lemma block_bound {a b p x : ℕ} (ha : 0 < a) (hx : 0 < x) (hd : p ∣ a*x+b) :
    (p : ℝ) / x ≤ blockWeight a b (x / p) := by
  unfold blockWeight
  split
  · rw [div_le_iff₀ (Nat.cast_pos.mpr hx)]
    have hle : a*x+b ≤ (a+b)*x := by
      rw [add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right b hx) _
    exact_mod_cast (Nat.le_of_dvd (Nat.add_pos_left (Nat.mul_pos ha hx) b) hd).trans hle
  · rename_i hq
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)),
      one_mul]
    exact_mod_cast Nat.mul_div_le x p

private lemma sum_divisible {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (hpa : ¬p ∣ a) (b N : ℕ) :
    (∑ x ∈ Ioc 0 N with p ∣ a*x+b, (p : ℝ) / x) ≤ (a : ℝ) + b + D N := by
  let X := (Ioc 0 N).filter (fun x ↦ p ∣ a*x+b)
  calc
    _ ≤ ∑ x ∈ X, blockWeight a b (x / p) := by
      refine sum_le_sum fun x hx ↦ ?_
      obtain ⟨hx, hd⟩ := mem_filter.mp hx
      exact block_bound ha (mem_Ioc.mp hx).1 hd
    _ = ∑ q ∈ X.image (fun x ↦ x / p), blockWeight a b q :=
      (sum_image (quotient_injective (hp.coprime_iff_not_dvd.mpr hpa) b (Ioc 0 N))).symm
    _ ≤ ∑ q ∈ Icc 0 N, blockWeight a b q := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro q hq
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
        exact mem_Icc.mpr ⟨Nat.zero_le _, (Nat.div_le_self x p).trans
          (mem_Ioc.mp (mem_filter.mp hx).1).2⟩
      · intro q _ _
        unfold blockWeight
        split <;> positivity
    _ = _ := by
      rw [← add_sum_Ioc_eq_sum_Icc (Nat.zero_le N)]
      refine congrArg₂ (· + ·) (if_pos rfl) (sum_congr rfl fun q hq ↦ ?_)
      exact if_neg (mem_Ioc.mp hq).1.ne'

/-- Interchange the finite sums over `x` and `p`. Each prime contributes at
most `(a+b+D N)/p²`, so the cut-off for the square series suffices. -/
private lemma tail_sum {ε : ℝ} {H a : ℕ}
    (hH : ∀ P : Finset ℕ, (∀ p ∈ P, H < p) → ∑ p ∈ P, 1 / (p : ℝ) ^ 2 ≤ ε ^ 2)
    (ha : 0 < a) (b N : ℕ) :
    S (fun x ↦ tail a H (a*x+b)) N ≤ ((a : ℝ) + b + D N) * ε ^ 2 := by
  let P := (Ioc 0 N).biUnion (fun x ↦
    (a*x+b).primeFactors.filter fun p ↦ H < p ∧ ¬p ∣ a)
  have hP : ∀ p ∈ P, p.Prime ∧ H < p ∧ ¬p ∣ a := by
    intro p hp
    obtain ⟨x, _, h⟩ := mem_biUnion.mp hp
    obtain ⟨hprime, h⟩ := mem_filter.mp h
    exact ⟨Nat.prime_of_mem_primeFactors hprime, h⟩
  calc
    _ ≤ ∑ p ∈ P, ∑ x ∈ Ioc 0 N with p ∣ a*x+b, (p : ℝ)⁻¹ / x := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun x hx ↦ ?_
      dsimp only
      rw [tail, ← sum_filter, sum_div, ← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
      exact fun p hp ↦ mem_filter.mpr ⟨mem_biUnion.mpr ⟨x, hx, hp⟩,
        Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1⟩
    _ ≤ ∑ p ∈ P, ((a : ℝ) + b + D N) * (1 / (p : ℝ) ^ 2) := by
      refine sum_le_sum fun p h ↦ ?_
      obtain ⟨hp, _, hpa⟩ := hP p h
      calc
        _ = (∑ x ∈ Ioc 0 N with p ∣ a*x+b, (p : ℝ) / x) * (1 / (p : ℝ) ^ 2) := by
          rw [sum_mul]
          refine sum_congr rfl fun x hx ↦ ?_
          have hp' := hp.pos
          have hx' := (mem_Ioc.mp (mem_filter.mp hx).1).1
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (sum_divisible ha hp hpa b N) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hH P fun p hp ↦ (hP p hp).2.1)
        (add_nonneg (by positivity) (D_nonneg N))

end LogMean

lemma mu_tail {ε : ℝ} (hε : 0 < ε) : ∃ H : ℕ, ∀ a : ℕ, 0 < a → ∀ b : ℕ,
    μ (fun x ↦ if ε ≤ tail a H (a*x+b) then (1:ℝ) else 0) ≤ ε := by
  obtain ⟨H, hH⟩ := small_squares hε
  refine ⟨H, fun a ha b ↦ ?_⟩
  let bad := fun x ↦ if ε ≤ tail a H (a*x+b) then (1 : ℝ) else 0
  have hbad : Bd bad := by
    refine ⟨1, fun x ↦ ?_⟩
    unfold bad
    split <;> norm_num
  refine (mu_le_of_sum_le hbad (g := fun _ ↦ ε) ⟨|ε|, fun _ ↦ le_rfl⟩
    (ε * ((a : ℝ) + b)) ?_).trans (mu_const ε).le
  refine .of_forall fun N ↦ ?_
  rw [S_const]
  apply le_of_mul_le_mul_left _ hε
  calc
    ε * S bad N ≤ S (fun x ↦ tail a H (a*x+b)) N := by
      rw [S, mul_sum]
      refine sum_le_sum fun x _ ↦ ?_
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      unfold bad
      split
      · rename_i h
        rwa [mul_one]
      · dsimp only
        rw [mul_zero, tail]
        exact sum_nonneg fun _ _ ↦ by split <;> positivity
    _ ≤ _ := tail_sum hH ha b N
    _ = ε * (ε * D N + ε * ((a : ℝ) + b)) := by ring

end Erdos172.Avg
