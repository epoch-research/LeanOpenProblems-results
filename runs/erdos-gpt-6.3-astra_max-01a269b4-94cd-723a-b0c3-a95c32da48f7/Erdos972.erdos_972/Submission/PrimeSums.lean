import Submission.Bilinear
import Submission.Decomposition
import Mathlib.Data.Nat.Log

/-!
An elementary power saving for additive characters summed over primes, when
both the order of the character and the length/order ratio are large. All
bounds are finite; no prime number theorem or asymptotic estimates are needed.
-/

noncomputable section
set_option exponentiation.threshold 8192
namespace Erdos972.Fourier
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {z : ℂ} {r R N T : ℕ}

private lemma sum_div (hN : 0 < N) (s : Finset ℕ) (hs : ∀ u ∈ s, 0 < u)
    (F : ℕ → ℕ → ℂ) (hf : ∀ u v, 0 < u → 0 < v → u*v < N → F u v ≠ 0 → u ∈ s) :
    ∑ n ∈ range N, ∑ u ∈ n.divisors, F u (n/u) =
      ∑ u ∈ s, ∑ v ∈ Icc 1 ((N-1)/u), F u v := by
  rw [sum_sigma', sum_sigma', eq_comm]
  refine sum_bij_ne_zero (fun p _ _ => ⟨p.1 * p.2,p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨u,v⟩ h _
    simp only [mem_sigma, mem_Icc] at h
    obtain ⟨hu,hv,hb⟩ := h
    have h₀ : 0 < u := hs _ hu
    have hv' : 0 < v := hv
    have h' : v*u ≤ N-1 := (Nat.le_div_iff_mul_le h₀).mp hb
    rw [mul_comm] at h'
    exact mem_sigma.mpr ⟨mem_range.mpr (show u*v < N by omega),
      Nat.mem_divisors.mpr ⟨dvd_mul_right u v, (Nat.mul_pos h₀ hv').ne'⟩⟩
  · rintro ⟨u,v⟩ h _ ⟨u',v'⟩ _ _ he
    obtain ⟨he₁,he₂⟩ : u*v = u'*v' ∧ u = u' := by simpa using he
    subst u'
    rw [Nat.eq_of_mul_eq_mul_left (hs u (mem_sigma.mp h).1) he₁]
  · rintro ⟨n,u⟩ h he
    obtain ⟨hn,hu⟩ := mem_sigma.mp h
    change n ∈ range N at hn
    change u ∈ n.divisors at hu
    have h₀ := Nat.pos_of_mem_divisors hu
    have h' := Nat.dvd_of_mem_divisors hu
    have hn' := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hu)
    have hv := Nat.div_pos (Nat.le_of_dvd hn' h') h₀
    have e : u*(n/u) = n := Nat.mul_div_cancel' h'
    have hn₁ := mem_range.mp hn
    refine ⟨⟨u,n/u⟩, mem_sigma.mpr ⟨hf _ _ h₀ hv (by rwa [e]) he,
      mem_Icc.mpr ⟨hv,Nat.div_le_div_right (show n ≤ N-1 by omega)⟩⟩, he, ?_⟩
    simp [e]
  · rintro ⟨u,v⟩ h _
    dsimp
    rw [Nat.mul_div_cancel_left v (hs u (mem_sigma.mp h).1)]

lemma mu_bound (u : ℕ) : ‖(μ u : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast abs_moebius_le_one

lemma norm_sum_bound {ι : Type*} {s : Finset ι} {f : ι → ℂ} {c : ℝ}
    (hf : ∀ i ∈ s, ‖f i‖ ≤ c) : ‖∑ i ∈ s, f i‖ ≤ #s * c := by
  apply (norm_sum_le _ _).trans
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul s (fun i => ‖f i‖) c hf

lemma short_bound (hr : 0 < r) (hr' : r ≤ R) (hN : 0 < N) (hz : IsPrimitiveRoot z R) :
    ‖∑ n ∈ range N, (short r n : ℂ)*z^n‖ ≤ r * (R : ℝ) := by
  let F (u v : ℕ) := if u < r then (μ u : ℂ) * z^(u*v) else 0
  have hs : ∀ u ∈ Ico 1 r, 0 < u := fun _ hu => (mem_Ico.mp hu).1
  have eq : ∀ n, (short r n : ℂ)*z^n = ∑ u ∈ n.divisors, F u (n/u) := by
    intro n
    rw [short, sum_filter, Int.cast_sum, sum_mul]
    refine sum_congr rfl fun u hu => ?_
    simp [F, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu)]
  simp_rw [eq]
  rw [sum_div hN _ hs]
  · refine (norm_sum_bound (c := (R:ℝ)) ?_).trans ?_
    · intro u hu
      have hu₀ := hs u hu
      have hu₁ := (mem_Ico.mp hu).2
      simp only [F, if_pos hu₁, pow_mul, ← mul_sum, norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (mu_bound u)).trans
      have hp : (z^u)^R = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
      have he : z^u ≠ 1 := hz.pow_ne_one_of_pos_of_lt hu₀.ne' (hu₁.trans_le hr')
      have hg := geom_bound (hr.trans_le hr') hp he ((N-1)/u)
      rw [show Icc 1 ((N-1)/u) = (range ((N-1)/u)).image (fun x => x+1) by
        ext x
        simp only [mem_Icc, mem_image, mem_range]
        constructor
        · intro h
          exact ⟨x-1, by omega, by omega⟩
        · rintro ⟨y,hy,rfl⟩; omega,
        sum_image (fun _ _ _ _ heq => Nat.add_right_cancel heq)]
      simp only [pow_succ, ← sum_mul, norm_mul, norm_pow, hz.norm'_eq_one (hr.trans_le hr').ne',
        one_pow, mul_one]
      exact hg
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show #(Ico 1 r) ≤ r by simp)
  · intro u v hu _ _ h
    exact mem_Ico.mpr ⟨hu, lt_of_not_ge fun he => h (if_neg he.not_gt)⟩

private lemma ratios {U V : ℕ} (hT : 4 ≤ T) (hU : U ≤ T^1300) (hV : V ≤ T^1300)
    (h : U*V = T^1501) (hr : T^200 ≤ R) (hR : R ≤ T^1002) :
    (U/R+1)*R*(V/R+1) ≤ T^1302 := by
  have ht : 0 < T := by omega
  have h₁ : U*(V/R) ≤ T^1301 := by
    apply le_of_mul_le_mul_right _ (pow_pos ht 200)
    rw [mul_assoc, ← pow_add, show 1301+200=1501 from rfl, ← h]
    exact Nat.mul_le_mul_left U ((Nat.mul_le_mul_left _ hr).trans (Nat.div_mul_le_self _ _))
  have h₂ := Nat.pow_le_pow_right ht (show 1300 ≤ 1301 by decide)
  have h₃ := Nat.pow_le_pow_right ht (show 1002 ≤ 1301 by decide)
  calc
    _ ≤ (U+R)*(V/R+1) := by
      rw [add_mul, one_mul]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
    _ = U*(V/R) + U + (V/R*R) + R := by ring
    _ ≤ 4 * T^1301 := by have := Nat.div_mul_le_self V R; omega
    _ ≤ T^1302 := by
      rw [show 1302=1301+1 from rfl, pow_succ' T 1301]
      exact Nat.mul_le_mul_right _ hT

private def av (N u : ℕ) : ℕ := N-1-(N-1)/u
private def bv (N v : ℕ) : ℕ := N-1-v
private def block (N : ℕ) (z : ℂ) :=
  cut (av N) (bv N) (cut Nat.minFac Nat.minFac (wave z))

private lemma block_eq {u v : ℕ} (hv : v < N) :
    block N z u v = if v ≤ (N-1)/u ∧ u.minFac ≤ v.minFac then z^(u*v) else 0 := by
  have h₀ := Nat.div_le_self (N-1) u
  have h : av N u ≤ bv N v ↔ v ≤ (N-1)/u := by unfold av bv; omega
  simp only [block,cut,h,wave,ite_and]

private lemma block_bound {U V : ℕ} (hz : IsPrimitiveRoot z R) (hT : 4 ≤ T)
    (hT' : 4^1500 ≤ T) (hU : U ≤ T^1300) (hV : V ≤ T^1300) (h : U*V = T^1501)
    (hr : T^200 ≤ R) (hR : R ≤ T^1002) {S B : Finset ℕ}
    (hS : S ⊆ range U) (hB : B ⊆ range V) {g : ℕ → ℂ} (hg : ∀ u ∈ S, ‖g u‖ ≤ 1) :
    ‖∑ u ∈ S, g u * ∑ v ∈ B, block (T^1500) z u v‖ ≤ (T:ℝ)^1420 := by
  have ht : 0 < T := by omega
  have hl : 2 < T^1500 := lt_of_lt_of_le (by omega : 2 < T)
    (Nat.le_self_pow (by decide) T)
  have hmin : ∀ x < T^1300, Nat.minFac x < T^1500 := by
    intro x hx
    rcases Nat.eq_zero_or_pos x with h₀|h₀
    · simpa [h₀] using hl
    exact (Nat.minFac_le h₀).trans_lt
      (hx.trans_le (Nat.pow_le_pow_right ht (by decide)))
  have ha : ∀ u < U, av (T^1500) u < T^1500 := fun u _ => (Nat.sub_le _ _).trans_lt (Nat.sub_lt (by omega) (by decide))
  have hb : ∀ v < V, bv (T^1500) v < T^1500 := fun v _ => (Nat.sub_le _ _).trans_lt (Nat.sub_lt (by omega) (by decide))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  refine (bilinear hz ((pow_pos ht 200).trans_le hr) ht 1500 _ _ Nat.minFac Nat.minFac ha hb
    (fun u hu => hmin u (hu.trans_le hU)) (fun v hv => hmin v (hv.trans_le hV)) hS hB hg).trans ?_
  have h' := ratios hT hU hV h hr hR
  have he : (4^1500*T)^2 * (U*V) * ((U/R+1)*R*(V/R+1)) ≤ (T^1420)^2 := by
    calc
      _ ≤ (T*T)^2 * T^1501 * T^1302 := by
        rw [h]; gcongr
      _ = T^2807 := by
        rw [← sq T, ← pow_mul, ← pow_add, ← pow_add]
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right ht (by decide)
  exact_mod_cast he

private def coeff (r u : ℕ) : ℂ := if u/u.minFac < r then μ u else 0

private lemma cross_block {u V : ℕ} (hr : 1 ≤ r) (hu : r ≤ u) (hv : V ≤ N)
    (hn' : 0 < N) (hn : N ≤ u*V) :
    ∑ v ∈ Icc 1 ((N-1)/u), (cross r u v : ℂ) * z^(u*v) =
      coeff r u * ∑ v ∈ Ico r V, block N z u v := by
  have hu₀ : 0 < u := hr.trans hu
  have h₁ : (N-1)/u < V := by
    rw [Nat.div_lt_iff_lt_mul hu₀, mul_comm]
    omega
  rw [mul_sum]
  refine sum_bij_ne_zero (fun v _ _ => v) ?_ ?_ ?_ ?_
  · intro v h he
    have hv' := mem_Icc.mp h
    exact mem_Ico.mpr ⟨le_of_not_gt fun ht => he (by simp [cross, ht.not_ge]),
      hv'.2.trans_lt h₁⟩
  · exact fun _ _ _ _ _ _ h => h
  · intro v h he
    have hv' := mem_Ico.mp h
    rw [block_eq (hv'.2.trans_le hv)] at he
    have h₂ : v ≤ (N-1)/u := le_of_not_gt fun ht => he (by simp [ht.not_ge])
    refine ⟨v,mem_Icc.mpr ⟨hr.trans hv'.1,h₂⟩,?_,rfl⟩
    by_cases ha : u.minFac ≤ v.minFac <;> by_cases hb : u/u.minFac < r <;>
      simp [coeff, cross, hu, hv'.1, h₂, ha, hb] at he ⊢
    exact he
  · intro v h he
    have hv' := mem_Icc.mp h
    have hr' : r ≤ v := le_of_not_gt fun ht => he (by simp [cross, ht.not_ge])
    rw [block_eq ((hv'.2.trans_lt h₁).trans_le hv)]
    by_cases h₁ : u.minFac ≤ v.minFac <;> by_cases h₂ : u/u.minFac < r <;>
      simp [cross, coeff, hu, hr', hv'.2, h₁, h₂]

private lemma cross_bound (hz : IsPrimitiveRoot z R) (hT : 4 ≤ T) (hT' : 4^1500 ≤ T)
    (hr : T^200 ≤ R) (hR : R ≤ T^1002) :
    ‖∑ n ∈ range (T^1500), (balanced (T^200) n : ℂ)*z^n‖ ≤ (T:ℝ)^1421 := by
  have ht : 1 < T := by omega
  have ht' : 0 < T := by omega
  let r := T^200
  let N := T^1500
  let s := Ico r (T^1300)
  let F (u v : ℕ) := (cross r u v : ℂ) * z^(u*v)
  have hr₀ : 1 ≤ r := pow_pos ht' 200
  have hn : 0 < N := pow_pos ht' _
  have eq : ∀ n, (balanced r n : ℂ)*z^n = ∑ u ∈ n.divisors, F u (n/u) := by
    intro n
    rw [balanced, Nat.sum_divisorsAntidiagonal, Int.cast_sum, sum_mul]
    refine sum_congr rfl fun u hu => ?_
    simp only [F, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu)]
  have h₀ : ∀ u ∈ s, 0 < u := fun u h => hr₀.trans (mem_Ico.mp h).1
  have h₁ : ∀ u v, 0 < u → 0 < v → u*v < N → F u v ≠ 0 → u ∈ s := by
    intro u v _ _ h e
    have hu : r ≤ u := le_of_not_gt fun hl => e (by simp [F, cross, hl.not_ge])
    have hv : r ≤ v := le_of_not_gt fun hl => e (by simp [F, cross, hl.not_ge])
    refine mem_Ico.mpr ⟨hu,lt_of_not_ge fun hl => h.not_ge ?_⟩
    exact (show N = T^1300*r by rw [show N = T^(1300+200) from rfl, pow_add]).le.trans
      (Nat.mul_le_mul hl hv)
  have hs : ∀ u ∈ s, Nat.log T u ∈ Ico 200 1300 := by
    intro u h
    have hu := (h₀ u h).ne'
    exact mem_Ico.mpr ⟨(Nat.le_log_iff_pow_le ht hu).mpr (mem_Ico.mp h).1,
      (Nat.log_lt_iff_lt_pow ht hu).mpr (mem_Ico.mp h).2⟩
  change ‖∑ n ∈ range N, (balanced r n : ℂ)*z^n‖ ≤ _
  simp_rw [eq]
  rw [sum_div hn s h₀ F h₁, ← sum_fiberwise_of_maps_to hs]
  refine (norm_sum_bound (c := (T:ℝ)^1420) ?_).trans ?_
  · intro i hi
    obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
    let U := T^(i+1)
    let V := T^(1500-i)
    have hu : U ≤ T^1300 := Nat.pow_le_pow_right ht' (by omega)
    have hv : V ≤ T^1300 := Nat.pow_le_pow_right ht' (by omega)
    have h : U*V = T^1501 := by dsimp [U,V]; rw [← pow_add]; congr; omega
    have hv' : V ≤ N := Nat.pow_le_pow_right ht' (Nat.sub_le 1500 i)
    let S := s.filter (fun u => Nat.log T u = i)
    have hS : S ⊆ range U := by
      intro u h'
      have he := (mem_filter.mp h').2
      dsimp [U]
      rw [mem_range, ← he]
      exact Nat.lt_pow_succ_log_self ht u
    have hB : Ico r V ⊆ range V := fun _ h' => mem_range.mpr (mem_Ico.mp h').2
    have hg (u) (_ : u ∈ S) : ‖coeff r u‖ ≤ 1 := by
      unfold coeff
      split
      · exact mu_bound u
      · simp
    refine le_trans (le_of_eq (congrArg _ (sum_congr rfl ?_)))
      (block_bound hz hT hT' hu hv h hr hR hS hB hg)
    intro u h'
    obtain ⟨hm,he⟩ := mem_filter.mp h'
    refine cross_block hr₀ (mem_Ico.mp hm).1 hv' hn ?_
    have hu' := Nat.pow_log_le_self T (h₀ u hm).ne'
    rw [he] at hu'
    apply le_trans _ (Nat.mul_le_mul_right V hu')
    dsimp [V,N]
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  · rw [show (T:ℝ)^1421 = T * (T:ℝ)^1420 by rw [pow_succ' (T:ℝ) 1420]]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show #(Ico 200 1300) ≤ T by simp; omega)

private lemma small_error (hz : ‖z‖ = 1) (hr : 2 ≤ r) (hN : r^3 ≤ N) :
    ‖(∑ n ∈ range N, (primal n : ℂ)*z^n) - (∑ n ∈ range N, (short r n : ℂ)*z^n) -
      ∑ n ∈ range N, (balanced r n : ℂ)*z^n‖ ≤ (r:ℝ)^3 * (1 + (r:ℝ)^3 + (r:ℝ)^3) := by
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  rw [← sum_subset (range_mono hN) (by
    intro n _ hn
    rw [primal_eq_short_add_balanced hr (le_of_not_gt (mt mem_range.mpr hn)),
      Int.cast_add, add_mul, add_sub_cancel_left, sub_self])]
  refine (norm_sum_bound (c := (1 + (r:ℝ)^3 + (r:ℝ)^3)) ?_).trans_eq (by simp)
  intro n hn
  have h₁ : ‖(primal n : ℂ)‖ ≤ 1 := by unfold primal; split <;> simp
  have h₂ : #(n.divisors) ≤ r^3 := by
    apply le_trans (card_le_card (t := range (r^3)) ?_) (card_range _).le
    intro d hd
    exact mem_range.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd))
      (Nat.dvd_of_mem_divisors hd)).trans_lt (mem_range.mp hn))
  have h₃ : ‖(short r n : ℂ)‖ ≤ (r:ℝ)^3 := by
    rw [short, Int.cast_sum]
    refine (norm_sum_bound (fun u _ => mu_bound u)).trans ?_
    rw [mul_one]
    exact_mod_cast (card_filter_le n.divisors (fun d => d < r)).trans h₂
  have h₄ : ‖(balanced r n : ℂ)‖ ≤ (r:ℝ)^3 := by
    rw [balanced, Nat.sum_divisorsAntidiagonal, Int.cast_sum]
    refine (norm_sum_bound (c := 1) ?_).trans ?_
    · intro u _
      dsimp only [cross]
      split
      · exact mu_bound u
      · simp
    · rw [mul_one]; exact_mod_cast h₂
  rw [← sub_mul, ← sub_mul, norm_mul, norm_pow, hz, one_pow, mul_one]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add h₁ h₃)) h₄)

/-- A power saving for an additive character over primes in `[0,T^1500)`.
The order `R` may be any integer in the indicated range. -/
theorem prime_sum (hz : IsPrimitiveRoot z R) (hT : 4 ≤ T) (hT' : 4^1500 ≤ T)
    (hr : T^200 ≤ R) (hR : R ≤ T^1002) :
    ‖∑ n ∈ range (T^1500) with n.Prime, z^n‖ ≤ (T:ℝ)^1430 := by
  have ht : 0 < T := by omega
  have ht₁ : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  have ht₂ := (show 2 ≤ T by omega).trans (Nat.le_self_pow (by decide : 200 ≠ 0) T)
  have h₀ : 0 < T^200 := pow_pos ht _
  have hh : (T^200)^3 ≤ T^1500 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right ht (by decide)
  have h₁ := short_bound h₀ hr (pow_pos ht 1500) hz
  have h₂ := cross_bound hz hT hT' hr hR
  have h₃ := small_error (hz.norm'_eq_one (h₀.trans_le hr).ne') ht₂ hh
  have h : ∀ x y w : ℂ, ‖x‖ ≤ ‖x-y-w‖ + ‖w‖ + ‖y‖ := by
    intro x y w
    have h' := norm_add_le (x-y-w) w
    rw [sub_add_cancel] at h'
    have h'' := norm_add_le (x-y) y
    rw [sub_add_cancel] at h''
    exact h''.trans (add_le_add_left h' _)
  rw [show (∑ n ∈ range (T^1500) with n.Prime, z^n) =
      ∑ n ∈ range (T^1500), (primal n : ℂ)*z^n by
    simp [sum_filter, primal, ite_mul]]
  refine (h _ _ _).trans ((add_le_add (add_le_add h₃ h₂) h₁).trans ?_)
  have a : (T^200)^3 * (1 + (T^200)^3 + (T^200)^3) + T^1421 + T^200*R ≤ T^1430 := by
    have h : 1 ≤ T^600 := pow_pos ht 600
    have h' : T^600 * (1+T^600+T^600) ≤ T*T^1200 := by
      calc
        _ ≤ T^600 * (3*T^600) := Nat.mul_le_mul_left _ (by omega)
        _ = 3*T^1200 := by rw [← mul_assoc, mul_comm _ 3, mul_assoc, ← pow_add]
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have ha : (T^200)^3 * (1 + (T^200)^3 + (T^200)^3) ≤ T^1421 := by
      rw [← pow_mul]
      apply h'.trans
      rw [← pow_succ']
      exact Nat.pow_le_pow_right ht (by decide)
    have hb : T^200*R ≤ T^1421 := by
      apply (Nat.mul_le_mul_left _ hR).trans
      rw [← pow_add]
      exact Nat.pow_le_pow_right ht (by decide)
    apply le_trans _ (Nat.pow_le_pow_right ht (by decide : 1422 ≤ 1430))
    apply le_trans _ ((Nat.mul_le_mul_right (T^1421) (show 3 ≤ T by omega)).trans_eq
      (pow_succ' T 1421).symm)
    omega
  exact_mod_cast a

end Erdos972.Fourier
