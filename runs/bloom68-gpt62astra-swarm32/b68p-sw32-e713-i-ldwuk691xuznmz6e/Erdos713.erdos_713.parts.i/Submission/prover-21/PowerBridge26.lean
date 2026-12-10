import FormalConjecturesUtil

/-!
# Transferring power-law peaks to off-peak host orders

If a positive pure power law holds, even a sparse subsequence of high normalized values
forces the same lower bound asymptotically at *every* order. In particular we do not have
to prove the upper bound on the exponent separately. The final lemmas quantify the gap
between orders proportional to `2 * 4^k` and those proportional to `4^j`.
-/
open Filter Asymptotics SimpleGraph
namespace Erdos713.PowerBridge

/-- A frequently attained lower bound on the normalized leading coefficient. -/
def Peak (f : ℕ → ℝ) (b A : ℝ) : Prop :=
  ∀ y < A, ∃ᶠ n : ℕ in atTop, y * (n : ℝ)^b ≤ f n

theorem peak_of_subsequence {f : ℕ → ℝ} {b A : ℝ} {I : Type*} {l : Filter I} [NeBot l]
    {u : I → ℕ} (hu : Tendsto u l atTop) {C : I → ℝ} (hC : Tendsto C l (nhds A))
    (he : ∀ᶠ i in l, C i * (u i : ℝ)^b ≤ f (u i)) : Peak f b A := by
  intro y hy
  apply hu.frequently
  apply Eventually.frequently
  filter_upwards [he, hC.eventually (lt_mem_nhds hy)] with i hi hiy
  exact le_trans (mul_le_mul_of_nonneg_right hiy.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hi

private theorem peak_analysis {f : ℕ → ℝ} {a c b A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hf : f ~[atTop] (fun n : ℕ => c * (n:ℝ)^a)) (hp : Peak f b A) :
    (b ≤ a ∧ (a = b → A ≤ c)) ∧ (∀ y < A, ∀ᶠ n : ℕ in atTop, y * (n:ℝ)^b < f n) := by
  obtain ⟨φ,hφ,hfφ⟩ := isEquivalent_iff_exists_eq_mul.mp hf
  let r (n : ℕ) : ℝ := f n / (n:ℝ)^b
  have hr : r =ᶠ[atTop] (fun n : ℕ => (φ n * c) * (n:ℝ)^(a-b)) := by
    filter_upwards [hfφ,eventually_gt_atTop (0:ℕ)] with n hn hnpos
    have hx : (0:ℝ)<n := by exact_mod_cast hnpos
    change f n = φ n * (c * (n:ℝ)^a) at hn
    dsimp only [r]; rw [hn, Real.rpow_sub hx]; ring
  have hpc : Tendsto (fun n => φ n * c) atTop (nhds c) := by simpa using hφ.mul_const c
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ)^b :=
    (eventually_gt_atTop (0:ℕ)).mono fun n hn => Real.rpow_pos_of_pos (by exact_mod_cast hn) b
  have hpr (z : ℝ) (hz : z < A) : ∃ᶠ n in atTop, z ≤ r n := by
    apply ((hp z hz).and_eventually hpos).mono
    exact fun n hn => (le_div_iff₀ hn.2).mpr hn.1
  have hlift {y : ℝ} (hh : ∀ᶠ n in atTop, y < r n) : ∀ᶠ n : ℕ in atTop, y * (n:ℝ)^b < f n := by
    filter_upwards [hh,hpos] with n hn hd using (lt_div_iff₀ hd).mp hn
  rcases lt_trichotomy a b with hab | rfl | hba
  · have he : Tendsto (fun n : ℕ => (n:ℝ)^(a-b)) atTop (nhds 0) := by
      simpa [neg_sub, Function.comp_def] using (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
    have hzero : Tendsto r atTop (nhds 0) := by simpa using (hpc.mul he).congr' hr.symm
    have hh := ge_of_tendsto_of_frequently hzero (hpr (A/2) (by linarith)); exfalso; linarith
  · have hlim : Tendsto r atTop (nhds c) := hpc.congr' (by simpa using hr.symm)
    have hcA : A ≤ c := by
      by_contra! hh
      have hmiddle := ge_of_tendsto_of_frequently hlim (hpr ((c+A)/2) (by linarith)); linarith
    exact ⟨⟨le_rfl,fun _ => hcA⟩,fun y hy => hlift (hlim.eventually (lt_mem_nhds (hy.trans_le hcA)))⟩
  · have he := (tendsto_rpow_atTop (sub_pos.mpr hba)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    have htop := (hpc.pos_mul_atTop hc he).congr' hr.symm
    exact ⟨⟨hba.le,fun h => (hba.ne' h).elim⟩, fun y _ => hlift (htop.eventually (eventually_gt_atTop y))⟩

/-- With pure power asymptotics, a positive peak bounds the exponent, and at the threshold
bounds the leading constant. -/
theorem peak_constraints {f : ℕ → ℝ} {a c b A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hf : f ~[atTop] (fun n : ℕ => c * (n:ℝ)^a)) (hp : Peak f b A) :
    b ≤ a ∧ (a = b → A ≤ c) := (peak_analysis hc hA hf hp).1

/-- A high normalized limsup at exponent `b` for a pure power law is an asymptotic lower
bound at *all* orders. This includes the case in which the law has exponent greater than `b`. -/
theorem eventually_large {f : ℕ → ℝ} {a c b A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hf : f ~[atTop] (fun n : ℕ => c * (n:ℝ)^a)) (hp : Peak f b A) :
    ∀ y < A, ∀ᶠ n : ℕ in atTop, y * (n:ℝ)^b < f n := (peak_analysis hc hA hf hp).2

/-- The midpoint ratio tends to infinity, so an eventual-in-order result applies to every
sufficiently large midpoint; no distribution of field orders is needed. -/
def midOrder (t k : ℕ) := 2*t*4^k

theorem tendsto_midOrder {t : ℕ} (ht : 0 < t) : Tendsto (midOrder t) atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show 1 < (4:ℕ) by decide)).eventually
    (eventually_ge_atTop B)] with k hk
  exact hk.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*t))

theorem midOrder_gap (t k j : ℕ) : 2*(t*4^j) ≤ midOrder t k ∨ 2*midOrder t k ≤ t*4^j := by
  rcases le_or_gt j k with hj | hj
  · left
    dsimp [midOrder]; rw [mul_assoc]; gcongr; decide
  · right
    calc
      _ = t*4^(k+1) := by simp [midOrder,pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj)

open scoped Classical in
/-- A witness host at every sufficiently large off-peak order. In applications `A` is half
the square root of the clone multiplicity `t`, and `b = 3/2`. -/
theorem exists_mid_host {W : Type*} {H : SimpleGraph W} {a c b A : ℝ} {t : ℕ}
    (hn : H ≠ ⊥) (ht : 0 < t) (hc : 0 < c) (hA : 0 < A)
    (hf : (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop] (fun n : ℕ => c * (n:ℝ)^a))
    (hp : Peak (fun n : ℕ => (extremalNumber n H : ℝ)) b A) {y : ℝ} (hy : y < A) :
    ∀ᶠ k : ℕ in atTop, ∃ G : SimpleGraph (Fin (midOrder t k)), H.Free G ∧
      y * (midOrder t k : ℝ)^b < G.edgeFinset.card := by
  classical
  filter_upwards [(tendsto_midOrder ht).eventually (eventually_large hc hA hf hp y hy)] with k hk
  obtain ⟨G, inst, hext⟩ := exists_isExtremal_free (V:=Fin (midOrder t k)) hn
  refine ⟨G,hext.prop,?_⟩
  rw [← Fintype.card_fin (midOrder t k), ← card_edgeFinset_of_isExtremal_free hext] at hk
  simp only [Fintype.card_fin] at hk
  convert! hk using 6

/-- Coarse numerical exclusion: quotient order near `midOrder t k / t` cannot have its
square root near a power of two, even with ten percent errors at both stages. -/
theorem no_dyadic_root {t k j : ℕ} (ht : 0 < t) {N q : ℝ} (hq : 0 ≤ q) (hN : q*q=N)
    (hlo : (9/10:ℝ) * midOrder t k ≤ t * N) (hhi : (t:ℝ) * N ≤ (11/10:ℝ) * midOrder t k)
    (hqlo : (9/10:ℝ) * q ≤ 2^j) (hqhi : (2:ℝ)^j ≤ (11/10:ℝ)*q) : False := by
  have hmid : 0 < (midOrder t k : ℝ) := by exact_mod_cast (show 0 < midOrder t k from by dsimp [midOrder]; positivity)
  have ht' : 0 ≤ (t:ℝ) := Nat.cast_nonneg _
  have hs : (2:ℝ)^j * 2^j = 4^j := by rw [← mul_pow]; norm_num
  have h1 := mul_le_mul hqlo hqlo (by positivity) (by positivity)
  have h2 := mul_le_mul hqhi hqhi (by positivity) (by positivity)
  have hl : (9/10:ℝ)^2 * N ≤ (4:ℝ)^j := by rw [← hs,← hN]; linarith
  have hr : (4:ℝ)^j ≤ (11/10:ℝ)^2 * N := by rw [← hs,← hN]; linarith
  have hlo' := mul_le_mul_of_nonneg_left hl ht'
  have hhi' := mul_le_mul_of_nonneg_left hr ht'
  rcases midOrder_gap t k j with h | h
  · have hh : 2*((t:ℝ)*4^j) ≤ midOrder t k := by exact_mod_cast h
    linarith
  · have hh : 2*(midOrder t k:ℝ) ≤ (t:ℝ)*4^j := by exact_mod_cast h
    linarith


/-- Dyadic polarity graph count `2e ≥ t² q²(q−1)`, `n=t q²`, `q=2^k`, proves the peak. -/
theorem peak_of_dyadic_count {g : ℕ → ℕ} {t : ℕ} (ht : 0 < t)
    (h : ∀ᶠ k : ℕ in atTop, t^2 * (2^k)^2 * (2^k-1) ≤ 2 * g (t*4^k)) :
    Peak (fun n => (g n : ℝ)) (3/2) (Real.sqrt t / 2) := by
  let u (k : ℕ) := t*4^k
  have hu : Tendsto u atTop atTop := by
    refine tendsto_atTop.2 fun B => ?_
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show 1 < (4:ℕ) by decide)).eventually
      (eventually_ge_atTop B)] with k hk using hk.trans (Nat.le_mul_of_pos_left _ ht)
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)
  have hC : Tendsto (fun k : ℕ => Real.sqrt ↑t / 2 * (1 - ((2:ℝ)^k)⁻¹)) atTop
      (nhds (Real.sqrt ↑t / 2)) := by
    have hh := (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_inv_atTop_zero.comp hpow)
    simpa using (hh.const_mul (Real.sqrt ↑t / 2))
  apply peak_of_subsequence hu hC
  filter_upwards [h] with k hk
  have h4 : (4:ℝ)^k = (2^k)^2 := by rw [← pow_mul, mul_comm k, pow_mul]; norm_num
  have hx : 0 < (u k : ℝ) := by exact_mod_cast (show 0 < u k from by dsimp [u]; positivity)
  have hs : Real.sqrt (u k : ℝ) = Real.sqrt ↑t * 2^k := by
    simp [u, h4,Real.sqrt_mul (Nat.cast_nonneg t),Real.sqrt_sq (by positivity : (0:ℝ)≤2^k)]
  have hthree : (u k:ℝ)^(3/2:ℝ) = Real.sqrt ↑t * 2^k * (u k:ℝ) := by
    rw [show (3/2:ℝ)=1/2+1 by norm_num, Real.rpow_add_one hx.ne', ← Real.sqrt_eq_rpow,hs]
  have h1 : 1 ≤ (2:ℕ)^k := Nat.one_le_two_pow
  have hn : (t:ℝ)^2 * ((2:ℝ)^k)^2 * ((2:ℝ)^k-1) ≤ 2 * (g (t*4^k):ℝ) := by
    exact_mod_cast hk
  calc
    _ = (t:ℝ)^2 * ((2:ℝ)^k)^2 * ((2:ℝ)^k-1) / 2 := by
      rw [hthree]; simp only [u,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,h4]
      field_simp; rw [Real.sq_sqrt (Nat.cast_nonneg t)]; ring
    _ ≤ _ := by linarith

end Erdos713.PowerBridge
