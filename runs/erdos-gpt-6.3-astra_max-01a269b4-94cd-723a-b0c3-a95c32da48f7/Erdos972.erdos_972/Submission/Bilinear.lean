import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Finite Fourier estimates. The second moment on rectangles can also be used
for sums over regions cut out by ordering two projections. The proof uses a
recursive decomposition of the order relation and does not require the
projections to be injective.
-/

noncomputable section
namespace Erdos972.Fourier
open Finset
open scoped ComplexConjugate

variable {z : ℂ} {R U V : ℕ}

lemma sum_full (hz : z ^ R = 1) (hne : z ≠ 1) : ∑ i ∈ range R, z^i = 0 := by
  have h := geom_sum_mul z R
  rw [hz, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)

lemma periodic_sum_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (hf : ∀ i, f (R + i) = f i) (m : ℕ) :
    ∑ i ∈ range (m * R), f i = m • ∑ i ∈ range R, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, add_comm, sum_range_add]
    simp only [hf, ih, succ_nsmul, add_comm]

lemma geom_bound (hR : 0 < R) (hz : z^R = 1) (hne : z ≠ 1) (N : ℕ) :
    ‖∑ i ∈ range N, z^i‖ ≤ R := by
  have hu : ‖z‖ = 1 := by
    obtain ⟨k,hk,h⟩ := IsPrimitiveRoot.exists_pos hz hR.ne'
    exact h.norm'_eq_one hk.ne'
  have hp (i : ℕ) : z^(R+i) = z^i := by rw [pow_add, hz, one_mul]
  have h := periodic_sum_mul (fun i => z^i) hp (N/R)
  rw [sum_full hz hne, smul_zero] at h
  rw [← Nat.mod_add_div' N R, sum_range_add]
  simp only [pow_add, ← mul_sum, h, mul_zero, add_zero]
  apply (norm_sum_le _ _).trans
  simpa [norm_pow, hu] using (show (↑(N%R) : ℝ) ≤ R by exact_mod_cast (Nat.mod_lt N hR).le)

lemma pow_mod (hz : IsPrimitiveRoot z R) (i : ℕ) : z ^ (i % R) = z^i := by
  calc
    _ = z^(i%R + R*(i/R)) := by rw [pow_add, pow_mul, hz.pow_eq_one, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

lemma orthog (hR : 0 < R) (hz : IsPrimitiveRoot z R) (v w : ℕ) :
    ∑ u ∈ range R, z^(u*v) * conj (z^(u*w)) =
      if v%R = w%R then (R : ℂ) else 0 := by
  have h (i : ℕ) : z^i * conj (z^i) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hz.norm'_eq_one hR.ne',
      one_pow, one_pow, Complex.ofReal_one]
  simp only [mul_comm _ v, mul_comm _ w, pow_mul, map_pow _ (z^w), ← mul_pow]
  split
  next he =>
    have hvw : z^v = z^w := by rw [← pow_mod hz v, he, pow_mod hz]
    simp only [hvw, h, one_pow]
    simp
  next hn =>
    refine sum_full ?_ ?_
    · have hp (i : ℕ) : (z^i)^R = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
      rw [mul_pow, ← map_pow, hp, hp, map_one, one_mul]
    · intro he
      apply hn
      refine hz.pow_inj (Nat.mod_lt _ hR) (Nat.mod_lt _ hR) ?_
      rw [pow_mod hz, pow_mod hz]
      calc
        _ = z^v * (z^w * conj (z^w)) := by rw [h w, mul_one]
        _ = z^w := by rw [mul_comm (z^w), ← mul_assoc, he, one_mul]

def wave (z : ℂ) (u v : ℕ) : ℂ := z^(u*v)

def second (U : ℕ) (s : Finset ℕ) (f : ℕ → ℕ → ℂ) : ℝ :=
  ∑ u ∈ range U, ‖∑ v ∈ s, f u v‖^2

lemma moment (hR : 0 < R) (hz : IsPrimitiveRoot z R) (s : Finset ℕ) :
    second R s (wave z) = ∑ v ∈ s, (R : ℝ) * #{w ∈ s | v%R = w%R} := by
  apply Complex.ofReal_injective
  simp only [second, wave, Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj, map_sum, sum_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  simp only [orthog hR hz, ← sum_filter, sum_const, nsmul_eq_mul]
  rw [mul_comm]

lemma residue_card {s : Finset ℕ} (hs : s ⊆ range V) (R v : ℕ) :
    #{w ∈ s | v%R = w%R} ≤ V/R + 1 := by
  rw [← card_range (V/R + 1)]
  refine card_le_card_of_injOn (fun w => w/R) ?_ ?_
  · intro w hw
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_range.mp (hs (mem_filter.mp hw).1)).le))
  · intro w hw w' hw' he
    have h := (mem_filter.mp hw).2.symm.trans (mem_filter.mp hw').2
    exact (Nat.mod_add_div w R).symm.trans
      ((congrArg₂ (· + ·) h (congrArg (R * ·) he)).trans (Nat.mod_add_div w' R))

lemma wave_second (hR : 0 < R) (hz : IsPrimitiveRoot z R) (U : ℕ)
    {s : Finset ℕ} (hs : s ⊆ range V) :
    second U s (wave z) ≤ (↑(U/R+1) : ℝ) * R * ↑(V/R+1) * #s := by
  let f (u : ℕ) := ‖∑ v ∈ s, wave z u v‖^2
  have hp (u : ℕ) : f (R+u) = f u := by
    simp only [f, wave, add_mul, pow_add, pow_mul z R, hz.pow_eq_one, one_pow, one_mul]
  have hU : U ≤ (U / R + 1) * R :=
    ((Nat.div_lt_iff_lt_mul hR).mp (lt_add_one (U/R))).le
  calc
    second U s (wave z) ≤ ∑ u ∈ range ((U/R+1)*R), f u :=
      sum_le_sum_of_subset_of_nonneg (range_mono hU) fun _ _ _ => sq_nonneg _
    _ = (↑(U/R+1) : ℝ) * second R s (wave z) := by
      rw [periodic_sum_mul f hp, nsmul_eq_mul]
      rfl
    _ ≤ (↑(U/R+1) : ℝ) * ∑ _ ∈ s, (R : ℝ) * ↑(V/R+1) := by
      rw [moment hR hz]
      gcongr with v _
      exact residue_card hs _ v
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

variable {T : ℕ} {C : ℝ} {f : ℕ → ℕ → ℂ}

/-- The estimate is uniform on subsets of the columns. -/
def Estimate (U V : ℕ) (C : ℝ) (f : ℕ → ℕ → ℂ) : Prop :=
  ∀ ⦃s⦄, s ⊆ range V → second U s f ≤ C * #s

def cut (a b : ℕ → ℕ) (f : ℕ → ℕ → ℂ) (u v : ℕ) : ℂ :=
  if a u ≤ b v then f u v else 0

private lemma cut_step {d : ℕ} (a b : ℕ → ℕ) (s : Finset ℕ) (u : ℕ) :
    ∑ v ∈ s, cut a b f u v =
      (∑ v ∈ s with a u/d < b v/d, f u v) +
      (∑ v ∈ s with b v/d = a u/d, cut (fun u => a u%d) (fun v => b v%d) f u v) := by
  simp only [cut, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rcases lt_trichotomy (a u/d) (b v/d) with h|h|h
  · simp [h, h.ne', (Nat.lt_of_div_lt_div h).le]
  · have he : a u ≤ b v ↔ a u%d ≤ b v%d := by
      have ha := Nat.mod_add_div (a u) d
      rw [h] at ha
      have hb := Nat.mod_add_div (b v) d
      omega
    simp [h, he]
  · simp [h.not_gt, h.ne, (Nat.lt_of_div_lt_div h).not_ge]

private lemma norm_add_sq (x y : ℂ) : ‖x+y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  linarith [sq_nonneg (‖x‖ - ‖y‖)]

private lemma cut_fiber {d : ℕ} (a b : ℕ → ℕ) (s : Finset ℕ) (i : ℕ) :
    ∑ u ∈ range U with a u/d = i, ‖∑ v ∈ s, cut a b f u v‖^2 ≤
      2 * (second U (s.filter (fun v => i < b v/d)) f +
           second U (s.filter (fun v => b v/d = i))
            (cut (fun u => a u%d) (fun v => b v%d) f)) := by
  simp only [second, ← sum_add_distrib, mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun u => a u/d = i) _)
    (fun _ _ _ => by positivity))
  refine sum_le_sum fun u hu => ?_
  rw [cut_step (d := d), (mem_filter.mp hu).2]
  exact norm_add_sq _ _

lemma Estimate.cut_le (he : Estimate U V C f) (hc : 0 ≤ C) (ht : 0 < T) (k : ℕ)
    (a b : ℕ → ℕ) (ha : ∀ u < U, a u < T^k) (hb : ∀ v < V, b v < T^k) :
    Estimate U V (4^k * T * C) (cut a b f) := by
  induction k generalizing a b with
  | zero =>
    intro s hs
    have eq : second U s (cut a b f) = second U s f := by
      refine sum_congr rfl fun u hu => ?_
      have hz : a u = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
        (by simpa using ha u (mem_range.mp hu)))
      simp only [cut, hz, zero_le, ite_true]
    rw [eq, pow_zero, one_mul]
    apply (he hs).trans
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hc (by exact_mod_cast ht)) (by positivity)
  | succ k ih =>
    intro s hs
    let d := T^k
    have hd : 0 < d := pow_pos ht _
    have hA : ∀ u ∈ range U, a u/d ∈ range T := by
      intro u hu
      rw [mem_range, Nat.div_lt_iff_lt_mul hd]
      simpa only [pow_succ'] using ha u (mem_range.mp hu)
    have hB : ∀ v ∈ s, b v/d ∈ range T := by
      intro v hv
      rw [mem_range, Nat.div_lt_iff_lt_mul hd]
      simpa only [pow_succ'] using hb v (mem_range.mp (hs hv))
    have e := ih (fun u => a u%d) (fun v => b v%d) (fun _ _ => Nat.mod_lt _ hd)
      (fun _ _ => Nat.mod_lt _ hd)
    have hsum : (∑ i ∈ range T, (↑(#{v ∈ s | b v/d = i}) : ℝ)) = #s := by
      simpa only [sum_const, nsmul_eq_mul, mul_one] using
        sum_fiberwise_of_maps_to hB (fun _ => (1 : ℝ))
    calc
      _ = ∑ i ∈ range T, ∑ u ∈ range U with a u/d = i, ‖∑ v ∈ s, cut a b f u v‖^2 :=
        (sum_fiberwise_of_maps_to hA _).symm
      _ ≤ ∑ i ∈ range T, 2*(C * #s + (4^k * T * C) * #{v ∈ s | b v/d = i}) := by
        refine sum_le_sum fun i _ => (cut_fiber a b s i).trans ?_
        gcongr
        · exact (he ((filter_subset _ _).trans hs)).trans
            (mul_le_mul_of_nonneg_left (by exact_mod_cast card_filter_le _ _) hc)
        · exact e ((filter_subset _ _).trans hs)
      _ = 2 * ((T:ℝ) * (C * #s) + 4^k * T * C * #s) := by
        rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, card_range,
          ← mul_sum, hsum]
      _ ≤ _ := by
        rw [pow_succ]
        have h4 : (1 : ℝ) ≤ 4^k := one_le_pow₀ (by norm_num)
        linarith [mul_le_mul_of_nonneg_right h4
          (show 0 ≤ (T:ℝ) * C * #s by positivity)]

lemma Estimate.bound (he : Estimate U V C f) (hc : 0 ≤ C)
    {S B : Finset ℕ} (hS : S ⊆ range U) (hB : B ⊆ range V)
    {g : ℕ → ℂ} (hg : ∀ u ∈ S, ‖g u‖ ≤ 1) :
    ‖∑ u ∈ S, g u * ∑ v ∈ B, f u v‖^2 ≤ (U : ℝ) * (C * V) := by
  have h : ‖∑ u ∈ S, g u * ∑ v ∈ B, f u v‖ ≤ ∑ u ∈ S, ‖∑ v ∈ B, f u v‖ := by
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun u hu => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hg u hu)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (sq_sum_le_card_mul_sum_sq.trans ?_)
  apply mul_le_mul _ _ (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  · exact_mod_cast (card_le_card hS).trans (card_range _).le
  · apply le_trans (sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => sq_nonneg _)
    apply (he hB).trans
    gcongr
    exact (card_le_card hB).trans (card_range _).le

/-- General bilinear estimate with two ordering constraints. -/
theorem bilinear (hz : IsPrimitiveRoot z R) (hR : 0 < R) (ht : 0 < T) (k : ℕ)
    (a b c d : ℕ → ℕ) (ha : ∀ u < U, a u < T^k) (hb : ∀ v < V, b v < T^k)
    (hc : ∀ u < U, c u < T^k) (hd : ∀ v < V, d v < T^k)
    {S B : Finset ℕ} (hS : S ⊆ range U) (hB : B ⊆ range V)
    {g : ℕ → ℂ} (hg : ∀ u ∈ S, ‖g u‖ ≤ 1) :
    ‖∑ u ∈ S, g u * ∑ v ∈ B, cut a b (cut c d (wave z)) u v‖^2 ≤
      ((4:ℝ)^k*T)^2 * (U*V) * ↑((U/R+1)*R*(V/R+1)) := by
  have he : Estimate U V (↑(U/R+1) * (R:ℝ) * ↑(V/R+1)) (wave z) :=
    fun _ hs => wave_second hR hz U hs
  have he' := he.cut_le (by positivity) ht k c d hc hd
  refine ((he'.cut_le (by positivity) ht k a b ha hb).bound
    (by positivity) hS hB hg).trans_eq ?_
  push_cast
  ring

end Erdos972.Fourier
