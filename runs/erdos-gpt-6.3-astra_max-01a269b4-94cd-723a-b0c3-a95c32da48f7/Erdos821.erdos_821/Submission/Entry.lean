import Submission.Trim
import Submission.Merge
import Submission.Long
/-! Merged divisor sequences at the scale of the short and the long averages. -/
noncomputable section
namespace E821
open Finset

lemma sample_stable (V K : ℕ) (hV : 0 < V) (hK : 0 < K) (hk : K ≤ V) (z : ℕ × ℕ)
    (F G : ℕ → ℂ) :
    (∑ n ∈ Icc V (8*V), ‖sample K z F n - sample K z G n‖) ≤
      ∑ n ∈ Icc 1 (16*V), ‖F n - G n‖ := by
  simp only [sample, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  rw [← mul_sum]
  apply (inv_mul_le_iff₀ (by positivity)).mpr
  refine (sum_le_sum (fun n _ => norm_sum_le _ _)).trans ?_
  rw [sum_comm]
  simp only [norm_mul,norm_e,one_mul]
  refine (sum_le_card_nsmul _ _ (∑ n ∈ Icc 1 (16*V), ‖F n - G n‖) ?_).trans_eq ?_
  · intro w hw
    have hs : Set.InjOn (· + w : ℕ → ℕ) (Icc V (8*V)) := (add_left_injective _).injOn
    have hs' : (Icc V (8*V)).image (· + w) ⊆ Icc 1 (16*V) := by
      intro n hn
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
      simp only [mem_Icc] at *; omega
    simpa only [sum_image hs] using (sum_le_sum_of_subset_of_nonneg (f:=fun n => ‖F n - G n‖)
      hs' (fun _ _ _ => norm_nonneg _))
  · simp

namespace Band
variable (b : Band) {P M : ℝ} {Z J G Y t l m L B : ℕ}
  {D S : Finset ℕ} {A : ℕ → ℂ}

lemma Basis.data (d : b.Basis M Z J G Y t D S A) : ∀ n ∈ D, 0 < n ∧ b.clean n :=
  fun n h => ⟨(d.hd n h).1, (d.hd n h).2.1⟩
lemma Basis.cleanS (d : b.Basis M Z J G Y t D S A) : ∀ n ∈ S, b.clean n :=
  fun n h => (d.hj n h).2
lemma Basis.inv (d : b.Basis M Z J G Y t D S A) : b.invariant (clip P (jdv D A S)) := by
  intro p hp n; simp [clip,b.invariant_jdv D S A (d.data b) (d.cleanS b) p hp n]
lemma Basis.val (d : b.Basis M Z J G Y t D S A) (hm : 0 ≤ M) :
    ∀ n, 0 < n → ‖jdv D A S n‖ ≤ M * tau n^6 := jdv_bound hm D S A 4 d.ha

section
variable (o : b.Room P M Z J G Y t l m L B) (d : b.Basis M Z J G Y t D S A)
include o d

lemma merge_size : ∀ n ∈ b.merged D t, 0 < n ∧ 8*n*J*G ≤ Z := by
  intro n hn
  obtain ⟨a,ha,U,hU,he,_⟩ := b.merge_mem D A (d.data b) l t n hn
  have hcp : b.cardP U ≤ Y^t := le_trans (prod_le_pow_card U _ Y (fun p _ => o.maxp _ p.property))
    (Nat.pow_le_pow_right o.hY (mem_filter.mp hU).2)
  rw [he]
  exact ⟨Nat.mul_pos (d.hd a ha).1 (b.cardP_pos U), le_trans (by gcongr) (d.hd _ ha).2.2⟩

lemma basis_range : D ⊆ Icc 1 (16*Z^2) := by
  intro n hn
  have hg : 1 ≤ G := Nat.one_le_cast.mp ((one_le_pow₀ (show 1 ≤ P by linarith [o.big])).trans o.hG)
  refine mem_Icc.mpr ⟨(d.hd _ hn).1,?_⟩
  have hx : n ≤ Z :=
    calc
      _ ≤ n * Y^t := Nat.le_mul_of_pos_right _ (Nat.pow_pos o.hY)
      _ ≤ 8*(n*Y^t)*J*G := (Nat.le_mul_of_pos_left _ (by decide : 0<8)).trans
        ((Nat.le_mul_of_pos_right _ o.hJ).trans (Nat.le_mul_of_pos_right _ hg))
      _ ≤ _ := (d.hd _ hn).2.2
  nlinarith [o.hZ]

lemma merge_mom (i : ℕ) (hi : i ≤ l+m) (r N : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 4)
    (T : Finset ℕ) (hs : T ⊆ b.merged D t) (ht : T ⊆ Icc 1 (2*N)) (hn : N ≤ 2*Z) :
    ∑ n ∈ T, ‖b.mixCoef i A n‖^r ≤ P*N := by
  have hB := o.mid.trans o.slow
  have hB0 : 0 < (B:ℝ) := by linarith
  have hM0 : 0 < M := by linarith [o.mid]
  calc
    _ ≤ ∑ n ∈ T, ((B:ℝ)^8 * tau n^(4*r)) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨a,ha,U,hU,he,he'⟩ := b.merge_mem D A (d.data b) i t n (hs hn)
      have hu : tau a ≤ tau n := tau_dvd (by rw [he]; exact dvd_mul_right _ _) (mem_Icc.mp (ht hn)).1
      rw [he',norm_mul,Complex.norm_real,Real.norm_eq_abs]
      have hv : ‖A a‖ ≤ B * tau n^4 := (d.ha _ ha).trans
        (mul_le_mul o.slow (pow_le_pow_left₀ (tau_nonneg _) hu _) (by positivity) (by positivity))
      refine (pow_le_pow_left₀ (by positivity) (mul_le_mul (o.score_bound b i hi _) hv
        (norm_nonneg _) hB0.le) r).trans ?_
      rw [← mul_assoc,← pow_two,mul_pow,← pow_mul,← pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega))
        (pow_nonneg (tau_nonneg _) _)
    _ ≤ (B:ℝ)^8 * ((2*N:ℕ)*M) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg ht
        (fun n _ _ => pow_nonneg (tau_nonneg n) _)).trans (o.htau.sum _ (by nlinarith [o.hZ]) _ (by omega)))
        (by positivity)
    _ ≤ _ := by
      push_cast
      rcases eq_or_ne N 0 with rfl|h
      · simp
      have : 0 < P := by linarith [o.big]
      have := Nat.pos_of_ne_zero h
      grow [o.fast,o.slow,hB]

lemma dens_bd (q : ℕ) : ‖jden D A S q‖ ≤ P := by
  have hb := o.mid.trans o.slow
  refine (jden_bound o.htau D S A (b.basis_range o d) d.hs d.ha _).trans ?_
  exact ((pow_le_pow_left₀ (by linarith [o.mid]) o.slow _).trans
    (pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 100))).trans o.fast

lemma merge_density (i : ℕ) (hi : i ≤ l+m) {z : ℕ × ℕ} (hz : z ∈ freq (B^20)) :
    ‖jden (b.merged D t) (b.mixCoef i A) S z.1 - b.center D S A z.1‖ ≤ 1/P^99 := by
  have h := freq_pos hz
  rw [center,b.merge_den D S A (d.data b) (d.cleanS b) i t _ h.1
    (fun p hp => h.2.trans_lt (o.minp p hp)), ← sub_mul,norm_mul,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  have hp : 0 < P := by linarith [o.big]
  exact (mul_le_mul (o.ave i hi) (b.dens_bd o d _) (norm_nonneg _) (by positivity)).trans_eq (by field_simp)

lemma merge_gap (i : ℕ) (hi : i ≤ l+m) (N : ℕ) (hn : N ≤ 16*Z^2) :
    ∑ n ∈ Icc 1 N, ‖b.field i (clip P (jdv D A S)) n - jdv (b.merged D t) (b.mixCoef i A) S n‖ ≤
      (N:ℝ)/P^90 := by
  simp only [b.merge_value D S A (d.data b) (d.cleanS b)]
  exact b.merge_close o i hi _ (d.val b (by linarith [o.mid])) N hn
end
end Band
end E821
