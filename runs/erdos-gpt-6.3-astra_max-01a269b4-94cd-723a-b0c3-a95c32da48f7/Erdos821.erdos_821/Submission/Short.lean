import Submission.Triple
import Submission.Partition
import Submission.BoxScales

/-! A short-interval theorem for divisor sums with a short prime convolution. -/
noncomputable section
namespace E821
open Finset Real
open scoped ComplexConjugate

lemma dual_norm_sum {α : Type} (I : Finset α) (F : α → ℂ) (M : ℝ)
    (h : ∀ f : α → ℂ, (∀ x ∈ I, ‖f x‖ ≤ 1) → ‖∑ x ∈ I, f x * F x‖ ≤ M) :
    ∑ x ∈ I, ‖F x‖ ≤ M := by
  let f x := conj (F x) / ‖F x‖
  have hf : ∀ x ∈ I, ‖f x‖ ≤ 1 := by
    intro x _
    simp only [f,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_norm]
    exact div_self_le_one _
  have he x : f x * F x = (‖F x‖:ℂ) := by
    rw [show f x = _ from rfl,div_mul_eq_mul_div,Complex.conj_mul']
    by_cases hx : F x = 0
    · simp [hx]
    · have hn : (‖F x‖:ℂ) ≠ 0 := by simp [hx]
      field_simp
  have hu := h f hf
  rw [sum_congr rfl (fun i _ => he i), ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_of_nonneg (sum_nonneg fun x _ => norm_nonneg _)] at hu
  exact hu

lemma window_sum (V K : ℕ) (hK : 1 ≤ K) (hk : K ≤ V) (f F : ℕ → ℂ) (z : ℕ × ℕ) (c : ℂ) :
    (∑ x ∈ Icc V (8*V), f x * (sample K z F x - c)) =
    ∑ n ∈ Icc V (16*V), window (Icc V (8*V)) K f n * (e ((n:ℝ)*ratf z) * F n - c) := by
  have h0 : (K:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hK)
  have he (x : ℕ) : sample K z F x - c =
      (K:ℂ)⁻¹ * ∑ w ∈ Icc 1 K, (e (((x+w:ℕ):ℝ)*ratf z) * F (x+w) - c) := by
    rw [sample, sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul,mul_sub,inv_mul_cancel_left₀ h0]
  simp only [he, window, mul_sum, sum_mul]
  rw [sum_comm (s:=Icc V (16*V))]
  refine sum_congr rfl fun x hx => ?_
  simp only [mem_Icc] at hx
  refine sum_of_injOn (fun w => x + w) (add_right_injective _).injOn ?_ ?_ ?_
  · intro w hw; simp only [SetLike.mem_coe,mem_Icc] at *; omega
  · intro n _ hn
    have hnx : n ∉ Ioc x (x+K) := by
      intro h; rw [mem_Ioc] at h; exact hn ⟨n-x, mem_Icc.mpr (by omega), by dsimp; omega⟩
    simp [hnx]
  · intro w hw
    rw [if_pos (show x+w ∈ Ioc x (x+K) from mem_Ioc.mpr (by rw [mem_Icc] at hw; omega))]
    ring

structure ShortOK (P : ℝ) (L V J G Q : ℕ) : Prop where
  big : 1000 ≤ P
  hV : 1 ≤ V
  hL : 16*V < 2^L
  hLP : (L:ℝ) ≤ P
  hJ : 1 ≤ J
  hG : 2 ≤ G
  boxes : ∀ R H q : ℕ, 1 ≤ R → G ≤ H → R*J*H ≤ 16*V → 1 ≤ q → q ≤ Q →
    ∃ s U : ℕ, BoxOK P J R H q s U

variable {P : ℝ} {L V J G Q : ℕ}

lemma dyads_card (L : ℕ) : (dyads L).card ≤ L := card_image_le.trans_eq (card_range _)
lemma dyads_pos {i L : ℕ} (hi : i ∈ dyads L) : 0 < i := by
  obtain ⟨j, _, rfl⟩ := mem_image.mp hi; positivity

/-- Power saving in the mean absolute discrepancy in moving additive windows. -/
theorem short (ok : ShortOK P L V J G Q) (D S : Finset ℕ) (A : ℕ → ℂ)
    (hd : ∀ d ∈ D, 0 < d ∧ 8*d*J*G ≤ V) (hs : S ⊆ dy J) (hpr : ∀ p ∈ S, p.Prime)
    (ha : ∀ R : ℕ, (∑ n ∈ D ∩ dy R, ‖A n‖^4) ≤ P*R)
    (K : ℕ) (hk : P^150 * J ≤ (K:ℝ)) (hk' : K ≤ V) (z : ℕ × ℕ) (hz : z ∈ freq Q) :
    ∑ x ∈ Icc V (8*V), ‖sample K z (jdv D A S) x - jden D A S z.1‖ ≤ (V:ℝ)/P^100 := by
  have hp := ok.big
  have hp0 : 0 < P := by linarith
  have hj : 0 < J := ok.hJ
  have hg : 0 < G := by have := ok.hG; omega
  have hv : 0 < V := ok.hV
  have hk0 : 0 < K := by exact_mod_cast (show (0:ℝ) < K from lt_of_lt_of_le (by positivity) hk)
  have hsz (d : ℕ) (h : d ∈ D) : 2*d*J ≤ V := le_trans (by
    have hh : 2*d*J ≤ 8*d*J := Nat.mul_le_mul_right J (by omega)
    exact hh.trans (Nat.le_mul_of_pos_right _ hg)) (hd d h).2
  have hd' : D ⊆ Icc 1 (16*V) := fun d h => mem_Icc.mpr ⟨(hd d h).1,
    by have := (Nat.le_mul_of_pos_right (2*d) hj).trans (hsz d h); omega⟩
  apply dual_norm_sum
  intro f hf
  rw [window_sum V K hk0 hk', partition_eq L V J hv ok.hL D S A hd' hs hsz]
  · have hq := (mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).1)
    let E := fun R H => onbox (D ∩ dy R) A S z (window (Icc V (8*V)) K f) H
    have he R (hr : R ∈ dyads L) H (hh : H ∈ slabs L V R J) : ‖E R H‖ ≤ (V:ℝ)/P^105 := by
      rcases (D ∩ dy R).eq_empty_or_nonempty with hem | ⟨d,h⟩
      · simp only [E,onbox,hem,sum_empty,norm_zero]; positivity
      obtain ⟨hd0,hdr⟩ := mem_inter.mp h
      obtain ⟨_, h1,h2⟩ := mem_filter.mp hh
      have hgh : G ≤ H := by
        apply le_of_mul_le_mul_left _ (show 0 < 8*R*J from by have := dyads_pos hr; positivity)
        exact (Nat.mul_le_mul_right G (Nat.mul_le_mul_right J (Nat.mul_le_mul_left 8
          (mem_Ico.mp hdr).1))).trans ((hd d hd0).2.trans h1)
      obtain ⟨s,U,ho⟩ := ok.boxes R H z.1 (dyads_pos hr) hgh h2 hq.1 hq.2
      have hm (D' S') (ha' : D' ⊆ D ∩ dy R) (hs' : S' ⊆ S) (b : ℕ) :
          ‖box D' S' A H z.1 b (window (Icc V (8*V)) K f)‖ ≤ (R:ℝ)*J*H/P^110 := by
        have hA := (sum_le_sum_of_subset_of_nonneg ha' (fun _ _ _ => by positivity)).trans (ha R)
        have hr' := Subset.trans ha' inter_subset_right
        have hjs := Subset.trans hs' hs
        exact box_window ho D' S' hr' hjs A (moment_one P (by linarith) D' hr' A hA) b
          (triple_ms ho D' S' hr' hjs (fun p h => hpr p (hs' h)) A hA b) _ _ _ hf hk
      refine (combine _ _ A _ _ Q z hz _ hm).trans ?_
      have h2' : (R:ℝ)*J*H ≤ 16*V := by exact_mod_cast h2
      have hR := dyads_pos hr
      have hH := hg.trans_le hgh
      have hq0 : 0 < z.1 := hq.1
      grow [show 2 ≤ P by linarith, ho.hq', h2', show 16 ≤ P by linarith]
    have hcl : ((dyads L).card:ℝ) ≤ P := (Nat.cast_le.mpr (dyads_card L)).trans ok.hLP
    calc
      _ ≤ ∑ R ∈ dyads L, P * ((V:ℝ)/P^105) := by
        refine norm_sum_le_of_le _ fun R hr => ?_
        refine (norm_sum_le_of_le _ (n:=fun _ => (V:ℝ)/P^105) (he R hr)).trans ?_
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_filter_le ..)).trans hcl) (by positivity)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right hcl (by positivity)).trans ?_
        grow [show 2 ≤ P by linarith]
  · intro n hn
    rw [window, sum_eq_zero, mul_zero]
    intro x hx
    exact if_neg (by simp only [mem_Icc,mem_Ioc] at *; omega)

end E821
