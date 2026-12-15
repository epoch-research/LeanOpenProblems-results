import Submission.Forecast

/-! Dyadic averaging of sampled errors over the label products. -/
noncomputable section
namespace E821.Band
open Finset
open scoped Classical
variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι] {P : ℝ} {l B h Z : ℕ}

private def markedProd (I : Finset ι) (x : ℕ) (s : b.Labels ι) : ℝ :=
  if ∀ i ∈ I, s i ∈ b.marks x then (b.prod I s : ℝ) else 0

/-- The harmonic weight cancels each marked prime, even for repeated labels. -/
private lemma markedProd_avg (ok : b.RiskOK ι P l B h Z) (I : Finset ι)
    (x : ℕ) (hx : 0 < x) (hx' : x ≤ 8*Z^2) : (b.labels ι).r (b.markedProd I x) ≤ P := by
  let F (p : b.Pr) : ℝ := if p ∈ b.marks x then (p.val : ℝ) else 0
  have he : b.markedProd I x = fun s => ∏ i ∈ I, F (s i) := by
    funext s
    simp only [markedProd, Band.prod, Nat.cast_prod, F, prod_ite_zero]
    split_ifs <;> rfl
  have hf : b.law.r F = ((b.marks x).card : ℝ) / b.L := by
    have hw (p : b.Pr) : b.law.w p * p.val = 1 / b.L := by
      change (p.val : ℝ)⁻¹ / b.L * p.val = _
      rw [div_mul_eq_mul_div, inv_mul_cancel₀ (by exact_mod_cast (b.pr p).ne_zero)]
    simp only [Law.r, F, mul_ite, mul_zero, sum_ite_mem, univ_inter, hw, sum_const,
      nsmul_eq_mul, ← mul_div_assoc, mul_one]
  rw [he, Links.r_prod b I (fun _ => F), prod_const, hf, div_pow]
  refine (div_le_self (by positivity) (one_le_pow₀ b.mass)).trans (le_trans ?_ (ok.hm x hx hx'))
  exact (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) _).trans
    (pow_le_pow_right₀ (by simp) (Nat.le_succ_of_le (card_le_univ _)))

theorem sample_avg (ok : b.RiskOK ι P l B h Z) (L : ℕ) (hL : Z < 2^L) (hlp : (L:ℝ) ≤ P)
    (I : Finset ι) (hi : I.Nonempty) (J : Finset ℕ) (hj : J ⊆ Ico Z (2*Z))
    (E : ℕ → ℕ → ℝ) (hn : ∀ r x, 0 ≤ E r x)
    (hs : ∀ R : ℕ, 1 ≤ R → R ≤ Z → b.deep R →
      (∑ x ∈ Icc (R*Z) (8*(R*Z)), E (rad B R) x) ≤ (R:ℝ)*Z/P^60) :
    (b.labels ι).r (fun s => ∑ u ∈ J, E (rad B (b.prod I s)) (b.prod I s * (u+h))) ≤
      (Z:ℝ)/P^58 := by
  have hP : 0 < P := lt_of_lt_of_le (by norm_num) ok.big
  let D := (dyads L).filter fun R => R ≤ Z ∧ b.deep R
  let W (s : b.Labels ι) (R x : ℕ) := b.markedProd I x s * (E (rad B R) x / R)
  have hw s R x : 0 ≤ W s R x :=
    mul_nonneg (by unfold markedProd; split <;> positivity) (div_nonneg (hn _ _) (Nat.cast_nonneg _))
  calc
    _ ≤ (b.labels ι).r (fun s => ∑ R ∈ D, ∑ x ∈ Icc (R*Z) (8*(R*Z)), W s R x) := by
      refine (b.labels ι).mono fun s => ?_
      let p := b.prod I s
      let R := 2^p.log2
      have hp : 0 < p := b.prod_pos I s
      have hpz : p ≤ Z := ok.hpr s I
      have hr : 0 < R := by unfold R; positivity
      have hrp : R ≤ p := Nat.log2_self_le hp.ne'
      have hpr : p < 2*R := by unfold R; rw [mul_comm, ← pow_succ]; exact Nat.lt_log2_self
      have he : rad B p = rad B R := by simp only [rad, R, Nat.log2_two_pow]
      have hd : R ∈ D := by
        refine mem_filter.mpr ⟨mem_image.mpr ⟨p.log2, ?_, rfl⟩, hrp.trans hpz, ?_⟩
        · exact mem_range.mpr ((Nat.log2_lt hp.ne').mpr (hpz.trans_lt hL))
        · obtain ⟨i,hii⟩ := hi
          exact ⟨_,(s i).property,(Nat.le_of_dvd hp (dvd_prod_of_mem (fun j => (s j).val) hii)).trans hpr.le⟩
      refine le_trans ?_ (single_le_sum (f := fun R => ∑ x ∈ Icc (R*Z) (8*(R*Z)), W s R x)
        (fun R _ => sum_nonneg fun x _ => hw s R x) hd)
      let g (u : ℕ) := p * (u+h)
      have hinj : Set.InjOn g J := fun _ _ _ _ e =>
        Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hp e)
      have hsub : J.image g ⊆ Icc (R*Z) (8*(R*Z)) := by
        intro x hx
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
        obtain ⟨hu₁, hu₂⟩ := mem_Ico.mp (hj hu)
        have hh := ok.hhz
        refine mem_Icc.mpr ⟨Nat.mul_le_mul hrp (by omega), ?_⟩
        exact (Nat.mul_le_mul hpr.le (show u+h ≤ 4*Z by omega)).trans_eq (by ring)
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hw s R x))
      rw [sum_image hinj]
      refine sum_le_sum fun u _ => ?_
      have hm : ∀ i ∈ I, s i ∈ b.marks (g u) := fun i hi' => (b.marks_mem _ _).mpr
        ((dvd_prod_of_mem (fun j => (s j).val) hi').trans (dvd_mul_right p (u+h)))
      change E (rad B p) (g u) ≤ b.markedProd I (g u) s * (E (rad B R) (g u) / R)
      rw [he, markedProd, if_pos hm, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrp) (hn _ _)
    _ ≤ ∑ _R ∈ D, P * ((Z:ℝ)/P^60) := by
      rw [Law.r_sum]
      refine sum_le_sum fun R hR => ?_
      obtain ⟨hd, hrz, hb⟩ := mem_filter.mp hR
      have hr := dyads_pos hd
      rw [Law.r_sum]
      calc
        _ ≤ P * ((∑ x ∈ Icc (R*Z) (8*(R*Z)), E (rad B R) x) / R) := by
          rw [sum_div, mul_sum]
          refine sum_le_sum fun x hx => ?_
          obtain ⟨hlo, hhi⟩ := mem_Icc.mp hx
          have hx₀ := lt_of_lt_of_le (Nat.mul_pos hr ok.hZ) hlo
          have hx₁ : x ≤ 8*Z^2 := by
            rw [pow_two]
            exact hhi.trans (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right Z hrz))
          unfold W
          rw [Law.r_mul']
          exact mul_le_mul_of_nonneg_right (b.markedProd_avg ok I x hx₀ hx₁)
            (div_nonneg (hn _ _) (Nat.cast_nonneg _))
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right (hs R hr hrz hb)
            (Nat.cast_nonneg R)).trans_eq ?_) hP.le
          rw [mul_div_assoc, mul_div_cancel_left₀ _ (by positivity)]
    _ ≤ _ := by
      have hc : (D.card:ℝ) ≤ P :=
        (Nat.cast_le.mpr ((card_filter_le ..).trans (dyads_card L))).trans hlp
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
      field_simp

end E821.Band
