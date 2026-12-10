import Submission.FlagCenterLaw
import Submission.FlagLawDiffuse

/-! # First-moment bounds for stationary-center samples -/
set_option warningAsError true

namespace FlagWalk.Complex
open Finset Function
set_option linter.style.openClassical false
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} (C : FlagWalk.Complex G)

/-- At any fixed center, on either side of any specified sampled flag, a given
ordinary host label has total hit probability at most `p` after positive time. -/
theorem centerCond_label_le (l : ℕ) (hl : 0 < l) {p : ℝ} (hd : C.diffuse p) (W : C.F)
    {N : ℕ} (i : Fin N) (v : V) :
    (∑ s : Fin N → C.F, if (s i).val.1 = v ∨ (s i).val.2 = v then C.centerCondWeight l W s else 0) ≤ p := by
  have marginal := C.centerCondWeight_one l W i
    (fun x => if x.val.1 = v ∨ x.val.2 = v then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at marginal
  exact marginal.trans_le (by simpa only [sum_filter] using C.powK_diffuse l hl hd W v)

theorem centerProb_pair (l : ℕ) {N : ℕ} (i j : Fin N) (hij : i ≠ j) (R : C.F → C.F → Prop) [DecidableRel R] :
    C.centerProb l N (fun s => R (s i) (s j)) =
      ∑ x, ∑ z, if R x z then C.pi x * C.powK (l+l) x z else 0 := by
  calc
    _ = C.centerLaw l N (fun s => if R (s i) (s j) then 1 else 0) := by
      unfold centerProb; apply congrArg (C.centerLaw l N); funext s
      by_cases h : R (s i) (s j) <;> simp [h]
    _ = _ := by simpa only [mul_ite, mul_one, mul_zero] using
                  C.centerLaw_pair l i j hij (fun x z => if R x z then 1 else 0)

private theorem centerProb_le_one (l N : ℕ) (E : (Fin N → C.F) → Prop) : C.centerProb l N E ≤ 1 := by
  calc
    _ ≤ C.centerLaw l N (fun _ => 1) := by
      apply C.centerLaw_mono; intro s; split <;> norm_num
    _ = _ := C.centerLaw_const ..

private theorem centerProb_le_sum_of_cover {I : Type*} [Fintype I] (l N : ℕ)
    (E : (Fin N → C.F) → Prop) (U : I → (Fin N → C.F) → Prop) (cover : ∀ s, E s → ∃ i, U i s) :
    C.centerProb l N E ≤ ∑ i, C.centerProb l N (U i) := by
  unfold centerProb
  rw [← C.centerLaw_sum]
  apply C.centerLaw_mono; intro s
  have nn (i : I) : (0:ℝ) ≤ if U i s then 1 else 0 := ite_nonneg zero_le_one le_rfl
  by_cases e : E s
  · obtain ⟨i,hi⟩ := cover s e
    simpa only [if_pos e, if_pos hi] using single_le_sum (fun i _ => nn i) (mem_univ i)
  · simp only [if_neg e]; exact sum_nonneg fun i _ => nn i

/-- The expectation counts *all ordered* bad pairs. A diagonal contributes at most
one, without any independence assertion there. -/
theorem centerLaw_badPairs_le (l M N : ℕ) (c : ℝ)
    (hmass : (∑ x, ∑ z, if ¬ Compatible C (l+l) M x z then C.pi x * C.powK (l+l) x z else 0) ≤ c) :
    C.centerLaw l N (fun s => (badPairs C (l+l) M s : ℝ)) ≤ (N:ℝ) + (N:ℝ)^2 * c := by
  let E (q : Fin N × Fin N) (s : Fin N → C.F) := ¬ Compatible C (l+l) M (s q.1) (s q.2)
  have c0 : 0 ≤ c := le_trans (sum_nonneg fun x _ => sum_nonneg fun z _ =>
    ite_nonneg (mul_nonneg (C.pi_nonneg x) (C.powK_nonneg (l+l) x z)) le_rfl) hmass
  have bound (i j : Fin N) : C.centerProb l N (E (i,j)) ≤ (if i = j then 1 else 0) + c := by
    by_cases eq : i = j
    · rw [if_pos eq]; exact (C.centerProb_le_one ..).trans (le_add_of_nonneg_right c0)
    · rw [if_neg eq, zero_add]
      exact (C.centerProb_pair l i j eq (fun x z => ¬ Compatible C (l+l) M x z)).trans_le hmass
  have tally (s : Fin N → C.F) : (badPairs C (l+l) M s : ℝ) =
      ∑ q : Fin N × Fin N, if E q s then 1 else 0 := by
    exact natCast_card_filter _ _
  calc
    _ = C.centerLaw l N (fun s => ∑ q : Fin N × Fin N, if E q s then 1 else 0) :=
      congrArg (C.centerLaw l N) (funext tally)
    _ = ∑ q : Fin N × Fin N, C.centerProb l N (E q) := by
      unfold centerProb; rw [← C.centerLaw_sum]
      apply congrArg (C.centerLaw l N); funext s; apply sum_congr rfl; intro q _
      by_cases h : E q s <;> simp [h]
    _ ≤ ∑ q : Fin N × Fin N, ((if q.1 = q.2 then 1 else 0) + c) :=
      sum_le_sum fun q _ => bound q.1 q.2
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [sum_add_distrib, Fintype.sum_ite_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

private theorem center_diffuse_nonneg {p : ℝ} (hd : C.diffuse p) : 0 ≤ p := by
  have pos : 0 < ∑ x, C.pi x := C.pi_sum.trans_gt zero_lt_one
  obtain ⟨W,_,_⟩ := (sum_pos_iff_of_nonneg fun x _ => C.pi_nonneg x).mp pos
  exact (sum_nonneg fun y _ => C.K_nonneg W y).trans (hd W W.val.1)

private theorem centerProb_overlap (l : ℕ) (hl : 0 < l) {N : ℕ} (i j : Fin N) (hij : i ≠ j)
    {p : ℝ} (hd : C.diffuse p) :
    C.centerProb l N (fun s => C.labelHit (C.coordSet (s i)) (s j)) ≤ 2*p := by
  calc
    _ = ∑ x, C.pi x * ∑ z, if C.labelHit (C.coordSet x) z then C.powK (l+l) x z else 0 := by
      rw [C.centerProb_pair l i j hij (fun x z => C.labelHit (C.coordSet x) z)]
      simp only [Finset.mul_sum, mul_ite, mul_zero]
    _ ≤ ∑ x, C.pi x * (2*p) := by
      apply sum_le_sum; intro x _; apply mul_le_mul_of_nonneg_left _ (C.pi_nonneg x)
      simpa [coordSet, (C.inc x.val x.property).ne] using
        C.powK_labelHit_le (l+l) (by omega) hd x (C.coordSet x)
    _ = _ := by rw [← Finset.sum_mul, C.pi_sum, one_mul]

/-- The chance of *any* repeated ordinary host label. Distinct sides of a single
flag never collide, by looplessness. Overlaps of two flags cost only `2p`, not `4p`,
since diffusion counts either side of the flag hitting a specified label. -/
theorem centerProb_repeat_le (l N : ℕ) (hl : 0 < l) {p : ℝ} (hd : C.diffuse p) :
    C.centerProb l N (fun s => ¬ Injective (labels C s)) ≤ 2*(N:ℝ)^2*p := by
  let E (q : Fin N × Fin N) (s : Fin N → C.F) := q.1 ≠ q.2 ∧ C.labelHit (C.coordSet (s q.1)) (s q.2)
  have bound (i j : Fin N) : C.centerProb l N (E (i,j)) ≤ 2*p := by
    by_cases eq : i = j
    · subst j
      simpa [E, centerProb] using (show (0:ℝ) ≤ 2*p by linarith [C.center_diffuse_nonneg hd])
    · simpa [E, eq] using C.centerProb_overlap l hl i j eq hd
  have cover (s : Fin N → C.F) (fail : ¬ Injective (labels C s)) : ∃ q, E q s := by
    obtain ⟨⟨i,a⟩,⟨j,b⟩,eq,ne⟩ := not_injective_iff.mp fail
    change flagCoord (s i).val a = flagCoord (s j).val b at eq
    refine ⟨(i,j), ?_, ?_⟩
    · change i ≠ j; rintro rfl; apply ne; refine Prod.ext rfl ?_
      have dist := (C.inc (s i).val (s i).property).ne
      cases a <;> cases b <;> simp_all [flagCoord]
    · apply C.labelHit_of_coord_mem _ _ b
      rw [← eq]; cases a <;> simp [flagCoord, coordSet]
  calc
    _ ≤ ∑ q, C.centerProb l N (E q) := C.centerProb_le_sum_of_cover l N _ E cover
    _ ≤ ∑ _ : Fin N × Fin N, (2*p) := sum_le_sum fun q _ => bound q.1 q.2
    _ = _ := by simp [Fintype.card_prod, nsmul_eq_mul]; ring

end FlagWalk.Complex
