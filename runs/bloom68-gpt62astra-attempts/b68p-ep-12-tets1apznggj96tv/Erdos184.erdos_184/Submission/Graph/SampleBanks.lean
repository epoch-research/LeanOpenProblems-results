import Submission.Graph.SampleBounds

/-!
# Vertex banks for a fixed family of large witnesses

`bank_coloring_of_budget` is finite and works for any number of colors. For
fixed `b > 0`, `vertex_bank_coloring` discharges its budget at exponents
`.97, .96`. `vertex_banks` returns the disjoint nonempty banks themselves.
-/

namespace CyclePartition.Sample

open Finset Real Filter

/-- In a single coloring, each bank receives at least a quarter of its
expected count from *every* witness, provided the total tail budget fits. -/
theorem bank_coloring_of_budget {α η : Type*} (b : ℕ) [NeZero b]
    (H : Finset α) (I : Finset η) (A : η → Finset α) (hA : ∀ i ∈ I, A i ⊆ H)
    (m : ℝ) (hm : ∀ i ∈ I, m ≤ (A i).card)
    (budget : I.card * (b : ℝ) * exp (-(m / (4*b))) < 1) :
    ∃ c : α → Fin b, ∀ i ∈ I, ∀ j : Fin b,
      (A i).card / (4*(b : ℝ)) ≤ (((A i).filter fun x => c x = j).card : ℝ) := by
  classical
  have hb : 0 < (b : ℝ) := Nat.cast_pos.mpr (NeZero.pos b)
  have heq (v : ℝ) : v / (4*b) = v * (b : ℝ)⁻¹ / 4 := by field_simp
  let J := I ×ˢ (univ : Finset (Fin b))
  let a := fun z : η × Fin b => A z.1
  let V := fun z : η × Fin b => -((a z).card / (4*(b : ℝ)))
  obtain ⟨c, hc⟩ := exists_coloring H J a (fun z hz => hA _ (mem_product.mp hz).1)
    Prod.snd (fun _ => (b : ℝ)⁻¹) (fun _ => (inv_pos.mpr hb).le) (by simp [hb.ne'])
    (fun _ => -1) V (by
      apply lt_of_le_of_lt _ budget
      calc ∑ z ∈ J, exp ((a z).card * (b : ℝ)⁻¹ * (exp (-1) - 1) - V z)
           ≤ ∑ z ∈ J, exp (-(m / (4*b))) := by
             apply sum_le_sum
             intro z hz
             apply exp_le_exp.mpr
             apply (lowerExponent_le (mul_nonneg (Nat.cast_nonneg _) (inv_pos.mpr hb).le)
               (le_of_eq (heq (a z).card))).trans
             rw [neg_div, ← heq]
             exact neg_le_neg (div_le_div_of_nonneg_right (hm _ (mem_product.mp hz).1) (by positivity))
           _ = _ := by simp [J])
  refine ⟨c, fun i hi j => ?_⟩
  have h := hc (i,j) (mem_product.mpr ⟨hi, mem_univ _⟩)
  change -1 * (((A i).filter fun x => c x = j).card : ℝ) < -((A i).card / (4*(b : ℝ))) at h
  linarith

/-- The three numerical requirements for the `.97`-to-`.96` bank regime. -/
theorem eventually_bank_scales (b : ℕ) [NeZero b] : ∀ᶠ n : ℕ in atTop,
    1 ≤ n ∧ (n : ℝ)^(0.96 : ℝ) ≤ (n : ℝ)^(0.97 : ℝ) / (4*b) ∧
    3*(n : ℝ)^2*b * exp (-((n : ℝ)^(0.97 : ℝ) / (4*b))) < 1 := by
  have hb : 0 < (b : ℝ) := Nat.cast_pos.mpr (NeZero.pos b)
  filter_upwards [eventually_gt_atTop (3*b),
    eventually_const_le_rpow (4*(b : ℝ)) (by norm_num : (0:ℝ) < 0.01),
    eventually_mul_log_le_rpow (12*b) (by positivity) (by norm_num : (0:ℝ) < 0.97)] with n hn hg hl
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbn : 3*(b : ℝ) < n := by exact_mod_cast hn
  refine ⟨by omega, (le_div_iff₀ (by positivity)).mpr ?_, ?_⟩
  · calc (n : ℝ)^(0.96 : ℝ) * (4*b) ≤ (n : ℝ)^ (0.96 : ℝ) * (n : ℝ)^(0.01 : ℝ) :=
           mul_le_mul_of_nonneg_left hg (rpow_pos_of_pos hn0 _).le
         _ = _ := by rw [← rpow_add hn0]; norm_num
  · have hcost : 3 * log n ≤ (n : ℝ) ^ (0.97 : ℝ) / (4*b) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith only [hl])
    calc 3*(n : ℝ)^2*b * exp (-((n : ℝ)^(0.97 : ℝ) / (4*b)))
         ≤ 3*(n : ℝ)^2*b * exp (-(3 * log n)) := by gcongr
         _ = (3*(b : ℝ)) / n := by
           rw [exp_neg, show (3:ℝ) * log n = (3:ℕ) * log n by norm_num, exp_nat_mul, exp_log hn0]
           field_simp
         _ < 1 := (div_lt_one hn0).mpr hbn

/-- Polynomially many indexed witnesses (repetitions allowed), in a single
coloring. In particular this applies to `b = 3`, `4`, or `256`. -/
theorem vertex_bank_coloring {α η : Type*} (b : ℕ) [NeZero b] : ∃ N : ℕ,
    ∀ (H : Finset α) (I : Finset η) (A : η → Finset α), N ≤ H.card →
      I.card ≤ 3 * H.card^2 → (∀ i ∈ I, A i ⊆ H) →
      (∀ i ∈ I, (H.card : ℝ)^(0.97 : ℝ) ≤ (A i).card) →
      ∃ c : α → Fin b, ∀ i ∈ I, ∀ j : Fin b,
        (H.card : ℝ)^(0.96 : ℝ) ≤ (((A i).filter fun x => c x = j).card : ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_bank_scales b)
  refine ⟨N, fun H I A hH hI hA hm => ?_⟩
  obtain ⟨_, hT, hbudget⟩ := hN H.card hH
  have hI' : (I.card : ℝ) ≤ 3*(H.card : ℝ)^2 := by exact_mod_cast hI
  obtain ⟨c, hc⟩ := bank_coloring_of_budget b H I A hA _ hm (lt_of_le_of_lt (by gcongr) hbudget)
  exact ⟨c, fun i hi j => hT.trans ((div_le_div_of_nonneg_right (hm i hi) (by positivity)).trans
    (hc i hi j))⟩

/-- Partition form: every bank is nonempty, the banks are pairwise disjoint,
and they cover `H`. Even if the witness family is empty we enforce
nonemptiness by adding the whole host as an extra witness. -/
theorem vertex_banks {α : Type*} [DecidableEq α] (b : ℕ) [NeZero b] : ∃ N : ℕ,
    ∀ (H : Finset α) (W : Finset (Finset α)), N ≤ H.card → W.card ≤ 2 * H.card^2 →
      (∀ U ∈ W, U ⊆ H ∧ (H.card : ℝ)^(0.97 : ℝ) ≤ U.card) →
      ∃ B : Fin b → Finset α, (∀ j, (B j).Nonempty) ∧
        (Pairwise fun i j => Disjoint (B i) (B j)) ∧ univ.biUnion B = H ∧
        ∀ U ∈ W, ∀ j, (H.card : ℝ)^(0.96 : ℝ) ≤ ((U ∩ B j).card : ℝ) := by
  classical
  obtain ⟨N, hN⟩ := vertex_bank_coloring (α := α) (η := Finset α) b
  refine ⟨max 1 N, fun H W hn hW hU => ?_⟩
  have hn1 : 1 ≤ (H.card : ℝ) := Nat.one_le_cast.mpr (le_trans (le_max_left ..) hn)
  have hsq : 1 ≤ H.card ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have hcount : (insert H W).card ≤ 3*H.card^2 :=
    (card_insert_le ..).trans (by omega)
  have hW' (U) (h : U ∈ insert H W) : U ⊆ H ∧ (H.card : ℝ)^(0.97 : ℝ) ≤ U.card := by
    rcases mem_insert.mp h with rfl | h
    · exact ⟨Subset.rfl, (rpow_le_rpow_of_exponent_le hn1 (by norm_num : (0.97:ℝ) ≤ 1)).trans_eq
        (rpow_one _)⟩
    · exact hU U h
  obtain ⟨c, hc⟩ := hN H (insert H W) id (le_trans (le_max_right ..) hn) hcount
    (fun U h => (hW' U h).1) (fun U h => (hW' U h).2)
  let B := fun j => H.filter fun x => c x = j
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro j
    have hh := hc H (mem_insert_self ..) j
    exact card_pos.mp (Nat.cast_pos.mp ((rpow_pos_of_pos (zero_lt_one.trans_le hn1) _).trans_le hh))
  · intro i j hij
    exact disjoint_left.mpr fun x hi hj => hij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  · ext x
    constructor
    · intro hx
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hj).1
    · intro hx
      exact mem_biUnion.mpr ⟨c x, mem_univ _, mem_filter.mpr ⟨hx, rfl⟩⟩
  · intro U h j
    have heq : U ∩ B j = U.filter fun x => c x = j := by
      ext x
      simp only [B, mem_inter, mem_filter]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun hx => ⟨hx.1, (hU U h).1 hx.1, hx.2⟩⟩
    rw [heq]
    exact hc U (mem_insert_of_mem h) j

end CyclePartition.Sample
