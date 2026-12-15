import Submission.GMSpatialData

/-! # The modular Gram identity and regularity of spatial projections -/
noncomputable section
namespace E773.GM
open Finset

variable {m : ℕ}

private theorem avgPairs_units_comm [NeZero m] (H : GU.Pair m → GU.Pair m → ℂ) :
    GU.avgPairs m (fun s => GU.avgUnits m (fun t => H s t)) =
      GU.avgUnits m (fun t => GU.avgPairs m (fun s => H s t)) := by
  simp only [GU.avgPairs, GU.avgUnits, ← sum_div]
  rw [sum_comm, div_right_comm]

theorem avgPairs_modProj [NeZero m] (F : GU.Pair m → ℂ) :
    GU.avgPairs m (modProj F) = GU.avgPairs m F := by
  unfold modProj
  simpa only [GU.avgUnits_const] using
    GU.avgPairs_avgUnits_ratio_swap (fun _ s => F s)

/-- Change the first argument to `s * bar t`, then use the invariance of
`modProj G` under all ratio rotations to project the first factor too. -/
theorem modular : Modular := by
  intro m hm F G
  calc
    _ = GU.avgPairs m (fun s => GU.avgUnits m fun t =>
          F s * star (G (GU.mul s (GU.ratio t)))) := by
      rw [avgPairs_units_comm, avgPairs_units_comm]
      exact GU.avgUnits_congr fun _ ht =>
        GU.avgPairs_mul_bar_mul ht (fun s u => F s * star (G u))
    _ = GU.avgPairs m (fun s => F s * star (modProj G s)) := by
      simp only [modProj, GU.avgUnits, star_div₀, star_sum, star_natCast, ← mul_sum,
        mul_div_assoc]
    _ = GU.avgPairs m (modProj (fun s => F s * star (modProj G s))) :=
      (avgPairs_modProj _).symm
    _ = _ := by
      apply congrArg (GU.avgPairs m)
      funext s
      trans GU.avgUnits m (fun t => F (GU.mul s (GU.ratio t)) * star (modProj G s))
      · apply GU.avgUnits_congr
        intro t ht
        have hi : modProj G (GU.mul s (GU.ratio t)) = modProj G s :=
          GU.avgUnits_ratio_action ht s G
        simp only [hi]
      · simp only [modProj, GU.avgUnits, ← sum_mul, div_mul_eq_mul_div]

variable {K L D : ℝ} {f g : ℂ → ℂ}

theorem Reg.rotate (h : Reg K L f) {z : ℂ} (hz : ‖z‖ = 1) :
    Reg K L (fun x => f (z * x)) := by
  refine ⟨fun x => h.1 _, ?_, ?_⟩
  · intro x y
    simpa only [← mul_sub, norm_mul, hz, one_mul] using h.2.1 (z*x) (z*y)
  · intro x hx
    exact h.2.2 (z*x) (by simpa only [norm_mul, hz, one_mul] using hx)

theorem Reg.mul_conj (hf : Reg K (K*D) f) (hg : Reg L (L*D) g)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hD : 0 ≤ D) :
    Reg (2*K*L) (2*K*L*D) (fun x => f x * star (g x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [norm_mul, norm_star]
    exact (mul_le_mul (hf.1 x) (hg.1 x) (norm_nonneg _) hK).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hK (by norm_num)) hL)
  · intro x y
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f x * star (g y)) _).trans ?_
    rw [← mul_sub, ← star_sub, ← sub_mul, norm_mul, norm_mul, norm_star, norm_star]
    calc
      _ ≤ K * (L*D * ‖x-y‖) + (K*D * ‖x-y‖) * L :=
        add_le_add (mul_le_mul (hf.1 x) (hg.2.1 x y) (norm_nonneg _) hK)
          (mul_le_mul (hf.2.1 x y) (hg.1 y) (norm_nonneg _) (by positivity))
      _ = 2*K*L*D * ‖x-y‖ := by ring
  · intro x hx
    simp only [hf.2.2 x hx, zero_mul]

/-- A finite average preserves both uniform bounds and the common support. -/
private theorem reg_mean {ι : Type*} (s : Finset ι) (hs : 0 < s.card) (H : ℂ → ι → ℂ)
    (h : ∀ i, Reg K L (fun x => H x i)) :
    Reg K L (fun x => (∑ i ∈ s, H x i) / (s.card : ℂ)) := by
  have hs' : 0 < (s.card : ℝ) := by exact_mod_cast hs
  have bound (a : ι → ℂ) (b : ℝ) (ha : ∀ i, ‖a i‖ ≤ b) :
      ‖(∑ i ∈ s, a i) / (s.card : ℂ)‖ ≤ b := by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hs', mul_comm]
    simpa only [sum_const, nsmul_eq_mul] using
      norm_sum_le_of_le s (n := fun _ => b) (fun i _ => ha i)
  refine ⟨fun x => bound _ _ (fun i => (h i).1 x), ?_, ?_⟩
  · intro x y
    rw [← sub_div, ← sum_sub_distrib]
    exact bound _ _ (fun i => (h i).2.1 x y)
  · intro x hx
    have hz (i : ι) : H x i = 0 := (h i).2.2 x hx
    simp [hz]

variable {r C : ℕ} {A B : Leaf m}

theorem Band.prod (h : Band r C K A) (h' : Band r C L B) :
    Band r C (2*K*L) (prodLeaf A B) := by
  refine ⟨one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) h.1) h'.1, fun s => ?_⟩
  exact (h.2 s).mul_conj (h'.2 s) (zero_le_one.trans h.1) (zero_le_one.trans h'.1)
    (by positivity)

theorem Band.avg [NeZero m] (h : Band r C K A) :
    Reg K (K*(r:ℝ)^C) (fun x => GU.avgPairs m (A x)) := by
  have ha := reg_mean (univ : Finset (GU.Pair m)) (card_pos.mpr univ_nonempty) A h.2
  simpa only [GU.avgPairs, card_univ, GU.card_pair, Nat.cast_pow] using ha

theorem Band.proj [NeZero m] (h : Band r C K A) (J : ℕ) (hJ : 0 < J) :
    Band r C K (proj J A) := by
  refine ⟨h.1, fun s => ?_⟩
  apply reg_mean (GU.units m) (GU.card_units_pos m)
    (fun x t => realProj J A x (GU.mul s (GU.ratio t)))
  intro t
  have hjc : 0 < (range J).card := by simpa only [card_range] using hJ
  have ha := reg_mean (range J) hjc
    (fun x k => A (root J k * x) (GU.mul s (GU.ratio t)))
    (fun k => (h.2 _).rotate (norm_root J k))
  simpa only [realProj, circ, card_range, div_eq_inv_mul] using ha

end E773.GM
