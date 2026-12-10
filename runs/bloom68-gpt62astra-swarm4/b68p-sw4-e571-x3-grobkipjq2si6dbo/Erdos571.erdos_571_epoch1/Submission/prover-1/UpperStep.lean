import Submission.Spread
import Submission.Child
import Submission.BundleLift
import Submission.Parameters

/-!
# The upper bound for a short-hub child

`Upper F a b` is the extremal-number upper bound with exponent `2 - a / b`.
The child step uses the heavy-path and regularization theorems as explicit inputs.
-/

namespace Erdos571.Template.Model

open Filter SimpleGraph

variable {V E : Type}

/-- The extremal-number upper bound in real Big-O form, with natural parameters. -/
abbrev Upper (F : Model V E) (a b : ℕ) : Prop :=
  (fun n : ℕ => (extremalNumber n F.graph : ℝ)) =O[atTop]
    (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ) / b))

/-- Clear the denominator in `Upper` and absorb the finitely many exceptions into one
natural constant. The restriction to positive `n` ensures `1 ≤ n ^ (2 * b - a)` even
on the exceptional range. -/
theorem Upper.exists_nat_bound {F : Model V E} {a b : ℕ} (hu : Upper F a b)
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → extremalNumber n F.graph ^ b ≤ C * n ^ (2 * b - a) := by
  obtain ⟨c, _, hc⟩ := hu.exists_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc.bound
  obtain ⟨J, hJ⟩ := exists_nat_ge (c ^ b)
  let M := (Finset.range N).sup (fun n => extremalNumber n F.graph ^ b)
  refine ⟨max J M, fun n hn => ?_⟩
  by_cases h : N ≤ n
  · have hbound : (extremalNumber n F.graph : ℝ) ≤ c * (n : ℝ) ^ (2 - (a : ℝ) / b) := by
      simpa only [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
        using hN n h
    have hb : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ha.trans_le hab).ne'
    have hpow : (2 - (a : ℝ) / b) * b = ((2 * b - a : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : a ≤ 2 * b), Nat.cast_mul, Nat.cast_ofNat, sub_mul,
        div_mul_cancel₀ _ hb]
    have hj : (extremalNumber n F.graph : ℝ) ^ b ≤ (J : ℝ) * (n : ℝ) ^ (2 * b - a) := calc
      _ ≤ (c * (n : ℝ) ^ (2 - (a : ℝ) / b)) ^ b :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hbound _
      _ = c ^ b * (n : ℝ) ^ (2 * b - a) := by
        rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n), hpow, Real.rpow_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_right hJ (by positivity)
    exact (show extremalNumber n F.graph ^ b ≤ J * n ^ (2 * b - a) by exact_mod_cast hj).trans
      (Nat.mul_le_mul_right _ (le_max_left J M))
  · have hm : extremalNumber n F.graph ^ b ≤ M :=
      Finset.le_sup (f := fun n => extremalNumber n F.graph ^ b) (Finset.mem_range.mpr (by omega))
    exact (hm.trans (le_max_right J M)).trans (Nat.le_mul_of_pos_right _ (pow_pos hn _))

/-- The statement of `Heavy.heavy_main`. -/
abbrev HeavyInput : Prop :=
  ∀ k s K : ℕ, ∃ B D₀ : ℕ, ∀ {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (D : ℕ), D₀ ≤ D → (∀ w, G.degree w ≤ D) → ¬ Nonempty (Heavy.DoubleHub G k s) →
    Heavy.LightFamilies G k D B K

/-- The statement of `Regular.isBigO_extremalNumber_of_almost_regular` specialized to the
forbidden graph `H` and the degree exponent `β`. -/
abbrev RegularInput {W : Type*} (H : SimpleGraph W) (β : ℝ) : Prop :=
  0 < β →
    (∀ K : ℕ, ∃ C : ℝ, ∃ D₀ : ℕ, ∀ {X : Type} [Fintype X] [Nonempty X]
      (G : SimpleGraph X) [DecidableRel G.Adj] (d : ℕ), D₀ ≤ d →
      (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K * d) → G.IsBipartite → H.Free G →
      (d : ℝ) ≤ C * (Fintype.card X : ℝ) ^ β) →
    (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 + β))

/-- Take the positive `q`-th root of the integer estimate without changing the exponent of `n`. -/
private theorem le_rpow_of_pow_le {d q T n b : ℕ} (hq : 0 < q) (hd : d ^ q ≤ T * n ^ b) :
    (d : ℝ) ≤ (T : ℝ) ^ (q : ℝ)⁻¹ * (n : ℝ) ^ ((b : ℝ) / q) := by
  have h : (d : ℝ) ^ q ≤ (T : ℝ) * (n : ℝ) ^ b := by exact_mod_cast hd
  have hr := Real.rpow_le_rpow (by positivity) h (show 0 ≤ (q : ℝ)⁻¹ by positivity)
  simpa only [Real.pow_rpow_inv_natCast (Nat.cast_nonneg d) hq.ne',
    Real.mul_rpow (Nat.cast_nonneg T) (pow_nonneg (Nat.cast_nonneg n) b),
    ← Real.rpow_natCast_mul (Nat.cast_nonneg n), div_eq_mul_inv] using hr

/-- The two-short-hub operation preserves the upper bound with the transformed parameters.
`heavy` is the uniform heavy-path theorem; `regular` is required only at this child and its
specific degree exponent. No finiteness or nonemptiness assumption on the old edge type is needed. -/
theorem upper_child_of (F : Model V E) [Fintype V] {a b : ℕ} (h : ℕ)
    (ha : 0 < a) (hab : a ≤ b) (heavy : HeavyInput)
    (regular : RegularInput (F.child h).graph ((b : ℝ) / ((h + 1) * b + a : ℕ)))
    (rigid : F.Rigid) (hu : Upper F a b) : Upper (F.child h) (a + h * b) ((h + 1) * b + a) := by
  classical
  let q := (h + 1) * b + a
  have hq : 0 < q := Nat.add_pos_right _ ha
  have hβ : 0 < (b : ℝ) / q := div_pos (Nat.cast_pos.mpr (ha.trans_le hab)) (Nat.cast_pos.mpr hq)
  have hexp : 2 - ((a + h * b : ℕ) : ℝ) / q = 1 + (b : ℝ) / q := by
    field_simp [Nat.cast_ne_zero.mpr hq.ne']
    dsimp only [q]
    push_cast
    ring
  change _ =O[atTop] (fun n : ℕ => (n : ℝ) ^ (2 - ((a + h * b : ℕ) : ℝ) / q))
  rw [hexp]
  apply regular hβ
  obtain ⟨C, hC⟩ := hu.exists_nat_bound ha hab
  intro K
  obtain ⟨L, dₛ, spread⟩ := Spread.spread_main h K
  obtain ⟨B, D₀, light⟩ := heavy (h + 1) (Fintype.card V) L
  obtain ⟨S, project⟩ := spread B
  let T := S ^ b * C * (2 * K) ^ (2 * b - a)
  refine ⟨(T : ℝ) ^ (q : ℝ)⁻¹, dₛ + D₀ + 1, ?_⟩
  intro W _ _ G _ d hd hdeg _ free
  have hmax (w : W) := (hdeg w).2
  have hKd : d ≤ K * d := let w := Classical.arbitrary W; (hdeg w).1.trans (hmax w)
  have noHub : ¬ Nonempty (Heavy.DoubleHub G (h + 1) (Fintype.card V)) :=
    fun ⟨H⟩ => free (F.bundleOfDoubleHub H).contained
  have lights := light G (K * d) (by omega) hmax noHub
  obtain ⟨A, I, _, _, P, hsize, hcount, ⟨bundle⟩⟩ :=
    project G d (by omega) (fun w => (hdeg w).1) hmax lights
  have hfree : F.graph.Free P.graph := by
    intro copy
    obtain ⟨lifted⟩ := F.bundleOfContained rigid copy bundle
    exact free lifted.contained
  have hedges : Fintype.card I ≤ extremalNumber (Fintype.card A) F.graph := by
    rw [← P.card_edges]
    exact card_edgeFinset_le_extremalNumber hfree
  have hI : 0 < Fintype.card I := Nat.pos_of_mul_pos_left
    ((pow_pos (by omega : 0 < d) (h + 3)).trans_le hcount)
  have hA := Fintype.card_pos_iff.mpr ((Fintype.card_pos_iff.mp hI).map P.left)
  have he := (Nat.pow_le_pow_left hedges b).trans (hC _ hA)
  have hpow : d ^ q ≤ T * Fintype.card W ^ b :=
    Parameters.degree_pow_le_of_counts hab hsize hcount he
  exact le_rpow_of_pow_le hq hpow

end Erdos571.Template.Model
