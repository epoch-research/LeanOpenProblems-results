import Submission.Power

/-!
# Contact orders of a power law

An asymptotic equivalent cannot in general be differentiated. Here we give
one-sided difference bounds at orders arbitrarily close to any prescribed
large scale, by using an upper quadratic touching the graph of the sequence.
-/

open SimpleGraph Finset Filter Asymptotics Topology

namespace Erdos713

variable {α c : ℝ} {f : ℕ → ℝ}

private noncomputable def penalty (a x : ℝ) := a / 2 * x^2 + (x-1)^2

private lemma pen_tangent (hα : α ∈ Set.Ico 1 2) (x : ℝ) (hx : 0 ≤ x) :
    x^α - penalty α x ≤ 1 - penalty α 1 - (x-1)^2 := by
  have h := rpow_one_add_le_one_add_mul_self (s := x^2 - 1)
    (by linarith [sq_nonneg x]) (show 0 ≤ α / 2 by linarith [hα.1]) (by linarith [hα.2])
  rw [show 1 + (x^2-1) = x^2 by ring, ← Real.rpow_natCast_mul hx,
    show ((2 : ℕ) : ℝ) * (α / 2) = α by norm_num; ring] at h
  unfold penalty
  linarith

private lemma pen_change {t : ℝ} (ht : 0 < t) (a c x y : ℝ) :
    c * (penalty a (x/t) - penalty a (y/t)) * t^a =
      c * t^(a-1) * ((a/2+1)*((x+y)/t)-2) * (x-y) := by
  unfold penalty
  rw [Real.rpow_sub_one ht.ne']
  field_simp
  ring

private lemma error_bound (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    {x u v : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2)
    (h : v - c * penalty α 1 ≤ u * x^α - c * penalty α x) :
    c * (x-1)^2 ≤ |v-c| + |u-c| * (2:ℝ)^α := by
  have hm : (u-c) * x^α ≤ |u-c| * (2:ℝ)^α := by
    have ha : 0 ≤ α := by linarith [hα.1]
    gcongr
    · exact le_abs_self _
  linarith [neg_le_abs (v-c), mul_le_mul_of_nonneg_left (pen_tangent hα x hx) hc.le]

/-- At a multiplicatively dense sequence of orders there is an upper
quadratic touching `f`, with the correct asymptotic derivative. -/
theorem contact_orders (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (hf : f ~[atTop] (fun n => c * (n : ℝ)^α)) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
      Tendsto (fun m : ℕ => (r m : ℝ)/(2*m)) atTop (𝓝 1) ∧
      (∀ m, m ≤ r m ∧ r m ≤ 3*m) ∧
      ∀ m : ℕ, 0 < m → ∀ k : ℕ, m ≤ k → k ≤ 3*m →
        f k ≤ f (r m) + c * (2*(m:ℝ))^(α-1) *
          ((α/2+1)*(((k:ℝ)+r m)/(2*m))-2) * ((k:ℝ)-r m) := by
  let z (m k : ℕ) := f k / (2*(m:ℝ))^α - c * penalty α ((k:ℝ)/(2*m))
  have hex (m : ℕ) : ∃ i ∈ Icc m (3*m), ∀ j ∈ Icc m (3*m), z m j ≤ z m i :=
    exists_max_image _ (z m) ⟨2*m, mem_Icc.mpr (by omega)⟩
  choose r hr hmax using hex
  have hr' (m : ℕ) := mem_Icc.mp (hr m)
  have hrtop : Tendsto r atTop atTop := tendsto_atTop_mono (fun m => (hr' m).1) tendsto_id
  have hd : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun m => by simp; omega) tendsto_id
  refine ⟨r, hrtop, ?_, hr', ?_⟩
  · let g (j : ℕ) := f j / (j:ℝ)^α
    have h0 : Tendsto g atTop (𝓝 c) := tendsto_normalize hc hf
    have h1 := (((h0.comp hd).sub_const c).abs.add
      (((h0.comp hrtop).sub_const c).abs.mul_const ((2:ℝ)^α))).div_const c
    have hs := h1.sqrt
    simp only [sub_self, abs_zero, zero_mul, add_zero, zero_div, Real.sqrt_zero,
      Function.comp_apply] at hs
    refine tendsto_iff_dist_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
        (.of_forall fun _ => dist_nonneg) ?_)
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [Real.dist_eq]
    have hmax' := hmax m (2*m) (mem_Icc.mpr (by omega))
    have ht : 0 < 2*(m:ℝ) := by positivity
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, le_div_iff₀ hc, mul_comm _ c]
    apply error_bound hα hc (by positivity) ((div_le_iff₀ ht).mpr (by
      exact_mod_cast (show r m ≤ 2 * (2*m) by have := hr' m; omega)))
    unfold z at hmax'
    unfold g
    push_cast at hmax' ⊢
    rw [div_self ht.ne'] at hmax'
    rw [Real.div_rpow (by positivity) ht.le, div_mul_div_cancel₀]
    · exact hmax'
    · have : 0 < r m := lt_of_lt_of_le hm (hr' m).1
      positivity
  · intro m hm k hk hk'
    have ht : 0 < 2*(m:ℝ) := by positivity
    rw [← pen_change ht]
    have h := hmax m k (mem_Icc.mpr ⟨hk,hk'⟩)
    unfold z at h
    have htα := Real.rpow_pos_of_pos ht α
    rw [← sub_le_iff_le_add', ← div_le_iff₀ htα, sub_div]
    linarith

/-- Both one-sided finite differences can be controlled at the same orders;
the first difference need not itself have an asymptotic equivalent. -/
theorem contact_differences (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (hf : f ~[atTop] (fun n => c * (n : ℝ)^α)) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
      Tendsto (fun m : ℕ => (r m : ℝ)/(2*m)) atTop (𝓝 1) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
        (α*c-ε) * (r m : ℝ)^(α-1) ≤ f (r m) - f (r m - 1) ∧
        f (r m + 1) - f (r m) ≤ (α*c+ε) * (r m : ℝ)^(α-1) := by
  obtain ⟨r, hr, ht, hI, he⟩ := contact_orders hα hc hf
  refine ⟨r, hr, ht, fun ε hε => ?_⟩
  have hτ : Tendsto (fun m : ℕ => (1:ℝ)/(2*m)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2)).const_div_atTop _
  have hβ := ht.rpow_const (p := α-1) (.inl one_ne_zero)
  rw [Real.one_rpow] at hβ
  have hm := ((((ht.add ht).sub hτ).const_mul (α/2+1)).sub_const 2).const_mul c
  have hp := ((((ht.add ht).add hτ).const_mul (α/2+1)).sub_const 2).const_mul c
  have hlo := (hβ.const_mul (α*c-ε)).eventually_lt hm (by linarith)
  have hhi := hp.eventually_lt (hβ.const_mul (α*c+ε)) (by linarith)
  filter_upwards [eventually_gt_atTop 0, ht.eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num),
    ht.eventually_lt_const (show (1:ℝ) < 3/2 by norm_num), hlo, hhi] with m hm0 l u hl hu
  have h2 : 0 < 2*(m:ℝ) := by positivity
  have h2β : 0 < (2*(m:ℝ))^(α-1) := by positivity
  have hm' : m < r m := by
    have h := (lt_div_iff₀ h2).mp l
    exact_mod_cast (show (m:ℝ) < r m by linarith)
  have hm'' : r m < 3*m := by
    have h := (div_lt_iff₀ h2).mp u
    exact_mod_cast (show (r m:ℝ) < 3*m by linarith)
  rw [Real.div_rpow (by positivity) h2.le, ← mul_div_assoc, div_lt_iff₀ h2β] at hl
  rw [Real.div_rpow (by positivity) h2.le, ← mul_div_assoc (α*c+ε), lt_div_iff₀ h2β] at hu
  have hl' := he m hm0 (r m - 1) (by omega) (by omega)
  have hu' := he m hm0 (r m + 1) (by omega) (by omega)
  rw [Nat.cast_sub (by omega), Nat.cast_one, sub_right_comm, add_div, sub_div,
    sub_right_comm] at hl'
  rw [Nat.cast_add, Nat.cast_one, add_right_comm, add_div, add_div,
    add_sub_cancel_left] at hu'
  constructor <;> linarith

theorem extremal_degree_ge_backward {q n : ℕ} {H : SimpleGraph (Fin q)}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.IsExtremal H.Free) (x : Fin n) :
    (extremalNumber n H : ℝ) - extremalNumber (n-1) H ≤ G.degree x := by
  obtain ⟨h,he⟩ := isExtremal_free_iff.mp hG
  have hd := card_edgeFinset_deleteIncidenceSet_le_extremalNumber h x
  rw [card_edgeFinset_deleteIncidenceSet, he, Fintype.card_fin] at hd
  rw [sub_le_iff_le_add]
  exact_mod_cast (show extremalNumber n H ≤ G.degree x + extremalNumber (n-1) H by omega)

/-- At a sequence of asymptotically prescribed scales, all exact optimizers
have minimum degree at least `α/2 - o(1)` times the asymptotic average degree. -/
theorem contact_min_degree {q : ℕ} {H : SimpleGraph (Fin q)}
    (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop] (fun n => c * (n : ℝ)^α)) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
      Tendsto (fun m : ℕ => (r m : ℝ)/(2*m)) atTop (𝓝 1) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
        ∀ G : SimpleGraph (Fin (r m)), ∀ [DecidableRel G.Adj], G.IsExtremal H.Free →
          ∀ x, (α*c-ε) * (r m : ℝ)^(α-1) ≤ G.degree x := by
  obtain ⟨r,hr,ht,h⟩ := contact_differences hα hc hf
  refine ⟨r,hr,ht,fun ε hε => ?_⟩
  filter_upwards [h ε hε] with m hm G _ hG x
  exact hm.1.trans (extremal_degree_ge_backward hG x)

end Erdos713
