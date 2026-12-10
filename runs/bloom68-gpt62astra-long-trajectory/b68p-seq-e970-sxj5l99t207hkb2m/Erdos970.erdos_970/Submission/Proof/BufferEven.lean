import Submission.Proof.BufferEvenSift
import Submission.Proof.SharpCap

/-! # Pointwise allowances at a buffered last row

`even_sifted_upper` charges the even reference only on `stripRows`.
`lastRow_sharp_cap` caps the **actual** count needed for the odd sign. It
uses the ordinary sharp level when `√t < p`, and a shortened level when
`p ≤ √t` (including equality). Both results use the same `evenConst j`.
-/
namespace Erdos970.Research.Brun.Edge.Buffer
open Finset Real Parity Tower
noncomputable section

/-- The unshortened sharp cap on the strict prefix. The strict square-root
inequality ensures that even an integral prime endpoint is available. -/
theorem strict_square_cap {p d m : ℕ} {a : ℤ} {t : ℝ} (ht : 1 < t) (hsq : sqrt t < p)
    (hd : 0 < d) (hc : ∀ q ∈ Nat.primesBelow p, d.Coprime q) (hlen : (m:ℝ)/d = t) :
    ((liv (Nat.primesBelow p) d a m).card : ℝ) ≤ 2*primaryUnit t + 256*secondaryUnit t := by
  simpa only [hlen, primaryUnit, secondaryUnit, mul_div_assoc] using Sharp.sharp_row_cap
    (fun q hq => (Nat.mem_primesBelow.mp hq).2) ht (primesLE_floor_sqrt_subset_primesBelow hsq) hd hc a m

/-- A level strictly below the square even when `p = √t` or `p < √t`.
Only its log loss `H+2` will enter the correction to the main term. -/
theorem LastRowGeometry.short_level {p : ℕ} {H t : ℝ} (g : LastRowGeometry p H t) :
    let X := t*exp (-H-2)
    1 < X ∧ X ≤ t ∧ sqrt X < p ∧ log X = log t - (H+2) ∧ log t/2 ≤ log X := by
  let X := t*exp (-H-2)
  have hX₀ : 0 < X := mul_pos g.pos (exp_pos _)
  have hc : 0 < log t := by linarith only [g.room,g.nonneg]
  have hlog : log X = log t - (H+2) := by dsimp [X]; rw [log_mul g.pos.ne' (exp_pos _).ne', log_exp]; ring
  have hhalf : log t/2 ≤ log X := by linarith only [hlog,g.room,g.nonneg]
  have hsmall : X < t*exp (-H) := mul_lt_mul_of_pos_left (exp_lt_exp.mpr (by linarith)) g.pos
  exact ⟨(log_pos_iff hX₀.le).mp ((half_pos hc).trans_le hhalf),
    mul_le_of_le_one_right g.pos.le (exp_le_one_iff.mpr (by linarith only [g.nonneg])),
    (sqrt_lt' (Nat.cast_pos.mpr g.prime.pos)).mpr (hsmall.trans g.square_lower),hlog,hhalf⟩

/-- If `c/2 ≤ c-e`, shortening the sharp level by `e` in log height
costs at most `4e` secondary units in the leading term, not a fixed
fraction of that leading term. -/
private theorem shifted_cap_cost {c e X t : ℝ} (hc : 0 < c) (he : 0 ≤ e) (ht : 0 ≤ t)
    (hhalf : c/2 ≤ c-e) (hXt : X ≤ t) :
    2*t/(c-e) + 256*X/(c-e)^2 ≤ 2*t/c + (1024+4*e)*(t/c^2) := by
  have hce := (half_pos hc).trans_le hhalf
  have hmain : 2*t/(c-e) = 2*t/c + 2*e*t/(c*(c-e)) := by field_simp [hc.ne',hce.ne']; ring
  have h₁ : 2*e*t/(c*(c-e)) ≤ 2*e*t/(c*(c/2)) := div_le_div_of_nonneg_left
    (by positivity) (mul_pos hc (half_pos hc)) (mul_le_mul_of_nonneg_left hhalf hc.le)
  have h₂ : 256*X/(c-e)^2 ≤ 256*t/(c/2)^2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hXt (by norm_num)) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (half_pos hc))
        (pow_le_pow_left₀ (half_pos hc).le hhalf 2))
  rw [hmain]
  exact (add_le_add (add_le_add (le_refl (2*t/c)) h₁) h₂).trans_eq (by ring)

/-- SharpCap at the shortened level. The conductor and the length here are
already the child's; the phase is arbitrary and the prime pool is strict. -/
theorem lastRow_short_cap {p d m : ℕ} {a : ℤ} {H t : ℝ} (g : LastRowGeometry p H t)
    (hd : 0 < d) (hc : ∀ q ∈ Nat.primesBelow p, d.Coprime q) (hlen : (m:ℝ)/d = t) :
    ((liv (Nat.primesBelow p) d a m).card : ℝ) ≤
      2*primaryUnit t + (1024 + 4*(H+2))*secondaryUnit t := by
  obtain ⟨hX,hXt,hsq,hlog,hhalf⟩ := g.short_level
  have hcap := Sharp.sharp_row_cap (fun q hq => (Nat.mem_primesBelow.mp hq).2) hX
    (primesLE_floor_sqrt_subset_primesBelow hsq) hd hc a m
  rw [hlen,hlog] at hcap
  rw [hlog] at hhalf
  refine hcap.trans ((shifted_cap_cost (by linarith only [g.room,g.nonneg])
    (by linarith only [g.nonneg]) g.pos.le hhalf hXt).trans_eq ?_)
  unfold primaryUnit secondaryUnit; ring

/-- For consumers starting with coprimality of the parent conductor, the
new prime is automatically coprime to the whole strict prefix. -/
theorem strict_child_coprime {p d : ℕ} (hp : p.Prime) (hc : ∀ q ∈ Nat.primesBelow p, d.Coprime q) :
    ∀ q ∈ Nat.primesBelow p, (d*p).Coprime q := by
  intro q hq
  obtain ⟨hlt,hpr⟩ := Nat.mem_primesBelow.mp hq
  exact (hc q hq).mul_left ((Nat.coprime_primes hp hpr).mpr hlt.ne')

/-- Actual sharp cap at a buffered last row, with `m/d = T` at the
**parent**. The extra `h+1` charge is confined to the strip, whereas
all rows retain the leading coefficient exactly `2`. -/
theorem lastRow_sharp_cap (j : ℕ) {T V s h : ℝ} {p d m : ℕ} {a : ℤ} (hh : 1 ≤ h) (hT : 0 < T)
    (hL : 100*(radius j h+1) ≤ log T) (hb : buffered T s (radius j h)) (hp : p ∈ lastRows T V s (radius j h))
    (hd : 0 < d) (hc : ∀ q ∈ Nat.primesBelow p, (d*p).Coprime q) (hlen : (m:ℝ)/d = T) :
    ((liv (Nat.primesBelow p) (d*p) a m).card : ℝ) ≤ 2*primaryUnit (T/p) +
      evenConst j*(1 + (if p ∈ stripRows T V s (radius j h) then h+1 else 0))*secondaryUnit (T/p) := by
  let t := T/(p:ℝ)
  have hh₀ := zero_lt_one.trans_le hh
  have g : LastRowGeometry p (radius j h) t :=
    lastRow_geometry hT (by unfold radius; positivity) hL hb hp
  have ht : 1 < t := (log_pos_iff g.pos.le).mp (by linarith only [g.room,g.nonneg])
  have hF : 0 ≤ secondaryUnit t := div_nonneg g.pos.le (sq_nonneg _)
  have hd' := Nat.mul_pos hd g.prime.pos
  have hlen' := Model.child_length hlen p
  have hC : 1032 + 2*((j+1:ℕ):ℝ) ≤ evenConst j := le_max_right ..
  have h₁ : 1032 ≤ evenConst j := (le_add_of_nonneg_right (by positivity)).trans hC
  by_cases hsq : sqrt t < p
  · have he := strict_square_cap (a := a) ht hsq hd' hc hlen'
    apply he.trans (add_le_add (le_refl (2*primaryUnit t)) (mul_le_mul_of_nonneg_right ?_ hF))
    calc (256:ℝ) ≤ evenConst j := by linarith only [h₁]
         _ ≤ _ := le_mul_of_one_le_right (evenConst_pos j).le (le_add_of_nonneg_right (by split_ifs <;> positivity))
  · -- This branch includes a cut exactly at the prime square root.
    have hs : p ∈ stripRows T V s (radius j h) := (mem_stripRows_iff_square hT hp).mpr (calc
      (p:ℝ)^2 ≤ t := le_of_not_gt (fun e => hsq ((sqrt_lt' (Nat.cast_pos.mpr g.prime.pos)).mpr e))
      _ ≤ _ := le_mul_of_one_le_right g.pos.le (one_le_exp_iff.mpr g.nonneg))
    rw [if_pos hs]
    have he := lastRow_short_cap (a := a) g hd' hc hlen'
    apply he.trans (add_le_add (le_refl (2*primaryUnit t)) (mul_le_mul_of_nonneg_right ?_ hF))
    have h₂ : 2*((j+1:ℕ):ℝ) ≤ evenConst j := (le_add_of_nonneg_left (by norm_num)).trans hC
    calc _ = 1032 + 2*((j+1:ℕ):ℝ)*h := by unfold radius; ring
         _ ≤ evenConst j + evenConst j*h := add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ hh₀.le)
         _ ≤ _ := by linarith only [evenConst_pos j]

/-- Joint interface: one positive constant before all row data. In the
actual-count clause it suffices to know coprimality of `d` with the prefix. -/
theorem buffered_last_bounds (j : ℕ) : ∃ C > (0:ℝ), ∀ {h T V s : ℝ} {p : ℕ}, 1 ≤ h → 0 < T →
    100*(radius j h+1) ≤ log T → buffered T s (radius j h) → p ∈ lastRows T V s (radius j h) →
    (sifted j 1 h (T/p) (Nat.primesBelow p) ≤
      if p ∈ stripRows T V s (radius j h) then C*(h+1)*secondaryUnit (T/p) else 0) ∧
    ∀ {d m : ℕ} {a : ℤ}, 0 < d → (∀ q ∈ Nat.primesBelow p, d.Coprime q) → (m:ℝ)/d = T →
      ((liv (Nat.primesBelow p) (d*p) a m).card : ℝ) ≤ 2*primaryUnit (T/p) +
        C*(1 + (if p ∈ stripRows T V s (radius j h) then h+1 else 0))*secondaryUnit (T/p) := by
  refine ⟨evenConst j,evenConst_pos j,fun hh hT hL hb hp => ⟨even_sifted_upper j hh hT hL hb hp,?_⟩⟩
  intro d m a hd hc hlen
  exact lastRow_sharp_cap j hh hT hL hb hp hd (strict_child_coprime (mem_edgeChildren.mp (mem_filter.mp hp).1).1 hc) hlen

end
end Erdos970.Research.Brun.Edge.Buffer
