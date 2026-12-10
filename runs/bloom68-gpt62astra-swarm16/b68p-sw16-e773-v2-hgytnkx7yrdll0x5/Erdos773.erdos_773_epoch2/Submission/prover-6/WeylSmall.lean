import FormalConjecturesUtil

/-!
# Finite inverse theorem for small fractional parts

Dense returns of an affine phase on an integer interval force a rational approximation to
its slope.  The proof counts integer levels after a short Dirichlet approximation; it does
not divide by the residual slope, so exact returns are included.
-/

namespace Erdos773.Weyl

open Finset

/-- The real-scaled cardinality bound `card ≤ diameter + 1` for integer points. -/
private theorem card_mul_le_of_diameter (s : Finset ℤ) {e B : ℝ}
    (he : 0 ≤ e) (hB : 0 ≤ B)
    (h : ∀ x ∈ s, ∀ y ∈ s, |(x : ℝ) - y| * e ≤ B) :
    (s.card : ℝ) * e ≤ B + e := by
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    let b := s.max' hs
    have hab : a ≤ b := s.min'_le_max' hs
    have hsub : s ⊆ Icc a b := fun x hx ↦ mem_Icc.mpr ⟨s.min'_le x hx, s.le_max' x hx⟩
    have hc : (s.card : ℤ) ≤ b + 1 - a := calc
      (s.card : ℤ) ≤ ((Icc a b).card : ℤ) := by exact_mod_cast card_le_card hsub
      _ = b + 1 - a := Int.card_Icc_of_le a b (by omega)
    have hc' : (s.card : ℝ) ≤ (b : ℝ) + 1 - a := by exact_mod_cast hc
    have hd := h b (s.max'_mem hs) a (s.min'_mem hs)
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hab : (a : ℝ) ≤ b))] at hd
    linarith only [mul_le_mul_of_nonneg_right hc' he, hd]
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simpa using add_nonneg hB he

/-- Count visits to integer levels in a narrow strip. No nonvanishing assumption on `ε`.
Here `L` bounds the diameter of the time set and `w` is the half-width of the strip. -/
theorem integerLevel_count (s : Finset ℤ) (f : ℤ → ℤ) {ε β w L : ℝ}
    (hw : 0 ≤ w) (hL : 0 ≤ L)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, |(x : ℝ) - y| ≤ L)
    (hclose : ∀ x ∈ s, |(x : ℝ) * ε - β - (f x : ℝ)| ≤ w) :
    (s.card : ℝ) * |ε| ≤ (L * |ε| + 2*w + 1) * (2*w + |ε|) := by
  classical
  have hpair (x : ℤ) (hx : x ∈ s) (y : ℤ) (hy : y ∈ s) :
      |((x : ℝ) - y) * ε - ((f x : ℝ) - f y)| ≤ 2*w := calc
    _ = |((x : ℝ) * ε - β - f x) - ((y : ℝ) * ε - β - f y)| := by congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (show _ ≤ 2*w by linarith only [hclose x hx, hclose y hy])
  -- The number of distinct levels costs the traversed distance plus the strip width.
  have hi : ((s.image f).card : ℝ) ≤ L * |ε| + 2*w + 1 := by
    suffices hh : ((s.image f).card : ℝ) * 1 ≤ (L * |ε| + 2*w) + 1 by simpa using hh
    apply card_mul_le_of_diameter _ zero_le_one (by positivity)
    intro u hu v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    rw [mul_one]
    calc
      |(f x : ℝ) - f y| = |((x : ℝ) - y) * ε - (((x : ℝ) - y) * ε - (f x - (f y : ℝ)))| := by
        congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ L * |ε| + 2*w := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (hdiam x hx y hy) (abs_nonneg _))
          (hpair x hx y hy)
  -- On a single level the time diameter times |ε| is at most the full strip width.
  have hf (z : ℤ) : ((s.filter fun x ↦ f x = z).card : ℝ) * |ε| ≤ 2*w + |ε| := by
    apply card_mul_le_of_diameter _ (abs_nonneg _) (by positivity)
    intro x hx y hy
    obtain ⟨hx, ex⟩ := mem_filter.mp hx
    obtain ⟨hy, ey⟩ := mem_filter.mp hy
    simpa [ex, ey, abs_mul] using hpair x hx y hy
  have hsum : (s.card : ℝ) = ∑ z ∈ s.image f, ((s.filter fun x ↦ f x = z).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_image f s
  calc
    (s.card : ℝ) * |ε| = ∑ z ∈ s.image f, ((s.filter fun x ↦ f x = z).card : ℝ) * |ε| := by
      rw [hsum, sum_mul]
    _ ≤ ∑ _z ∈ s.image f, (2*w + |ε|) := sum_le_sum fun z _ ↦ hf z
    _ = ((s.image f).card : ℝ) * (2*w + |ε|) := by simp [mul_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right hi (by positivity)

-- Isolate the absorption step to display exactly where the constants enter.
private theorem absorb_level_count {δ H q θ e : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1)
    (ht0 : 0 ≤ θ) (ht : θ ≤ δ^2 / 100) (hH : 8 ≤ δ * H)
    (hq0 : 0 ≤ q) (hq : q * δ ≤ 4) (he0 : 0 ≤ e) (he : e ≤ δ/4)
    (hcount : δ * H * e ≤ (H*e + 2*(q*θ) + 1) * (2*(q*θ) + e)) :
    e ≤ 64*θ / (δ^2 * H) := by
  have hH0 : 0 < H := pos_of_mul_pos_right (by linarith only [hH] : 0 < δ * H) hd.le
  have hqt : q*θ ≤ δ/25 := calc
    q*θ ≤ q*(δ^2/100) := mul_le_mul_of_nonneg_left ht hq0
    _ = (q*δ)*δ/100 := by ring
    _ ≤ δ/25 := by linarith only [mul_le_mul_of_nonneg_right hq hd.le]
  have hfac : 2*(q*θ) + e ≤ δ/2 := by linarith only [hqt, he, hd]
  have hone : 2*(q*θ) + 1 ≤ 2 := by linarith only [hqt, hd1]
  have hbound : δ * H * e ≤ H*e*(δ/2) + 2*(2*(q*θ) + e) := hcount.trans <| calc
    _ = H*e*(2*(q*θ) + e) + (2*(q*θ) + 1)*(2*(q*θ) + e) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hfac (mul_nonneg hH0.le he0))
      (mul_le_mul_of_nonneg_right hone (by positivity))
  have hfinal : δ * H * e ≤ 16*(q*θ) := by
    linarith only [hbound, mul_le_mul_of_nonneg_right hH he0]
  apply (le_div_iff₀ (by positivity : 0 < δ^2 * H)).mpr
  linarith only [mul_le_mul_of_nonneg_right hfinal hd.le, mul_le_mul_of_nonneg_right hq ht0]

/-- Dense small fractional parts for an affine phase, on any finite integer time set
of diameter at most `H`. The intercept `β` is arbitrary; only `8 ≤ δ * H` is required. -/
theorem smallFractionalPartsInverse_finset {α β θ δ H : ℝ} (s : Finset ℤ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hθ0 : 0 ≤ θ) (hθ : θ ≤ δ^2 / 100)
    (hH : 8 ≤ δ * H) (hdiam : ∀ x ∈ s, ∀ y ∈ s, |(x : ℝ) - y| ≤ H)
    (hdensity : δ * H ≤ s.card) (hgood : ∀ h ∈ s, ∃ k : ℤ, |(h : ℝ)*α - β - k| ≤ θ) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 4/δ ∧ ∃ p : ℤ, |(q : ℝ)*α - p| ≤ 64*θ/(δ^2 * H) := by
  let N : ℕ := ⌊4 / δ⌋₊
  have hN : 0 < N := Nat.floor_pos.mpr ((le_div_iff₀ hδ).mpr (by linarith only [hδ1]))
  obtain ⟨q, hq1, hqN, happ⟩ := Real.exists_nat_abs_mul_sub_round_le α hN
  let p : ℤ := round ((q : ℝ) * α)
  let ε : ℝ := (q : ℝ)*α - p
  change |ε| ≤ 1/((N : ℝ)+1) at happ
  have hq : (q : ℝ) ≤ 4/δ := (Nat.cast_le.mpr hqN).trans (Nat.floor_le (by positivity))
  have hfloor : 4/δ < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have he : |ε| ≤ δ/4 := happ.trans <| (div_le_iff₀ (by positivity : 0 < (N : ℝ)+1)).mpr
    (by linarith only [(div_lt_iff₀ hδ).mp hfloor])
  let k (x : ℤ) := round ((x : ℝ)*α - β)
  let f (x : ℤ) : ℤ := (q : ℤ)*k x - p*x
  have hclose (x : ℤ) (hx : x ∈ s) : |(x : ℝ)*ε - (q : ℝ)*β - (f x : ℝ)| ≤ (q : ℝ)*θ := by
    obtain ⟨j, hj⟩ := hgood x hx
    have hk : |(x : ℝ)*α - β - k x| ≤ θ := (round_le _ j).trans hj
    calc
      _ = |(q : ℝ)*((x : ℝ)*α - β - k x)| := by congr 1; dsimp [ε, f]; push_cast; ring
      _ = (q : ℝ)*|(x : ℝ)*α - β - k x| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)
  have hH0 : 0 < H := pos_of_mul_pos_right (by linarith only [hH] : 0 < δ * H) hδ.le
  have hc := (mul_le_mul_of_nonneg_right hdensity (abs_nonneg ε)).trans
    (integerLevel_count s f (mul_nonneg (Nat.cast_nonneg q) hθ0) hH0.le hdiam hclose)
  exact ⟨q, hq1, hq, p, absorb_level_count hδ hδ1 hθ0 hθ hH (Nat.cast_nonneg q)
    ((le_div_iff₀ hδ).mp hq) (abs_nonneg ε) he hc⟩

private theorem mass_of_size {δ : ℝ} {H : ℕ} (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hH : 100/δ^2 ≤ (H : ℝ)) : 8 ≤ δ*(H : ℝ) := by
  have hs : δ^2 ≤ δ := by nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hd1)]
  linarith only [(div_le_iff₀ (sq_pos_of_pos hd)).mp hH,
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) H)]

open scoped Classical in
/-- Finite Vinogradov small fractional parts inverse, with hits counted on `[1,H]` in `ℤ`. -/
theorem smallFractionalPartsInverse {α θ δ : ℝ} {H : ℕ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hθ0 : 0 ≤ θ) (hθ : θ ≤ δ^2 / 100)
    (hH : 100/δ^2 ≤ (H : ℝ))
    (hdensity : δ*(H : ℝ) ≤ (((Icc (1 : ℤ) H).filter fun h : ℤ ↦
      ∃ k : ℤ, |(h : ℝ)*α - k| ≤ θ).card : ℝ)) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 4/δ ∧ ∃ p : ℤ, |(q : ℝ)*α - p| ≤ 64*θ/(δ^2 * (H : ℝ)) := by
  let s := (Icc (1 : ℤ) H).filter fun h : ℤ ↦ ∃ k : ℤ, |(h : ℝ)*α - k| ≤ θ
  have hin (x : ℤ) (hx : x ∈ s) : (0 : ℝ) ≤ x ∧ (x : ℝ) ≤ H := by
    obtain ⟨hx1, hxH⟩ := mem_Icc.mp (mem_filter.mp hx).1
    exact ⟨by exact_mod_cast (show (0 : ℤ) ≤ x by omega), by exact_mod_cast hxH⟩
  refine smallFractionalPartsInverse_finset (β := 0) s hδ hδ1 hθ0 hθ
    (mass_of_size hδ hδ1 hH) ?_ hdensity ?_
  · intro x hx y hy
    simpa using abs_sub_le_of_le_of_le (hin x hx).1 (hin x hx).2 (hin y hy).1 (hin y hy).2
  · intro h hh
    simpa using (mem_filter.mp hh).2

open scoped Classical in
/-- The same quantitative inverse, with hits counted on `Finset.range H` in `ℕ`. -/
theorem smallFractionalPartsInverse_range {α θ δ : ℝ} {H : ℕ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hθ0 : 0 ≤ θ) (hθ : θ ≤ δ^2 / 100)
    (hH : 100/δ^2 ≤ (H : ℝ))
    (hdensity : δ*(H : ℝ) ≤ (((range H).filter fun h : ℕ ↦
      ∃ k : ℤ, |(h : ℝ)*α - k| ≤ θ).card : ℝ)) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 4/δ ∧ ∃ p : ℤ, |(q : ℝ)*α - p| ≤ 64*θ/(δ^2 * (H : ℝ)) := by
  let t := (range H).filter fun h : ℕ ↦ ∃ k : ℤ, |(h : ℝ)*α - k| ≤ θ
  let s := t.image ((↑) : ℕ → ℤ)
  have hs : s.card = t.card := card_image_of_injective t Int.ofNat_injective
  have hds : δ*(H : ℝ) ≤ (s.card : ℝ) := by rw [hs]; exact hdensity
  have hin (x : ℤ) (hx : x ∈ s) : (0 : ℝ) ≤ x ∧ (x : ℝ) ≤ H := by
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    have hlt : n < H := mem_range.mp (mem_filter.mp hn).1
    simpa using And.intro (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_le.mpr hlt.le : (n : ℝ) ≤ H)
  refine smallFractionalPartsInverse_finset (β := 0) s hδ hδ1 hθ0 hθ
    (mass_of_size hδ hδ1 hH) ?_ hds ?_
  · intro x hx y hy
    simpa using abs_sub_le_of_le_of_le (hin x hx).1 (hin x hx).2 (hin y hy).1 (hin y hy).2
  · intro x hx
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    simpa using (mem_filter.mp hn).2

end Erdos773.Weyl
