import Submission.LCWordsDyadic

/-! # Collinearity and dyadic normalization for small affine lifting errors -/

namespace LogCut

/-- A dyadic zoom level between `8*(l+1)` and `16*(l+1)`. -/
def zoomExp (l : ℕ) : ℕ := Nat.log 2 (8*(l+1)) + 1

def zoomSize (l : ℕ) : ℕ := 2 ^ zoomExp l

theorem zoomSize_bounds (l : ℕ) : 8*(l+1) < zoomSize l ∧ zoomSize l ≤ 16*(l+1) := by
  refine ⟨Nat.lt_pow_succ_log_self (by decide) _, ?_⟩
  have h := Nat.pow_log_le_self 2 (show 8*(l+1) ≠ 0 by positivity)
  dsimp [zoomSize,zoomExp]; rw [pow_succ]; omega

/-- We use the unevaluated affine lift throughout the local geometry. -/
def slot {l : ℕ} (x y : ℝ) (i : Fin l) : ℝ := x + (i.val : ℝ)*y

private theorem indexDiff_le {l : ℕ} (i j : Fin l) : |(i.val : ℝ) - (j.val : ℝ)| ≤ (l : ℝ) := by
  have hi : (i.val : ℝ) ≤ l := by exact_mod_cast i.isLt.le
  have hj : (j.val : ℝ) ≤ l := by exact_mod_cast j.isLt.le
  rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val, Nat.cast_nonneg (α := ℝ) j.val]

private theorem indexDiff_ge {l : ℕ} {i j : Fin l} (h : i ≠ j) :
    1 ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
  have hn : (i.val : ℤ) - (j.val : ℤ) ≠ 0 := by
    intro hh; apply h; apply Fin.ext; omega
  exact_mod_cast Int.one_le_abs hn

/-- Integer interpolation defects vanish on the slots whose lifting errors are small. -/
theorem near_affine_lifts {l : ℕ} (x y : ℝ) (q : Fin l → ℤ) :
    ∃ a b : ℝ, ∀ i : Fin l, (zoomSize l : ℝ) * |slot x y i - (q i : ℝ)| < 1 →
      slot x y i - (q i : ℝ) = slot a b i := by
  classical
  let r (i : Fin l) := slot x y i - (q i : ℝ)
  let near (i : Fin l) := (zoomSize l : ℝ) * |r i| < 1
  change ∃ a b, ∀ i, near i → r i = slot a b i
  by_cases h0 : ∃ i, near i
  · obtain ⟨i,hi⟩ := h0
    by_cases h1 : ∃ j, near j ∧ j ≠ i
    · obtain ⟨j,hj,hji⟩ := h1
      let d := (j.val : ℝ) - i.val
      have hd : d ≠ 0 := by have := indexDiff_ge hji; intro he; change |d| ≥ 1 at this; norm_num [he] at this
      let b := (r j - r i) / d
      refine ⟨r i - (i.val : ℝ)*b, b, ?_⟩
      intro t ht
      let z : ℤ := ((j.val : ℤ)-i.val)*q t + ((t.val : ℤ)-j.val)*q i + ((i.val : ℤ)-t.val)*q j
      have hz : -(z : ℝ) = ((j.val : ℝ)-i.val)*r t + ((t.val : ℝ)-j.val)*r i + ((i.val : ℝ)-t.val)*r j := by
        dsimp [z,r,slot]; push_cast; ring
      have hK : (4:ℝ) * l ≤ zoomSize l := by
        exact_mod_cast (show 4*l ≤ zoomSize l by have := (zoomSize_bounds l).1; omega)
      have htiny (a b c : Fin l) (hc : near c) : |((a.val : ℝ)-b.val)*r c| ≤ 1/4 := by
        change (zoomSize l : ℝ) * |r c| < 1 at hc
        rw [abs_mul]
        have h := (indexDiff_le a b).trans (show (l : ℝ) ≤ zoomSize l / 4 by linarith)
        nlinarith [mul_le_mul_of_nonneg_right h (abs_nonneg (r c))]
      have hsmall : |(z : ℝ)| < 1 := by
        rw [← abs_neg (z : ℝ), hz]
        calc _ ≤ (|((j.val : ℝ)-i.val)*r t| + |((t.val : ℝ)-j.val)*r i|) + |((i.val : ℝ)-t.val)*r j| :=
                (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
          _ < 1 := by linarith [htiny j i t ht, htiny t j i hi, htiny i t j hj]
      have hzero : z = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hsmall)
      rw [hzero, Int.cast_zero, neg_zero] at hz
      dsimp only [slot, b]; field_simp [hd]; dsimp [d]; linarith only [hz]
    · refine ⟨r i, 0, ?_⟩
      intro j hj
      have h : j = i := by by_contra hn; exact h1 ⟨j,hj,hn⟩
      simp [h,slot]
  · exact ⟨0,0, fun i hi => (h0 ⟨i,hi⟩).elim⟩

private theorem two_small_bound {l : ℕ} {a b : ℝ} {i j : Fin l} (hij : i ≠ j)
    (hi : |slot a b i| < 1) (hj : |slot a b j| < 1) (k : Fin l) :
    |slot a b k| ≤ 1 + 2*(l : ℝ) := by
  have he : ((i.val : ℝ) - j.val)*b = slot a b i - slot a b j := by dsimp [slot]; ring
  have hd : |(i.val : ℝ) - j.val| * |b| < 2 := by
    rw [← abs_mul, he]
    exact (abs_sub _ _).trans_lt (by linarith)
  have hb : |b| ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_right (indexDiff_ge hij) (abs_nonneg b)]
  have hk : slot a b k = slot a b i + ((k.val : ℝ)-i.val)*b := by dsimp [slot]; ring
  rw [hk]; apply (abs_add_le _ _).trans
  rw [abs_mul]
  nlinarith [mul_le_mul (indexDiff_le k i) hb (abs_nonneg _) (Nat.cast_nonneg (α := ℝ) l)]

/-- After a common dyadic zoom, all slots are bounded, and all but one are either zero
or at least one in magnitude. Thus an integer grid suffices for those mantissa labels. -/
theorem normalize_affine_slots {l : ℕ} (hl : 0 < l) (a b : ℝ) :
    ∃ (e : ℤ) (j : Fin l),
      (∀ i : Fin l, (2 : ℝ)^e * |slot a b i| ≤ 2 * zoomSize l) ∧
      ∀ i : Fin l, i ≠ j → slot a b i = 0 ∨ 1 ≤ (2 : ℝ)^e * |slot a b i| := by
  classical
  let i₀ : Fin l := ⟨0,hl⟩
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun i : Fin l => |slot a b i|)
    ⟨i₀, Finset.mem_univ _⟩
  let M := |slot a b k|
  have hiM (i : Fin l) : |slot a b i| ≤ M := hk i (Finset.mem_univ _)
  by_cases hp : M = 0
  · have hzero (i : Fin l) : slot a b i = 0 := abs_nonpos_iff.mp (hp ▸ hiM i)
    exact ⟨0,i₀, fun i => by simp [hzero i], fun i _ => Or.inl (hzero i)⟩
  have hM : 0 < M := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hp)
  let e := (zoomExp l : ℤ) - Int.log 2 M
  have he : (2 : ℝ)^e = (zoomSize l : ℝ) / (2 : ℝ)^Int.log 2 M := by
    simp [e,zoomSize,zpow_sub₀]
  have hP : 0 < (2 : ℝ)^Int.log 2 M := by positivity
  have hK : (0 : ℝ) < zoomSize l := by dsimp [zoomSize]; positivity
  have ⟨h1,h2⟩ := dyadic_bounds hM
  have h3 : (zoomSize l : ℝ) ≤ (2 : ℝ)^e * M := by
    rw [he, div_mul_eq_mul_div, le_div_iff₀ hP]; gcongr
  have h4 : (2 : ℝ)^e * M ≤ 2 * (zoomSize l : ℝ) := by
    rw [he, div_mul_eq_mul_div, div_le_iff₀ hP]; nlinarith [mul_lt_mul_of_pos_left h2 hK]
  have hlim (i : Fin l) : (2 : ℝ)^e * |slot a b i| ≤ 2 * zoomSize l :=
    (mul_le_mul_of_nonneg_left (hiM i) (by positivity)).trans h4
  have hz (i : Fin l) : |slot ((2 : ℝ)^e*a) ((2 : ℝ)^e*b) i| = (2 : ℝ)^e * |slot a b i| := by
    rw [show slot ((2 : ℝ)^e*a) ((2 : ℝ)^e*b) i = (2 : ℝ)^e*slot a b i by dsimp [slot]; ring,
      abs_mul, abs_of_pos (zpow_pos (by norm_num) e)]
  by_cases h : ∃ i : Fin l, (2 : ℝ)^e*|slot a b i| < 1
  · obtain ⟨i,hi⟩ := h
    refine ⟨e,i,hlim, fun j hji => Or.inr (le_of_not_gt fun hj => ?_)⟩
    have hh := two_small_bound hji ((hz j).trans_lt hj) ((hz i).trans_lt hi) k
    rw [hz] at hh
    have hbig : 1 + 2*(l : ℝ) < zoomSize l := by
      exact_mod_cast (show 1 + 2*l < zoomSize l by have := (zoomSize_bounds l).1; omega)
    exact (not_le_of_gt hbig) (h3.trans hh)
  · exact ⟨e,i₀,hlim, fun i _ => Or.inr (le_of_not_gt (fun h' => h ⟨i,h'⟩))⟩

end LogCut
