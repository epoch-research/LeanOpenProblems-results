import Submission.LCWordsDyadic

/-! # Scalar dichotomy at a torus cut

A short signed lift either stays in the chart `[0,1)`, or meets an integer.
In the latter case an entire block at the farther endpoint is separated by the
dyadic mantissa buckets when sampled at stride `n`.
-/

namespace LogCut

/-- On a common dyadic octave a full bucket width suffices for separation. -/
private theorem cross_same_octave {m : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : Int.log 2 a = Int.log 2 b)
    (hgap : (2 : ℝ) ^ Int.log 2 a ≤ (m : ℝ) * (b-a)) :
    mantbin m a ≠ mantbin m b := by
  intro hab
  let P := (2 : ℝ) ^ Int.log 2 a
  have hP : 0 < P := zpow_pos (by norm_num) _
  have h₁ := ((mantbin_eq_iff (m := m) ha _).mp rfl).1
  have h₂ := ((mantbin_eq_iff (m := m) hb _).mp hab.symm).2
  rw [← he] at h₂
  change (mantbin m a : ℝ) ≤ m * (a/P-1) at h₁
  change (m : ℝ) * (b/P-1) < (mantbin m a : ℝ) + 1 at h₂
  have hlt : (m : ℝ) * (b-a) / P < 1 := calc
    _ = m * (b/P-1) - m * (a/P-1) := by ring
    _ < _ := by linarith only [h₁, h₂]
  exact (not_lt_of_ge hgap) (by simpa using (div_lt_iff₀ hP).mp hlt)

/-- The ratio bound prevents a collision across an octave seam as well:
if `b` is in the next octave, compare `b/2` and `a` in the same octave. -/
private theorem cross_mantbin_ne {m : ℕ} {a b : ℝ} (hm : (4 : ℝ) ≤ m)
    (ha : 0 < a) (hab : a ≤ b) (hratio : 2*b ≤ 3*a)
    (hgap : a ≤ (m : ℝ) * (b-a)) : mantbin m a ≠ mantbin m b := by
  let P := (2 : ℝ) ^ Int.log 2 a
  have ⟨hlo, hhi⟩ := dyadic_bounds ha
  change P ≤ a at hlo
  change a < P*2 at hhi
  have hb := lt_of_lt_of_le ha hab
  by_cases h : b < P*2
  · exact cross_same_octave ha hb (dyadic_log_eq (hlo.trans hab) h).symm (hlo.trans hgap)
  · have hhalf : 0 < b/2 := by positivity
    have he : Int.log 2 (b/2) = Int.log 2 a := dyadic_log_eq
      (by change P ≤ b/2; linarith only [not_lt.mp h])
      (by change b/2 < P*2; linarith only [hhi, hratio, ha])
    have hg : P ≤ (m : ℝ) * (a-b/2) := by
      have hmul := mul_le_mul_of_nonneg_right hm (by linarith only [ha, hratio] : 0 ≤ a-b/2)
      linarith only [hlo, hratio, hmul]
    have hn := cross_same_octave (m := m) hhalf ha he (by rwa [he])
    have hscale := mantbin_zpow_mul m 1 (le_of_lt hhalf)
    have hs : mantbin m b = mantbin m (b/2) := by
      convert hscale using 2; norm_num; ring
    exact fun hcollision => hn (hs.symm.trans hcollision.symm)

/-- Separation criterion expressed in units of the (positive) step magnitude. -/
private theorem cross_scaled_ne {m : ℕ} {w a b n k : ℝ}
    (hm : (4 : ℝ) ≤ m) (hw : 0 < w) (ha : 0 < a) (hn : 0 ≤ n)
    (hsep : n ≤ b-a) (hratio : 2*b ≤ 3*a) (hak : a ≤ k) (hkm : k ≤ (m : ℝ)*n) :
    mantbin m (w*a) ≠ mantbin m (w*b) := by
  apply cross_mantbin_ne hm (mul_pos hw ha)
  · exact mul_le_mul_of_nonneg_left (by linarith only [hsep, hn]) hw.le
  · linarith only [mul_le_mul_of_nonneg_left hratio hw.le]
  · calc w*a ≤ w*((m:ℝ)*(b-a)) := mul_le_mul_of_nonneg_left
           (hak.trans (hkm.trans (mul_le_mul_of_nonneg_left hsep (by positivity)))) hw.le
         _ = (m:ℝ)*(w*b-w*a) := by ring

/-- The affine lift using the signed representative of the step. -/
private theorem cross_lift (x y : ℝ) (q : ℕ) :
    fr (x + (q:ℝ)*y) = fr (fr x + (q:ℝ)*(y - round y)) := by
  apply Int.fract_eq_fract.mpr
  refine ⟨⌊x⌋ + (q:ℤ)*round y, ?_⟩
  simp only [fr, Int.fract, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  ring

/-- Failure of the single chart supplies a real crossing time, not necessarily
an integral time.  Starting at zero is allowed. -/
private theorem cross_witness {u v I : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u < 1) (hI : 0 ≤ I)
    (hbad : ¬ (0 ≤ u+I*v ∧ u+I*v < 1)) :
    v ≠ 0 ∧ ∃ (s : ℝ) (z : ℤ), 0 ≤ s ∧ s ≤ I ∧ u+s*v = (z : ℝ) := by
  by_cases hz : 0 ≤ u+I*v
  · have htop : 1 ≤ u+I*v := le_of_not_gt (fun hh => hbad ⟨hz, hh⟩)
    have hv : 0 < v := by
      by_contra! h
      linarith only [hu₁, htop, mul_nonpos_of_nonneg_of_nonpos hI h]
    refine ⟨hv.ne', (1-u)/v, 1, div_nonneg (by linarith) hv.le,
      (div_le_iff₀ hv).mpr (by linarith only [htop]), ?_⟩
    rw [div_mul_cancel₀ _ hv.ne']; push_cast; ring
  · have hbot : u+I*v < 0 := lt_of_not_ge hz
    have hv : v < 0 := by
      by_contra! h
      linarith only [hu₀, hbot, mul_nonneg hI h]
    have hv' : 0 < -v := neg_pos.mpr hv
    refine ⟨hv.ne, u/(-v), 0, div_nonneg hu₀ hv'.le,
      (div_le_iff₀ hv').mpr (by linarith only [hbot]), ?_⟩
    simp only [Int.cast_zero, div_neg, neg_mul, div_mul_cancel₀ _ hv.ne, add_neg_cancel]

/-- At distance strictly less than one half from zero the torus norm is the
ordinary absolute value (including the point zero itself). -/
private theorem cross_norm_small {d : ℝ} (hd : |d| < 1/2) : normT d = |d| := by
  have hr : round d = 0 := round_eq_zero_iff.mpr ⟨(abs_lt.mp hd).1.le, (abs_lt.mp hd).2⟩
  change min (Int.fract d) (1-Int.fract d) = |d|
  rw [← abs_sub_round_eq_min, hr]; simp

/-- Along a crossing, the radii on the entire index interval have exactly the
form `|v| * |q-s|`; the integer at the seam causes no endpoint exception. -/
private theorem cross_radii {x y v s : ℝ} {k : ℕ} {z : ℤ}
    (hv : v = y-round y) (hs₀ : 0 ≤ s) (hsk : s ≤ k) (hz : fr x+s*v = z)
    (hshort : (k : ℝ)*|v| < 1/4) (q : ℕ) (hq : q ≤ k) :
    normT (x+(q:ℝ)*y) = |v| * |(q:ℝ)-s| := by
  let d := ((q:ℝ)-s)*v
  have hadd : fr x+(q:ℝ)*v = d+(z:ℝ) := by dsimp [d]; linarith only [hz]
  have hfr : fr (x+(q:ℝ)*y) = fr d := by
    rw [cross_lift, ← hv, hadd]; exact Int.fract_add_intCast d z
  have hq' : (q : ℝ) ≤ k := by exact_mod_cast hq
  have hq₀ : (0:ℝ) ≤ q := by positivity
  have hdist : |(q:ℝ)-s| ≤ k := abs_le.mpr ⟨by linarith, by linarith⟩
  have hd : |d| < 1/2 := calc
    _ = |(q:ℝ)-s| * |v| := abs_mul _ _
    _ ≤ (k:ℝ)*|v| := mul_le_mul_of_nonneg_right hdist (abs_nonneg _)
    _ < _ := by linarith only [hshort]
  calc normT (x+(q:ℝ)*y) = normT d := by simp only [normT, hfr]
       _ = |d| := cross_norm_small hd
       _ = _ := by rw [abs_mul]; exact mul_comm _ _

/-- Each residue class of a rectangle has stride `n`. -/
private theorem cross_block_injective {L n start : ℕ} {f : ℕ → ℤ}
    (hsep : ∀ p q : ℕ, start ≤ p → q ≤ start+L*n → p+n ≤ q → f p ≠ f q) :
    ∀ j < n, Function.Injective (fun t : Fin L => f (start+j+t.val*n)) := by
  intro j hj
  have hlt (a b : Fin L) (hab : a < b) :
      f (start+j+a.val*n) ≠ f (start+j+b.val*n) := by
    have hab' := Nat.mul_le_mul_right n (show a.val+1 ≤ b.val from hab)
    have hbL := Nat.mul_le_mul_right n (show b.val+1 ≤ L from b.isLt)
    rw [Nat.add_mul, Nat.one_mul] at hab' hbL
    apply hsep <;> omega
  intro a b heq
  rcases lt_trichotomy a b with h | h | h
  · exact False.elim (hlt a b h heq)
  · exact h
  · exact False.elim (hlt b a h heq.symm)

/-- Sample the last block if the crossing is in the first half, and the first
block otherwise. Within the chosen block the distances have ratio at most
`3/2`, and slots in any one column are at least `n` apart. -/
private theorem cross_endpoint {m L k n : ℕ} {r : ℕ → ℝ} {s w : ℝ}
    (hL : 1 ≤ L) (hn : 1 ≤ n) (hk : 8*(L*n) ≤ k) (hm : 4 ≤ m) (hkm : k ≤ m*n)
    (hw : 0 < w) (hs₀ : 0 ≤ s) (hsk : s ≤ k)
    (hr : ∀ q : ℕ, q ≤ k → r q = w*|(q:ℝ)-s|) :
    ∃ start : ℕ, (start = 0 ∨ start = k-L*n) ∧ start+L*n ≤ k ∧
      ∀ j < n, Function.Injective (fun t : Fin L => mantbin m (r (start+j+t.val*n))) := by
  let B := L*n
  change 8*B ≤ k at hk
  have hB : 0 < B := Nat.mul_pos hL hn
  have hBk : B ≤ k := by omega
  have hB' : (0:ℝ) < B := by exact_mod_cast hB
  have hk' : 8*(B:ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hkm' : (k:ℝ) ≤ (m:ℝ)*n := by exact_mod_cast hkm
  by_cases hs : 2*s ≤ k
  · refine ⟨k-B, Or.inr rfl, by change k-B+B ≤ k; omega, ?_⟩
    apply cross_block_injective (f := fun q => mantbin m (r q))
    intro p q hp hq hpq
    change q ≤ k-B+B at hq
    rw [Nat.sub_add_cancel hBk] at hq
    have hp' : (k:ℝ)-B ≤ p := by
      rw [← Nat.cast_sub hBk]; exact_mod_cast hp
    have hq' : (q:ℝ) ≤ k := by exact_mod_cast hq
    have hpq' : (p:ℝ)+n ≤ q := by exact_mod_cast hpq
    have hn₀ : (0:ℝ) ≤ n := by positivity
    have hps : 0 < (p:ℝ)-s := by linarith only [hp', hk', hs, hB']
    have hqs : 0 ≤ (q:ℝ)-s := by linarith only [hps, hpq', hn₀]
    change mantbin m (r p) ≠ mantbin m (r q)
    rw [hr p (by omega), hr q hq, abs_of_nonneg hps.le, abs_of_nonneg hqs]
    apply cross_scaled_ne (k := (k:ℝ)) (n := (n:ℝ)) hm' hw hps hn₀ _ _ _ hkm'
    · linarith only [hpq']
    · linarith only [hp', hq', hs, hk']
    · linarith only [hq', hpq', hn₀, hs₀]
  · refine ⟨0, Or.inl rfl, by simpa using hBk, ?_⟩
    apply cross_block_injective (f := fun q => mantbin m (r q))
    intro p q _ hq hpq
    change q ≤ 0+B at hq
    rw [Nat.zero_add] at hq
    have hq' : (q:ℝ) ≤ B := by exact_mod_cast hq
    have hpq' : (p:ℝ)+n ≤ q := by exact_mod_cast hpq
    have hp₀ : (0:ℝ) ≤ p := by positivity
    have hq₀ : (0:ℝ) ≤ q := by positivity
    have hn₀ : (0:ℝ) ≤ n := by positivity
    have hqs : 0 < s-(q:ℝ) := by linarith only [hq', hk', not_le.mp hs, hB']
    have hps : 0 ≤ s-(p:ℝ) := by linarith only [hqs, hpq', hn₀]
    change mantbin m (r p) ≠ mantbin m (r q)
    rw [hr p (by omega), hr q (hq.trans hBk), abs_sub_comm (p:ℝ) s,
      abs_sub_comm (q:ℝ) s, abs_of_nonneg hps, abs_of_nonneg hqs.le]
    apply Ne.symm
    apply cross_scaled_ne (k := (k:ℝ)) (n := (n:ℝ)) hm' hw hqs hn₀ _ _ _ hkm'
    · linarith only [hpq']
    · linarith only [hq', hp₀, not_le.mp hs, hk']
    · linarith only [hsk, hq₀]

/-- General endpoint form.  `k` need not be a multiple of the block length.
The hypotheses give room to select the farther endpoint and guarantee at
least a bucket width of separation within one octave. -/
theorem scalar_crossing_dichotomy_of_bounds (m L k n : ℕ)
    (hL : 1 ≤ L) (hn : 1 ≤ n) (hk : 8*(L*n) ≤ k) (hm : 4 ≤ m) (hkm : k ≤ m*n)
    (x y : ℝ) (hy : (k:ℝ)*normT y < 1/4) :
    (∃ u v : ℝ, ∀ i : Fin k, fr (x+(i.val:ℝ)*y) = u+(i.val:ℝ)*v) ∨
    ∃ start : ℕ, (start = 0 ∨ start = k-L*n) ∧ start+L*n ≤ k ∧
      ∀ j < n, Function.Injective (fun t : Fin L => radbin m (x+(↑(start+j+t.val*n):ℝ)*y)) := by
  classical
  let v := y-(round y : ℝ)
  by_cases hchart : ∀ i : Fin k, 0 ≤ fr x+(i.val:ℝ)*v ∧ fr x+(i.val:ℝ)*v < 1
  · refine Or.inl ⟨fr x, v, fun i => ?_⟩
    exact (cross_lift x y i.val).trans (Int.fract_eq_self.mpr (hchart i))
  · obtain ⟨i, hi⟩ := not_forall.mp hchart
    obtain ⟨hv, s, z, hs₀, hsi, hz⟩ := cross_witness (u := fr x) (I := (i.val:ℝ))
      (Int.fract_nonneg x) (Int.fract_lt_one x) (by positivity) hi
    have hsk : s ≤ k := hsi.trans (by exact_mod_cast i.isLt.le)
    have hv' : |v| = normT y := abs_sub_round_eq_min y
    have hshort : (k:ℝ)*|v| < 1/4 := hv' ▸ hy
    exact Or.inr (cross_endpoint (r := fun q => normT (x+(q:ℝ)*y)) hL hn hk hm hkm
      (abs_pos.mpr hv) hs₀ hsk (cross_radii (y := y) rfl hs₀ hsk hz hshort))

/-- Scalar crossing dichotomy in the exact `k = 32*L*n` parameterization. -/
theorem scalar_crossing_dichotomy (m L k n : ℕ)
    (hL : 1 ≤ L) (hn : 1 ≤ n) (hk : k = 32*L*n) (hm : 1024*L ≤ m)
    (x y : ℝ) (hy : (k:ℝ)*normT y < 1/4) :
    (∃ u v : ℝ, ∀ i : Fin k, fr (x+(i.val:ℝ)*y) = u+(i.val:ℝ)*v) ∨
    ∃ start : ℕ, start+L*n ≤ k ∧
      ∀ j < n, Function.Injective (fun t : Fin L => radbin m (x+(↑(start+j+t.val*n):ℝ)*y)) := by
  have hk₈ : 8*(L*n) ≤ k := by rw [hk, Nat.mul_assoc]; omega
  have hkm : k ≤ m*n := by rw [hk]; exact Nat.mul_le_mul_right n (by omega)
  rcases scalar_crossing_dichotomy_of_bounds m L k n hL hn hk₈ (by omega) hkm x y hy with
    h | ⟨s, _, hs, hinj⟩
  · exact Or.inl h
  · exact Or.inr ⟨s, hs, hinj⟩

/-- Floor-stride version, valid for every `k ≥ 32*L`, with no divisibility
hypothesis. The block can still be chosen at one of the two endpoints. -/
theorem scalar_crossing_dichotomy_div (m L k : ℕ)
    (hL : 1 ≤ L) (hk : 32*L ≤ k) (hm : 1024*L ≤ m)
    (x y : ℝ) (hy : (k:ℝ)*normT y < 1/4) :
    let n := k/(32*L)
    (∃ u v : ℝ, ∀ i : Fin k, fr (x+(i.val:ℝ)*y) = u+(i.val:ℝ)*v) ∨
    ∃ start : ℕ, (start = 0 ∨ start = k-L*n) ∧ start+L*n ≤ k ∧
      ∀ j < n, Function.Injective (fun t : Fin L => radbin m (x+(↑(start+j+t.val*n):ℝ)*y)) := by
  let n := k/(32*L)
  have hden : 0 < 32*L := by omega
  have hn : 1 ≤ n := Nat.div_pos hk hden
  have hlo : 32*L*n ≤ k := Nat.mul_div_le k (32*L)
  have hk₈ : 8*(L*n) ≤ k := by rw [Nat.mul_assoc] at hlo; omega
  have hhi : k < 32*L*(n+1) := Nat.lt_mul_div_succ k hden
  have hkm : k ≤ m*n := calc
    k ≤ 32*L*(n+1) := hhi.le
    _ ≤ 32*L*(2*n) := Nat.mul_le_mul_left _ (by omega)
    _ = 64*L*n := by ring
    _ ≤ m*n := Nat.mul_le_mul_right n (by omega)
  exact scalar_crossing_dichotomy_of_bounds m L k n hL hn hk₈ (by omega) hkm x y hy

end LogCut
