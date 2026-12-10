import Mathlib

namespace Erdos138.Tag

noncomputable def tag {m : ℕ} (M : ℕ) (x y : Fin m → ℝ) (t : ℕ) : Fin m → ℤ :=
  fun r => ⌊(M : ℝ) * (x r + (t : ℝ) * y r)⌋ % (M : ℤ)

structure Frame {m : ℕ} (k M : ℕ) (x y : Fin m → ℝ) where
  g : ℕ
  v : Fin m → ℤ
  pos : 0 < g
  gap : ∀ {s t : ℕ}, s ≤ t → t < k → tag M x y s = tag M x y t → g ∣ t - s
  floor_inc : ∀ {s l : ℕ}, s + g*l < k → tag M x y s = tag M x y (s + g*l) → ∀ r,
    ⌊x r + ((s + g*l : ℕ) : ℝ)*y r⌋ = ⌊x r + (s : ℝ)*y r⌋ + (l : ℤ)*v r
  fill : ∀ {s q : ℕ}, s + g*q < k → tag M x y s = tag M x y (s + g*q) → ∀ l ≤ q,
    tag M x y (s + g*l) = tag M x y s
  drift : ∀ {s q : ℕ}, s + g*q < k → tag M x y s = tag M x y (s + g*q) → ∀ r,
    |(M : ℝ)*((g : ℝ)*y r - (v r : ℝ))| * (q : ℝ) < 1


private lemma cell_div {M : ℕ} (hM : 0 < M) (z : ℝ) :
    ⌊(M : ℝ) * z⌋ / (M : ℤ) = ⌊z⌋ := by
  rw [← Int.floor_div_natCast, mul_div_cancel_left₀ _ (by exact_mod_cast hM.ne')]

private lemma cell_inc {M : ℕ} (hM : 0 < M) {z z' : ℝ}
    (h : ⌊(M : ℝ) * z⌋ % (M : ℤ) = ⌊(M : ℝ) * z'⌋ % (M : ℤ)) :
    ⌊(M : ℝ) * z'⌋ - ⌊(M : ℝ) * z⌋ = (M : ℤ) * (⌊z'⌋ - ⌊z⌋) := by
  have h1 := Int.emod_add_mul_ediv ⌊(M : ℝ) * z⌋ (M : ℤ)
  have h2 := Int.emod_add_mul_ediv ⌊(M : ℝ) * z'⌋ (M : ℤ)
  rw [cell_div hM, h] at h1
  rw [cell_div hM] at h2
  linarith

private lemma cell_error {M : ℕ} (hM : 0 < M) {z z' : ℝ}
    (h : ⌊(M : ℝ) * z⌋ % (M : ℤ) = ⌊(M : ℝ) * z'⌋ % (M : ℤ)) :
    |(M : ℝ) * ((z' - z) - ((⌊z'⌋ - ⌊z⌋ : ℤ) : ℝ))| < 1 := by
  have e : (⌊(M : ℝ) * z'⌋ : ℝ) - (⌊(M : ℝ) * z⌋ : ℝ) =
      (M : ℝ) * ((⌊z'⌋ - ⌊z⌋ : ℤ) : ℝ) := by exact_mod_cast cell_inc hM h
  rw [abs_lt]; constructor <;> linarith only [e, Int.floor_le ((M:ℝ)*z), Int.floor_le ((M:ℝ)*z'),
      Int.lt_floor_add_one ((M:ℝ)*z), Int.lt_floor_add_one ((M:ℝ)*z')]

/-- An integral determinant with absolute value strictly below one vanishes. -/
private lemma det_zero {M h p : ℕ} {w u : ℤ} {y : ℝ}
    (hsize : h + p < M)
    (h1 : |(M : ℝ) * ((h : ℝ)*y - (w : ℝ))| < 1)
    (h2 : |(M : ℝ) * ((p : ℝ)*y - (u : ℝ))| < 1) :
    (h : ℤ)*u = (p : ℤ)*w := by
  have he : (M : ℝ) * ((h : ℝ)*(u : ℝ) - (p : ℝ)*(w : ℝ)) =
      (p : ℝ)*((M : ℝ)*((h : ℝ)*y - (w : ℝ))) -
      (h : ℝ)*((M : ℝ)*((p : ℝ)*y - (u : ℝ))) := by ring
  let d := (h : ℤ)*u - (p : ℤ)*w
  have he2 : |(M : ℝ) * (d : ℝ)| ≤ (p : ℝ) + (h : ℝ) := by
    dsimp [d]; push_cast
    rw [he]
    have ht := abs_sub_le (p*((M : ℝ)*(h*y-w))) (0:ℝ) (h*((M : ℝ)*(p*y-u)))
    simp only [sub_zero, zero_sub, abs_neg, abs_mul (p:ℝ), abs_mul (h:ℝ), abs_of_nonneg (Nat.cast_nonneg p : (0:ℝ) ≤ p), abs_of_nonneg (Nat.cast_nonneg h : (0:ℝ) ≤ h)] at ht
    nlinarith only [ht, mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg p : (0:ℝ) ≤ p),
      mul_le_mul_of_nonneg_left h2.le (Nat.cast_nonneg h : (0:ℝ) ≤ h)]
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), ← Int.cast_abs] at he2
  have hlt : (p:ℝ) + h < (M:ℝ) := by exact_mod_cast (by omega : p+h < M)
  have ha : |d| < 1 := by
    by_contra! hneg
    have hn : (1:ℝ) ≤ (|d| : ℤ) := by exact_mod_cast hneg
    have hn' := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg M : (0:ℝ) ≤ M)
    linarith
  exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp ha)

private noncomputable def jump {m : ℕ} (x y : Fin m → ℝ) (s p : ℕ) (r : Fin m) : ℤ :=
  ⌊x r + ((s+p : ℕ) : ℝ)*y r⌋ - ⌊x r + (s : ℝ)*y r⌋

private lemma gap_error {M m s p : ℕ} {x y : Fin m → ℝ} (hM : 0 < M)
    (h : tag M x y s = tag M x y (s+p)) (r : Fin m) :
    |(M:ℝ) * ((p:ℝ)*y r - (jump x y s p r : ℝ))| < 1 := by
  have he := cell_error hM (congrFun h r)
  dsimp [jump]
  convert! he using 3; push_cast; ring

private lemma refines {l q : ℕ} (a b : ℝ) (h : l ≤ q)
    (hf : ⌊a + (q : ℝ)*b⌋ = ⌊a⌋) : ⌊a + (l : ℝ)*b⌋ = ⌊a⌋ := by
  have hl : (l:ℝ) ≤ (q:ℝ) := by exact_mod_cast h
  by_cases hb : 0 ≤ b
  · apply le_antisymm _ (Int.floor_mono (by linarith only [mul_nonneg (Nat.cast_nonneg l : (0:ℝ) ≤ l) hb] : a ≤ a + (l:ℝ)*b))
    rw [← hf]
    exact Int.floor_mono (by linarith only [mul_le_mul_of_nonneg_right hl hb])
  · apply le_antisymm (Int.floor_mono (by have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg l) (le_of_not_ge hb); linarith))
    rw [← hf]
    exact Int.floor_mono (by linarith only [mul_le_mul_of_nonpos_right hl (le_of_not_ge hb)])

private lemma scaled_floor (M s g i : ℕ) (x y : ℝ) (v : ℤ) :
    ⌊(M:ℝ)*(x+((s+g*i:ℕ):ℝ)*y)⌋ =
      ⌊(M:ℝ)*(x+(s:ℝ)*y)+(i:ℝ)*((M:ℝ)*((g:ℝ)*y-(v:ℝ)))⌋ + (M:ℤ)*((i:ℤ)*v) := by
  rw [← Int.floor_add_intCast]
  congr 1
  push_cast
  ring

private lemma no_holes {M m s g q l : ℕ} {x y : Fin m → ℝ} (hM : 0 < M)
    (h : tag M x y s = tag M x y (s+g*q)) (v : Fin m → ℤ)
    (hv : ∀ r, jump x y s (g*q) r = (q:ℤ)*v r) (hl : l ≤ q) :
    tag M x y (s+g*l) = tag M x y s := by
  funext r
  have he := cell_inc hM (congrFun h r)
  change _ - _ = (M:ℤ) * jump x y s (g*q) r at he
  rw [hv r, scaled_floor M s g q (x r) (y r) (v r)] at he
  have hq : ⌊(M:ℝ)*(x r+(s:ℝ)*y r)+(q:ℝ)*((M:ℝ)*((g:ℝ)*y r-(v r:ℝ)))⌋ =
      ⌊(M:ℝ)*(x r+(s:ℝ)*y r)⌋ := by omega
  dsimp [tag]
  rw [scaled_floor M s g l (x r) (y r) (v r), refines _ _ hl hq, Int.add_mul_emod_self_left]

/-- The reduced common period of a rational vector `w/h`. -/
private lemma common_period {h m : ℕ} (hh : 0 < h) (w : Fin m → ℤ) :
    ∃ (g : ℕ) (v : Fin m → ℤ), 0 < g ∧ (∀ r, (h:ℤ)*v r = (g:ℤ)*w r) ∧
      ∀ (p : ℕ), (∀ r, (h : ℤ) ∣ (p : ℤ)*w r) → g ∣ p := by
  let a : Fin m → ZMod h := fun r => (w r : ZMod h)
  let g := addOrderOf a
  have hchar (p : ℕ) : g ∣ p ↔ ∀ r, (h:ℤ) ∣ (p:ℤ)*w r := by
    rw [show g = addOrderOf a from rfl, addOrderOf_dvd_iff_nsmul_eq_zero]
    constructor
    · intro he r
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa only [Int.cast_mul, Int.cast_natCast, a, Pi.smul_apply, nsmul_eq_mul,
        Pi.zero_apply] using congrFun he r
    · intro he
      funext r
      have hr := (ZMod.intCast_zmod_eq_zero_iff_dvd _ h).2 (he r)
      simpa only [Int.cast_mul, Int.cast_natCast, Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply, a] using hr
  have hg : 0 < g := Nat.pos_of_dvd_of_pos ((hchar h).2 fun r => dvd_mul_right _ _) hh
  choose v hv using (hchar g).1 (dvd_refl _)
  exact ⟨g, v, hg, fun r => (hv r).symm, fun p => (hchar p).2⟩

private lemma exists_frame_aux {k M m : ℕ} {x y : Fin m → ℝ} (hM : 2*k < M)
    {s₀ h : ℕ} (hh : 0 < h) (hk : s₀+h < k) (he : tag M x y s₀ = tag M x y (s₀+h)) :
    Nonempty (Frame k M x y) := by
  have hm : 0 < M := by omega
  let w := jump x y s₀ h
  obtain ⟨g, v, hg, hv, hper⟩ := common_period hh w
  have hdet {s p : ℕ} (ht : s+p < k) (hs : tag M x y s = tag M x y (s+p)) (r : Fin m) :
      (h:ℤ)*jump x y s p r = (p:ℤ)*w r :=
    det_zero (M := M) (by omega) (gap_error hm he r) (gap_error hm hs r)
  have hjump {s q : ℕ} (ht : s+g*q<k) (hs : tag M x y s = tag M x y (s+g*q)) (r : Fin m) :
      jump x y s (g*q) r = (q:ℤ)*v r := by
    apply mul_left_cancel₀ (by exact_mod_cast hh.ne' : (h:ℤ) ≠ 0)
    calc (h:ℤ)*jump x y s (g*q) r = ((g*q:ℕ):ℤ)*w r := hdet ht hs r
      _ = (q:ℤ)*((g:ℤ)*w r) := by push_cast; ring
      _ = _ := by rw [← hv]; ring
  refine ⟨⟨g, v, hg, ?_, ?_, ?_, ?_⟩⟩
  · intro s t hst ht hs
    let p := t-s
    have hep : s+p=t := by dsimp [p]; omega
    apply hper p
    intro r
    exact ⟨jump x y s p r, (hdet (hep ▸ ht) (hep ▸ hs) r).symm⟩
  · intro s l ht hs r
    exact sub_eq_iff_eq_add.mp (hjump ht hs r) |>.trans (add_comm _ _)
  · intro s q ht hs l hl
    exact no_holes hm hs v (hjump ht hs) hl
  · intro s q ht hs r
    have he := gap_error hm hs r
    rw [hjump ht hs r] at he
    push_cast at he
    rw [← abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q), ← abs_mul]
    convert! he using 2; ring

/-- A fine cyclic cell partition resolves every arithmetic path into fibers that are
arithmetic intervals of common stride. On all these fibers the integer parts of
the coordinates have the same step vector. -/
theorem exists_frame {m : ℕ} (k M : ℕ) (x y : Fin m → ℝ) (hM : 2*k < M) :
    Nonempty (Frame k M x y) := by
  by_cases hc : ∃ s p : ℕ, 0 < p ∧ s+p < k ∧ tag M x y s = tag M x y (s+p)
  · obtain ⟨s,p,hp,ht,he⟩ := hc
    exact exists_frame_aux hM hp ht he
  · have hq {s q : ℕ} (ht : s+1*q<k) (hs : tag M x y s = tag M x y (s+1*q)) : q=0 := by
      by_contra! hn
      apply hc
      exact ⟨s,q, Nat.pos_of_ne_zero hn, by simpa using ht, by simpa using hs⟩
    refine ⟨⟨1, fun _ => 0, Nat.zero_lt_one, fun _ _ _ => one_dvd _, ?_, ?_, ?_⟩⟩
    · intro s l ht hs r; simp [hq ht hs]
    · intro s q ht hs l hl
      have := hq ht hs
      have hl₀ : l=0 := by omega
      simp [hl₀]
    · intro s q ht hs r; simp [hq ht hs]

end Erdos138.Tag
