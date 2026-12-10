import Submission.LCBase

/-! # Short returns versus a uniformly separated stride

We test the two torus clocks `y` and `M*y` together. A stride is certified by
separation at each nonzero lag below `L`; this certificate is independent of
both offsets. At a short return, amplify its signed displacement just to bin
scale. If such amplification requires too long a stride for both clocks, the
divisibility of `M` by the return time forces `M*y` itself to be small.
-/

namespace LogCut

private theorem inverse_norm_round (u : ℝ) : normT u = |u - round u| :=
  (abs_sub_round_eq_min u).symm

private theorem inverse_norm_nonneg (u : ℝ) : 0 ≤ normT u := by
  rw [inverse_norm_round]; exact abs_nonneg _

/-- Candidate integer lift for a multiple of a torus displacement. -/
private theorem inverse_mul_lift (n : ℕ) (u : ℝ) :
    |(n : ℝ)*u - (((n : ℤ)*round u : ℤ) : ℝ)| = (n : ℝ)*normT u := by
  rw [Int.cast_mul, Int.cast_natCast, ← mul_sub, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg n), inverse_norm_round]

private theorem inverse_norm_mul_le (n : ℕ) (u : ℝ) :
    normT ((n : ℝ)*u) ≤ (n : ℝ)*normT u := by
  rw [inverse_norm_round ((n : ℝ)*u), ← inverse_mul_lift]
  exact round_le _ _

private theorem inverse_norm_mul_eq (n : ℕ) (u : ℝ) (h : (n : ℝ)*normT u < 1/2) :
    normT ((n : ℝ)*u) = (n : ℝ)*normT u := by
  rw [← inverse_mul_lift] at h
  have hr : round ((n : ℝ)*u) = (n : ℤ)*round u := round_eq_iff.mpr
    ⟨by linarith only [(abs_lt.mp h).1], by linarith only [(abs_lt.mp h).2]⟩
  rw [inverse_norm_round, hr, inverse_mul_lift]

/-- Equality of ordinary bins gives a *strict* bound even at bin edges. -/
private theorem inverse_same_bin {m : ℕ} {a b : ℝ} (e : bin m a = bin m b) :
    (m : ℝ)*normT (b-a) < 1 := by
  change ⌊(m : ℝ)*fr a⌋ = ⌊(m : ℝ)*fr b⌋ at e
  have ha₀ := Int.floor_le ((m : ℝ)*fr a)
  have ha₁ := Int.lt_floor_add_one ((m : ℝ)*fr a)
  have hb₀ := Int.floor_le ((m : ℝ)*fr b)
  have hb₁ := Int.lt_floor_add_one ((m : ℝ)*fr b)
  rw [← e] at hb₀ hb₁
  have hd : normT (b-a) ≤ |fr b-fr a| := calc
    _ ≤ |(b-a) - ((⌊b⌋-⌊a⌋ : ℤ) : ℝ)| := by rw [inverse_norm_round]; exact round_le _ _
    _ = _ := by simp only [fr, Int.fract, Int.cast_sub]; congr 1; ring
  calc
    _ ≤ (m : ℝ)*|fr b-fr a| := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
    _ = |(m : ℝ)*fr b - m*fr a| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg m : 0 ≤ (m : ℝ))]
    _ < _ := abs_lt.mpr ⟨by linarith only [ha₁, hb₀], by linarith only [ha₀, hb₁]⟩

private theorem inverse_collision {m a b s : ℕ} (hab : a ≤ b) {x u : ℝ}
    (he : bin m (x+(↑(a*s) : ℝ)*u) = bin m (x+(↑(b*s) : ℝ)*u)) :
    (m : ℝ)*normT ((↑((b-a)*s) : ℝ)*u) < 1 := by
  have hd : (x+(↑(b*s) : ℝ)*u) - (x+(↑(a*s) : ℝ)*u) = (↑((b-a)*s) : ℝ)*u := by
    push_cast [Nat.cast_sub hab]; ring
  simpa only [hd] using inverse_same_bin he

/-- A separation certificate in *units of a bin width*, with no offsets. -/
private def inverse_separates {D : ℕ} (L m s : ℕ) (u v : Fin D → ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → d < L → ∃ j : Fin D,
    1 ≤ (m : ℝ)*normT ((↑(d*s) : ℝ)*u j) ∨ 1 ≤ (m : ℝ)*normT ((↑(d*s) : ℝ)*v j)

private theorem inverse_injective {D L m s : ℕ} {u v : Fin D → ℝ}
    (hsep : inverse_separates L m s u v) (x z : Fin D → ℝ) :
    Function.Injective (fun t : Fin L =>
      (fun j => bin m (x j+(↑(t.val*s) : ℝ)*u j),
       fun j => bin m (z j+(↑(t.val*s) : ℝ)*v j))) := by
  let f (t : Fin L) := (fun j => bin m (x j+(↑(t.val*s) : ℝ)*u j),
                        fun j => bin m (z j+(↑(t.val*s) : ℝ)*v j))
  change Function.Injective f
  have sep (a b : Fin L) (hab : a < b) : f a ≠ f b := by
    intro he
    have hab' : a.val < b.val := hab
    obtain ⟨j, hj | hj⟩ := hsep (b.val-a.val) (Nat.sub_pos_of_lt hab')
      ((Nat.sub_le _ _).trans_lt b.isLt)
    · exact hj.not_gt (inverse_collision hab'.le (congrFun (congrArg Prod.fst he) j))
    · exact hj.not_gt (inverse_collision hab'.le (congrFun (congrArg Prod.snd he) j))
  intro a b he
  rcases lt_trichotomy a b with h | h | h
  · exact False.elim (sep a b h he)
  · exact h
  · exact False.elim (sep b a h he.symm)

/-- At a scalar short return, amplify by a ceiling. If the resulting stride
is too long, the return was small on the much finer scale `h/(4*k)`. -/
private theorem inverse_amplify {L m k h : ℕ} (hL : 0 < L) (hm : 16*L ≤ m)
    (hh : 0 < h) (u : ℝ) (htiny : (m : ℝ)*normT ((h : ℝ)*u) < 1) :
    4*(k : ℝ)*normT ((h : ℝ)*u) < h ∨
    ∃ s : ℕ, 0 < s ∧ 2*L*s ≤ k ∧ ∀ d : ℕ, 0 < d → d < L →
      1 ≤ (m : ℝ)*normT ((↑(d*s) : ℝ)*u) := by
  let b := normT ((h : ℝ)*u)
  have hb₀ : 0 ≤ b := inverse_norm_nonneg _
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  have hhr : 0 < (h : ℝ) := by exact_mod_cast hh
  have hmr : 16*(L : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : 0 < (m : ℝ) := by linarith only [hLr, hmr]
  change 4*(k : ℝ)*b < h ∨ _
  by_cases hb : 0 < b
  · let w := (m : ℝ)*b
    have hw : 0 < w := mul_pos hm₀ hb
    have hw₁ : w < 1 := htiny
    let r := ⌈1 / w⌉₊
    have hr : 0 < r := Nat.ceil_pos.mpr (one_div_pos.mpr hw)
    have hlo : 1 ≤ (r : ℝ)*w := (div_le_iff₀ hw).mp (Nat.le_ceil _)
    have hhi : (r : ℝ)*w < 2 := calc
      _ < (1/w+1)*w := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (one_div_pos.mpr hw).le) hw
      _ = 1+w := by field_simp
      _ < _ := by linarith only [hw₁]
    by_cases hlen : 2*L*(h*r) ≤ k
    · refine Or.inr ⟨h*r, Nat.mul_pos hh hr, hlen, ?_⟩
      intro d hd hdL
      have hdr : 0 < (d : ℝ) := by exact_mod_cast hd
      have hdLr : (d : ℝ) < L := by exact_mod_cast hdL
      have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hscale : (m : ℝ)*((↑(d*r) : ℝ)*b) < (m : ℝ)*(1/2) := calc
        _ = (d : ℝ)*((r : ℝ)*w) := by dsimp [w]; push_cast; ring
        _ < (d : ℝ)*2 := mul_lt_mul_of_pos_left hhi hdr
        _ ≤ _ := by linarith only [hdLr, hmr, hLr]
      have heq := inverse_norm_mul_eq (d*r) ((h : ℝ)*u) ((mul_lt_mul_iff_right₀ hm₀).mp hscale)
      have harg : (↑(d*(h*r)) : ℝ)*u = (↑(d*r) : ℝ)*((h : ℝ)*u) := by push_cast; ring
      rw [harg, heq]
      calc
        1 ≤ (r : ℝ)*w := hlo
        _ ≤ (d : ℝ)*((r : ℝ)*w) := le_mul_of_one_le_left (by positivity) hd₁
        _ = _ := by dsimp [w, b]; push_cast; ring
    · left
      have hlong : (k : ℝ) < 2*(L : ℝ)*((h : ℝ)*r) := by exact_mod_cast not_le.mp hlen
      have hsmall : (k : ℝ)*w < 4*(L : ℝ)*h := calc
        _ < (2*(L : ℝ)*((h : ℝ)*r))*w := mul_lt_mul_of_pos_right hlong hw
        _ = (2*(L : ℝ)*h)*((r : ℝ)*w) := by ring
        _ < (2*(L : ℝ)*h)*2 := mul_lt_mul_of_pos_left hhi (by positivity)
        _ = _ := by ring
      apply (mul_lt_mul_iff_right₀ (by positivity : 0 < 4*(L : ℝ))).mp
      calc
        4*(L : ℝ)*(4*(k : ℝ)*b) = (16*(L : ℝ))*((k : ℝ)*b) := by ring
        _ ≤ (m : ℝ)*((k : ℝ)*b) := mul_le_mul_of_nonneg_right hmr (by positivity)
        _ = (k : ℝ)*w := by dsimp [w]; ring
        _ < _ := hsmall
  · have hz := le_antisymm (le_of_not_gt hb) hb₀
    exact Or.inl (by simpa only [hz, mul_zero] using hhr)

/-- A common tiny return for both clocks gives a tiny step for the second.
The first return has no wrap even after multiplication by `M`; the bound on
the *second* return can therefore be transferred back using `h ∣ M`. -/
private theorem inverse_recover {M h k : ℕ} (hh : 0 < h) (hMk : M*h ≤ k)
    (hdvd : h ∣ M) (u : ℝ) (h₁ : 4*(k : ℝ)*normT ((h : ℝ)*u) < h)
    (h₂ : 4*(k : ℝ)*normT ((h : ℝ)*((M : ℝ)*u)) < h) :
    (k : ℝ)*normT ((M : ℝ)*u) < 1/4 := by
  let b := normT ((h : ℝ)*u)
  change 4*(k : ℝ)*b < h at h₁
  have hb₀ : 0 ≤ b := inverse_norm_nonneg _
  have hhr : 0 < (h : ℝ) := by exact_mod_cast hh
  have hMkr : (M : ℝ)*h ≤ k := by exact_mod_cast hMk
  have hnowrap : (M : ℝ)*b < 1/2 := by
    apply (mul_lt_mul_iff_right₀ hhr).mp
    calc
      (h : ℝ)*((M : ℝ)*b) = ((M : ℝ)*h)*b := by ring
      _ ≤ (k : ℝ)*b := mul_le_mul_of_nonneg_right hMkr hb₀
      _ < _ := by linarith only [h₁, hhr]
  have heq : normT ((h : ℝ)*((M : ℝ)*u)) = (M : ℝ)*b := calc
    _ = normT ((M : ℝ)*((h : ℝ)*u)) := by rw [mul_left_comm]
    _ = _ := inverse_norm_mul_eq M _ hnowrap
  obtain ⟨q, hq⟩ := hdvd
  have hqr : (M : ℝ) = (h : ℝ)*q := by exact_mod_cast hq
  have hle : normT ((M : ℝ)*u) ≤ (q : ℝ)*b := calc
    _ = normT ((q : ℝ)*((h : ℝ)*u)) := by rw [hqr]; congr 1; ring
    _ ≤ _ := inverse_norm_mul_le q _
  have hlag : (h : ℝ)*normT ((M : ℝ)*u) ≤ normT ((h : ℝ)*((M : ℝ)*u)) := calc
    _ ≤ (h : ℝ)*((q : ℝ)*b) := mul_le_mul_of_nonneg_left hle hhr.le
    _ = (M : ℝ)*b := by rw [hqr, mul_assoc]
    _ = _ := heq.symm
  apply (mul_lt_mul_iff_right₀ hhr).mp
  calc
    (h : ℝ)*((k : ℝ)*normT ((M : ℝ)*u)) = (k : ℝ)*((h : ℝ)*normT ((M : ℝ)*u)) :=
      mul_left_comm _ _ _
    _ ≤ (k : ℝ)*normT ((h : ℝ)*((M : ℝ)*u)) := mul_le_mul_of_nonneg_left hlag (Nat.cast_nonneg _)
    _ < _ := by linarith only [h₂]

/-- Quantitative inverse for the joint ordinary-bin clock. In fact it suffices
that `m ≥ 16*L`, `k ≥ 2*L`, and `k ≥ M*L`. The stride is chosen *before*
either offset. No positivity assumption on the dimension or on `M` is needed. -/
theorem short_return_inverse_of_bounds (D L m M k : ℕ)
    (hL : 1 ≤ L) (hm : 16*L ≤ m) (hM : ∀ h : ℕ, 0 < h → h < L → h ∣ M)
    (hk₁ : 2*L ≤ k) (hk₂ : M*L ≤ k) (y : Fin D → ℝ) :
    (∀ j, (k : ℝ)*normT ((M : ℝ)*y j) < 1/4) ∨
    ∃ s : ℕ, 0 < s ∧ 2*L*s ≤ k ∧ ∀ x z : Fin D → ℝ,
      Function.Injective (fun t : Fin L =>
        (fun j => bin m (x j+(↑(t.val*s) : ℝ)*y j),
         fun j => bin m (z j+(↑(t.val*s) : ℝ)*((M : ℝ)*y j)))) := by
  let v (j : Fin D) := (M : ℝ)*y j
  by_cases hs : ∃ s : ℕ, 0 < s ∧ 2*L*s ≤ k ∧ inverse_separates L m s y v
  · obtain ⟨s, hs₀, hsk, hsep⟩ := hs
    exact Or.inr ⟨s, hs₀, hsk, inverse_injective hsep⟩
  · left
    have hn : ¬ ∀ h : ℕ, 0 < h → h < L → ∃ j : Fin D,
        1 ≤ (m : ℝ)*normT ((h : ℝ)*y j) ∨ 1 ≤ (m : ℝ)*normT ((h : ℝ)*v j) := by
      intro hall
      exact hs ⟨1, by decide, by simpa using hk₁, by simpa [inverse_separates] using hall⟩
    push Not at hn
    obtain ⟨h, hh, hhL, hnear⟩ := hn
    intro j
    apply inverse_recover hh ((Nat.mul_le_mul_left M hhL.le).trans hk₂) (hM h hh hhL) (y j)
    · apply (inverse_amplify (k := k) hL hm hh (y j) (hnear j).1).resolve_right
      rintro ⟨s, hs₀, hsk, hsep⟩
      exact hs ⟨s, hs₀, hsk, fun d hd hdL => ⟨j, Or.inl (hsep d hd hdL)⟩⟩
    · apply (inverse_amplify (k := k) hL hm hh (v j) (hnear j).2).resolve_right
      rintro ⟨s, hs₀, hsk, hsep⟩
      exact hs ⟨s, hs₀, hsk, fun d hd hdL => ⟨j, Or.inr (hsep d hd hdL)⟩⟩

/-- Short-return/small-step inverse with the large-parameter hypotheses. For
`M = L.factorial` use `fun _ h₀ hlt => Nat.dvd_factorial h₀ hlt.le`. -/
theorem short_return_inverse (D L m M k : ℕ)
    (hL : 2 ≤ L) (hm : 1024*L ≤ m) (hM : ∀ h : ℕ, 0 < h → h < L → h ∣ M)
    (hk : 1024*(M+1)*(L+1)^3 ≤ k) (y : Fin D → ℝ) :
    (∀ j, (k : ℝ)*normT ((M : ℝ)*y j) < 1/4) ∨
    ∃ s : ℕ, 0 < s ∧ 2*L*s ≤ k ∧ ∀ x z : Fin D → ℝ,
      Function.Injective (fun t : Fin L =>
        (fun j => bin m (x j+(↑(t.val*s) : ℝ)*y j),
         fun j => bin m (z j+(↑(t.val*s) : ℝ)*((M : ℝ)*y j)))) := by
  have hpow : L ≤ (L+1)^3 :=
    (Nat.le_succ L).trans (le_self_pow₀ (by omega) (by decide))
  apply short_return_inverse_of_bounds D L m M k (by omega) (by omega) hM _ _ y
  · exact (Nat.mul_le_mul (by omega : 2 ≤ 1024*(M+1)) hpow).trans hk
  · exact (Nat.mul_le_mul (by omega : M ≤ 1024*(M+1)) hpow).trans hk

end LogCut
