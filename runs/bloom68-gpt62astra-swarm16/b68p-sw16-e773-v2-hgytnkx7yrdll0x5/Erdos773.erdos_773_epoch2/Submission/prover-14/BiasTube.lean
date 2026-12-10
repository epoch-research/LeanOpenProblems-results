import Submission.BiasParseval
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.Normed.Group.AddCircle

/-! # Ordinary quadratic bias from a populated affine frequency tube
Finite, explicit estimates, normalized by `N` throughout. The frequencies in the core
theorems are real radian lifts. The `_mod_one` theorems accept tube membership modulo one
and peak frequencies in turns, as in the `e(t)` Fourier convention. -/
namespace Erdos773.Bias
noncomputable section
open scoped BigOperators ComplexConjugate
open Finset

/-- Magnitude of an ordinary Fourier coefficient of a derivative, divided by `N`. -/
def derivPeak (N : ℕ) (f : ℤ → ℂ) (h : ℤ) (ω : ℝ) : ℝ := ‖derivSum N f h ω‖ / N

/-- Magnitude of an ordinary quadratic phase sum, divided by `N`. -/
def quadPeak (N : ℕ) (f : ℤ → ℂ) (a b : ℝ) : ℝ := ‖quadSum N f a b‖ / N

theorem derivSum_off {N} {f : ℤ → ℂ} (hf : ∀ x ∉ box N, f x = 0) {h : ℤ}
    (hh : h ∉ box (2*N)) (ω : ℝ) : derivSum N f h ω = 0 := by
  apply sum_eq_zero; intro x hx
  rw [hf (x+h) (by simp only [mem_box] at *; omega), zero_mul, zero_mul]

/-- Sharp elementary Lipschitz bound for an unnormalized frequency polynomial,
up to replacing the weighted sum of `|x|` by `(2N+1)N`. -/
theorem derivSum_lipschitz {N} {f : ℤ → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (h : ℤ) (s t : ℝ) :
    ‖derivSum N f h s - derivSum N f h t‖ ≤ (2*N+1) * N * |s-t| := by
  rw [derivSum, derivSum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _x ∈ box N, (N:ℝ) * |s-t| := by
      apply norm_sum_le_of_le; intro x hx
      have hprod : ‖f (x+h) * conj (f x)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_conj]; exact mul_le_one₀ (hf _) (norm_nonneg _) (hf _)
      have hx' : |(x:ℝ)| ≤ N := by
        apply abs_le.mpr; exact_mod_cast mem_box.mp hx
      rw [← mul_sub, norm_mul]
      calc
        _ ≤ 1 * ‖phase (s*x) - phase (t*x)‖ := mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
        _ ≤ |s*(x:ℝ)-t*x| := by simpa only [one_mul] using phase_lipschitz (s*x) (t*x)
        _ ≤ _ := by rw [← sub_mul, abs_mul, mul_comm]; gcongr
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- Moving a frequency by `d` costs at most `3N|d|` in the normalized derivative peak. -/
theorem derivPeak_lipschitz {N} (hn : 0 < N) {f : ℤ → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (h : ℤ) (s t : ℝ) : |derivPeak N f h s - derivPeak N f h t| ≤ 3*N*|s-t| := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  rw [derivPeak, derivPeak, ← sub_div, abs_div, abs_of_pos hn', div_le_iff₀ hn']
  refine ((abs_norm_sub_norm_le _ _).trans (derivSum_lipschitz hf h s t)).trans ?_
  calc
    _ ≤ (3*N) * N * |s-t| := by gcongr; linarith only [h1]
    _ = _ := by ring

/-- The exact-center implication: many *distinct* lags having the same residual
frequency force a genuine ordinary quadratic peak, with fixed quadratic coefficient. -/
theorem exists_quadPeak_of_line {N} (hn : 0 < N) {f : ℤ → ℂ}
    (hs : ∀ x ∉ box N, f x = 0) (hf : ∀ x, ‖f x‖ ≤ 1) (H : Finset ℤ)
    (s c : ℝ) {τ : ℝ} (hτ : 0 < τ) (hp : ∀ h ∈ H, τ ≤ derivPeak N f h (s*h+c)) :
    ∃ b : ℝ, (H.card:ℝ)/N * τ^2 ≤ 3 * (quadPeak N f (s/2) b)^2 := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hH : H ⊆ box (2*N) := by
    intro h hh; by_contra hbad
    have he := hp h hh; rw [derivPeak, derivSum_off hs hbad, norm_zero, zero_div] at he
    linarith
  obtain ⟨b, hb⟩ := exists_quadSum_line_energy f hs (s/2) c
  simp only [show 2*(s/2) = s by ring] at hb
  have hlow : (H.card:ℝ)*(τ*N)^2 ≤ ∑ h ∈ box (2*N), ‖derivSum N f h (s*h+c)‖^2 := by
    calc
      _ = ∑ _h ∈ H, (τ*N)^2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ h ∈ H, ‖derivSum N f h (s*h+c)‖^2 := by
        apply sum_le_sum; intro h hh
        have hh' := (le_div_iff₀ hn').mp (hp h hh)
        gcongr
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hH (fun h _ _ ↦ sq_nonneg _)
  have hnorm : ∑ x ∈ box N, ‖f x‖^2 ≤ 3*N := by
    calc
      _ ≤ ∑ _x ∈ box N, (1:ℝ) := by
        exact sum_le_sum fun x _ ↦ (sq_le_one_iff_abs_le_one _).mpr (by simpa using hf x)
      _ ≤ _ := by simp; linarith
  have h := hlow.trans (hb.trans (mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)))
  refine ⟨b, ?_⟩
  rw [quadPeak]
  field_simp
  apply (mul_le_mul_iff_left₀ hn').mp
  convert h using 1 <;> ring

/-- Binning a bounded set of transverse real coordinates: at most
`1 + 2*κ/δ` bins, and *one actual center* for all retained lags. -/
theorem exists_transverse_bin {α : Type*} (H : Finset α) (r : α → ℝ) {κ δ : ℝ}
    (hδ : 0 < δ) (hr : ∀ h ∈ H, |r h| ≤ κ) :
    ∃ (d : ℝ) (G : Finset α), G ⊆ H ∧ (H.card:ℝ) ≤ (1+2*κ/δ)*G.card ∧
      ∀ h ∈ G, |r h-d| ≤ δ := by
  classical
  let L := ⌊2*κ/δ⌋₊ + 1
  let j := fun x ↦ ⌊(r x+κ)/δ⌋₊
  have hL : (0:ℝ) < L := by dsimp [L]; positivity
  have hm : ∀ x ∈ H, j x ∈ range L := by
    intro x hx; rw [mem_range]; apply Nat.lt_succ_of_le
    apply Nat.floor_mono; gcongr
    linarith [(abs_le.mp (hr x hx)).2]
  by_cases hH : H.Nonempty
  · have hk := (abs_nonneg _).trans (hr _ hH.choose_spec)
    obtain ⟨k, _, hcard⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
      (b := (H.card:ℝ)/L) hm (nonempty_range_iff.mpr (by dsimp [L]; omega))
      (by simp [nsmul_eq_mul]; field_simp; norm_num)
    refine ⟨(k:ℝ)*δ-κ, H.filter (fun x ↦ j x = k), filter_subset .., ?_, ?_⟩
    · have hl : (L:ℝ) ≤ 1+2*κ/δ := by
        dsimp [L]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ 2*κ/δ)]
      calc
        _ ≤ (L:ℝ) * ((H.filter (fun x ↦ j x = k)).card:ℝ) := by
          rw [mul_comm]; exact (div_le_iff₀ hL).mp hcard
        _ ≤ _ := by gcongr
    · intro x hx
      obtain ⟨hx, hj⟩ := mem_filter.mp hx
      have h0 : 0 ≤ (r x+κ)/δ := div_nonneg (by linarith [(abs_le.mp (hr x hx)).1]) hδ.le
      have hleft := (le_div_iff₀ hδ).mp (Nat.floor_le h0)
      have hright := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((r x+κ)/δ))
      change ⌊(r x+κ)/δ⌋₊ = k at hj
      rw [hj] at hleft hright
      rw [abs_le]; constructor <;> nlinarith
  · exact ⟨0, ∅, empty_subset H, by simp [not_nonempty_iff_eq_empty.mp hH], by simp⟩

/-- Tube-to-ordinary-quadratic bias for *any* 1-bounded, compactly supported complex
word. Width is `κ/N` radians around one affine frequency line; `H` need not be chosen
in advance and none of its peaks needs to be the maximum on its lag. -/
theorem exists_quadPeak_of_tube {N} (hn : 0 < N) {f : ℤ → ℂ}
    (hs : ∀ x ∉ box N, f x = 0) (hf : ∀ x, ‖f x‖ ≤ 1) (H : Finset ℤ)
    (ω : ℤ → ℝ) (s c : ℝ) {κ τ : ℝ} (hκ : 0 ≤ κ) (hτ : 0 < τ)
    (hω : ∀ h ∈ H, |ω h - (s*h+c)| ≤ κ/N) (hp : ∀ h ∈ H, τ ≤ derivPeak N f h (ω h)) :
    ∃ b : ℝ, (H.card:ℝ)/N * τ^2 ≤ 12*(1+12*κ/τ) * (quadPeak N f (s/2) b)^2 := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  let r := fun h : ℤ ↦ (ω h - (s*h+c)) * N
  have hr : ∀ h ∈ H, |r h| ≤ κ := by
    intro h hh; rw [show |r h| = |ω h-(s*h+c)| * N by simp [r, abs_mul]]
    exact (le_div_iff₀ hn').mp (hω h hh)
  have hτ' : 0 < τ/6 := by positivity
  obtain ⟨d, G, hGH, hcard, hd⟩ := exists_transverse_bin H r hτ' hr
  have hg : ∀ h ∈ G, τ/2 ≤ derivPeak N f h (s*h+(c+d/N)) := by
    intro h hh
    have he : |ω h-(s*h+(c+d/N))| ≤ (τ/6)/N := by
      apply (le_div_iff₀ hn').mpr
      have heq : (ω h-(s*h+(c+d/N)))*N = r h-d := by dsimp [r]; field_simp; ring
      simpa only [← heq, abs_mul, abs_of_pos hn'] using hd h hh
    have hl := (le_abs_self _).trans (derivPeak_lipschitz hn hf h (ω h) (s*h+(c+d/N)))
    have hl' := hl.trans (mul_le_mul_of_nonneg_left he (by positivity))
    have heq : 3*N*((τ/6)/N) = τ/2 := by field_simp; ring
    rw [heq] at hl'; linarith only [hl', hp h (hGH hh)]
  obtain ⟨b, hb⟩ := exists_quadPeak_of_line hn hs hf G s (c+d/N) (by positivity) hg
  refine ⟨b, ?_⟩
  rw [show 2*κ/(τ/6) = 12*κ/τ by ring] at hcard
  calc
    _ ≤ ((1+12*κ/τ)*G.card)/N * τ^2 := by gcongr
    _ = (4*(1+12*κ/τ)) * ((G.card:ℝ)/N*(τ/2)^2) := by ring
    _ ≤ (4*(1+12*κ/τ)) * (3*(quadPeak N f (s/2) b)^2) := by gcongr
    _ = _ := by ring

/-- A full turn at an integer is invisible to the phase. -/
theorem phase_full_turn (k : ℤ) : phase (2*Real.pi*k) = 1 := by
  rw [phase, show (↑(2*Real.pi*k) : ℂ) * Complex.I = (k:ℂ) * (2*(Real.pi:ℂ)*Complex.I) by
    push_cast; ring, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

theorem derivSum_add_full_turn (N : ℕ) (f : ℤ → ℂ) (h : ℤ) (t : ℝ) (k : ℤ) :
    derivSum N f h (t+2*Real.pi*k) = derivSum N f h t := by
  apply sum_congr rfl; intro x _
  rw [show (t+2*Real.pi*k)*(x:ℝ) = t*x + 2*Real.pi*((k*x:ℤ):ℝ) by push_cast; ring,
    phase_add, phase_full_turn, mul_one]

/-- The final implication in the `e(t)=exp(2πit)` convention. The tube has width
`κ/N` in `ℝ/ℤ`: no compatibility of frequency lifts at different lags is required.
The resulting quadratic coefficient is `s/2` in turns, i.e. `π*s` in radians. -/
theorem exists_quadPeak_of_tube_mod_one {N} (hn : 0 < N) {f : ℤ → ℂ}
    (hs : ∀ x ∉ box N, f x = 0) (hf : ∀ x, ‖f x‖ ≤ 1) (H : Finset ℤ)
    (ω : ℤ → ℝ) (s c : ℝ) {κ τ : ℝ} (hκ : 0 ≤ κ) (hτ : 0 < τ)
    (hω : ∀ h ∈ H, ‖((ω h-(s*h+c) : ℝ) : UnitAddCircle)‖ ≤ κ/N)
    (hp : ∀ h ∈ H, τ ≤ derivPeak N f h (2*Real.pi*ω h)) :
    ∃ b : ℝ, (H.card:ℝ)/N * τ^2 ≤ 12*(1+24*Real.pi*κ/τ) *
      (quadPeak N f (Real.pi*s) (2*Real.pi*b))^2 := by
  let k := fun h : ℤ ↦ round (ω h-(s*h+c))
  let w := fun h : ℤ ↦ 2*Real.pi*(ω h-k h)
  have hw : ∀ h ∈ H, |w h-(2*Real.pi*s*h+2*Real.pi*c)| ≤ 2*Real.pi*κ/N := by
    intro h hh
    have hres := hω h hh
    rw [UnitAddCircle.norm_eq] at hres
    rw [show w h-(2*Real.pi*s*h+2*Real.pi*c) = (2*Real.pi)*((ω h-(s*h+c))-k h) by dsimp [w]; ring,
      abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
    calc
      _ ≤ (2*Real.pi)*(κ/N) := mul_le_mul_of_nonneg_left hres (by positivity)
      _ = _ := by ring
  have hp' : ∀ h ∈ H, τ ≤ derivPeak N f h (w h) := by
    intro h hh
    rw [show w h = 2*Real.pi*ω h + 2*Real.pi*((-(k h):ℤ):ℝ) by dsimp [w]; push_cast; ring,
      derivPeak, derivSum_add_full_turn]
    exact hp h hh
  obtain ⟨b, hb⟩ := exists_quadPeak_of_tube hn hs hf H w (2*Real.pi*s) (2*Real.pi*c)
    (by positivity) hτ hw hp'
  refine ⟨b/(2*Real.pi), ?_⟩
  rwa [show 2*Real.pi*(b/(2*Real.pi)) = b by field_simp,
    show Real.pi*s = 2*Real.pi*s/2 by ring,
    show 24*Real.pi*κ = 12*(2*Real.pi*κ) by ring]

theorem quadPeak_le_three {N} (hn : 0 < N) {f : ℤ → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (a b : ℝ) :
    quadPeak N f a b ≤ 3 := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  rw [quadPeak, div_le_iff₀ hn', quadSum]
  calc
    _ ≤ ∑ _x ∈ box N, (1:ℝ) := norm_sum_le_of_le _ fun x _ ↦ by simpa using hf x
    _ ≤ _ := by simp; linarith

/-- A polynomial (non-square-root) lower bound ready for a reciprocal-budget argument. -/
theorem exists_quadPeak_ge_of_tube_mod_one {N} (hn : 0 < N) {f : ℤ → ℂ}
    (hs : ∀ x ∉ box N, f x = 0) (hf : ∀ x, ‖f x‖ ≤ 1) (H : Finset ℤ)
    (ω : ℤ → ℝ) (s c : ℝ) {κ τ : ℝ} (hκ : 0 ≤ κ) (hτ : 0 < τ)
    (hω : ∀ h ∈ H, ‖((ω h-(s*h+c) : ℝ) : UnitAddCircle)‖ ≤ κ/N)
    (hp : ∀ h ∈ H, τ ≤ derivPeak N f h (2*Real.pi*ω h)) :
    ∃ b : ℝ, ((H.card:ℝ)/N * τ^2) / (36*(1+24*Real.pi*κ/τ)) ≤
      quadPeak N f (Real.pi*s) (2*Real.pi*b) := by
  obtain ⟨b, hb⟩ := exists_quadPeak_of_tube_mod_one hn hs hf H ω s c hκ hτ hω hp
  refine ⟨b, (div_le_iff₀ (by positivity)).mpr (hb.trans ?_)⟩
  let q := quadPeak N f (Real.pi*s) (2*Real.pi*b)
  have hq : 0 ≤ q := by dsimp [q, quadPeak]; positivity
  have h3 : q ≤ 3 := quadPeak_le_three hn hf _ _
  change 12*(1+24*Real.pi*κ/τ)*q^2 ≤ q*(36*(1+24*Real.pi*κ/τ))
  calc
    _ ≤ 12*(1+24*Real.pi*κ/τ)*(q*3) := by rw [sq]; gcongr
    _ = _ := by ring

/-- End-to-end real-word version of the radian tube inequality. -/
theorem exists_atomMean_of_tube {N} (hn : 0 < N) (f : Fin N → ℝ) (hf : ∀ i, |f i| ≤ 1)
    (H : Finset ℤ) (ω : ℤ → ℝ) (s c : ℝ) {κ τ : ℝ} (hκ : 0 ≤ κ) (hτ : 0 < τ)
    (hω : ∀ h ∈ H, |ω h-(s*h+c)| ≤ κ/N)
    (hp : ∀ h ∈ H, τ ≤ derivPeak N (fun x ↦ (evenExt f x : ℂ)) h (ω h)) :
    ∃ b d : ℝ, (H.card:ℝ)/N * τ^2 ≤ 48*(1+12*κ/τ) * (atomMean f (s/2) b d)^2 := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  obtain ⟨b, hb⟩ := exists_quadPeak_of_tube hn (f := fun x ↦ (evenExt f x : ℂ))
    (by intro x hx; simp [evenExt_off f hx])
    (by intro x; simpa using abs_evenExt_le_one hf x) H ω s c hκ hτ hω hp
  obtain ⟨d, hd⟩ := exists_atomMean_eq f (s/2) b
  refine ⟨b, d, hb.trans_eq ?_⟩
  rw [quadPeak, hd]; field_simp; ring

end
end Erdos773.Bias
