import Submission.Proof66.Work66.NearWeight
/-! Weight changes caused by freezing both factors to cell lower endpoints. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace E66.Weight
variable {b h : ℕ → ℝ}

def snap (d x : ℕ) := x / d * d

theorem snap_compare {d x : ℕ} (hd : 0 < d) (hxd : d ≤ x) :
    (x:ℝ)/2 ≤ snap d x ∧ |(snap d x:ℝ) - x| ≤ d := by
  have hadd : x % d + snap d x = x := by simpa [snap,mul_comm] using Nat.mod_add_div x d
  have hd' : d ≤ snap d x := by
    have h1 : 1 ≤ x / d := (Nat.le_div_iff_mul_le hd).2 (by simpa using hxd)
    simpa [snap] using Nat.mul_le_mul_right d h1
  have hm := Nat.mod_lt x hd
  have h2 : x ≤ 2*(snap d x) := by omega
  have h3 : x ≤ snap d x + d := by omega
  constructor
  · have hh : (x:ℝ) ≤ 2*(snap d x:ℝ) := by exact_mod_cast h2
    linarith
  · rw [abs_sub_le_iff]
    have h₁ : (snap d x:ℝ) ≤ x := by exact_mod_cast Nat.div_mul_le_self x d
    have h₂ : (x:ℝ) ≤ (snap d x:ℝ)+d := by exact_mod_cast h3
    constructor <;> linarith [show 0≤(d:ℝ) by positivity]

/-- Symmetric multiplicative loss from moving one index to the start of its cell. -/
theorem wt_snap (H : Control b h) {D d x : ℕ} {A : ℝ}
    (hA : 0 < A) (hx : A ≤ x) (hd : 0 < d) (hxd : d ≤ x) (hdD : d ≤ D) :
    wt b h x ≤ (1+2*D/A)*wt b h (snap d x) ∧ wt b h (snap d x) ≤ (1+2*D/A)*wt b h x := by
  obtain ⟨hs,hv⟩ := snap_compare hd hxd
  have hDs : |(snap d x:ℝ)-x| ≤ D := hv.trans (by exact_mod_cast hdD)
  have hDs' : |(x:ℝ)-(snap d x:ℝ)| ≤ D := by rwa [abs_sub_comm]
  have hx' : A/2 ≤ x := by linarith
  have hs' : A/2 ≤ snap d x := by linarith
  have hfac : (D:ℝ)/(A/2) = 2*D/A := by ring
  simpa only [hfac] using And.intro
    (nearby H (by positivity : 0 < A/2) hx' hs' hDs')
    (nearby H (by positivity : 0 < A/2) hs' hx' hDs)

def frozen (b h : ℕ → ℝ) (d e n x : ℕ) := wt b h (snap d x) * wt b h (snap e (n-x))

/-- Freeze the two arc-density factors to their cell bases. The cell widths `d,e` may differ. -/
theorem kernel_freeze (H : Control b h) {d e D n x : ℕ} {A : ℝ}
    (hA : 0 < A) (hx : A ≤ x) (hy : A ≤ (n-x:ℕ))
    (hd : 0 < d) (he : 0 < e) (hxd : d ≤ x) (hye : e ≤ n-x) (hdD : d ≤ D) (heD : e ≤ D) :
    ((1+2*D/A)^2)⁻¹ * kern b h n x ≤ frozen b h d e n x ∧
      frozen b h d e n x ≤ (1+2*D/A)^2 * kern b h n x := by
  have ⟨hl,hu⟩ := wt_snap H hA hx hd hxd hdD
  have ⟨hl',hu'⟩ := wt_snap H hA hy he hye heD
  rw [inv_mul_le_iff₀ (by positivity)]
  constructor
  · simpa only [kern,frozen,sq,mul_assoc,mul_left_comm] using mul_le_mul hl hl' (wt_nonneg H _)
      (mul_nonneg (by positivity) (wt_nonneg H _))
  · simpa only [kern,frozen,sq,mul_assoc,mul_left_comm] using mul_le_mul hu hu' (wt_nonneg H _)
      (mul_nonneg (by positivity) (wt_nonneg H _))

/-- Variation hypothesis needed by the periodic block estimate. -/
theorem kernel_hclose (H : Control b h) {I : Finset ℕ} {A : ℝ} {P n : ℕ}
    (hA : 0 < A) (hside : ∀ x ∈ I, A ≤ x ∧ A ≤ (n-x:ℕ))
    {x : ℕ} (hx : x ∈ I) {y : ℕ} (hy : y ∈ I) (hxy : x < y+P) (hyx : y < x+P) :
    ((1+P/A)^2)⁻¹ * kern b h n x ≤ kern b h n y ∧ kern b h n x ≤ (1+P/A)^2 * kern b h n y := by
  have hdist : |(x:ℝ)-y| ≤ P := by
    rw [abs_sub_le_iff]; constructor
    · have hh : (x:ℝ) ≤ (y:ℝ)+P := by exact_mod_cast hxy.le
      linarith
    · have hh : (y:ℝ) ≤ (x:ℝ)+P := by exact_mod_cast hyx.le
      linarith
  have hl := kernel_nearby H hA (hside _ hx).1 (hside _ hy).1 (hside _ hx).2 (hside _ hy).2 hdist
  exact ⟨(inv_mul_le_iff₀ (by positivity)).2 hl, hl⟩

open Finset

/-- Pass from smooth to frozen pointwise density, on any finite summation set. -/
theorem sum_frozen_bounds (H : Control b h) {d e D n : ℕ} {A : ℝ} {I : Finset ℕ}
    (hA : 0 < A) (hd : 0 < d) (he : 0 < e) (hdD : d ≤ D) (heD : e ≤ D)
    (hside : ∀ x ∈ I, A ≤ x ∧ A ≤ (n-x:ℕ) ∧ d ≤ x ∧ e ≤ n-x)
    (f : ℕ → ℝ) (hf : ∀ x ∈ I, 0 ≤ f x) :
    ((1+2*D/A)^2)⁻¹ * ∑ x ∈ I, f x * kern b h n x ≤ ∑ x ∈ I, f x * frozen b h d e n x ∧
    (∑ x ∈ I, f x * frozen b h d e n x) ≤ (1+2*D/A)^2 * ∑ x ∈ I, f x * kern b h n x := by
  have hh (x) (hx : x ∈ I) := kernel_freeze H hA (hside x hx).1 (hside x hx).2.1
    hd he (hside x hx).2.2.1 (hside x hx).2.2.2 hdD heD
  constructor <;> rw [mul_sum] <;> apply sum_le_sum <;> intro x hx
  · simpa only [mul_left_comm,mul_assoc] using mul_le_mul_of_nonneg_left (hh x hx).1 (hf x hx)
  · simpa only [mul_left_comm,mul_assoc] using mul_le_mul_of_nonneg_left (hh x hx).2 (hf x hx)
end E66.Weight
