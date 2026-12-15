import Mathlib

/-!
# Progression-free product rectangles

If two integer sets avoid four-term arithmetic progressions, the first is
positive and bounded by `R`, and the second lies in one invertible residue
class modulo `m > 2*R`, then their product set is also four-term
progression-free. This is an auxiliary construction lemma; it does not prove
the harmonic divergence conjecture.
-/
namespace Erdos3PrimeRectangle

/-- A multiple of m strictly between -m and m is zero. -/
theorem small_multiple_zero (m z : ℤ) (_hm : 0 < m)
    (hlo : -m < z) (hhi : z < m) (hdiv : m ∣ z) : z = 0 := by
  by_cases hz : 0 ≤ z
  · exact Int.eq_zero_of_dvd_of_nonneg_of_lt hz hhi hdiv
  · have hneg : m ∣ -z := dvd_neg.mpr hdiv
    have h : -z = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) hneg
    omega

/-- The residue-lock lemma for one of the two midpoint equations.
    It does not assume that products share a factor. -/
theorem residue_lock_midpoint (m r u₀ u₁ u₂ x₀ x₁ x₂ : ℤ)
    (hm : 0 < m) (hc : IsCoprime m r)
    (hr₀ : m ∣ x₀-r*u₀) (hr₁ : m ∣ x₁-r*u₁) (hr₂ : m ∣ x₂-r*u₂)
    (hx : x₀+x₂=2*x₁)
    (hlo : -m < u₀+u₂-2*u₁) (hhi : u₀+u₂-2*u₁ < m) :
    u₀+u₂=2*u₁ := by
  have hd : m ∣ (x₀-r*u₀)+(x₂-r*u₂)-2*(x₁-r*u₁) :=
    dvd_sub (dvd_add hr₀ hr₂) (dvd_mul_of_dvd_right hr₁ 2)
  have he : -((x₀-r*u₀)+(x₂-r*u₂)-2*(x₁-r*u₁)) = r*(u₀+u₂-2*u₁) := by nlinarith
  have hprod : m ∣ r*(u₀+u₂-2*u₁) := by rw [← he]; exact dvd_neg.mpr hd
  have hz : m ∣ u₀+u₂-2*u₁ := hc.dvd_of_dvd_mul_left hprod
  have := small_multiple_zero m (u₀+u₂-2*u₁) hm hlo hhi hz
  linarith

/-- A prime larger than 3 dividing two members of a 4-AP divides the
    difference and hence every member, regardless of factorization. -/
theorem repeated_large_prime (q a d i j : ℕ) (hq : Nat.Prime q)
    (hq3 : 3 < q) (hij : i < j) (hj : j < 4)
    (hi : q ∣ a+i*d) (hjj : q ∣ a+j*d) :
    q ∣ d ∧ q ∣ a := by
  have hs : q ∣ (a+j*d)-(a+i*d) := Nat.dvd_sub hjj hi
  have hsub : (a+j*d)-(a+i*d) = (j-i)*d := by
    rw [Nat.add_sub_add_left, Nat.sub_mul]
  rw [hsub] at hs
  have hkn : ¬ q ∣ j-i := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hd : q ∣ d := (hq.dvd_mul.mp hs).resolve_left hkn
  have hid : q ∣ i*d := dvd_mul_of_dvd_right hd i
  have ha : q ∣ (a+i*d)-i*d := Nat.dvd_sub hi hid
  exact ⟨hd, by simpa using ha⟩

/-- Weighted averaging inequality: total graph mass is bounded by
    the row palette mass times a uniform neighbor-mass bound. -/
theorem weighted_fiber_bound {U : Type*} (S : Finset U)
    (w f : U → ℝ) (rho : ℝ)
    (hw : ∀ u ∈ S, 0 ≤ w u) (hf : ∀ u ∈ S, f u ≤ rho) :
    (∑ u ∈ S, w u * f u) ≤ (∑ u ∈ S, w u) * rho := by
  calc
    (∑ u ∈ S, w u * f u) ≤ ∑ u ∈ S, w u * rho := by
      apply Finset.sum_le_sum
      intro u hu
      exact mul_le_mul_of_nonneg_left (hf u hu) (hw u hu)
    _ = _ := by rw [Finset.sum_mul]

/-- Nonconstant progressions in either direction are excluded. -/
def FourFree (S : Set ℤ) : Prop :=
  ∀ a d : ℤ, 0 < d → ¬ (a ∈ S ∧ a+d ∈ S ∧ a+2*d ∈ S ∧ a+3*d ∈ S)

theorem four_roots_constant (S : Set ℤ) (hf : FourFree S)
    (u₀ u₁ u₂ u₃ : ℤ) (h₀ : u₀ ∈ S) (h₁ : u₁ ∈ S)
    (h₂ : u₂ ∈ S) (h₃ : u₃ ∈ S)
    (e₁ : u₀+u₂=2*u₁) (e₂ : u₁+u₃=2*u₂) :
    u₀=u₁ ∧ u₁=u₂ ∧ u₂=u₃ := by
  by_cases hpos : u₀ < u₁
  · have z₁ : u₀+(u₁-u₀)=u₁ := by ring
    have z₂ : u₀+2*(u₁-u₀)=u₂ := by linarith
    have z₃ : u₀+3*(u₁-u₀)=u₃ := by linarith
    have bad := hf u₀ (u₁-u₀) (by omega)
    exfalso
    apply bad
    exact ⟨h₀, by simpa [z₁] using h₁, by simpa [z₂] using h₂, by simpa [z₃] using h₃⟩
  · by_cases hneg : u₁ < u₀
    · have dpos : 0 < u₂-u₃ := by linarith
      have z₁ : u₃+(u₂-u₃)=u₂ := by ring
      have z₂ : u₃+2*(u₂-u₃)=u₁ := by linarith
      have z₃ : u₃+3*(u₂-u₃)=u₀ := by linarith
      have bad := hf u₃ (u₂-u₃) dpos
      exfalso
      apply bad
      exact ⟨h₃, by simpa [z₁] using h₂, by simpa [z₂] using h₁, by simpa [z₃] using h₀⟩
    · refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Global mixed-product theorem: if the second factor lies in one unit
    residue class modulo m > 2 max(U), no 4-AP occurs in U*T. -/
theorem residue_locked_rectangle (S T : Set ℤ) (m r R : ℤ)
    (hS : FourFree S) (hT : FourFree T)
    (hSpos : ∀ u ∈ S, 0 < u ∧ u ≤ R)
    (hTmod : ∀ v ∈ T, m ∣ v-r)
    (hunit : IsCoprime m r) (hmR : 2*R < m) :
    FourFree {x : ℤ | ∃ u ∈ S, ∃ v ∈ T, x = u*v} := by
  intro a d hd hAP
  rcases hAP with ⟨ha,hb,hc,he⟩
  rcases ha with ⟨u₀,hu₀,v₀,hv₀,ha⟩
  rcases hb with ⟨u₁,hu₁,v₁,hv₁,hb⟩
  rcases hc with ⟨u₂,hu₂,v₂,hv₂,hc⟩
  rcases he with ⟨u₃,hu₃,v₃,hv₃,he⟩
  have b₀ := hSpos u₀ hu₀
  have b₁ := hSpos u₁ hu₁
  have b₂ := hSpos u₂ hu₂
  have b₃ := hSpos u₃ hu₃
  have hm : 0 < m := by linarith
  have r₀ : m ∣ a-r*u₀ := by
    rw [ha]
    have ident : u₀*v₀-r*u₀ = u₀*(v₀-r) := by ring
    rw [ident]
    exact dvd_mul_of_dvd_right (hTmod v₀ hv₀) u₀
  have r₁ : m ∣ (a+d)-r*u₁ := by
    rw [hb]
    have ident : u₁*v₁-r*u₁ = u₁*(v₁-r) := by ring
    rw [ident]
    exact dvd_mul_of_dvd_right (hTmod v₁ hv₁) u₁
  have r₂ : m ∣ (a+2*d)-r*u₂ := by
    rw [hc]
    have ident : u₂*v₂-r*u₂ = u₂*(v₂-r) := by ring
    rw [ident]
    exact dvd_mul_of_dvd_right (hTmod v₂ hv₂) u₂
  have r₃ : m ∣ (a+3*d)-r*u₃ := by
    rw [he]
    have ident : u₃*v₃-r*u₃ = u₃*(v₃-r) := by ring
    rw [ident]
    exact dvd_mul_of_dvd_right (hTmod v₃ hv₃) u₃
  have mid₁ : u₀+u₂=2*u₁ :=
    residue_lock_midpoint m r u₀ u₁ u₂ a (a+d) (a+2*d) hm hunit r₀ r₁ r₂
      (by ring) (by linarith [b₀.1,b₀.2,b₁.1,b₁.2,b₂.1,b₂.2])
      (by linarith [b₀.1,b₀.2,b₁.1,b₁.2,b₂.1,b₂.2])
  have mid₂ : u₁+u₃=2*u₂ :=
    residue_lock_midpoint m r u₁ u₂ u₃ (a+d) (a+2*d) (a+3*d) hm hunit r₁ r₂ r₃
      (by ring) (by linarith [b₁.1,b₁.2,b₂.1,b₂.2,b₃.1,b₃.2])
      (by linarith [b₁.1,b₁.2,b₂.1,b₂.2,b₃.1,b₃.2])
  obtain ⟨z₁,z₂,z₃⟩ := four_roots_constant S hS u₀ u₁ u₂ u₃ hu₀ hu₁ hu₂ hu₃ mid₁ mid₂
  have z₁' : u₁=u₀ := by linarith
  have z₂' : u₂=u₀ := by linarith
  have z₃' : u₃=u₀ := by linarith
  rw [z₁'] at hb
  rw [z₂'] at hc
  rw [z₃'] at he
  have ed : d = u₀*(v₁-v₀) := by nlinarith [ha,hb]
  have vinc : v₀ < v₁ := by
    by_contra hn
    have hh : u₀*(v₁-v₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt b₀.1) (by omega)
    linarith
  have ep₁ : u₀*(v₀+v₂-2*v₁)=0 := by nlinarith [ha,hb,hc]
  have ep₂ : u₀*(v₁+v₃-2*v₂)=0 := by nlinarith [hb,hc,he]
  have eq₁ : v₀+v₂=2*v₁ := by
    have hh := (mul_eq_zero.mp ep₁).resolve_left (ne_of_gt b₀.1)
    linarith
  have eq₂ : v₁+v₃=2*v₂ := by
    have hh := (mul_eq_zero.mp ep₂).resolve_left (ne_of_gt b₀.1)
    linarith
  have eqv := four_roots_constant T hT v₀ v₁ v₂ v₃ hv₀ hv₁ hv₂ hv₃ eq₁ eq₂
  omega

end Erdos3PrimeRectangle
