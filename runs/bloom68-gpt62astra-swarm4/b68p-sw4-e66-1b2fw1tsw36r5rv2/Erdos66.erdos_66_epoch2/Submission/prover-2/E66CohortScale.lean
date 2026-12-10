import Mathlib

/-! Multiplicative AP windows at an actual binary radix. No integral rounding
of an interval endpoint, no divisibility by the prime, and no PNT uniformity. -/
set_option autoImplicit false
noncomputable section
namespace E66Cohort
open Filter

/-- Fixed-class AP data. Only its *arguments*, not C or start, depend on bit width. -/
structure Gap (M u : ℕ) where
  C : ℕ
  C_pos : 0 < C
  start : ℕ
  hit : ∀ X : ℝ, start ≤ X → ∃ p : ℕ, p.Prime ∧ p ≡ u [MOD M] ∧ X ≤ p ∧ p ≤ C*X

/-- Round the two constants outwards, but keep the actual evaluation point real. -/
theorem Gap.of_real {M u : ℕ}
    (supply : ∃ c : ℝ, 1 < c ∧ ∀ᶠ X : ℝ in atTop,
      ∃ p : ℕ, p.Prime ∧ (p : ZMod M) = u ∧ X ≤ p ∧ p ≤ c*X) : Nonempty (Gap M u) := by
  obtain ⟨c,hc,hs⟩ := supply
  obtain ⟨T,hT⟩ := eventually_atTop.1 hs
  obtain ⟨C,hC⟩ := exists_nat_ge c
  obtain ⟨T',hT'⟩ := exists_nat_ge T
  have hC' : (0:ℝ) < C := by linarith
  refine ⟨⟨C,by exact_mod_cast hC',T',fun X hX => ?_⟩⟩
  obtain ⟨p,hp,hu,hl,hr⟩ := hT X (hT'.trans hX)
  have hx : 0 ≤ X := (Nat.cast_nonneg T').trans hX
  exact ⟨p,hp,(ZMod.natCast_eq_natCast_iff ..).mp hu,hl,hr.trans (mul_le_mul_of_nonneg_right hC hx)⟩

namespace Gap
variable {M u : ℕ} (g : Gap M u)

/-- `lo` is the requested *strict* field cutoff; on an unfitted tiny width we
still get every sign and every separator, not a fictitious prime of size zero. -/
def floorAt (lo : ℕ) := max g.start (lo+1)
def need (lo h H : ℕ) := g.floorAt lo * (g.C*h*H)
def scale (bits h H : ℕ) : ℝ := ((2^bits : ℕ) : ℝ) / (g.C*h*H : ℕ)
def target (bits lo h H : ℕ) : ℝ := max (g.floorAt lo : ℕ) (g.scale bits h H)

theorem hit_target (bits lo h H : ℕ) : ∃ p : ℕ, p.Prime ∧ p ≡ u [MOD M] ∧
    g.target bits lo h H ≤ p ∧ (p:ℝ) ≤ g.C * g.target bits lo h H := by
  apply g.hit
  exact (Nat.cast_le.mpr (le_max_left ..)).trans (le_max_left ..)

def primeAt (bits lo h H : ℕ) := (g.hit_target bits lo h H).choose

theorem primeAt_spec (bits lo h H : ℕ) : let p := g.primeAt bits lo h H
    p.Prime ∧ p ≡ u [MOD M] ∧ g.target bits lo h H ≤ p ∧ (p:ℝ) ≤ g.C * g.target bits lo h H :=
  (g.hit_target bits lo h H).choose_spec

theorem lt_primeAt (bits lo h H : ℕ) : lo < g.primeAt bits lo h H := by
  have hx : (g.floorAt lo : ℝ) ≤ g.primeAt bits lo h H :=
    (le_max_left ..).trans (g.primeAt_spec bits lo h H).2.2.1
  have hx' : g.floorAt lo ≤ g.primeAt bits lo h H := by exact_mod_cast hx
  exact (le_max_right ..).trans hx'

theorem target_eq {bits lo h H : ℕ} (hh : 0<h) (hH : 0<H) (fit : g.need lo h H ≤ 2^bits) :
    g.target bits lo h H = g.scale bits h H := by
  apply max_eq_right; apply (le_div_iff₀ (by exact_mod_cast Nat.mul_pos (Nat.mul_pos g.C_pos hh) hH :
    (0:ℝ) < (g.C*h*H:ℕ))).mpr
  exact_mod_cast fit

/-- Exact rational endpoints at W=2^bits, not a fixed prime per *tag stage*. -/
theorem prime_window {bits lo h H : ℕ} (hh : 0<h) (hH : 0<H) (fit : g.need lo h H ≤ 2^bits) :
    let p := g.primeAt bits lo h H
    g.scale bits h H ≤ p ∧ (p:ℝ) ≤ ((2^bits : ℕ) : ℝ)/(h*H : ℕ) := by
  have ha := (g.primeAt_spec bits lo h H).2.2
  rw [g.target_eq hh hH fit] at ha
  refine ⟨ha.1,ha.2.trans_eq ?_⟩
  unfold scale; push_cast; field_simp [Nat.ne_of_gt g.C_pos]

theorem repeat_bounds {bits lo h H : ℕ} (hh : 0<h) (hH : 0<H) (fit : g.need lo h H ≤ 2^bits) :
    let p := g.primeAt bits lo h H
    h*p*H ≤ 2^bits ∧ 2^bits ≤ h*p*(g.C*H) := by
  let p := g.primeAt bits lo h H
  have ha := g.prime_window hh hH fit
  have hl := (le_div_iff₀ (by exact_mod_cast Nat.mul_pos hh hH : (0:ℝ)<(h*H:ℕ))).mp ha.2
  have hr := (div_le_iff₀ (by exact_mod_cast Nat.mul_pos (Nat.mul_pos g.C_pos hh) hH :
    (0:ℝ)<(g.C*h*H:ℕ))).mp ha.1
  have hl' : p * (h * H) ≤ 2^bits := by exact_mod_cast hl
  have hr' : 2^bits ≤ p * (g.C*h*H) := by exact_mod_cast hr
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using And.intro hl' hr'

end Gap
end E66Cohort
