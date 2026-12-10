import Submission.Proof.Short127CRT
import Submission.Proof.Short127Weights

/-! # Common finite interface at one fixed chart and signed mode -/
namespace Erdos970.Research.Short127
open Finset ClassSmooth126
open scoped Classical
noncomputable section

/-- A matched group is specified on distinct *product integers*. No phase estimate,
grid hypothesis, inverse-sum estimate, or oscillation saving is a field. -/
structure Group where
  N : ℕ
  P : ℕ
  m : ℕ
  K : ℕ
  C : ℕ
  b : ℕ
  l : ℕ
  R : ℕ
  h : ℤ
  F : ℚ
  β : ℚ
  H : Finset ℕ
  T : Finset ℕ
  coeff : ℕ → ℂ
  pp : 0<P
  mp : 0 < m
  kp : 0<K
  cn : 0 < C
  hn : h≠0
  box : H ⊆ Ico P (P+P)
  ne : H.Nonempty
  products : ∀ k ∈ T, K≤k ∧ k≤C*K
  chart : F = (R%m:ℕ)+m*β
  coprime : ∀ v ∈ H, ∀ k ∈ T, (v*k).Coprime (F.den*m)
  matched : ∀ v ∈ H, ∀ k ∈ T, ((v*k:ℕ):ℤ) ∣ F.den*(R:ℤ)-F.num
  centered : 2*|(h:ℝ)| ≤ (P:ℝ)*m*K

namespace Group
variable (G : Group)

def q := (G.h:ℚ)*G.β
abbrev D := G.q.den

def physical (v : ℕ) : ℂ := ∑ k ∈ G.T, G.coeff k * Surplus127.mode G.N G.b (G.l+1) G.R (v*G.m*k) G.h

def Signal (δ : ℝ) : Prop := (G.H.card:ℝ)*δ ≤ ∑ v ∈ G.H, ‖G.physical v‖

theorem full_half {k} (hk : k∈G.T) : 2*|(G.h:ℝ)| ≤ (G.P:ℝ)*G.m*k := G.centered.trans (by gcongr; exact (G.products k hk).1)
theorem kpos {k} (hk : k∈G.T) : 0 < k := G.kp.trans_le (G.products k hk).1
theorem kunn {k} (hk : k∈G.T) : k.Coprime G.D := by
  obtain ⟨v,hv⟩ := G.ne
  exact ((Nat.coprime_mul_iff_left.mp (G.coprime v hv k hk)).2).of_dvd_right
    (conductor_facts G.F G.β ((G.R%G.m:ℕ):ℤ) G.m G.h (by simpa only [Int.cast_natCast] using G.chart)).1

end Group
end
end Erdos970.Research.Short127
