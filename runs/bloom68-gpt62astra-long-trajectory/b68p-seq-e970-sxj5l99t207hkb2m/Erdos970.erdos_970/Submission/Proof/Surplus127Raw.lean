import Submission.Proof.Surplus127Scale

/-! Combined (4)-(5): force a signed retained signal on any original rich
owner. `row_lift` permits choosing the *one* CRT representative before any
owner or group is chosen. -/
namespace Erdos970.Research.Surplus127
open Finset Supply126 ClassSmooth126 Real Brun
noncomputable section

/-- The offset convention from `IntervalBound`: coprimality is tested
at `a+x` and the forbidden *offset* is therefore `-a` at a divisor. -/
theorem official_iff (a x : ℤ) (s : ℕ) : (x:ZMod s) = -(a:ZMod s) ↔ s ∣ (a+x).natAbs := by
  rw [eq_neg_iff_add_eq_zero,← Int.cast_add,ZMod.intCast_zmod_eq_zero_iff_dvd,add_comm,
    ← Int.dvd_natAbs,Int.natCast_dvd_natCast]

/-- One lift for the complete installed finite word. Original purchases can
coexist with any choices at added primes. No bound on its bit length is used. -/
theorem official_lift (U : Finset ℕ) (pr : ∀ s ∈ U, Nat.Prime s) (ρ : (s : ℕ) → ZMod s)
    (original : Finset ℕ) (sub : original ⊆ U) (a : ℤ) (installed : ∀ s ∈ original, ρ s = -(a:ZMod s)) :
    ∃ R : ℕ, R < denom U ∧ (∀ s ∈ U, (R:ZMod s)=ρ s) ∧
      ∀ s ∈ original, ∀ x : ℤ, (x:ZMod s)=(R:ZMod s) ↔ s ∣ (a+x).natAbs := by
  obtain ⟨R,lo,all⟩ := global_lift U pr ρ
  exact ⟨R,lo,all,fun s hs x => by rw [all s (sub hs),installed s hs]; exact official_iff ..⟩

namespace Family
variable (F : Family)

/-- A uniform finite family of owners and actual tested symbols: in
particular the different owners do not require independent CRT installations. -/
theorem row_lift (owners : Finset ℕ) (hp : ∀ p ∈ owners, Nat.Prime p) (ρ : (s : ℕ) → ZMod s) :
    ∃ R : ℕ, (∀ p ∈ owners, (R:ZMod p)=ρ p) ∧ ∀ j ∈ F.J, ∀ s ∈ j.primeFactors, (R:ZMod s)=ρ s := by
  obtain ⟨R,_,all⟩ := global_lift (owners ∪ F.primes) (fun s hs => (mem_union.mp hs).elim (hp s) Nat.prime_of_mem_primesLE) ρ
  exact ⟨R,fun p h => all p (mem_union_left _ h),fun j hj s hs => all s (mem_union_right _ (F.support_sub hj hs))⟩

/-- The complete per-owner finite inequality. Only the numerical sieve
mass, genuine private sites, and cutoff/bank tests enter. In particular the
signed parent is not a chosen owner-dependent frequency or an absolute sum. -/
theorem raw_to_retained {p N k H : ℕ} {V ℓ K : ℝ} (t : F.Tests N p H (log N) V) (hk : 1≤k)
    (hp : p.Prime) (above : F.cap < p) (E : Finset ℤ) (R : ℕ) (ρ : (s : ℕ) → ZMod s)
    (row : (R:ZMod p)=ρ p) (digits : ∀ j ∈ F.J, ∀ l ∈ j.primeFactors, (R:ZMod l)=ρ l)
    (hE : ∀ x ∈ E, 0≤x ∧ x<N) (hr : ∀ x ∈ E, (x:ZMod p)=ρ p)
    (avoid : ∀ x ∈ E, ∀ j ∈ F.J, ∀ l ∈ j.primeFactors, (x:ZMod l)≠ρ l) (hK : 0≤K) (hℓ : 0≤ℓ) :
    let L := log N; let b := radius N L; let τ := (N:ℝ)/p; let G := phiMass F.J
    1<τ → log τ/2+(K+2)*ℓ ≤ G → G ≤ log τ → 2*τ/log τ-K*ℓ*τ/(log τ)^2 ≤ E.card → (k:ℝ)/L^3 ≤ ℓ/log τ →
    τ*ℓ ≤ energy N b k p F.J ρ - (width N b k:ℝ)/p*G ∧
    energy N b k p F.J ρ - (width N b k:ℝ)/p*G ≤
      (8*(F.Z:ℝ))^2 + 512*F.X^2*F.W^2*(4*(8*L^3*F.W^2/V)^k) + 512*F.X^2*F.W^2*(2*(16*L^3/F.W^2)^k) + F.retainedSum N b k H p R := by
  dsimp only; intro ht lo hi count budget
  refine ⟨raw_surplus k E F.J ρ (fun _ => F.sf) hE hr avoid hK hℓ t.hN t.hL ht lo hi count budget,?_⟩
  exact sub_le_iff_le_add.mp ((abs_le.mp (F.surplus_bound t hk hp above R ρ row digits)).2)

/-- Read (4)-(5) with a concrete error fraction (tending to zero for k=8
at the scheduled scales) after the ordinary radius has been fixed. -/
theorem retained_lower {p N k H : ℕ} {L V gain : ℝ} (t : F.Tests N p H L V) (hk : 1≤k) (hp : p.Prime)
    (above : F.cap < p) (R : ℕ) (ρ : (s : ℕ) → ZMod s) (row : (R:ZMod p)=ρ p)
    (digits : ∀ j ∈ F.J, ∀ l ∈ j.primeFactors, (R:ZMod l)=ρ l) (z : F.Z=⌊F.X/L^10⌋₊)
    (rich : gain ≤ energy N (radius N L) k p F.J ρ - (width N (radius N L) k:ℝ)/p*phiMass F.J) :
    gain - F.X^2*fraction k L F.W V ≤ F.retainedSum N (radius N L) k H p R := by
  have up := (abs_le.mp (F.surplus_bound t hk hp above R ρ row digits)).2.trans (F.budget_fraction (F.ordinary_floor t.hL z) k)
  linarith only [up,rich]

end Family
end
end Erdos970.Research.Surplus127
