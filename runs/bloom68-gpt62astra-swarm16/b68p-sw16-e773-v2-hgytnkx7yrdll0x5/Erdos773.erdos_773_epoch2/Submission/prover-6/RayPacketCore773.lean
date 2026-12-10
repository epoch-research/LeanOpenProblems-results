import Submission.RowRays773

/-! # Common finite interfaces for the variable-row ray argument

`Packet` only involves the plus difference host; the second original host is
still essential to `FixedRayInput`, which produces a joint ray on each base.
All widths are measured in real turns and packet moduli are natural numbers.
-/

namespace Erdos773.RayPacket

open Finset RowRays RayHost
open scoped Pointwise

/-- The actual oriented square difference expressed as an orientation-free natural modulus. -/
abbrev bare (p : ℕ × ℕ) : ℕ := Nat.dist (p.1^2) (p.2^2)

/-- One successful ordered pair of rows. Counts are of distinct horizontal lags;
the single phase at a lag must satisfy the packet estimate on that same point. -/
def Packet (Y : Host) (M N K : ℕ) (p : ℕ × ℕ) : Prop :=
  ∃ (t : ℕ) (v : Phase) (A : Finset ℤ), 0 < t ∧ t ≤ K ∧
    M^2 ≤ K * (t * bare p) ∧ t * bare p ≤ K * M^2 ∧
    N ≤ K*A.card ∧ ∀ h ∈ A, |h| ≤ 4*(N:ℤ) ∧
      ∃ z : Phase, (h,z) ∈ W Y 1 ∧
        ‖(t * bare p) • z - h • v‖ ≤ (K:ℝ)*(M:ℝ)^2/N

/-- Many packets in a common true difference host. -/
def Family (Y : Host) (M N K : ℕ) : Prop :=
  ∃ P : Finset (ℕ × ℕ), P ⊆ (Icc 1 (2*M)).offDiag ∧
    M^2 ≤ K*P.card ∧ ∀ p ∈ P, Packet Y M N K p

/-- Rich unwrapped aligned minors on the two independent integer-by-circle hosts. -/
def AlignedHits (Yp Ym : Host) (T : Finset (ℤ × ℤ × ℤ)) (w : ℝ) : Prop :=
  ∀ x ∈ T, ∃ θ : Phase,
    (∃ z : Phase, ((x.1^2+x.2.1^2)*x.2.2,z) ∈ Yp ∧ ‖z-(x.1^2+x.2.1^2) • θ‖ ≤ w) ∧
    (∃ z : Phase, ((x.1^2-x.2.1^2)*x.2.2,z) ∈ Ym ∧ ‖z-(x.1^2-x.2.1^2) • θ‖ ≤ w)

/-- Directly the single fixed row-pair packet synthesis requested from the ray inverse.
`l` is multiplied only on vertical phases. No positivity of `l` is needed here. -/
def OneRayAt (M H N K B : ℕ) : Prop :=
  ∀ (Yp Ym : Host) (l : ℤ) (A : Finset ℤ) (T : ℤ → Finset ℕ) (φ : ℤ → Phase),
    SmallHost Yp K → SmallHost Ym K →
    A ⊆ Icc (-(H:ℤ)) H → H ≤ K*A.card →
    (∀ a ∈ A, T a ⊆ Icc M (2*M) ∧ M ≤ K*(T a).card ∧
      ∀ r ∈ squareDiffs (T a), RayHit Yp Ym l a (φ a) r ((K:ℝ)*(M:ℝ)^2/N)) →
    ∃ (S : ℕ) (v : Phase) (C : Finset ℤ), 0 < S ∧ S ≤ B ∧ N ≤ B*C.card ∧
      ∀ h ∈ C, |h| ≤ 4*(N:ℤ) ∧ ∃ z : Phase, (h,z) ∈ W Yp 1 ∧
        ‖((S:ℤ)*l) • z - h • v‖ ≤ (B:ℝ)*(M:ℝ)^2/N

/-- Matched thin tube on one host, in turns on actual original points. -/
def Thin (Y : Host) (N K : ℕ) : Prop :=
  ∃ v b : ℝ, N ≤ K*(tubeLags Y (v:Phase) (b:Phase) (1/(N:ℝ))).card

end Erdos773.RayPacket
