import Submission.R970.CellProfile4
import Submission.R970.ListGrid4
import Submission.R970.SignedPacket10

/-! # Physical inputs to the complete signed-column estimate

The terminal primes and the row primes are different finite sets. The row
identifier is exposed separately so that one dictionary can serve every tag.
No Fourier tests or incidence estimate occur among the input fields. -/
namespace Erdos970.SignedGrid11
open Real Finset CellProfile4 RadialFreeze4 SignedPacket10

/-- Positions and leaf arithmetic of a true occupied grid. -/
structure Inputs (s H m : ℕ) (Cg Q Z : ℝ) (S row : Finset ℕ) (G : Finset (List ℕ)) where
  Y : ℝ
  mesh : Lanes ((log H)^(-Cg))
  profile : Profile s mesh Y
  grid : profile.toPrimeBox.IsListGrid G
  row_eq : profile.toPrimeBox.R = row
  ylo : (log H)^(3/100:ℝ) ≤ Y
  yhi : Y ≤ (log H)^(8/100:ℝ)
  zlo : (H:ℝ)^(37/100:ℝ) ≤ Z
  zhi : Z ≤ (H:ℝ)^(43/100:ℝ)
  pos : 0 < m
  prefix_le : (m:ℝ)*Z ≤ H
  prime : ∀ P ∈ S, P.Prime
  terms : ∀ P ∈ S, Z ≤ (P:ℝ) ∧ (P:ℝ) ≤ 2*Z
  squarefree : ∀ P ∈ S, ∀ g ∈ G, Squarefree (m*P*g.prod)
  coprime : ∀ h, Squarefree h → h.primeFactors ⊆ core Q → ∀ P ∈ S, ∀ g ∈ G, (m*P*g.prod).Coprime h
  budget : ∀ P ∈ S, ∀ g ∈ G, (H:ℝ) / (m*P*g.prod:ℕ) ≤ 2*Q

end Erdos970.SignedGrid11
