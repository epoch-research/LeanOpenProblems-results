import Submission.Packet
/-! Divisor families, their rectangular decompositions, and dyadic boxes. -/
noncomputable section
namespace E821.Frame
open Finset Real
open scoped Classical
variable (a : Frame)

structure Stock (D : Finset ℕ) : Prop where
  good : ∀ d ∈ D, a.large d
  room : ∀ d ∈ D, d*a.U^20 ≤ a.X

structure Tile (N M : ℕ) : Prop where
  n : N ∈ dyads a.K
  m : M ∈ dyads a.K
  lo : a.X ≤ 128*N*M
  hi : N*M ≤ a.X
  u : a.U ≤ 2*N
  v : a.U ≤ 2*M

structure Piece (N M : ℕ) (A B : Finset ℕ) : Prop where
  span : ∃ R H c, a.Span N M R H c ∧ A ⊆ dy R ∧ a.Tail N c B (fun _ => 1)
  good : ∀ r ∈ A, a.large r

/-- Decomposition by the chosen blocks and the size of their product. -/
def Arrange (D : Finset ℕ) : Prop :=
  ∀ N M, a.Tile N M → N ≤ M →
  ∀ (F : ℕ → ℝ) (T : ℝ), 0 ≤ T →
    (∀ A B, a.Piece N M A B → |∑ r ∈ A, ∑ b ∈ B, F (r*b)| ≤ T) →
      |∑ d ∈ D, F d| ≤ (a.K:ℝ)^2 * T

def zone := Ico (a.X / 16) a.X

def patch := a.zone.filter (rough a.Y)

def batch (D : Finset ℕ) (N M : ℕ) (α β : ℕ → ℝ) :=
  ∑ n ∈ a.pool N, ∑ m ∈ a.pool M, α n * β m * a.delta D (n*m)

def fluct (N : ℕ) (α V : ℕ → ℝ) (z : ℝ) (r m : ℕ) :=
  a.ray N α V r m - z * a.proj N α r m

lemma card_factors {n : ℕ} (hn : 0 < n) (h : n ≤ a.X^8) : n.primeFactors.card ≤ a.K := by
  refine (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ?_
  refine le_trans ?_ (le_trans (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)) (h.trans a.logSize))
  rw [← prod_const]
  exact prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le

lemma mass_one : a.mean1 = a.b.main * harm a.S := by simp [mean1,mass,harm]
lemma harm_nn (D : Finset ℕ) : 0 ≤ harm D := by unfold harm; positivity
end E821.Frame
