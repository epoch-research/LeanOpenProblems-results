import Submission.Tower

/-! Bookkeeping for the finite padding bound. -/
namespace EP713
open Filter SimpleGraph Finset
open scoped Classical

/-- The number of entries in the arrays specifying a k-tile. -/
def entries (k : ℕ) := 9*k+4

def cost (k B d h r : ℕ) : ℕ :=
  (2*(d+1))^(2*entries k*B+1) * (h+1) * (r+1) * 2

def Budget (q k m r : ℕ) : Prop :=
  (100 * (m : ℝ)^4 * (entries k + 1 : ℝ)^2 * (r:ℝ)⁻¹)^m * (2 * (q:ℝ)^8) < 1

def scales (t l : ℕ) : ℕ := 3*2^(2*t*l)

/-- The exact finite theorem needed for passage to the limit. -/
def GuardsExist : Prop :=
  ∀ q k m d h r : ℕ, 0 < k → 2 ≤ m → 1 < r → q^2 ≤ 2^d → (q^2)^(entries k) < 2^h →
  Budget q k m r → Budget q k (m+1) r →
  ∀ G : SimpleGraph (Fin (q^2)), ¬ Contains G (4*k*m) →
    ∃ p : Guard (Fin (q^2)), Guarded G k p ∧
     ∀ L M u, (p L M u).card ≤ 2 * cost k (1000*(4*k*m+1)) d h r

/-- For fixed t and a long section, the finite budget can be met by taking l large. -/
def BudgetsExist : Prop :=
  ∀ t k m : ℕ, 0 < t → 0 < k → 20*t ≤ m → ∀ᶠ l : ℕ in atTop,
    let q := scales t l
    ∃ d h : ℕ, q^2 ≤ 2^d ∧ (q^2)^(entries k) < 2^h ∧ Budget q k m (2^l) ∧
      Budget q k (m+1) (2^l) ∧ 2 * cost k (1000*(4*k*m+1)) d h (2^l) ≤ (2^l)^2

end EP713
