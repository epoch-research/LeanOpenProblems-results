import Submission.Light.PLHered
import Submission.Light.PLDual

namespace PP.PL
open Filter Finset
noncomputable section
open Classical
variable {T : Page} {K : ℕ}

def badPorts (U : Page) (g s H J : ℕ) (w : Host K) (side : Bool) :=
  univ.filter (fun z => w.col z=side ∧ ¬GoodPort U g s H J w.d w.G z)

theorem port_of_not_bad {U : Page} {g s H J : ℕ} {w : Host K} {side : Bool} {z : Fin w.n}
    (hz : w.col z=side) (h : z∉badPorts U g s H J w side) : GoodPort U g s H J w.d w.G z :=
  by_contra (fun hn => h (mem_filter.mpr ⟨mem_univ _,hz,hn⟩))

/-- Induction-hypothesis interface, in integer neighbourhood-denominator and
bad-vertex-denominator form. Powers/exclusion budgets are specified before B. -/
def PortLaw (β : ℝ) (K : ℕ) (U : Page) (g : ℕ) := ∀ s : ℕ, 0<s → ∀ H J q : ℕ,
  ∀ᶠ w in regime β K, ∀ side, q*(badPorts U g s H J w side).card ≤ w.n

/-- A finite black-white sample suffices to discharge all the `PortLaw`
obligations; no hereditary induction hypotheses are needed in host-local
projection, relation matching or restoration constructors. -/
theorem portLaw_of_extract {β : ℝ} (hb : 0≤β) (hK : 1≤K) (U : Page) (g : ℕ) (IH : LightBound U β)
    (extract : ∀ s : ℕ, 0<s → ∀ H J q : ℕ, ∀ side : Bool, ∃ c : ℝ, 0<c ∧ ∃ d₀ : ℕ, ∀ w : Host K,
      d₀ ≤ w.d → w.n < q*(badPorts U g s H J w side).card →
      ∃ G ≤ w.G, c*w.n*w.d ≤ G.edgeFinset.card ∧ ∃ b, ¬Oriented U s G w.col b) : PortLaw β K U g := by
  intro s hs H J q; apply eventually_all.mpr; intro side
  exact port_exception hb hK IH s hs (fun w => badPorts U g s H J w side) q (extract s hs H J q side)

/-- Relation selection is an independently reusable PG input: no PortLaw,
packing, restoration, or page geometry in its statement. -/
def RelationLaw (K : ℕ) := ∀ A t : ℕ, ∃ s : ℕ, 0<s ∧ ∃ H₁ H₂ : ℕ, ∀ (w : Host K), 0<w.d →
  ∀ (z y : Fin w.n) (E : Finset (Fin w.n×Fin w.n)), E⊆(w.G.neighborFinset z)×ˢ(w.G.neighborFinset y) →
    w.d^2 ≤ A*E.card → Prepared w.G z y E s t H₁ H₂ w.d

end
end PP.PL
