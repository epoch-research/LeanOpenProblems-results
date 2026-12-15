import Submission.Graph
import Submission.Polar
import Submission.Cap

/-! Reduction to nearly regular hosts of order q² for which there are many
wedges coming from pairs with at least two common neighbors. -/

namespace EP713
open SimpleGraph Filter Finset
open scoped Classical

variable {V : Type}

/-- (a,b,x) is a wedge through x, and the join of a,b is not unique. -/
def Repeated (G : SimpleGraph V) (a b x : V) : Prop :=
  a ≠ b ∧ G.Adj a x ∧ G.Adj b x ∧ ∃ y, y ≠ x ∧ G.Adj a y ∧ G.Adj b y

noncomputable def crowd [Fintype V] (G : SimpleGraph V) : Finset (V × V × V) :=
  Finset.univ.filter (fun z => Repeated G z.1 z.2.1 z.2.2)

/-- The asymptotic assertion in the problem. -/
def PowerLaw : Prop :=
    ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α)

/-- The near-plane stability statement used in the reduction. -/
def PlaneBarrier (k : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ r : ℕ in atTop, let q := 3 * 2^r
    ∀ G : SimpleGraph (Fin (q^2)),
      (1-ε) * (q:ℝ)^3 ≤ 2 * G.edgeFinset.card →
      ((crowd G).card : ℝ) ≤ ε * (q:ℝ)^4 → Contains G k

/-- If the two estimates were compatible, there would be arbitrarily large
hosts with polynomially many repeated joins at each fixed length. -/
theorem hosts (h : PowerLaw) (k : ℕ) (hk : 0 < k) (he : k % 2 = 0)
    (barrier : PlaneBarrier k) :
    ∃ (ε : ℝ) (D : ℕ), 0 < ε ∧ ∀ᶠ r : ℕ in atTop, let q := 3 * 2^r
      ∃ G : SimpleGraph (Fin (q^2)), ¬ Contains G k ∧
        ε * (q:ℝ)^4 < (crowd G).card ∧ (∀ v, G.degree v ≤ D*q) := by
  obtain ⟨n, H, hb, h2, hfree⟩ := pattern_graph k hk he
  have hl : ∀ r : ℕ, 0 < r → let q := 2^r; q^2*(q-1) ≤ 2 * extremalNumber (q^2) H := by
    intro r hr
    obtain ⟨G, hg, hc⟩ := polar_bound k hk he r hr
    have hd := card_edgeFinset_le_extremalNumber ((hfree G).mpr hg)
    rw [Fintype.card_fin] at hd
    exact hc.trans (Nat.mul_le_mul_left _ hd)
  obtain ⟨ε, hp, hbarr⟩ := barrier
  obtain ⟨D,hD⟩ := capped H hl (h _ H hb h2) ε hp
  refine ⟨ε, D, hp, ?_⟩
  filter_upwards [hD, hbarr] with r hext hbar
  obtain ⟨G, hG, hedge, hdeg⟩ := hext
  have hn := (hfree G).mp hG
  exact ⟨G, hn, lt_of_not_ge fun hweak => hn (hbar G hedge hweak), hdeg⟩

end EP713
