import FormalConjecturesUtil

/-! # Heavy/light contradiction in near-regular hosts

The clean path family is produced if the desired embedding is absent. Its
window-multiplicity and density constants depend on the chosen ratio of maximum
to minimum degree, so we first choose this family profile, then apply the light
embedding implication for exactly that profile.
-/

open SimpleGraph Fintype

namespace Erdos571.CK

/-- Canonical near-regular forcing criterion for a host predicate. -/
def RegularForces (Goal : {V : Type} → SimpleGraph V → Prop) (x : ℝ) : Prop :=
  ∀ K : ℕ, 0 < K → ∃ C : ℝ,
    ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsBipartite → G.maxDegree ≤ K * G.minDegree →
        C * (Fintype.card V : ℝ)^x < G.minDegree → Goal G

/-- The heavy obstruction lemmas and the light embedding lemma together prove
forcing at the requested exponent. The parameter `S` is a finite tuple of
uniform constants (typically a loss factor and a window-multiplicity bound).
-/
theorem regularForces_of_cases {S : Type*} (x : ℝ) (hx : 0 ≤ x)
    (Goal : {V : Type} → SimpleGraph V → Prop)
    (Ready : {V : Type} → [Fintype V] → SimpleGraph V → ℕ → S → Prop)
    (hheavy : ∀ K : ℕ, 0 < K → ∃ s : S, ∃ d₀ : ℕ,
      ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
        0 < d → d₀ ≤ d → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) → G.IsBipartite →
        ¬Goal G → Ready G d s)
    (hlight : ∀ (K : ℕ) (s : S), 0 < K → ∃ C : ℝ,
      ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
        0 < d → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) → G.IsBipartite →
        C * (Fintype.card V : ℝ)^x < d → Ready G d s → Goal G) :
    RegularForces Goal x := by
  intro K hK
  obtain ⟨s, d₀, hH⟩ := hheavy K hK
  obtain ⟨C, hL⟩ := hlight K s hK
  let D : ℝ := max C (d₀ : ℝ)
  refine ⟨D,?_⟩
  intro V _ _ G _ hb hratio hscale
  let d := G.minDegree
  have hD : 0 ≤ D := (Nat.cast_nonneg d₀).trans (le_max_right ..)
  have hn : 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn₁ := Real.one_le_rpow hn hx
  have h₀' : (d₀ : ℝ) < d := calc
    (d₀ : ℝ) ≤ D := le_max_right ..
    _ ≤ D * (Fintype.card V : ℝ)^x := le_mul_of_one_le_right hD hn₁
    _ < d := hscale
  have h₀ : d₀ < d := by exact_mod_cast h₀'
  have hp : 0 < d := lt_of_le_of_lt (Nat.zero_le _) h₀
  have hscale' : C * (Fintype.card V : ℝ)^x < d :=
    (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)).trans_lt hscale
  have hdeg : ∀ v, d ≤ G.degree v ∧ G.degree v ≤ K * d := fun v ↦
    ⟨G.minDegree_le_degree v, (G.degree_le_maxDegree v).trans hratio⟩
  by_contra hf
  exact hf (hL G d hp hdeg hb hscale' (hH G d hp h₀.le hdeg hb hf))

/-- Match the exponents from the path count to the vertex/edge ratio of the
transformed rooted template. -/
theorem transform_exponent {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (l : ℕ) :
    1 + (1:ℝ)/((l:ℝ)+1+(a:ℝ)/b) =
    2 - ((a + l*b : ℕ) : ℝ) / (a+(l+1)*b : ℕ) := by
  have hbr : (0:ℝ)< b := by exact_mod_cast lt_of_lt_of_le ha hab
  have har : (0:ℝ)< a := by exact_mod_cast ha
  push_cast
  field_simp
  ring

end Erdos571.CK
