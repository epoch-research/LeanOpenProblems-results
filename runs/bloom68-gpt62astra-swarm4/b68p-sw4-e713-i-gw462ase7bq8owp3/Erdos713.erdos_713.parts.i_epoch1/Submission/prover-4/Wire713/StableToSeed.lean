import Submission.Wire713.Stability
import Submission.Wire713.QuotientGap

/-! # From a cleaned host at a midpoint to a quotient seed

`stable_to_seed` uses the same host estimates as `stable_quotient`, specialized to a
natural bag scale. Its cutoff is on the **input index** `j`, not on the order of an
as-yet-unconstructed quotient. The witness retains the original bags and specifies
which of them to keep; neither the host nor any of the bags is relabelled.
-/

open SimpleGraph

namespace Wire713
universe u

namespace StableBags

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {d τ : ℝ} {s₀ : ℕ}

/-- Lift data on the restriction of `B` to `S`. Use `J := B.graph.induce S` and
`C := fun i : S ↦ B.C i.val`. In particular `dense` bounds ordinary host edge
density for precisely the edges of `J`; `seed` means containment, not induced
containment. The density and degree fields work with the client's instances. -/
structure SeedOn (B : StableBags G d s₀ τ) (S : Set B.centers) (b : ℕ) : Prop where
  disjoint : Pairwise fun i k : S ↦ Disjoint (B.C i.val) (B.C k.val)
  size_lower : ∀ i : S, 99 * s₀ ≤ 100 * (B.C i.val).card
  size_upper : ∀ i : S, 100 * (B.C i.val).card ≤ 101 * s₀
  dense [DecidableRel G.Adj] : ∀ ⦃i k : S⦄, (B.graph.induce S).Adj i k →
    1 - 1 / 1000000000 ≤ (G.edgeDensity (B.C i.val) (B.C k.val) : ℝ)
  min_degree [(B.graph.induce S).LocallyFinite] : ∀ i : S, b ≤ (B.graph.induce S).degree i
  seed : (completeBipartiteGraph (Fin 2) (Fin 2)) ⊑ B.graph.induce S ∨ Mid713.F ⊑ B.graph.induce S

/-- Cancel the positive natural bag scale in the division-free order bounds. The
result is the *natural-number* window required by `Mid713.midpoint_forces_core`. -/
theorem midpoint_window (B : StableBags G d s₀ τ) (j : ℕ) (hs : 0 < (s₀ : ℝ))
    (hτ : τ ≤ 1 / 100) (hord : Fintype.card V = s₀ * 2 * 4 ^ j) :
    19 * 4 ^ j ≤ 10 * Fintype.card B.centers ∧ 10 * Fintype.card B.centers ≤ 21 * 4 ^ j := by
  have hn : (Fintype.card V : ℝ) = (2 * (4 : ℝ) ^ j) * s₀ := by rw [hord]; push_cast; ring
  have hlo : (1 - τ) * (2 * (4 : ℝ) ^ j) ≤ B.centers.card := by
    apply le_of_mul_le_mul_right (a := (s₀ : ℝ)) _ hs
    simpa only [hn, mul_assoc] using B.order_lower
  have hhi : (B.centers.card : ℝ) ≤ (1 + τ) * (2 * (4 : ℝ) ^ j) := by
    apply le_of_mul_le_mul_right (a := (s₀ : ℝ)) _ hs
    simpa only [hn, mul_assoc] using B.order_upper
  have hp : 0 ≤ (4 : ℝ) ^ j := by positivity
  have hτp := mul_le_mul_of_nonneg_right hτ hp
  rw [Fintype.card_coe]
  constructor
  · have : 19 * (4 : ℝ) ^ j ≤ 10 * B.centers.card := by linarith only [hlo, hτp, hp]
    exact_mod_cast this
  · have : 10 * (B.centers.card : ℝ) ≤ 21 * (4 : ℝ) ^ j := by linarith only [hhi, hτp, hp]
    exact_mod_cast this

end StableBags

open scoped Classical in
/-- Choose the tolerance before the desired minimum degree. For every sufficiently
large midpoint index, any cleaned host has a disjoint subfamily of dense bags
whose induced quotient has minimum degree at least `b` and contains K₂,₂ or `Mid713.F`.
The natural order equality is definitionally the one for `Conclusion.midpointOrder`. -/
theorem stable_to_seed : ∃ τ₀ : ℝ, 0 < τ₀ ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ min τ₀ (1 / 100) → ∀ b : ℕ, ∃ N : ℕ,
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (M s₀ j : ℕ) {d δ : ℝ},
    N ≤ j → Fintype.card V = s₀ * 2 * 4 ^ j →
    0 < (Fintype.card V : ℝ) → 0 < d → 0 < (s₀ : ℝ) →
    d ^ 2 = s₀ * (Fintype.card V : ℝ) → 0 < δ → δ ≤ τ ^ 2 / 1000 →
    1 ≤ δ * d → 1 ≤ δ * s₀ → (M : ℝ) < d / 4 → (s₀ : ℝ) ≤ τ * d / 10 →
    (1 - δ ^ 10) * (Fintype.card V : ℝ) * d ≤ 2 * (G.edgeFinset.card : ℝ) →
    (∀ y x, G.Adj y x → ((partners G M y x).card : ℝ) ≤ (1 + δ ^ 10) * s₀) →
    (failedWedges G M : ℝ) ≤ δ ^ 10 * (Fintype.card V : ℝ) * d ^ 2 →
    ∃ B : StableBags G d s₀ τ, ∃ S : Set B.centers, B.SeedOn S b := by
  obtain ⟨θ, hθ, hcore⟩ := Mid713.midpoint_forces_core.{u}
  refine ⟨min θ (1 / 1000000000), lt_min hθ (by norm_num), ?_⟩
  intro τ hτ ht b
  obtain ⟨htol, hτmax⟩ := le_min_iff.mp ht
  obtain ⟨hmid, hwire⟩ := le_min_iff.mp htol
  obtain ⟨N, hN⟩ := hcore τ hmid b
  refine ⟨N, ?_⟩
  intro V _ G M s₀ j d δ hj hord hn hd hs hscale hδ hδsmall hdlarge hslarge hM hdiag hedge hpartners hfail
  obtain ⟨B⟩ := stable_quotient G M hn hd hs hscale hτ hτmax hδ hδsmall hdlarge hslarge hM hdiag
    hedge hpartners hfail
  obtain ⟨hlo, hhi⟩ := B.midpoint_window j hs hτmax hord
  have hlarge : N ≤ Fintype.card B.centers := by
    have : j < 4 ^ j := Nat.lt_pow_self (by decide)
    omega
  obtain ⟨S, hdeg, hseed⟩ := hN B.graph j hlarge hlo hhi (by simpa only [Fintype.card_coe] using B.edges)
  refine ⟨B, S, ⟨fun i k hik ↦ B.disjoint (Subtype.val_injective.ne hik), ?_, ?_, ?_, ?_, hseed⟩⟩
  · intro i
    have : 99 * (s₀ : ℝ) ≤ 100 * (B.C i.val).card := by
      linarith only [B.lower i.val, mul_le_mul_of_nonneg_right hτmax hs.le]
    exact_mod_cast this
  · intro i
    have : 100 * ((B.C i.val).card : ℝ) ≤ 101 * s₀ := by
      linarith only [B.upper i.val, mul_le_mul_of_nonneg_right hτmax hs.le]
    exact_mod_cast this
  · intro dec i k hik
    obtain rfl : dec = Classical.decRel G.Adj := Subsingleton.elim ..
    exact (sub_le_sub_left hwire 1).trans (B.dense hik)
  · intro inst i
    simpa only [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] using hdeg i

end Wire713
