import Submission.ScaleArithmetic
import Submission.SignedPotentialBridge
import Submission.ApproxColoring

/-! Finite dyadic assembly of short parity signatures into a four-coloring. -/

open SimpleGraph
open scoped symmDiff

namespace Erdos74

/-- The mod-two indicator of a finite exceptional edge set. -/
noncomputable def edgeIndicator {V : Type*} (D : Finset (Sym2 V)) : Sym2 V → ZMod 2 := by
  classical
  exact fun e ↦ if e ∈ D then 1 else 0

/-- A finite signature has the correct parity on every short simple cycle. -/
def ShortParitySignature {V : Type*} (G : SimpleGraph V) (L : ℕ)
    (D : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ D, e ∈ G.edgeSet) ∧
    ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≤ L →
      signedWalkSum (edgeIndicator D) c = (c.length : ZMod 2)

/-- The local signed-potential theorem, separated here from its dyadic arithmetic. -/
def SparsePotentialProperty {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ (F : Finset (Sym2 V)) (M : ℕ), 0 < M →
    (∀ e ∈ F, e ∈ G.edgeSet) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≤ 2 * F.card * M →
      signedWalkSum (edgeIndicator F) c = 0) →
    ∃ (h : V → ℝ) (z : V → V → ℤ),
      (∀ ⦃v w : V⦄, G.Adj v w → |h v - h w - (z v w : ℝ)| ≤ 1 / (M : ℝ)) ∧
      (∀ ⦃v w : V⦄, G.Adj v w → (z v w : ZMod 2) = edgeIndicator F s(v, w))

lemma edgeIndicator_symmDiff {V : Type*} [DecidableEq V] (D₀ D₁ : Finset (Sym2 V)) (e : Sym2 V) :
    edgeIndicator (D₀ ∆ D₁) e = edgeIndicator D₀ e + edgeIndicator D₁ e := by
  classical
  by_cases h₀ : e ∈ D₀ <;> by_cases h₁ : e ∈ D₁ <;>
    simp [edgeIndicator, Finset.mem_symmDiff, h₀, h₁]

lemma parityLength_le_succ (i : ℕ) : parityLength i ≤ parityLength (i + 1) := by
  unfold parityLength
  rw [parityBudget_succ]
  nlinarith

/-- The dyadic integration step. The sole non-arithmetic input is the sparse
signed-potential property, supplied independently by the port construction. -/
theorem colorable_four_of_small_parity_signatures {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hpotential : SparsePotentialProperty G)
    (hsmall : ∀ i : ℕ, ∃ D : Finset (Sym2 V),
      D.card < parityBudget i ∧ ShortParitySignature G (parityLength i) D) :
    G.Colorable 4 := by
  classical
  choose D hcard hsig using hsmall
  let F (i : ℕ) : Finset (Sym2 V) := D i ∆ D (i + 1)
  have hFcard (i : ℕ) : (F i).card ≤ 3 * parityBudget i := by
    have h : (D i ∆ D (i + 1)).card ≤ (D i).card + (D (i + 1)).card :=
      (Finset.card_le_card Finset.symmDiff_subset_union).trans (Finset.card_union_le _ _)
    have h₀ := hcard i
    have h₁ := hcard (i + 1)
    rw [parityBudget_succ] at h₁
    dsimp only [F]
    omega
  have hFedges (i : ℕ) : ∀ e ∈ F i, e ∈ G.edgeSet := by
    intro e he
    obtain he | he := Finset.mem_union.mp (Finset.symmDiff_subset_union he)
    · exact (hsig i).1 e he
    · exact (hsig (i + 1)).1 e he
  have hFbalanced (i : ℕ) : ∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≤ 2 * (F i).card * potentialLength i → signedWalkSum (edgeIndicator (F i)) c = 0 := by
    intro v c hc hlen
    have hscale := sparse_walk_length_lt_scale (hFcard i)
    have hlen' : c.length ≤ parityLength i := by nlinarith
    have hfun : edgeIndicator (F i) = fun e ↦ edgeIndicator (D i) e + edgeIndicator (D (i + 1)) e := by
      funext e
      exact edgeIndicator_symmDiff _ _ _
    rw [hfun, signedWalkSum_add, (hsig i).2 v c hc hlen',
      (hsig (i + 1)).2 v c hc (hlen'.trans (parityLength_le_succ i))]
    exact CharTwo.add_self_eq_zero _
  have hp (i : ℕ) := hpotential (F i) (potentialLength i) (potentialLength_pos i)
    (hFedges i) (hFbalanced i)
  choose h z happrox hparity using hp
  let N := Fintype.card V
  obtain ⟨b, _, hb⟩ := exists_integer_cut_of_short_cycle_signature G (edgeIndicator (D N))
    (parityLength N) (Nat.le_of_lt (parityLength_large N)) (hsig N).2
  apply SimpleGraph.colorable_four_of_telescope_approx_potential N
    (fun i v w ↦ edgeIndicator (D i) s(v, w)) h z b
    (fun i ↦ 1 / (potentialLength i : ℝ))
  · exact (sum_inverse_potentialLength_lt N).trans (by norm_num)
  · intro i hi v w hvw
    exact happrox i hvw
  · intro v w hvw
    have hzero : D 0 = ∅ := by
      apply Finset.card_eq_zero.mp
      have hc := hcard 0
      rw [parityBudget_zero] at hc
      omega
    simp [hzero, edgeIndicator]
  · intro i hi v w hvw
    rw [hparity i hvw]
    exact edgeIndicator_symmDiff _ _ _
  · exact hb

/-- Any failure of four-colorability is witnessed by a dyadic scale without
an adequately small short-cycle parity signature. -/
theorem exists_scale_without_small_parity_signature {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hpotential : SparsePotentialProperty G)
    (hnot : ¬ G.Colorable 4) :
    ∃ i : ℕ, ∀ D : Finset (Sym2 V), D.card < parityBudget i →
      ¬ ShortParitySignature G (parityLength i) D := by
  classical
  by_contra h
  push Not at h
  exact hnot (colorable_four_of_small_parity_signatures G hpotential h)

end Erdos74
