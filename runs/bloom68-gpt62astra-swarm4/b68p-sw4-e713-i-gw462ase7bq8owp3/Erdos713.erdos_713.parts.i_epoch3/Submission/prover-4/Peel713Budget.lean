import Submission.Peel713Pairs
import Submission.Peel713Books

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Terminal coverage adapter and the two-resource Cauchy bound -/
namespace Erdos713.Peel
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W]

/-- External D9 estimate: actual ordered pairs, at every remainder order up
to the ambient order (including zero, with real division by zero). -/
def CoverageAt (N : ℕ) (r : ℝ) : Prop := ∀ m ≤ N, ∀ L : SimpleGraph (Fin m), D9Free L →
  twice L ^ 2 / (5 * (m : ℝ)) ≤ (covered L).card + r*(N : ℝ)^2

theorem covered_le_copy {G : SimpleGraph V} {H : SimpleGraph W} (f : Copy G H) : (covered G).card ≤ (covered H).card := by
  apply card_le_card_of_injOn (fun p : V × V => (f p.1,f p.2))
  · intro p hp; obtain ⟨hne,y,hy,hz⟩ := mem_covered.mp hp
    exact mem_covered.mpr ⟨f.injective.ne hne,f y,f.toHom.map_rel hy,f.toHom.map_rel hz⟩
  · intro x _ y _ h; exact Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))

theorem twice_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : twice G = twice H := by
  unfold twice; rw [e.card_edgeFinset_eq]

theorem twice_eq (G : SimpleGraph V) (i : Fintype G.edgeSet) :
    twice G = 2*((@SimpleGraph.edgeFinset V G i).card : ℝ) :=
  congrArg (fun k => 2*((@SimpleGraph.edgeFinset V G k).card : ℝ)) (Subsingleton.elim _ i)

theorem twice_induce_support (G : SimpleGraph V) (Y : Finset V) (h : G.support ⊆ (Y : Set V)) :
    twice (G.induce (↑Y : Set V)) = twice G := by
  have eq := card_edgeFinset_induce_of_support_subset (s := (↑Y : Set V)) (G := G) h
  exact (twice_eq _ _).trans ((congrArg (fun k : ℕ => 2*(k : ℝ)) eq).trans (twice_eq _ _).symm)

/-- Transport the Fin-host coverage hypothesis to the actual final surviving
set. Do NOT apply the bound with the isolated vertices left in its denominator. -/
theorem terminal_coverage {N : ℕ} {r : ℝ} (hcov : CoverageAt N r) (H L : SimpleGraph V)
    (Y : Finset V) (hy : Y.card ≤ N) (hL : L ≤ keep H Y) (hf : D9Free L) :
    twice L^2 / (5*(Y.card : ℝ)) ≤ (covered L).card + r*(N : ℝ)^2 := by
  let J := L.induce (↑Y : Set V)
  have hcard : Fintype.card (↑Y : Set V) = Y.card := by
    rw [← Nat.card_eq_fintype_card]; change Nat.card ↥Y = _; simp
  let e := J.overFinIso hcard
  let f : Copy (J.overFin hcard) L := (Copy.induce L _).comp e.symm.toCopy
  have hs : L.support ⊆ (Y : Set V) := fun _ hx => by
    obtain ⟨y,hy⟩ := L.mem_support.mp hx; exact (hL hy).2.1
  have hi : twice (J.overFin hcard) = twice L := (twice_iso e).symm.trans (twice_induce_support L Y hs)
  have ht := hcov _ hy _ (fun ⟨c⟩ => hf ⟨f.comp c⟩)
  rw [hi] at ht
  have hc : ((covered (J.overFin hcard)).card : ℝ) ≤ (covered L).card := by exact_mod_cast covered_le_copy f
  linarith

/-- Cauchy in the dual weights 2 and √(5y), reduced to primal scalar Cauchy.
No positive-size assumption for either part is hidden in the lemma. -/
theorem dual_cauchy {x y E T s b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hE : 0 ≤ E) (hT : 0 ≤ T)
    (h₁ : s^2 ≤ x*E) (h₂ : b^2 ≤ 5*y*T) :
    (2*s+b)^2 ≤ (4*x+5*y)*(E+T) := by
  have cross : 4*s*b ≤ 4*x*T+5*y*E := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    calc
      (4*s*b)^2 = 16*(s^2*b^2) := by ring
      _ ≤ 16*((x*E)*(5*y*T)) := by gcongr
      _ ≤ _ := by nlinarith only [sq_nonneg (4*x*T-5*y*E)]
  nlinarith only [cross,h₁,h₂]

/-- The weighted Cauchy–Schwarz estimate with the sharp dual factor
`4|X|+5|Y| = 5n-|X|`, also for an empty survivor set. -/
theorem weighted_budget (H L : SimpleGraph V) (Y : Finset V) (hL : L ≤ keep H Y) :
    (2*degreeMass H (univ \ Y)+twice L)^2 ≤
      (5*(Fintype.card V : ℝ) - (univ \ Y).card) * (energy H (univ \ Y)+twice L^2/(5*(Y.card : ℝ))) := by
  let X := univ \ Y
  have primal : degreeMass H X ^ 2 ≤ (X.card : ℝ)*energy H X := by
    exact sq_sum_le_card_mul_sum_sq
  have residual : twice L^2 ≤ 5*(Y.card : ℝ)*(twice L^2/(5*(Y.card : ℝ))) := by
    by_cases hy : Y = ∅
    · subst Y; have h : L = ⊥ := bot_unique (fun _ _ he => (notMem_empty _ (hL he).2.1).elim)
      simp [h,twice]
    · have hp : 0 < (Y.card : ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hy)
      rw [mul_div_cancel₀ _ (by positivity)]
  have hc : (X.card : ℝ) + Y.card = Fintype.card V := by
    exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ Y)).trans (card_univ : (univ : Finset V).card = _)
  have he : 0 ≤ energy H X := by unfold energy; positivity
  have hb := dual_cauchy (Nat.cast_nonneg X.card) (Nat.cast_nonneg Y.card) he (by positivity) primal residual
  have w : 5*(Fintype.card V : ℝ) - X.card = 4*X.card+5*Y.card := by linarith
  change _ ≤ (5*(Fintype.card V : ℝ) - X.card)*_; rwa [w]

end
end Erdos713.Peel
