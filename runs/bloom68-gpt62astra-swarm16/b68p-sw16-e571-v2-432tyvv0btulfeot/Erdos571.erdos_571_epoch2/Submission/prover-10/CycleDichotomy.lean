import Submission.CycleWords
import Submission.MomentInterpolation

/-! Each long even mass is dominated by injective cyclic words, unless every
shorter path multiplicity has a small second moment. -/
namespace Erdos571.Theta

open SimpleGraph Finset


variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- Union bound over all pairs of positions where a noninjective cyclic word
could repeat a vertex. -/
lemma card_noninj_le_mass {s D : ℕ} [NeZero (2*s)] (d₀ : ∀ u, 0 < G.degree u)
    (d₁ : ∀ u, G.degree u ≤ D) :
    Fintype.card {w : CycleWord G (2*s) // ¬Function.Injective w.val} ≤
      (2*s)^2 * D * mass (G.adjMatrix ℕ) (s-1) := by
  classical
  let I := Fin (2*s)
  let C (ij : I × I) := {w : CycleWord G (2*s) // ij.1 ≠ ij.2 ∧ w.val ij.1 = w.val ij.2}
  let h (w : {w : CycleWord G (2*s) // ¬Function.Injective w.val}) :=
    Function.not_injective_iff.mp w.property
  let f : {w : CycleWord G (2*s) // ¬Function.Injective w.val} → Σ ij, C ij := fun w =>
    ⟨((h w).choose, (h w).choose_spec.choose), w.val,
      (h w).choose_spec.choose_spec.2, (h w).choose_spec.choose_spec.1⟩
  have hi : Function.Injective f := fun a b e => Subtype.ext <| congrArg (fun y : Σ ij, C ij => y.2.val) e
  have hh := Fintype.card_le_of_injective f hi
  rw [Fintype.card_sigma] at hh
  have h' : ∀ ij : I × I, Fintype.card (C ij) ≤ D * mass (G.adjMatrix ℕ) (s-1) := by
    intro ij
    by_cases hij : ij.1 = ij.2
    · have : IsEmpty (C ij) := ⟨fun w => w.prop.1 hij⟩
      simp
    · exact (Fintype.card_subtype_mono (fun w : CycleWord G (2*s) => ij.1 ≠ ij.2 ∧ w.val ij.1 = w.val ij.2)
        (fun w => w.val ij.1 = w.val ij.2) fun _ h => h.2).trans
          (card_collision_le_mass G d₀ d₁ ij.1 ij.2 hij)
  apply hh.trans
  simpa [I, pow_two, Nat.mul_assoc] using
    sum_le_card_nsmul univ (fun ij : I × I => Fintype.card (C ij))
      (D * mass (G.adjMatrix ℕ) (s-1)) (fun ij _ => h' ij)

lemma path_second_eq_mass (j : ℕ) :
    ∑ u, ∑ v, Fintype.card (PathWord G j u v)^2 = mass (G.adjMatrix ℕ) j := by
  simp [mass, moment_eq_squares _ G.isSymm_adjMatrix, card_pathWord]

open Classical in
/-- If non-injective based words make up at least a `1/B` fraction of all
length `2*s` words, then *every* path length up to `s` has controlled second moment. -/
lemma second_cap_of_many_noninj [Nonempty V] {s B D : ℕ} [NeZero (2*s)]
    (d₀ : ∀ u, 0 < G.degree u) (d₁ : ∀ u, G.degree u ≤ D)
    (hB : Fintype.card (CycleWord G (2*s)) ≤
      B * Fintype.card {w : CycleWord G (2*s) // ¬Function.Injective w.val}) :
    ∀ j ≤ s, ∑ u, ∑ v, Fintype.card (PathWord G j u v)^2 ≤
      Fintype.card V * (B*(2*s)^2*D)^j := by
  classical
  let A := G.adjMatrix ℕ
  have hA : A.IsSymm := G.isSymm_adjMatrix
  have hp (u : V) : 0 < moment A u 1 := by
    simpa only [A, moment, mul_one, pow_two, G.adjMatrix_mul_self_apply_self, Nat.cast_id] using d₀ u
  have ht : mass A s ≤ (B*(2*s)^2*D) * mass A (s-1) := by
    apply le_trans _ (le_of_eq (show B*((2*s)^2*D*mass A (s-1)) = _ by ring))
    rw [show mass A s = Fintype.card (CycleWord G (2*s)) from (card_cycleWord G (2*s)).symm]
    exact hB.trans (Nat.mul_le_mul_left _ (card_noninj_le_mass G d₀ d₁))
  have hs : 0 < s := Nat.pos_of_mul_pos_left (NeZero.pos (2*s))
  have he : s-1+1=s := by omega
  have hor := moment_cap (mass A) (mass_pos A hp) (mass_convex A hA)
    (k := s-1) (L := B*(2*s)^2*D) (by rwa [he])
  rw [he, mass_zero] at hor
  intro j hj
  rw [path_second_eq_mass]
  exact mass_endpoint_cap A hA hp hor j hj

open Classical in
/-- Unconditional dichotomy for the sparse/dense cycle argument. -/
lemma few_noninj_or_second_cap [Nonempty V] {s D : ℕ} [NeZero (2*s)] (B : ℕ)
    (d₀ : ∀ u, 0 < G.degree u) (d₁ : ∀ u, G.degree u ≤ D) :
    B * Fintype.card {w : CycleWord G (2*s) // ¬Function.Injective w.val} <
      Fintype.card (CycleWord G (2*s)) ∨
    ∀ j ≤ s, ∑ u, ∑ v, Fintype.card (PathWord G j u v)^2 ≤
      Fintype.card V * (B*(2*s)^2*D)^j := by
  exact (lt_or_ge _ _).imp_right (second_cap_of_many_noninj G d₀ d₁)

end Erdos571.Theta
