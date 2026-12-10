import Submission.Proof.MixedMinorBounded
import Submission.Proof.MixedMinorLimit

/-! # The absolute finite mixed-height comparison

`mixed_height` is for the actual, unnormalized pole degree on every finite
extension of `k(T)` with algebraically closed characteristic-zero constants.
The bound is independent of the field, block, corner, pair, and row count.
-/
namespace MixedMinor
noncomputable section
open Filter Ultra
universe u v

/-- Bundling permits a counterexample sequence to vary its field. -/
structure Sample (I : Type v) where
  K : Type u
  [field : Field K]
  [char0 : CharZero K]
  law : HeightLaw K
  P : I → Pt K
  A : Fin 4 → Pt K
  T : I → Fin 4 → K
  good : Good P A T

attribute [instance] Sample.field Sample.char0

/-- Noetherian degree estimates are not needed: if the ratio is unbounded,
the bad distance lies outside the bounded-height subfield while all the
rectangles lie inside. Works without splitting off the case `M=0`. -/
theorem fixed_bound {I : Type v} [Finite I] (r : I) (c : Fin 4) (e f : I ⊕ Fin 4) :
    ∃ C : ℕ, ∀ (S : Sample.{u} I) (M : ℕ), (∀ i j, S.law.H (rectangle S.T r c i j) ≤ M) →
      S.law.H (distSq (pin S.P S.A e) (pin S.P S.A f)) ≤ C*M := by
  classical
  by_contra! h
  choose S M hm hbad using h
  let F := fun n ↦ (S n).K
  let H := fun n ↦ (S n).law
  let P := fun n ↦ (S n).P
  let A := fun n ↦ (S n).A
  let T := fun n ↦ (S n).T
  let B := bounded H M
  have hg := lim_good P A T (fun n ↦ (S n).good)
  have hr (i j) : rectangle (fun i j ↦ val F (fun n ↦ T n i j)) r c i j ∈ Set.range (algebraMap B (Limit F)) := by
    rw [lim_rect]
    have hs : Small H M (fun n ↦ rectangle (T n) r c i j) := ⟨1,Eventually.of_forall fun n ↦ (hm n i j).trans_eq (one_mul _).symm⟩
    exact ⟨⟨_,(mem_bounded H M _).mpr hs⟩,rfl⟩
  have hp (l : I ⊕ Fin 4) : pin (fun i ↦ limPt (fun n ↦ P n i)) (fun j ↦ limPt (fun n ↦ A n j)) l =
      limPt (fun n ↦ pin (P n) (A n) l) := by cases l <;> rfl
  have ha := algebraic_distance hg r c hr e f
  rw [hp,hp,lim_dist] at ha
  obtain ⟨C,hC⟩ := small_of_algebraic H M _ ha
  obtain ⟨n,hn,hn'⟩ := (hC.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop C))).exists
  exact (not_le_of_gt (hbad n)) (hn.trans (Nat.mul_le_mul_right _ hn'))

private abbrev Labels (N : ℕ) := Σ n : Fin (N+1), Fin n.val × Fin 4 × (Fin n.val ⊕ Fin 4) × (Fin n.val ⊕ Fin 4)

/-- Finite envelope over every allowed row count, corner, and distance label. -/
theorem size_bound (N : ℕ) : ∃ C : ℕ, ∀ n, n ≤ N → ∀ (S : Sample.{u} (Fin n)) (r : Fin n) (c : Fin 4)
    (e f : Fin n ⊕ Fin 4) (M : ℕ), (∀ i j, S.law.H (rectangle S.T r c i j) ≤ M) →
      S.law.H (distSq (pin S.P S.A e) (pin S.P S.A f)) ≤ C*M := by
  classical
  choose C hC using fun l : Labels N ↦ fixed_bound.{u} l.2.1 l.2.2.1 l.2.2.2.1 l.2.2.2.2
  refine ⟨Finset.univ.sup C,fun n hn S r c e f M hm ↦ ?_⟩
  let l : Labels N := ⟨⟨n,Nat.lt_succ_of_le hn⟩,r,c,e,f⟩
  exact (hC l S M hm).trans (Nat.mul_le_mul_right M (Finset.le_sup (f:=C) (Finset.mem_univ l)))

open Audit104.Height

/-- **Absolute mixed-height rigidity minor.** The left supremum includes row-row
and column-column distances. The only nonisotropy needed is on anchor pairs.
The right supremum uses rectangles relative to any one chosen corner. -/
theorem mixed_height : ∃ C : ℕ, ∀ (k : Type v) (F : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    [Field F] [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
    (n : ℕ), n ≤ Nat.choose 98 2 → ∀ (P : Fin n → Pt F) (A : Fin 4 → Pt F) (T : Fin n → Fin 4 → F),
    Good P A T → ∀ (r : Fin n) (c : Fin 4),
    Finset.univ.sup (fun ef : (Fin n ⊕ Fin 4) × (Fin n ⊕ Fin 4) ↦ height k (distSq (pin P A ef.1) (pin P A ef.2))) ≤
    C * Finset.univ.sup (fun ij : Fin n × Fin 4 ↦ height k (rectangle T r c ij.1 ij.2)) := by
  obtain ⟨C,hC⟩ := size_bound.{u} (Nat.choose 98 2)
  refine ⟨C,?_⟩
  intro k F _ _ _ _ _ _ _ _ n hn P A T H r c
  let _ : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let S : Sample (Fin n) := { K := F, law := curveLaw k, P := P, A := A, T := T, good := H }
  apply Finset.sup_le
  intro ef _; apply hC n hn S r c ef.1 ef.2
  intro i j; exact Finset.le_sup (b := (i,j)) (f := fun ij : Fin n × Fin 4 ↦ height k (rectangle T r c ij.1 ij.2)) (Finset.mem_univ _)

end
end MixedMinor
