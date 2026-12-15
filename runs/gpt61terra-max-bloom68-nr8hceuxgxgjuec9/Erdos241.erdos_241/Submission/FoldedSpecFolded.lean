import Submission.FoldedBridge
import Submission.FoldedFolded

/-! Connect the checked folded-tail inequality to the exact `f` in Spec.lean.
No admitted conjecture or disproof is used, and the asymptotic tail bound is
not asserted here. -/

open Finset
namespace IndependentUpperSpecFolded

open IndependentUpperBridge IndependentUpperFolded IndependentUpperTail

def intImage (A : Finset ℕ) : Finset ℤ := A.image (fun n : ℕ => (n : ℤ))

theorem intImage_card (A : Finset ℕ) : (intImage A).card = A.card :=
  Finset.card_image_of_injective A (Nat.cast_injective : Function.Injective (fun n : ℕ => (n : ℤ)))

/-- Exact finite inequality for the specification's natural-number B₃ condition. -/
theorem nat_folded_tail_cubic {A : Finset ℕ} {N : ℕ} [NeZero N]
    (hA : IsNatB3 A) (hbox : A ⊆ Icc 1 N) (hne : A.Nonempty) :
    (A.card : ℝ)^3 ≤ (N : ℝ) +
      tail (nu (intImage A) N) (exceptional (intImage A) N) (A.card : ℝ)/(A.card : ℝ) +
      10*(A.card : ℝ)^2 - 8*(A.card : ℝ) + 3 := by
  have hi : IndependentUpperMatching.IsB3 (intImage A) := nat_b3_to_int A hA
  have hb : ∀ a ∈ intImage A, 1 ≤ a ∧ a ≤ (N : ℤ) := by
    intro a ha
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp ha
    have hn' := Finset.mem_Icc.mp (hbox hn)
    constructor
    · exact_mod_cast hn'.1
    · exact_mod_cast hn'.2
  have hne' : (intImage A).Nonempty := hne.image _
  have h := folded_tail_cubic hi hb hne'
  simpa only [intImage_card] using h

theorem singleton_b3 (a : ℕ) : IsNatB3 {a} := by
  intro m₁ m₂ hc₁ hc₂ hm₁ hm₂ _
  have h₁ : m₁ = Multiset.replicate 3 a := by
    apply Multiset.eq_replicate.mpr
    exact ⟨hc₁, by intro x hx; simpa using hm₁ x hx⟩
  have h₂ : m₂ = Multiset.replicate 3 a := by
    apply Multiset.eq_replicate.mpr
    exact ⟨hc₂, by intro x hx; simpa using hm₂ x hx⟩
  exact h₁.trans h₂.symm

noncomputable def candidates (N : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Icc 1 N).powerset.filter IsNatB3

theorem f_eq_candidates_sup (N : ℕ) : Erdos241.f N 3 = (candidates N).sup Finset.card := by
  classical
  rfl

theorem singleton_candidate (N : ℕ) [NeZero N] : ({1} : Finset ℕ) ∈ candidates N := by
  classical
  change ({1} : Finset ℕ) ∈ (Icc 1 N).powerset.filter IsNatB3
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_powerset.mpr
    intro a ha
    have ha' : a=1 := Finset.mem_singleton.mp ha
    subst a
    exact Finset.mem_Icc.mpr ⟨le_rfl, NeZero.pos N⟩
  · exact singleton_b3 1

/-- The finite maximum used in the specification is attained by a nonempty
    repetition-aware B₃ set whenever N>0. -/
theorem exists_extremizer (N : ℕ) [NeZero N] :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ IsNatB3 A ∧ A.Nonempty ∧ A.card = Erdos241.f N 3 := by
  classical
  have hc : (candidates N).Nonempty := ⟨{1},singleton_candidate N⟩
  obtain ⟨A,hA,hmax⟩ := Finset.exists_mem_eq_sup (candidates N) hc Finset.card
  have h1 : 1 ≤ (candidates N).sup Finset.card := by
    have h := Finset.le_sup (f := Finset.card) (singleton_candidate N)
    simpa using h
  have hpos : 0 < A.card := by omega
  change A ∈ (Icc 1 N).powerset.filter IsNatB3 at hA
  have hm := Finset.mem_filter.mp hA
  refine ⟨A,Finset.mem_powerset.mp hm.1,hm.2,Finset.card_pos.mp hpos,?_⟩
  rw [f_eq_candidates_sup N]
  exact hmax.symm

/-- The exact extremal function admits the folded-tail reduction, with the
    tail evaluated at an actual maximizing set. -/
theorem f_folded_tail_cubic (N : ℕ) [NeZero N] :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ IsNatB3 A ∧ A.Nonempty ∧
      A.card = Erdos241.f N 3 ∧
      (Erdos241.f N 3 : ℝ)^3 ≤ (N : ℝ) +
        tail (nu (intImage A) N) (exceptional (intImage A) N) (Erdos241.f N 3 : ℝ)/
          (Erdos241.f N 3 : ℝ) +
        10*(Erdos241.f N 3 : ℝ)^2 - 8*(Erdos241.f N 3 : ℝ) + 3 := by
  obtain ⟨A,hbox,hA,hne,hmax⟩ := exists_extremizer N
  refine ⟨A,hbox,hA,hne,hmax,?_⟩
  have h := nat_folded_tail_cubic hA hbox hne
  simpa only [hmax] using h

#print axioms nat_folded_tail_cubic
#print axioms exists_extremizer
#print axioms f_folded_tail_cubic
end IndependentUpperSpecFolded
