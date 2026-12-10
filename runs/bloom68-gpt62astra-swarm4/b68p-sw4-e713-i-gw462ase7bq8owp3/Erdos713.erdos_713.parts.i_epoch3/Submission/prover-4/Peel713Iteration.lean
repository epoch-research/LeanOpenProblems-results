import Submission.Peel713Books
import Submission.Peel713Pairs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Finite active-book peeling
`peel_from` uses strict descent of the remaining finset. Each invocation of the
wedge hypothesis concerns ONE packing in the SAME trimmed graph `H`. Its cost
is amortised over the disjoint centres of that invocation. -/
namespace Erdos713.Peel
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

/-- Fixed-order, fixed-parameter embedding-lemma interface. `q` is the degree
scale (for the application `|V|=5q²`); the error uses ordered distinct ends. -/
def WAt (H : SimpleGraph V) (q a r : ℝ) : Prop :=
  ∀ (P : Finset (Book V)), IsPacking H P → ∀ U : Finset V,
  (∀ x ∈ U, a*q ≤ spineCount P x) → (repeatMass H U : ℝ) ≤ r*(Fintype.card V : ℝ)^2

/-- A whole-book packing with at least `a*q*n` books has many active
centres. The set lives in `S` but the degree cap is in `H`. -/
theorem large_stage {H : SimpleGraph V} {q a D : ℝ} (hq : 0 < q) (ha : 0 < a)
    (_hD : 0 < D) (hd : ∀ x, (H.degree x : ℝ) ≤ D*q)
    {S : Finset V} {P : Finset (Book V)} (hp : IsPacking (keep H S) P)
    (hlarge : a*q*(Fintype.card V : ℝ) ≤ P.card) :
    ∃ A ⊆ S, (∀ x ∈ A, a*q ≤ (spineCount P x : ℝ)) ∧ a*(Fintype.card V : ℝ) ≤ D*A.card := by
  let A := S.filter fun x => a*q ≤ (spineCount P x : ℝ)
  have hA : A ⊆ S := filter_subset _ _
  refine ⟨A,hA,fun _ h => (mem_filter.mp h).2,?_⟩
  have endsIn (b : Book V) (hb : b ∈ P) : ends b ⊆ S := by
    have e := hp.1 b hb (show arc .l .r from trivial)
    intro x hx; rcases (show x = b .l ∨ x = b .r by simpa [ends] using hx) with rfl|rfl
    exact e.2.1; exact e.2.2
  have tot : (∑ x ∈ S, (spineCount P x : ℝ)) = 2*(P.card : ℝ) := by exact_mod_cast sum_spineCount S P endsIn
  have boundA : (∑ x ∈ A, (spineCount P x : ℝ)) ≤ (A.card : ℝ)*(D*q) := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := A) (fun x _ => (show (spineCount P x : ℝ) ≤ H.degree x by exact_mod_cast spineCount_le_degree (hp.mono (keep_le ..)) x).trans (hd x))
  have boundB : (∑ x ∈ S \ A, (spineCount P x : ℝ)) ≤ ((S \ A).card : ℝ)*(a*q) := by
    apply (sum_le_sum (g := fun _ => a*q) ?_).trans_eq (by simp)
    intro x hx; exact le_of_not_ge fun hh => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hh⟩)
  have hc : (((S \ A).card : ℕ) : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ (S \ A)
  have ht := sum_sdiff (f := fun x => (spineCount P x : ℝ)) hA
  have hb := boundB.trans (mul_le_mul_of_nonneg_right hc (mul_pos ha hq).le)
  exact le_of_mul_le_mul_right (by nlinarith only [ht,tot,boundA,hb,hlarge] : a*(Fintype.card V : ℝ)*q ≤ D*A.card*q) hq

/-- Starting anywhere, stop with `Y⊆S`, a genuinely book-free spanning
subgraph on `Y`, the small terminal packing loss, and the total repeated wedge
charge. In particular this works when `Y=∅`. -/
theorem peel_from (H : SimpleGraph V) {q D a u : ℝ} (hq : 0 < q) (hD : 0 < D)
    (ha : 0 < a) (hu : 0 < u) (hn : 0 < Fintype.card V)
    (hd : ∀ x, (H.degree x : ℝ) ≤ D*q) (hW : WAt H q a (u*a/D)) (S : Finset V) :
    ∃ (Y : Finset V) (L : SimpleGraph V), Y ⊆ S ∧ L ≤ keep H Y ∧ D9Free L ∧
      twice (keep H Y) ≤ twice L + 56*a*q*(Fintype.card V : ℝ) ∧
      (repeatMass H (S \ Y) : ℝ) ≤ u*(Fintype.card V : ℝ)*(S \ Y).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨P,L,hP,hL,hfree,hcost⟩ := extract_packing (keep H S)
    by_cases hlarge : a*q*(Fintype.card V : ℝ) ≤ P.card
    · obtain ⟨A,hA,hact,hsize⟩ := large_stage hq ha hD hd hP hlarge
      have hn' : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hn
      have hpos : 0 < (A.card : ℝ) := pos_of_mul_pos_right ((mul_pos ha hn').trans_le hsize) hD.le
      have hlt : (S \ A).card < S.card := by
        have hc : 0 < A.card := by exact_mod_cast hpos
        have := card_sdiff_add_card_eq_card hA; omega
      obtain ⟨Y,L',hY,hL',hf',hc',hr'⟩ := ih (S \ A) (lt_of_le_of_ne sdiff_subset (fun h => hlt.ne (congrArg card h)))
      have dis : Disjoint A ((S \ A) \ Y) := Finset.disjoint_left.mpr fun _ h hm => (mem_sdiff.mp (mem_sdiff.mp hm).1).2 h
      have split : S \ Y = A ∪ ((S \ A) \ Y) := by
        ext x; simp only [mem_sdiff,mem_union]; specialize @hY x; specialize @hA x; simp only [mem_sdiff] at hY; tauto
      have rep : repeatMass H (S \ Y) = repeatMass H A + repeatMass H ((S \ A) \ Y) := by rw [split,repeatMass,sum_union dis]; rfl
      have cardSplit := congrArg card split; rw [card_union_of_disjoint dis] at cardSplit
      have step := hW P (hP.mono (keep_le ..)) A hact
      have ratio : a*(Fintype.card V : ℝ)/D ≤ A.card := (div_le_iff₀ hD).mpr (by linarith)
      have bound : u*a/D*(Fintype.card V : ℝ)^2 ≤ u*(Fintype.card V : ℝ)*A.card := calc
        _ = u*(Fintype.card V : ℝ)*(a*(Fintype.card V : ℝ)/D) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ratio (mul_pos hu hn').le
      refine ⟨Y,L',hY.trans sdiff_subset,hL',hf',hc',?_⟩
      rw [rep,cardSplit,Nat.cast_add,Nat.cast_add,mul_add]; exact add_le_add (step.trans bound) hr'
    · refine ⟨S,L,Subset.rfl,hL,hfree,?_,by simp [repeatMass]⟩
      have h : ((keep H S).edgeFinset.card : ℝ) ≤ L.edgeFinset.card + 28*(P.card : ℝ) := by exact_mod_cast hcost
      unfold twice; push Not at hlarge; linarith

end
end Erdos713.Peel
