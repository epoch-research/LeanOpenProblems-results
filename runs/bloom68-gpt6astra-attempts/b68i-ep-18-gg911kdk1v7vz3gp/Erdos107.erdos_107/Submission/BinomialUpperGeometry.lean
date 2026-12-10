import Submission.BinomialUpperCupCap
import Submission.LowerBoundJoin

/-!
# Generic coordinate order and consistency of local cup/cap turns

The shear is used only through its first coordinate. The polygon vertices
remain the original points, and every determinant is the original determinant.
-/

open EuclideanGeometry GeometryCertificate

namespace BinomialUpper

/-- First coordinate after a determinant-one shear. -/
def shearX (t : ℝ) (p : ℝ²) : ℝ := p 0 + t * p 1

/-- A finite configuration admits an injective generic linear coordinate. -/
theorem exists_injective_shearX (pts : Finset ℝ²) :
    ∃ t : ℝ, Set.InjOn (shearX t) (pts : Set ℝ²) := by
  classical
  obtain ⟨t, ht⟩ := LowerBound.exists_above_finset (pts.product pts)
    (fun q => (q.2 0 - q.1 0) / (q.1 1 - q.2 1))
  refine ⟨t, ?_⟩
  intro a ha b hb he
  change a 0 + t * a 1 = b 0 + t * b 1 at he
  by_cases hy : a 1 = b 1
  · apply PiLp.ext
    intro i
    fin_cases i
    · change a 0 = b 0
      rw [hy] at he
      linarith
    · exact hy
  · have hh := ht (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩)
    have heq : t = (b 0 - a 0) / (a 1 - b 1) := by
      apply (eq_div_iff (sub_ne_zero.mpr hy)).mpr
      nlinarith
    exact (ne_of_lt hh heq.symm).elim

/-- Two consecutive strict turns of the same sign force both skipped turns.
The signed version handles caps and cups uniformly. -/
theorem signed_turn_trans (t s : ℝ) {a b c d : ℝ²}
    (hab : shearX t a < shearX t b) (hbc : shearX t b < shearX t c)
    (hcd : shearX t c < shearX t d)
    (h₁ : 0 < s * det a b c) (h₂ : 0 < s * det b c d) :
    0 < s * det a b d ∧ 0 < s * det a c d := by
  have hleft : (shearX t c - shearX t b) * (s * det a b d) =
      (shearX t b - shearX t a) * (s * det b c d) +
      (shearX t d - shearX t b) * (s * det a b c) := by
    unfold shearX det
    ring
  have hright : (shearX t c - shearX t b) * (s * det a c d) =
      (shearX t c - shearX t a) * (s * det b c d) +
      (shearX t d - shearX t c) * (s * det a b c) := by
    unfold shearX det
    ring
  constructor
  · apply (mul_pos_iff_of_pos_left (sub_pos.mpr hbc)).mp
    rw [hleft]
    exact add_pos (mul_pos (sub_pos.mpr hab) h₂)
      (mul_pos (sub_pos.mpr (hbc.trans hcd)) h₁)
  · apply (mul_pos_iff_of_pos_left (sub_pos.mpr hbc)).mp
    rw [hright]
    exact add_pos (mul_pos (sub_pos.mpr (hab.trans hbc)) h₂)
      (mul_pos (sub_pos.mpr hcd) h₁)

variable {α : Type*} {R Q : α → α → α → Prop}

/-- The abstract local-to-global lemma for a transitive ternary relation. -/
theorem chain3_triplewise
    (htrans : ∀ a b c d, R a b c → R b c d → R a b d ∧ R a c d)
    {a b : α} {l : List α} (h : Chain3 R a b l) :
    (a :: b :: l).Triplewise R := by
  induction l generalizing a b with
  | nil => exact List.triplewise_pair _ _ _
  | cons c l ih =>
    obtain ⟨habc, htail⟩ := chain3_cons.mp h
    have ht := ih htail
    have hskip : Chain3 R a c l := by
      cases l with
      | nil => exact Chain3.nil
      | cons d l =>
        obtain ⟨hbcd, hrest⟩ := chain3_cons.mp htail
        exact Chain3.cons (htrans a b c d habc hbcd).2 hrest
    have hs := ih hskip
    apply List.Triplewise.cons _ ht
    apply List.pairwise_cons.mpr
    refine ⟨?_, (List.triplewise_cons.mp hs).1⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact habc
    · exact (htrans a b c d habc
        ((List.pairwise_cons.mp (List.triplewise_cons.mp ht).1).1 d hd)).1

theorem chain3'_triplewise
    (htrans : ∀ a b c d, R a b c → R b c d → R a b d ∧ R a c d)
    {l : List α} (h : Chain3' R l) : l.Triplewise R := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · exact List.Triplewise.nil
  · exact List.triplewise_singleton _ _
  · exact chain3_triplewise htrans h

/-- Enrich a local-turn chain using its increasing coordinate order. -/
theorem chain3'_ordered_imp {r : α → α → Prop}
    (himp : ∀ a b c, r a b → r b c → R a b c → Q a b c)
    {l : List α} (ho : l.Pairwise r) (h : Chain3' R l) : Chain3' Q l := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    cases l with
    | nil => trivial
    | cons b l =>
      cases l with
      | nil => exact Chain3.nil
      | cons c l =>
        obtain ⟨ha, ho⟩ := List.pairwise_cons.mp ho
        obtain ⟨habc, ht⟩ := chain3'_cons.mp h
        apply chain3'_cons.mpr
        exact ⟨himp a b c (ha b (by simp))
          ((List.pairwise_cons.mp ho).1 c (by simp)) habc, ih ho ht⟩

/-- On points sorted by the generic coordinate, local signed turns imply all
ordered triples have the same sign. -/
theorem signed_chain_triplewise (p : α → ℝ²) (t s : ℝ) {l : List α}
    (ho : l.Pairwise (fun a b => shearX t (p a) < shearX t (p b)))
    (h : Chain3' (fun a b c => 0 < s * det (p a) (p b) (p c)) l) :
    l.Triplewise (fun a b c => 0 < s * det (p a) (p b) (p c)) := by
  let T := fun a b c => shearX t (p a) < shearX t (p b) ∧
    shearX t (p b) < shearX t (p c) ∧ 0 < s * det (p a) (p b) (p c)
  have hc : Chain3' T l := chain3'_ordered_imp
    (fun _ _ _ hab hbc hsign => ⟨hab, hbc, hsign⟩) ho h
  have ht : l.Triplewise T := by
    apply chain3'_triplewise (h := hc)
    intro a b c d h₁ h₂
    obtain ⟨h₃, h₄⟩ := signed_turn_trans t s h₁.1 h₁.2.1 h₂.2.1 h₁.2.2 h₂.2.2
    exact ⟨⟨h₁.1, h₁.2.1.trans h₂.2.1, h₃⟩,
      ⟨h₁.1.trans h₁.2.1, h₂.2.1, h₄⟩⟩
  exact ht.imp (fun h => h.2.2)

end BinomialUpper
