import Submission.BinomialUpperGeometry

/-!
# The classical binomial Erdős–Szekeres upper bound

This is the cup–cap bound `choose (2*n-4) (n-2) + 1`, not the conjectural
`2^(n-2) + 1` formula. No declaration from `Submission.Spec` is imported.
-/

open EuclideanGeometry GeometryCertificate

namespace BinomialUpper

/-- A homogeneous list of distinct actual points gives the required polygon. -/
theorem hasConvexNGon_of_monochromatic_list {α : Type*} [LinearOrder α]
    {n : ℕ} (hn : 3 ≤ n) (p : α → ℝ²) (hp : Function.Injective p)
    (P : Set ℝ²) (l : List α) (hl : l.length = n) (ho : l.Pairwise (· < ·))
    (hmem : ∀ a ∈ l, p a ∈ P)
    (ht : l.Triplewise (fun a b c => 0 < det (p a) (p b) (p c)) ∨
      l.Triplewise (fun a b c => det (p a) (p b) (p c) < 0)) :
    HasConvexNGon n P := by
  classical
  let q : Fin l.length → ℝ² := fun i => p (l.get i)
  have hg : StrictMono l.get := List.pairwise_iff_get.mp ho
  have hq : Function.Injective q := hp.comp hg.injective
  have hc : ConvexIndep (Set.range q) := by
    rcases ht with ht | ht
    · apply UpperBound.convexIndep_of_det_pos (by omega) q
      intro i j k hij hjk
      exact List.triplewise_iff_getElem.mp ht i.val j.val k.val hij hjk k.isLt
    · apply UpperBound.convexIndep_of_det_neg (by omega) q
      intro i j k hij hjk
      exact List.triplewise_iff_getElem.mp ht i.val j.val k.val hij hjk k.isLt
  refine ⟨Finset.univ.image q, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hq, Finset.card_univ, Fintype.card_fin, hl]
  · intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact hmem _ (l.get_mem i)
  · simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hc

/-- The classical cup–cap binomial upper bound, for arbitrary finite planar
point sets in general position, with a cardinal inequality hypothesis. -/
theorem classical_ES_binomial_upper {n : ℕ} (hn : 3 ≤ n) (pts : Finset ℝ²)
    (hc : Nat.choose (2 * n - 4) (n - 2) + 1 ≤ pts.card)
    (hgp : NonTrilinear (pts : Set ℝ²)) :
    HasConvexNGon n (pts : Set ℝ²) := by
  classical
  obtain ⟨t, ht⟩ := exists_injective_shearX pts
  let f : pts → ℝ := fun a => shearX t a.val
  have hf : Function.Injective f := by
    intro a b he
    exact Subtype.ext (ht a.property b.property he)
  let : LinearOrder pts := LinearOrder.lift' f hf
  let p : pts → ℝ² := Subtype.val
  let C : Config pts := ⟨fun a b c => 0 < det (p a) (p b) (p c)⟩
  have hordered (a b : pts) (hab : a < b) : shearX t (p a) < shearX t (p b) := hab
  have hdet (a b c : pts) (hab : a < b) (hbc : b < c) :
      det (p a) (p b) (p c) ≠ 0 :=
    UpperBound.det_ne_zero_of_nonTrilinear hgp a.property b.property c.property
      (Subtype.val_injective.ne hab.ne) (Subtype.val_injective.ne hbc.ne)
      (Subtype.val_injective.ne (hab.trans hbc).ne)
  have hbound : Nat.choose ((n - 2) + (n - 2)) (n - 2) <
      (Finset.univ : Finset pts).card := by
    have he : (n - 2) + (n - 2) = 2 * n - 4 := by omega
    simpa only [he, Finset.card_univ, Fintype.card_coe] using
      (Nat.lt_of_succ_le hc)
  have h := C.cap_cup (n - 2) (n - 2) Finset.univ hbound
  have hn₂ : n - 2 + 2 = n := by omega
  rw [hn₂] at h
  rcases h with ⟨l, ⟨hcap, hl⟩, _⟩ | ⟨l, ⟨hcup, hl⟩, _⟩
  · have ho : l.Pairwise (· < ·) := List.isChain_iff_pairwise.mp hcap.1
    have hos : l.Pairwise (fun a b => shearX t (p a) < shearX t (p b)) :=
      ho.imp (fun {a b} h => hordered a b h)
    have hneg : Chain3' (fun a b c => 0 < (-1 : ℝ) * det (p a) (p b) (p c)) l := by
      apply chain3'_ordered_imp (r := (· < ·)) (R := C.Cap3) (ho := ho) (h := hcap.2)
      intro a b c hab hbc hno
      have hd := hdet a b c hab hbc
      change ¬ 0 < det (p a) (p b) (p c) at hno
      have hh : det (p a) (p b) (p c) < 0 := lt_of_le_of_ne (le_of_not_gt hno) hd
      linarith
    have hglobal := signed_chain_triplewise p t (-1) hos hneg
    apply hasConvexNGon_of_monochromatic_list hn p Subtype.val_injective
      (pts : Set ℝ²) l hl ho (fun a _ => a.property)
    right
    exact hglobal.imp (fun hh => by linarith)
  · have ho : l.Pairwise (· < ·) := List.isChain_iff_pairwise.mp hcup.1
    have hos : l.Pairwise (fun a b => shearX t (p a) < shearX t (p b)) :=
      ho.imp (fun {a b} h => hordered a b h)
    have hpos : Chain3' (fun a b c => 0 < (1 : ℝ) * det (p a) (p b) (p c)) l := by
      simpa only [one_mul] using hcup.2
    have hglobal := signed_chain_triplewise p t 1 hos hpos
    apply hasConvexNGon_of_monochromatic_list hn p Subtype.val_injective
      (pts : Set ℝ²) l hl ho (fun a _ => a.property)
    left
    simpa only [one_mul] using hglobal

/-- The same result in fully quantified form. -/
theorem classical_ES_binomial_upper_all : ∀ n ≥ 3, ∀ pts : Finset ℝ²,
    Nat.choose (2 * n - 4) (n - 2) + 1 ≤ pts.card →
    NonTrilinear (pts : Set ℝ²) → HasConvexNGon n (pts : Set ℝ²) := by
  intro n hn pts hc hgp
  exact classical_ES_binomial_upper hn pts hc hgp

/-- A corresponding bound on the natural infimum, without importing the Spec. -/
theorem classical_ES_binomial_sInf_le {n : ℕ} (hn : 3 ≤ n) :
    sInf {N : ℕ | ∀ pts : Finset ℝ², pts.card = N →
      NonTrilinear (pts : Set ℝ²) → HasConvexNGon n (pts : Set ℝ²)} ≤
    Nat.choose (2 * n - 4) (n - 2) + 1 := by
  apply Nat.sInf_le
  intro pts hc hgp
  exact classical_ES_binomial_upper hn pts (by omega) hgp

end BinomialUpper
