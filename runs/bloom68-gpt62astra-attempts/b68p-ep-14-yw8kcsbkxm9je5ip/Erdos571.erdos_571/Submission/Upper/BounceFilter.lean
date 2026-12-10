import Submission.Upper.BounceLight

/-! # Charges before and during thinning

One charge for each position of a rich proper slice; one charge per eligible
ordered endpair. The latter counts witnesses in the *whole host*, not just
among survivors of the slice filter.
-/

namespace Erdos571.Local.Bounce
open Finset SimpleGraph Batch

variable {V : Type} [Fintype V] {G : SimpleGraph V} {j k s : ℕ}

@[simp] theorem mem_raw {p : Segment G j} : p ∈ rawRichPaths G j s ↔ RichEnds G j s (p.get 0) (p.get j) := by
  classical simp [rawRichPaths]

@[simp] theorem mem_support {p : Segment G j} : p ∈ supportPaths G j k s ↔ RichEnds G k s (p.get 0) (p.get j) := by
  classical simp [supportPaths]

open Classical in
/-- If every earlier estimate is requested at reciprocal tolerance
`B * (j+1)^2`, the union of all the deletions costs at most `1/B`. -/
theorem proper_loss [DecidableRel G.Adj] {D B : ℕ} (hB : 0 < B) (deg : ∀ v, G.degree v ≤ D)
    (U : Finset (Segment G j)) (cut : ℕ → ℕ)
    (small : ∀ d, 2 ≤ d → d < j →
      (B*(j+1)^2) * (rawRichPaths G d (cut d)).card ≤ Fintype.card V * D^d) :
    B * (U.filter fun p ↦ ¬LightTo cut (j-1) p).card ≤ Fintype.card V * D^j := by
  classical
  let K := range (j+1) ×ˢ range (j+1)
  let bad (z : ℕ × ℕ) := U.filter fun p ↦ 2 ≤ z.2 ∧ z.2 < j ∧ z.1+z.2 ≤ j ∧
    RichEnds G z.2 (cut z.2) (p.get z.1) (p.get (z.1+z.2))
  have cov : (U.filter fun p ↦ ¬LightTo cut (j-1) p) ⊆ K.biUnion bad := by
    intro p hp
    obtain ⟨hu,hit⟩ := mem_filter.mp hp
    simp only [LightTo,not_forall,exists_prop,not_not] at hit
    obtain ⟨a,d,h2,hd,ha,he⟩ := hit
    exact mem_biUnion.mpr ⟨(a,d),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
      mem_filter.mpr ⟨hu,h2,by omega,ha,he⟩⟩
  let M := Fintype.card V * D^j
  let c := B*(j+1)^2
  have hc : 0 < c := by dsimp [c]; positivity
  have per (z : ℕ × ℕ) : (bad z).card ≤ M / c := by
    rcases z with ⟨a,d⟩
    by_cases hv : 2 ≤ d ∧ d < j ∧ a+d ≤ j
    · let f (p : Segment G j) := p.slice a d hv.2.2
      have cnt : (bad (a,d)).card ≤ D^(j-d) * (rawRichPaths G d (cut d)).card := by
        apply card_le_mul_card_image_of_maps_to (f := f)
        · intro p hp
          apply mem_raw.mpr
          simpa [f] using (mem_filter.mp hp).2.2.2.2
        · intro q _
          exact slice_fiber_le deg _ _ hv.2.2 fun p hp ↦ (mem_filter.mp hp).2
      apply (Nat.le_div_iff_mul_le hc).mpr
      calc
        _ ≤ (D^(j-d) * (rawRichPaths G d (cut d)).card)*c := Nat.mul_le_mul_right _ cnt
        _ = (c*(rawRichPaths G d (cut d)).card)*D^(j-d) := by ring
        _ ≤ (Fintype.card V*D^d)*D^(j-d) := Nat.mul_le_mul_right _ (small d hv.1 hv.2.1)
        _ = M := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le hv.2.1.le]
    · have h : bad (a,d) = ∅ := filter_eq_empty_iff.mpr (fun p _ he ↦ hv ⟨he.1,he.2.1,he.2.2.1⟩)
      simp [h]
  have loss := (card_le_card cov).trans (card_biUnion_le_card_mul _ _ _ (fun z _ ↦ per z))
  have hk : K.card = (j+1)^2 := by simp [K,pow_two]
  rw [hk] at loss
  exact (Nat.mul_le_mul_left B loss).trans (by
    rw [← mul_assoc,mul_comm (B*(j+1)^2)]; exact Nat.div_mul_le_self M c)

open Classical in
/-- Even after arbitrary deletions, eligibility of a used pair can still be
charged to `s` distinct paths of the raw family. -/
theorem pair_charge [DecidableEq V] [DecidableRel G.Adj] {D : ℕ} (deg : ∀ v, G.degree v ≤ D) (hj : 2 ≤ j)
    (U : Finset (Segment G j)) (sub : U ⊆ rawRichPaths G j s) :
    s * (U.image ends).card ≤ Fintype.card V * D^j := by
  classical
  let R := rawRichPaths G j s
  have h : s * (R.image ends).card ≤ R.card := by
    apply mul_card_image_le_card
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    have rich := mem_raw.mp hp
    obtain ⟨f,he,sep⟩ := rich
    let Z := R.filter fun q ↦ ends q = ends p
    let g (t : Fin s) : Z := ⟨f t,mem_filter.mpr ⟨mem_raw.mpr (by
      rw [(he t).1,(he t).2]; exact ⟨f,he,sep⟩),Prod.ext (he t).1 (he t).2⟩⟩
    have inj : Function.Injective g := by
      intro u v eq
      by_contra h
      exact sep u v h 1 (by omega) (by omega) 1 (by omega) (by omega) (congrArg (fun z ↦ z.val.get 1) eq)
    simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective g inj
  exact (Nat.mul_le_mul_left _ (card_le_card (image_mono ends sub))).trans (h.trans (paths_card_le deg R))

end Erdos571.Local.Bounce
