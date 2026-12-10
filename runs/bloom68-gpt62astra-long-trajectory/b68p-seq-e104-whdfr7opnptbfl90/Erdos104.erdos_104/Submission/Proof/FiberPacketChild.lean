import Submission.Proof.FiberPacketCatalog
import Submission.Proof.FiberPacketCore

/-! # Physical fixed-role fiber and dense-child counting endpoints

`Template.fixed_role_count` counts *entire labeled placements* (pins and
sites). `dense_child_catalog` also applies with just a width and a mark
lower bound, but then counts readings on a **restriction**, not on dangling
labels. `disjoint_child_count` needs only site disjointness across children.
None of these prices involve an ambient parent template. -/
namespace Audit104.FiberPacket
noncomputable section
open Finset
open scoped Classical

/-- Per-width minimum degree available after the dense-child pruning. -/
def childDensity (b : ℝ) (B : ℕ) := b/(6*B)/B

/-- At width at most `B*t` per role and at least `b*t²` marks, at least
`(b/2)*t²` different actual sites of *each* child occur in one finite plane
catalog. A child may have extra labels, even freely moving components. -/
theorem dense_child_catalog {B t : ℕ} (hB : 0 < B) {b : ℝ} (hb : 0 < b)
    (large : cutoff (childDensity b B) ≤ t) (c : Role) (L : Finset ℂ) (hL : L.card ≤ t) :
    ∃ Z : Finset ℂ, Z.card ≤ catalogPrice (B*t) t ∧
      ∀ {V : Role → Type} {E : Type} [∀ r, Fintype (V r)] [Fintype E] (T : Template V E),
        Template.Width (V := V) (B*t) → b*(t:ℝ)^2 ≤ Fintype.card E → ∀ w ∈ T.overList c L,
          (b/2)*(t:ℝ)^2 ≤ ((univ.image (site w)) ∩ Z).card := by
  have bp : (0:ℝ) < B := by exact_mod_cast hB
  have dp : 0 < childDensity b B := by unfold childDensity; positivity
  have eq : childDensity b B * (B*t:ℕ) = (b/(6*B))*t := by unfold childDensity; push_cast; field_simp
  obtain ⟨Z,cap,all⟩ := point_catalog dp (large.trans (Nat.le_mul_of_pos_left _ hB)) c L hL
  refine ⟨Z,cap,?_⟩; intro V E _ _ T width mass w hw
  obtain ⟨S,hs,lower⟩ := T.dense_core hB hb.le width mass
  have deg : (T.restrict S).MinOff c (childDensity b B*(B*t:ℕ)) := fun r _ v ↦ eq.symm ▸ lower r v
  have ok : T.restrictFrame S w ∈ (T.restrict S).overList c L := ⟨T.restrict_proper S hw.1,fun u ↦ hw.2 u.val⟩
  have incl : S.image (site w) ⊆ (univ.image (site w)) ∩ Z := by
    intro z hz; obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ e),all _ (T.restrict_width _ width) deg _ ok (siteLabel (⟨e,he⟩ : S))⟩
  have bound := card_le_card incl; rw [card_image_of_injective _ hw.1.sites] at bound
  exact hs.trans (Nat.cast_le.mpr bound)

/-- Family version. Children can have different templates, sizes and label
types. Only their sites must be disjoint; vertices and role assignments may
be shared. `t` can be held fixed as the parent size tends to infinity. -/
theorem disjoint_child_count {B t : ℕ} (hB : 0 < B) {b : ℝ} (hb : 0 < b)
    (large : cutoff (childDensity b B) ≤ t) (c : Role) (L : Finset ℂ) (hL : L.card ≤ t)
    {I : Type*} (family : Finset I) {V : I → Role → Type} {E : I → Type}
    [∀ i r, Fintype (V i r)] [∀ i, Fintype (E i)] (T : ∀ i, Template (V i) (E i))
    (w : ∀ i, Frame (V i) (E i)) (width : ∀ i ∈ family, Template.Width (V := V i) (B*t))
    (mass : ∀ i ∈ family, b*(t:ℝ)^2 ≤ Fintype.card (E i)) (ok : ∀ i ∈ family, w i ∈ (T i).overList c L)
    (disj : (family : Set I).PairwiseDisjoint fun i ↦ univ.image (site (w i))) :
    (family.card:ℝ)*((b/2)*(t:ℝ)^2) ≤ catalogPrice (B*t) t := by
  obtain ⟨Z,cap,all⟩ := dense_child_catalog hB hb large c L hL
  let hits (i : I) := (univ.image (site (w i))) ∩ Z
  have lower := family.card_nsmul_le_sum (fun i ↦ ((hits i).card : ℝ)) ((b/2)*(t:ℝ)^2)
    (fun i hi ↦ all _ (width i hi) (mass i hi) _ (ok i hi))
  have hd : (family : Set I).PairwiseDisjoint hits := disj.mono (fun i ↦ inter_subset_left)
  have sub : family.biUnion hits ⊆ Z := by
    intro x hx; obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx; exact (mem_inter.mp hi).2
  rw [nsmul_eq_mul,← Nat.cast_sum,← card_biUnion hd] at lower
  exact lower.trans (Nat.cast_le.mpr ((card_le_card sub).trans cap))

end
end Audit104.FiberPacket
