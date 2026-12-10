import Submission.Proof.FiberPacketChild
import Submission.Proof.FiberPacketMesoTemplate

/-! # Catalog charge in the actual physical site sets of MesoPack children -/
namespace Audit104.FiberPacket.Meso
noncomputable section
open Finset
open scoped Classical

/-- One fixed physical pool of size at most `t`. The same finite catalog
captures a positive density of the nominated sites in **every** dense
numerical child over it. No membership condition on off-child labels. -/
theorem physical_catalog {B t : ℕ} (hB : 0 < B) {b : ℝ} (hb : 0 < b)
    (large : cutoff (childDensity (b/8) B) ≤ t) (c : Role) (L : Finset ℂ) (hL : L.card ≤ t) :
    ∃ Z : Finset ℂ, Z.card ≤ catalogPrice (B*t) t ∧ ∀ (U : MesoPack.Table) (S : Finset ℂ),
      S ⊆ U.sites → U.pins.card ≤ B*t → b*(t:ℝ)^2 ≤ S.card → (∀ z ∈ S, U.w z c ∈ L) →
      (b/16)*(t:ℝ)^2 ≤ (S ∩ Z).card := by
  obtain ⟨Z,cap,all⟩ := dense_child_catalog hB (div_pos hb (by norm_num)) large c L hL
  refine ⟨Z,cap,?_⟩; intro U S hs width mass fixed
  obtain ⟨R,hR,hr,linear⟩ := simple_restriction U S hs
  let T := slotted U R linear
  let w := physical U R
  have sz := Meso.width U (hR.trans hs) width
  have low : (b/8)*(t:ℝ)^2 ≤ Fintype.card R := by
    rw [Fintype.card_coe]; have h' : (S.card : ℝ) ≤ 8*R.card := by exact_mod_cast hr
    linarith only [h',mass]
  have ok : w ∈ T.overList c L := by
    refine ⟨physical_proper U (hR.trans hs) linear,?_⟩
    intro v; change v.val ∈ L; obtain ⟨z,hz,eq⟩ := mem_image.mp v.property; exact eq ▸ fixed z (hR hz)
  have hit := all T sz low w ok
  have incl : (univ.image (site w)) ∩ Z ⊆ S ∩ Z := by
    intro z hz; obtain ⟨hi,hz⟩ := mem_inter.mp hz; obtain ⟨e,_,rfl⟩ := mem_image.mp hi
    exact mem_inter.mpr ⟨hR e.property,hz⟩
  exact (by convert hit using 1; ring : (b/16)*(t:ℝ)^2 ≤ ((univ.image (site w)) ∩ Z).card).trans
    (Nat.cast_le.mpr (card_le_card incl))

/-- Count site-disjoint children, even when only a sublist of each child's
marks uses `L`. This statement takes exactly finite plane sets as input. -/
theorem physical_count {B t : ℕ} (hB : 0 < B) {b : ℝ} (hb : 0 < b)
    (large : cutoff (childDensity (b/8) B) ≤ t) (c : Role) (L : Finset ℂ) (hL : L.card ≤ t)
    {I : Type*} (F : Finset I) (U : I → MesoPack.Table) (S : I → Finset ℂ)
    (sub : ∀ i ∈ F, S i ⊆ (U i).sites) (width : ∀ i ∈ F, (U i).pins.card ≤ B*t)
    (mass : ∀ i ∈ F, b*(t:ℝ)^2 ≤ (S i).card) (fixed : ∀ i ∈ F, ∀ z ∈ S i, (U i).w z c ∈ L)
    (disj : (F : Set I).PairwiseDisjoint S) : (F.card:ℝ)*((b/16)*(t:ℝ)^2) ≤ catalogPrice (B*t) t := by
  obtain ⟨Z,cap,hit⟩ := physical_catalog hB hb large c L hL
  have lower := F.card_nsmul_le_sum (fun i ↦ (((S i) ∩ Z).card : ℝ)) ((b/16)*(t:ℝ)^2)
    (fun i hi ↦ hit _ _ (sub i hi) (width i hi) (mass i hi) (fixed i hi))
  have hd : (F : Set I).PairwiseDisjoint fun i ↦ S i ∩ Z := disj.mono (fun _ ↦ inter_subset_left)
  rw [nsmul_eq_mul,← Nat.cast_sum,← card_biUnion hd] at lower
  have incl : (F.biUnion fun i ↦ S i ∩ Z) ⊆ Z := by
    intro z hz; obtain ⟨_,_,h⟩ := mem_biUnion.mp hz; exact (mem_inter.mp h).2
  exact lower.trans (Nat.cast_le.mpr ((card_le_card incl).trans cap))

end
end Audit104.FiberPacket.Meso
