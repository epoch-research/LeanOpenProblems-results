import Submission.Proof.SeedAmplifyExtract
import Submission.Proof.SeedAmplifyCompletion

/-! The third list is selected *after* freezing the first two actual pairs.
The two extractions can use different children and reference sets. -/
namespace SeedAmplify
noncomputable section
open Finset MesoPack
open scoped Classical

def Inside (w : Wires) (p h : ℂ) (X : Finset ℂ) := (ends w p h).1 ∈ X ∧ (ends w p h).2 ∈ X

theorem Inside.mono {w : Wires} {p h : ℂ} {X Y : Finset ℂ} (a : Inside w p h X) (s : X ⊆ Y) :
    Inside w p h Y := ⟨s a.1,s a.2⟩

def BulkGate (G : Menu) (T : Table) (X : Finset ℂ) (p : ℂ) := ∃ h ∈ star T p, ∃ i ∈ star T p,
  ∃ j ∈ star T p, Apart T.w p h i ∧ Third G T.w p h i j ∧
    Inside T.w p h X ∧ Inside T.w p i X ∧ Inside T.w p j X

theorem BulkGate.build {G : Menu} {T : Table} {X S : Finset ℂ} {p : ℂ} {l : ℕ} (b : BulkGate G T X p)
    (known : ∀ y ∈ X, Built G T S l y) : Built G T S (l+1) p := by
  obtain ⟨h,hh,i,hi,j,hj,hd,hg,A,B,C⟩ := b
  exact pay hh hi hj hd hg ⟨known _ A.1,known _ A.2⟩ ⟨known _ B.1,known _ B.2⟩ ⟨known _ C.1,known _ C.2⟩

def childCost (d a B : ℝ) := 2/(childRate d a B*(d/128))
def refCost (d a B : ℝ) := 12/(hitRate d a B*(d/128))

theorem two_extractions {G : Menu} {T : Table} {d a b B : ℝ} {k : ℕ} {F : Finset Table}
    (hd : 0 < d) (ha : 0 < a) (hB : 0 < B) (hk : 0 < k) (hn : 0 < vol T)
    (D : Dense T d) (P : T.Packs T.pins.card k a b B (d^2/128) F)
    (O : Table → Finset ℂ) (homit : ∀ U ∈ F, ((U.pins \ O U).card : ℝ) ≤ hitRate d a B*k)
    (scale : 16 ≤ hitRate d a B*k) (bad : ((T.pins \ good G T d).card : ℝ) ≤ d*vol T/32) :
    ∃ H ⊆ F, ∃ R ⊆ T.pins, ∃ E ⊆ good G T d, (H.card : ℝ) ≤ childCost d a B ∧
      (R.card : ℝ)*k ≤ refCost d a B*vol T ∧ ((T.pins \ E).card : ℝ) ≤ d*vol T/8 ∧
      ∀ p ∈ E, BulkGate G T (H.biUnion O ∪ R) p := by
  let V := good G T d
  have hV : V ⊆ T.pins := filter_subset ..
  let δ := d/128
  have δpos : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨H,hH,R,hR,A,hA,hc,rc,miss,cert⟩ := extract hd ha hB hk hn δpos D P O homit V hV
    (star T) (fun _ _ => Subset.rfl) (fun p hp => by linarith only [D p (hV hp),mul_pos hd hn]) 2 (by norm_num; exact scale)
  let X := H.biUnion O ∪ R
  have first (p : ℂ) (hp : p ∈ A) : ∃ h i, h ∈ star T p ∧ i ∈ star T p ∧ Apart T.w p h i ∧
      Inside T.w p h X ∧ Inside T.w p i X := by
    obtain ⟨J,m⟩ := cert p hp; obtain ⟨h,i,hne,eq⟩ := card_eq_two.mp m.count
    have ih : h ∈ J := by simp [eq]
    have ii : i ∈ J := by simp [eq]
    have paid (j : ℂ) (hj : j ∈ J) : Inside T.w p j X :=
      ⟨mem_union_left _ (mem_filter.mp (m.sub hj)).2,mem_union_right _ (m.paid j hj)⟩
    exact ⟨h,i,(mem_filter.mp (m.sub ih)).1,(mem_filter.mp (m.sub ii)).1,m.apart ih ii hne,paid h ih,paid i ii⟩
  choose! h i abc using first
  let L := fun p => (star T p).filter (Third G T.w p (h p) (i p))
  have off (p : ℂ) (hp : p ∈ A) : d*vol T/2 ≤ ((L p).card : ℝ) := by
    obtain ⟨hh,hi,hd',_⟩ := abc p hp
    have ready := (mem_filter.mp (hA hp)).2 (h p) hh (i p) hi hd'
    have eq := card_filter_add_card_filter_not (s := star T p) (Third G T.w p (h p) (i p))
    have eq' : ((L p).card : ℝ) + ((star T p).filter (fun j => ¬Third G T.w p (h p) (i p) j)).card = (star T p).card := by exact_mod_cast eq
    linarith only [ready,D p (hV (hA hp)),eq',mul_pos hd hn]
  obtain ⟨H',hH',R',hR',E,hE,hc',rc',miss',cert'⟩ := extract hd ha hB hk hn δpos D P O homit A (hA.trans hV)
    L (fun _ _ => filter_subset ..) off 1 (by norm_num; linarith only [scale])
  refine ⟨H ∪ H',union_subset hH hH',R ∪ R',union_subset hR hR',E,hE.trans hA,?_,?_,?_,?_⟩
  · have z : ((H ∪ H').card : ℝ) ≤ H.card + (H'.card : ℝ) := by exact_mod_cast card_union_le H H'
    dsimp only [childCost]; change _ ≤ 2/(childRate d a B*δ)
    simp only [div_eq_mul_inv] at hc hc' ⊢
    linarith only [z,hc,hc']
  · have z : ((R ∪ R').card : ℝ) ≤ R.card + (R'.card : ℝ) := by exact_mod_cast card_union_le R R'
    dsimp only [refCost]; change _ ≤ 12/(hitRate d a B*δ)*vol T
    push_cast at rc rc'; simp only [div_eq_mul_inv] at rc rc' ⊢; linarith only [mul_le_mul_of_nonneg_right z (Nat.cast_nonneg k),rc,rc']
  · have eq1 : ((T.pins \ V).card : ℝ) + V.card = vol T := by exact_mod_cast card_sdiff_add_card_eq_card hV
    have eq2 : ((T.pins \ E).card : ℝ) + E.card = vol T := by exact_mod_cast card_sdiff_add_card_eq_card (hE.trans (hA.trans hV))
    change ((T.pins \ V).card : ℝ) ≤ _ at bad
    dsimp only [δ] at miss miss'; push_cast at miss miss'
    linarith only [eq1,eq2,miss,miss',bad,mul_pos hd hn]
  · intro p hp; obtain ⟨J,m⟩ := cert' p hp
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < J.card by rw [m.count]; decide)
    obtain ⟨hjL,hjX⟩ := mem_filter.mp (m.sub hj); obtain ⟨hz,hg⟩ := mem_filter.mp hjL
    obtain ⟨hh,hi,hd',A',B'⟩ := abc p (hE hp)
    have incl : X ⊆ (H ∪ H').biUnion O ∪ (R ∪ R') := union_subset_union
      (biUnion_subset_biUnion_of_subset_left O subset_union_left) subset_union_left
    refine ⟨h p,hh,i p,hi,j,hz,hd',hg,A'.mono incl,B'.mono incl,?_,mem_union_right _ (mem_union_right _ (m.paid j hj))⟩
    exact mem_union_left _ ((biUnion_subset_biUnion_of_subset_left O subset_union_right) hjX)

/-- Price a bounded number of children's genuine seeds, not their full pin
lists. Unfold child certificates in parallel; two parent rounds suffice. -/
theorem parent_step {G : Menu} {T : Table} {d a b B : ℝ} {k l : ℕ} {F : Finset Table} {s : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hB : 0 < B) (hk : 0 < k) (hn : 0 < vol T)
    (D : Dense T d) (P : T.Packs T.pins.card k a b B (d^2/128) F)
    (O : Table → Finset ℂ) (homit : ∀ U ∈ F, ((U.pins \ O U).card : ℝ) ≤ hitRate d a B*k)
    (scale : 16 ≤ hitRate d a B*k) (denseScale : 16 ≤ d*vol T)
    (bad : ((T.pins \ good G T d).card : ℝ) ≤ d*vol T/32) (hs : 0 ≤ s)
    (child : ∀ U ∈ F, ∃ S ⊆ U.pins, (S.card : ℝ) ≤ s ∧ ∀ p ∈ O U, Built G U S l p) :
    ∃ S ⊆ T.pins, (S.card : ℝ) ≤ childCost d a B*s + refCost d a B*vol T/k ∧
      ∀ p ∈ good G T d, Built G T S (l+2) p := by
  obtain ⟨H,hH,R,hR,E,_hE,hc,rc,miss,bulk⟩ := two_extractions hd ha hB hk hn D P O homit scale bad
  choose! A hA size built using child
  let S := H.biUnion A ∪ R
  have sub (U : Table) (hU : U ∈ H) : Sub U T := ⟨P.pins_subset U (hH hU),P.sites_subset U (hH hU),P.inherited U (hH hU)⟩
  refine ⟨S,union_subset (biUnion_subset.mpr fun U hU => (hA U (hH hU)).trans (sub U hU).pins) hR,?_,?_⟩
  · have sum := H.sum_le_card_nsmul _ _ (fun U hU => size U (hH hU)); rw [nsmul_eq_mul] at sum
    have z : ((H.biUnion A).card : ℝ) ≤ ∑ U ∈ H, ((A U).card : ℝ) := by exact_mod_cast card_biUnion_le (s := H) (t := A)
    have cost : (S.card : ℝ) ≤ (H.biUnion A).card + (R.card : ℝ) := by exact_mod_cast card_union_le (H.biUnion A) R
    exact cost.trans (add_le_add ((z.trans sum).trans (mul_le_mul_of_nonneg_right hc hs)) ((le_div_iff₀ (Nat.cast_pos.mpr hk)).mpr rc))
  · apply complete D denseScale miss
    intro y hy; apply (bulk y hy).build
    intro x hx; rcases mem_union.mp hx with ha | hr
    · obtain ⟨U,hU,hx⟩ := mem_biUnion.mp ha
      exact (built U (hH hU) x hx).lift (sub U hU) ((subset_biUnion_of_mem A hU).trans subset_union_left)
    · exact .seed (mem_union_right _ hr)

end
end SeedAmplify
