import Submission.Proof.Work.CoreStar31
import Submission.Proof.Work.JointCalls19

/-! .                                                                         

                                                                                 
                                                                                   
                                                                                     
-/

noncomputable section
namespace Erdos1083.CoreResidualBill16
open Module (finrank)
open Finset Submodule QuadraticMap PolarClaims5 PolarForest32 PolarJoint19

open Classical in
/-- .                                                                              
                                                                                       
                                                                                  -/
theorem pay_selected {d e f L : ℕ} {ε : ℝ} (he : e < d) (hf : f < d) (hf' : 0 < f)
    (hL : 2 ≤ L) (hε : 0 < ε) (calls : SplitGate d e f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : SplitInput RealCanon d e f L) (XX YY : Finset (Space i.A.V)),
      XX ⊆ i.X → (∀ U ∈ YY, Perp (associated i.A.Q) U U) →
      ∀ E ⊆ (splitFamily RealCanon d e f L).flags i, E ⊆ XX ×ˢ YY →
      ∀ (Ks : Finset (Space i.A.V)) (N D : ℕ), Ks.card ≤ N →
      (∀ K ∈ Ks, finrank ℝ K = f ∧ ∃ U ∈ YY, K ≤ U) → (∀ u : XX,
        let S := YY.filter fun y => (u.val,y) ∈ E ∧ ¬∃ K ∈ Ks, K ≤ y
        S.card ≤ D ∨ ∃ M : Space i.A.V, finrank ℝ M = d+1 ∧ LinearMap.BilinForm.orthogonal (associated i.A.Q) M = M ∧
          u.val ≤ M ∧ ∀ U ∈ S, U ≤ M) →
      (E.card : ℝ) ≤ ((N:ℝ)*C + (D+5*L:ℕ)) * price (d-e) (d-f) i.R ε := by
  obtain ⟨C,hC,star⟩ := CoreStar31.star_selected (e := e) hf he hL hε.le
    (fun t ht _ _ => calls.smaller (d-f) t 0 ht (by omega) (by omega) L hL ε hε)
  refine ⟨C,hC,?_⟩
  intro i XX YY hXX hYY E hE ends Ks N D hN cores row
  let B : LinearMap.BilinForm ℝ i.A.V := associated i.A.Q
  let P := price (d-e) (d-f) i.R ε
  let H : ℕ := (d-e)+(d-f)-1
  let R := i.R
  have hR : 1 ≤ R := i.R_one
  have hc (K) (hk : K ∈ Ks) : Perp B K K := by
    obtain ⟨U,hu,hKU⟩ := (cores K hk).2
    exact (perp_iff ..).mpr fun v hv w hw => (perp_iff ..).mp (hYY U hu) v (hKU hv) w (hKU hw)
  let bucket (K : Space i.A.V) := E.filter (fun z => K ≤ z.2)
  have hb (K) (hk : K ∈ Ks) : ((bucket K).card : ℝ) ≤ C*P := by
    apply star i.A.V i.A.Q K (hc K hk) i.hdim i.hpos i.hneg (cores K hk).1 i.R i.R_one i.X i.Y i.hX i.hY
    · exact (E.filter_subset _).trans hE
    · intro z hz
      obtain ⟨hm,hle⟩ := mem_filter.mp hz
      exact ⟨hle,hYY _ (mem_product.mp (ends hm)).2⟩
  have pack := SplitPacking.good_packing i.A.Q i.hdim i.hpos i.hneg hf i.R_one hL i.Y i.hY
  obtain ⟨T,hTE,hclean,hpaid⟩ := PromotionMask2.clean E hE he pack
  let S (u : Space i.A.V) := YY.filter fun y => (u,y) ∈ T ∧ ¬ ∃ K ∈ Ks, K ≤ y
  let rect (u : Space i.A.V) := {u} ×ˢ S u
  have hcard (u) (hu : u ∈ XX) : (S u).card ≤ (D+L)*R^(d-f-1) := by
    let S' := YY.filter fun y => (u,y) ∈ E ∧ ¬∃ K ∈ Ks, K ≤ y
    have hsub : S u ⊆ S' := by
      intro v hv
      obtain ⟨hy,hv,ho⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hy,hTE hv,ho⟩
    rcases row ⟨u,hu⟩ with hs | ⟨M,hd,hm,hUM,hcover⟩
    · have hsmall := (card_le_card hsub).trans hs
      exact hsmall.trans (le_trans (Nat.le_add_right D L) (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)))
    · by_cases hne : (S u).Nonempty
      · obtain ⟨v,hv⟩ := hne
        have hs : S u ⊆ inside i.Y M := by
          intro v hv
          refine mem_inside.mpr ⟨(mem_flags.mp (hE (hTE (mem_filter.mp hv).2.1))).2.1,hcover v (hsub hv)⟩
        have hsmall : ¬ Rich i.Y (d-f) R L M := fun hyp => hclean (u,v) (mem_filter.mp hv).2.1
          ⟨M,⟨hd,le_of_eq hm.symm⟩,hUM,hcover v (hsub hv),hyp⟩
        exact (card_le_card hs).trans ((le_of_not_gt hsmall).trans (Nat.mul_le_mul_right _ (Nat.le_add_left L D)))
      · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  have cover : T ⊆ Ks.biUnion bucket ∪ XX.biUnion rect := by
    intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp (ends (hTE hz))
    by_cases hc : ∃ K ∈ Ks, K ≤ z.2
    · obtain ⟨K,hK,hv⟩ := hc
      exact mem_union_left _ (mem_biUnion.mpr ⟨K,hK,mem_filter.mpr ⟨hTE hz,hv⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨z.1,hx,mem_product.mpr ⟨mem_singleton_self _,mem_filter.mpr ⟨hy,hz,hc⟩⟩⟩)
  have hrect : ∑ u ∈ XX, (rect u).card ≤ (D+L)*R^H := by
    have hex : H = (d-e)+(d-f-1) := by dsimp only [H]; omega
    calc
      _ ≤ ∑ _u ∈ XX, (D+L)*R^(d-f-1) := sum_le_sum fun u hu => by simpa [rect] using hcard u hu
      _ = XX.card * ((D+L)*R^(d-f-1)) := by simp
      _ ≤ R^(d-e) * ((D+L)*R^(d-f-1)) := Nat.mul_le_mul_right _ ((card_le_card hXX).trans i.hX.size)
      _ = _ := by rw [hex,pow_add]; ring
  have hc' := (card_le_card cover).trans ((card_union_le ..).trans (add_le_add card_biUnion_le card_biUnion_le))
  have hsum : E.card ≤ (∑ K ∈ Ks, (bucket K).card) + (D+5*L)*R^H := by
    change E.card ≤ T.card + L*4*R^H at hpaid
    calc
      _ ≤ (∑ K ∈ Ks, (bucket K).card) + ∑ u ∈ XX, (rect u).card + L*4*R^H := hpaid.trans (Nat.add_le_add_right hc' _)
      _ ≤ (∑ K ∈ Ks, (bucket K).card) + (D+L)*R^H + L*4*R^H := by gcongr
      _ = _ := by ring
  have hmono : ((R^H : ℕ) : ℝ) ≤ P := by
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR) (le_add_of_nonneg_right hε.le)
  have hsum' : (E.card:ℝ) ≤ (∑ K ∈ Ks, ((bucket K).card:ℝ)) + (D+5*L:ℕ) * ((R^H : ℕ) : ℝ) := by exact_mod_cast hsum
  change (E.card:ℝ) ≤ ((N:ℝ)*C + (D+5*L:ℕ))*P
  rw [add_mul]
  refine hsum'.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)))
  calc
    ∑ K ∈ Ks, ((bucket K).card:ℝ) ≤ ∑ _K ∈ Ks, C*P := sum_le_sum hb
    _ = (Ks.card:ℝ)*C*P := by simp [mul_assoc]
    _ ≤ (N:ℝ)*C*P := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hC.le) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end Erdos1083.CoreResidualBill16
