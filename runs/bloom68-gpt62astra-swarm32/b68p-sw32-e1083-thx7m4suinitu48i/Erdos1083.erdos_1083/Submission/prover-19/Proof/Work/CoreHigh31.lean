import Submission.Proof.Work.CoreSetup31
import Submission.Proof.Work.CoreCarrier31
import Submission.Proof.Work.PolarCanonical5
import Submission.Proof.Work.CanonicalBill

/-! .                                                   

                                                                                       
                                                                                     
                                                                            
-/

namespace Erdos1083.CoreHigh31
open Module (finrank)
open LinearMap.BilinForm (orthogonal)
open Finset QuadraticMap PolarClaims5 CoreSetup31 CanonicalBill

variable {A : Type} [AddCommGroup A] [Module ℝ A]
variable (Q : QuadraticForm ℝ A) (K : Space A) {U V : Space A}

/-- .                                                                              
                                               -/
theorem perp_lift_push_iff (hK : K ≤ H Q K) (hU : U ≤ H Q K) (hV : V ≤ H Q K) :
    Perp (associated Q) (lift Q K (push Q K U)) V ↔ Perp (associated Q) U V := by
  rw [perp_iff_push Q K hK (lift_le_H Q K _) hV, push_lift, perp_iff_push Q K hK hU hV]

variable [FiniteDimensional ℝ A] {d e k R Lthr : ℕ} {X Y : Finset (Space A)}

/-- .                                                                                  -/
theorem lift_push_carrier (hK : K ≤ H Q K) (hU : RealCanon (associated Q) e U)
    (hUH : U ≤ H Q K) (hUK : ¬ U ≤ K) :
    RealCanon (associated Q) (e - finrank ℝ (U ⊓ K : Space A) + finrank ℝ K)
      (lift Q K (push Q K U)) := by
  let p := CorePairing21.project (associated Q) K
  have hp := C_project_project Q K hK
  have hker := CorePairing21.ker_project (associated Q) K
  have hF := CoreCarrier31.carrier_project_from (H Q K) K p hp hker hU hUH hUK
  exact (CoreCarrier31.carrier_lift_iff (H Q K) K p hp (CorePairing21.project_surjective _ _)
    hker hK _ _).2 hF

omit [FiniteDimensional ℝ A] in
private theorem not_rankCut_of_carrier {B : LinearMap.BilinForm ℝ A} {J : Space A} {s t : ℕ}
    (hJ : QuadricCore.Carrier B t J) (hst : s < t) : ¬ RankCut B s J := by
  rcases hJ with ⟨hn,hd⟩ | ⟨_,hd⟩
  · rintro (h | ⟨_,h⟩)
    · omega
    · exact h hn
  · rintro (h | ⟨h,_⟩) <;> omega

/-- .                                                                            
                                                              -/
theorem high_hull_cases (hK : K ≤ H Q K) (hN : finrank ℝ A = 2*d+2)
    (hp : sigPos Q = d+1) (hn : sigNeg Q = d+1) (hr : finrank ℝ K = k) (hk : k < d)
    (hU : RealCanon (associated Q) e U) (hUH : U ≤ H Q K) (hUK : ¬ U ≤ K)
    (ht : d-k ≤ e - finrank ℝ (U ⊓ K : Space A)) :
    let J := lift Q K (push Q K U)
    RankCut (associated Q) (d-1) (orthogonal (associated Q) J) ∨
      (MaxNull (associated Q) d J ∧ orthogonal (associated Q) J = J) := by
  have nd := LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr (ker_associated_eq_bot Q hN hp hn)
  exact (split_cut_or_max (by omega) hN nd _).resolve_left
    (not_rankCut_of_carrier (lift_push_carrier Q K hK hU hUH hUK) (by omega))

/-- .                                                                             
                                                                          -/
theorem high_row_bill (hK : K ≤ H Q K) (hN : finrank ℝ A = 2*d+2)
    (hp : sigPos Q = d+1) (hn : sigNeg Q = d+1) (hr : finrank ℝ K = k) (hk : k < d)
    (hR : 1 ≤ R) (hY : Good (RealCanon (associated Q)) d k R Y)
    (hU : RealCanon (associated Q) e U) (hUH : U ≤ H Q K) (hUK : ¬ U ≤ K)
    (ht : d-k ≤ e - finrank ℝ (U ⊓ K : Space A))
    (T : Finset (Space A)) (hTY : T ⊆ Y)
    (hV : ∀ V ∈ T, V ≤ H Q K ∧ Perp (associated Q) U V)
    (hMask : ∀ V ∈ T, ∀ M, MaxNull (associated Q) d M → U ≤ M → V ≤ M → ¬Rich Y (d-k) R Lthr M) :
    T.card ≤ max 2 Lthr * R^(d-k-1) := by
  let J := lift Q K (push Q K U)
  have hUJ : U ≤ J := (push_le_iff Q K hUH _).1 le_rfl
  have hi : T ⊆ inside Y (orthogonal (associated Q) J) := by
    intro V hv
    obtain ⟨hVH,hUV⟩ := hV V hv
    exact mem_inside.mpr ⟨hTY hv, (perp_lift_push_iff Q K hK hUH hVH).2 hUV⟩
  rcases high_hull_cases Q K hK hN hp hn hr hk hU hUH hUK ht with cut | ⟨hmax,hself⟩
  · have hc := canonical_inside ⟨associated_isSymm ℝ Q⟩ hR hY (by omega) cut
    rw [show d-1-k = d-k-1 by omega] at hc
    exact (card_le_card hi).trans (hc.trans (Nat.mul_le_mul_right _ (le_max_left ..)))
  · change orthogonal (associated Q) J = J at hself
    rw [hself] at hi
    rcases T.eq_empty_or_nonempty with h0 | ⟨V,hv⟩
    · simp [h0]
    · have hsmall := le_of_not_gt (hMask V hv J hmax hUJ (mem_inside.mp (hi hv)).2)
      exact (card_le_card hi).trans (hsmall.trans (Nat.mul_le_mul_right _ (le_max_right ..)))

/-- .                                                                       
                                                               -/
theorem center_bill (hr : finrank ℝ K = k) (hk : k < d) (he : e < d) (hR : 1 ≤ R)
    (hX : Good (RealCanon (associated Q)) d e R X) (hY : Good (RealCanon (associated Q)) d k R Y)
    (E : Finset (Space A × Space A)) (hE : E ⊆ inside X K ×ˢ Y) :
    E.card ≤ 2 * R^((d-e)+(d-k)-1) := by
  have cut : RankCut (associated Q) (d-1) K := Or.inl (by omega)
  have hc := canonical_inside ⟨associated_isSymm ℝ Q⟩ hR hX (by omega) cut
  calc
    E.card ≤ (inside X K ×ˢ Y).card := card_le_card hE
    _ = (inside X K).card * Y.card := card_product ..
    _ ≤ 2 * R^(d-1-e) * R^(d-k) := Nat.mul_le_mul hc hY.size
    _ = _ := by rw [Nat.mul_assoc, ← pow_add, show d-1-e+(d-k) = (d-e)+(d-k)-1 by omega]

/-- .                                                                                   -/
theorem high_only_bill (hK : K ≤ H Q K) (hN : finrank ℝ A = 2*d+2)
    (hp : sigPos Q = d+1) (hn : sigNeg Q = d+1) (hr : finrank ℝ K = k) (hk : k < d) (hR : 1 ≤ R)
    (hX : Good (RealCanon (associated Q)) d e R X) (hY : Good (RealCanon (associated Q)) d k R Y)
    (E : Finset (Space A × Space A)) (hE : E ⊆ flags (Perp (associated Q)) X Y)
    (hH : ∀ z ∈ E, z.1 ≤ H Q K ∧ z.2 ≤ H Q K)
    (hMask : ∀ z ∈ E, ∀ M, MaxNull (associated Q) d M → z.1 ≤ M → z.2 ≤ M → ¬Rich Y (d-k) R Lthr M)
    (hHigh : ∀ z ∈ E, (¬ z.1 ≤ K) ∧ d-k ≤ e - finrank ℝ (z.1 ⊓ K : Space A)) :
    E.card ≤ max 2 Lthr * R^((d-e)+(d-k)-1) := by
  classical
  let m := max 2 Lthr * R^(d-k-1)
  have rows (U) (hUX : U ∈ X) : (Y.filter fun V ↦ (U,V) ∈ E).card ≤ m := by
    let T := Y.filter fun V ↦ (U,V) ∈ E
    change T.card ≤ m
    rcases T.eq_empty_or_nonempty with h0 | ⟨V₀,h₀⟩
    · simp [h0]
    have hmem (V) (hv : V ∈ T) : (U,V) ∈ E := (mem_filter.mp hv).2
    have hz := hmem V₀ h₀
    exact high_row_bill Q K hK hN hp hn hr hk hR hY (hX.mem_carrier U hUX) (hH _ hz).1
      (hHigh _ hz).1 (hHigh _ hz).2 T (filter_subset ..)
      (fun V hv ↦ ⟨(hH _ (hmem V hv)).2, (mem_flags.mp (hE (hmem V hv))).2.2⟩)
      (fun V hv ↦ hMask _ (hmem V hv))
  calc
    E.card ≤ ((X ×ˢ Y).filter (· ∈ E)).card := card_le_card fun z hz ↦
      mem_filter.mpr ⟨mem_product.mpr ⟨(mem_flags.mp (hE hz)).1, (mem_flags.mp (hE hz)).2.1⟩, hz⟩
    _ = ∑ U ∈ X, (Y.filter fun V ↦ (U,V) ∈ E).card := by simp only [card_filter, sum_product]
    _ ≤ X.card * m := by simpa using sum_le_sum rows
    _ ≤ R^(d-e) * m := Nat.mul_le_mul_right _ hX.size
    _ = _ := by
      dsimp only [m]
      rw [Nat.mul_left_comm, ← pow_add, show d-e+(d-k-1) = (d-e)+(d-k)-1 by omega]

/-- .                                                                                  
                                                                                       
                                                                                    
                                                                       -/
theorem high_bill (hK : K ≤ H Q K) (hN : finrank ℝ A = 2*d+2)
    (hp : sigPos Q = d+1) (hn : sigNeg Q = d+1) (hr : finrank ℝ K = k) (hk : k < d)
    (he : e < d) (hR : 1 ≤ R)
    (hX : Good (RealCanon (associated Q)) d e R X) (hY : Good (RealCanon (associated Q)) d k R Y)
    (E : Finset (Space A × Space A)) (hE : E ⊆ flags (Perp (associated Q)) X Y)
    (hH : ∀ z ∈ E, z.1 ≤ H Q K ∧ z.2 ≤ H Q K)
    (hMask : ∀ z ∈ E, ∀ M, MaxNull (associated Q) d M → z.1 ≤ M → z.2 ≤ M → ¬Rich Y (d-k) R Lthr M)
    (hCase : ∀ z ∈ E, z.1 ≤ K ∨ d-k ≤ e - finrank ℝ (z.1 ⊓ K : Space A)) :
    E.card ≤ (2 + max 2 Lthr) * R^((d-e)+(d-k)-1) := by
  classical
  let S := E.filter fun z ↦ z.1 ≤ K
  let T := E.filter fun z ↦ ¬ z.1 ≤ K
  have hsum : S.card + T.card = E.card := card_filter_add_card_filter_not _
  have hc := center_bill Q K hr hk he hR hX hY S (by
    intro z hz
    obtain ⟨hzE,hzK⟩ := mem_filter.mp hz
    obtain ⟨hx,hy,_⟩ := mem_flags.mp (hE hzE)
    exact mem_product.mpr ⟨mem_inside.mpr ⟨hx,hzK⟩,hy⟩)
  have hT : T ⊆ E := filter_subset ..
  have hh := high_only_bill Q K hK hN hp hn hr hk hR hX hY T (hT.trans hE)
    (fun z hz ↦ hH z (hT hz)) (fun z hz ↦ hMask z (hT hz)) (fun z hz ↦
      ⟨(mem_filter.mp hz).2, (hCase z (hT hz)).resolve_left (mem_filter.mp hz).2⟩)
  exact hsum.symm.trans_le ((Nat.add_le_add hc hh).trans_eq (Nat.add_mul ..).symm)

end Erdos1083.CoreHigh31
