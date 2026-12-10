import Submission.Proof.Work.CoreSample31
import Submission.Proof.Work.PromotionMask2
import Submission.Proof.Work12.SplitPacking

/-! .                                                            

                                                                         
                                                                             
                                                                            
                                                                             
-/

namespace Erdos1083.AdjacentPromote16
open Finset Module Submodule QuadraticMap PolarClaims5 GoodSample13 CoreSample31

section Geometry
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- .                                                -/
abbrev promote (K U : Space V) : Space V := U ⊔ K

/-- .                                                                  -/
theorem promote_perp_iff {B : LinearMap.BilinForm ℝ V} {K U S : Space V}
    (hS : S ≤ B.orthogonal K) : Perp B (promote K U) S ↔ Perp B U S := by
  constructor
  · intro h
    exact h.trans (LinearMap.BilinForm.orthogonal_le le_sup_left)
  · intro h y hy x hx
    obtain ⟨u,hu,k,hk,rfl⟩ := mem_sup.mp hx
    simp only [map_add, LinearMap.add_apply, h hy u hu, hS hy k hk, add_zero]

open Classical in
/-- .                                                                     
                                                                           -/
theorem sum_fiber_inside_le (K : Space V) (Z : Finset (Space V)) (J : Space V) :
    ∑ i ∈ inside (Z.image (promote K)) J, fiberCard Z (promote K) i ≤ (inside Z J).card := by
  calc
    _ = (Z.filter fun U ↦ promote K U ∈ inside (Z.image (promote K)) J).card :=
      sum_card_fiberwise_eq_card_filter ..
    _ ≤ _ := card_le_card fun U hU ↦ by
      obtain ⟨hu,hg⟩ := mem_filter.mp hU
      exact mem_inside.mpr ⟨hu, (le_sup_left : U ≤ promote K U).trans (mem_inside.mp hg).2⟩

variable [FiniteDimensional ℝ V]

/-- .                                                                          -/
structure Page (B : LinearMap.BilinForm ℝ V) (K : Space V) (e : ℕ) (U : Space V) : Prop where
  null : Perp B U U
  dim : finrank ℝ U = e+1
  meet : finrank ℝ (U ⊓ K : Space V) = e
  perp : U ≤ B.orthogonal K

end Geometry

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem promote_carrier {B : LinearMap.BilinForm ℝ V} {K U : Space V} {e : ℕ}
    (hs : B.IsSymm) (hK : finrank ℝ K = e+1) (hk : Perp B K K) (h : Page B K e U) :
    RealCanon B (e+1) (promote K U) := by
  have huk : Perp B U K := (perp_iff ..).mpr fun u hu k hk' ↦ (hs.eq u k).trans (h.perp hu k hk')
  have hnull : Perp B (promote K U) (promote K U) :=
    sup_le ((promote_perp_iff h.perp).mpr h.null) ((promote_perp_iff hk).mpr huk)
  refine Or.inl ⟨(perp_iff ..).mp hnull, ?_⟩
  have hr := finrank_sup_add_finrank_inf_eq U K
  rw [h.dim,hK,h.meet] at hr
  change finrank ℝ (U ⊔ K : Space V) = _
  omega

open Classical in
/-- .                                                                           
                                                                       -/
theorem weighted_promote {B : LinearMap.BilinForm ℝ V} {d e R : ℕ} {K : Space V}
    {Z : Finset (Space V)} (ht : e+1 < d) (hs : B.IsSymm) (hR : 1 ≤ R)
    (hZ : Good (RealCanon B) d e R Z) (hc : ∀ U ∈ Z, RealCanon B (e+1) (promote K U)) :
    WeightedGood (RealCanon B) d (e+1) R 1 (d-e) (Z.image (promote K))
      (fun i ↦ (fiberCard Z (promote K) i : ℝ)/R) := by
  let g := promote K
  have hcar (J) (hJ : J ∈ Z.image g) : QuadricCore.Carrier B (e+1) J := by
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hJ
    exact hc U hu
  have shift (l : ℕ) (hl : e < l) : R^(l-e) = R * 1 * R^(l-(e+1)) := by
    nth_rw 1 [show l-e = (l-(e+1))+1 by omega]
    rw [pow_succ,mul_one,mul_comm]
  apply WeightPrice13.of_counts R (by omega) (fiberCard Z g)
  · intro J hJ
    have hsub : Z.filter (fun U ↦ g U = J) ⊆ inside Z J := by
      intro U hu
      obtain ⟨hU,hg⟩ := mem_filter.mp hu
      exact mem_inside.mpr ⟨hU,(le_sup_left : U ≤ g U).trans_eq hg⟩
    exact (card_le_card hsub).trans (by simpa using hZ.cap (e+1) (by omega) ht J (hcar J hJ))
  · exact hcar
  · intro J hJ
    apply card_le_one.mpr
    intro A hA A' hA'
    obtain ⟨ha,hle⟩ := mem_inside.mp hA
    obtain ⟨ha',hle'⟩ := mem_inside.mp hA'
    exact ((hcar A ha).eq_of_le_of_same_order hJ hs hle).trans
      ((hcar A' ha').eq_of_le_of_same_order hJ hs hle').symm
  · exact card_image_le.trans hZ.size
  · exact (card_eq_sum_card_image g Z).symm.le.trans (hZ.size.trans_eq (shift d (by omega)))
  · intro l hl hld J hJ
    exact (sum_fiber_inside_le K Z J).trans ((hZ.cap l (by omega) hld J hJ).trans_eq (shift l (by omega)))

private theorem price_shift {d e R : ℕ} {ε : ℝ} (ht : e+1 < d) (hR : 1 ≤ R) :
    (R:ℝ) * price (d-(e+1)) d R ε = price (d-e) d R ε := by
  unfold price
  have hexp : ((d-e+d-1 : ℕ):ℝ) + ε = (((d-(e+1)+d-1 : ℕ):ℝ) + ε) + 1 := by
    rw [show d-e+d-1 = (d-(e+1)+d-1)+1 by omega, Nat.cast_add, Nat.cast_one]
    ring
  rw [hexp, Real.rpow_add_one (by positivity)]
  exact mul_comm ..

/-- .                                                                     
                                                                            
                                                                           
                                                                 -/
theorem selected_price {d e L : ℕ} {ε : ℝ} (ht : e+1 < d) (hL : 2 ≤ L) (hε : 0 ≤ ε)
    (higher : SplitClaim RealCanon d (e+1) 0 L ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (Q : QuadraticForm ℝ V), finrank ℝ V = 2*d+2 → sigPos Q = d+1 → sigNeg Q = d+1 →
      ∀ (K : Space V), finrank ℝ K = e+1 → Perp (associated Q) K K → ∀ R : ℕ, 1 ≤ R →
      ∀ (X Y Xp : Finset (Space V)), Good (RealCanon (associated Q)) d e R X →
      Good (RealCanon (associated Q)) d 0 R Y → Xp ⊆ X → (∀ U ∈ Xp, Page (associated Q) K e U) →
      ∀ E ⊆ ordinary (associated Q) d e 0 R L X Y,
        (∀ z ∈ E, z.1 ∈ Xp ∧ z.2 ≤ LinearMap.BilinForm.orthogonal (associated Q) K) →
        (E.card : ℝ) ≤ C * price (d-e) d R ε := by
  classical
  obtain ⟨C,hC,H⟩ := CoreSample31.integral_price.{0,0} ht higher d
  refine ⟨C + (L*4 : ℕ), add_pos_of_pos_of_nonneg hC (Nat.cast_nonneg _), ?_⟩
  intro V _ _ _ Q hd hp hn K hK hk R hR X Y Xp hX hY hXp hpage E hE hsector
  let B : LinearMap.BilinForm ℝ V := associated Q
  have hs : B.IsSymm := ⟨QuadraticMap.associated_isSymm ℝ Q⟩
  obtain ⟨T,hTE,hclean,hbill⟩ := PromotionMask2.clean E hE (by omega)
    (SplitPacking.good_packing Q hd hp hn (show 0 < d by omega) hR hL Y hY)
  simp only [Nat.sub_zero] at hclean hbill
  have hTZ : T ⊆ Xp ×ˢ Y := fun _ ht' ↦ mem_product.mpr
    ⟨(hsector _ (hTE ht')).1,(mem_flags.mp (hE (hTE ht'))).2.1⟩
  have hw := weighted_promote ht hs hR (hX.mono hXp)
    (fun U hu ↦ promote_carrier hs hK hk (hpage U hu))
  have safe : BlueSafe B d R L Y (T.image (Prod.map (promote K) id)) := by
    intro z hz
    obtain ⟨p,hpT,rfl⟩ := mem_image.mp hz
    have hperp : Perp B p.1 p.2 := (mem_flags.mp (hE (hTE hpT))).2.2.1
    refine ⟨(promote_perp_iff (hsector p (hTE hpT)).2).mpr hperp, ?_⟩
    intro M hM hg hy hr
    exact hclean p hpT ⟨M,hM,(le_sup_left : p.1 ≤ promote K p.1).trans hg,hy,hr⟩
  have hres := H V Q hd hp hn R hR (d-e) (Nat.sub_le ..) Xp Y (promote K) id Y (R:ℝ) T
    (by positivity) hTZ (fun _ _ _ _ hij ↦ hij) (by simp) hw hY safe
  have hbase : (R:ℝ)^((d-e)+d-1) ≤ price (d-e) d R ε := by
    rw [price, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR) (le_add_of_nonneg_right hε)
  calc
    (E.card : ℝ) ≤ (T.card : ℝ) + (L*4 : ℕ) * (R:ℝ)^((d-e)+d-1) := by exact_mod_cast hbill
    _ ≤ (R:ℝ)*C*price (d-(e+1)) d R ε + (L*4 : ℕ)*price (d-e) d R ε :=
      add_le_add hres (mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg _))
    _ = (C + (L*4 : ℕ))*price (d-e) d R ε := by
      rw [mul_comm (R:ℝ) C, mul_assoc, price_shift ht hR, add_mul]

end Erdos1083.AdjacentPromote16
