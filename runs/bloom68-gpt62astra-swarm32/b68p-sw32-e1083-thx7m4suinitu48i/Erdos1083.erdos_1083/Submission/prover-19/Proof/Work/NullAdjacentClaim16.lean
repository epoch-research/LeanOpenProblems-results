import Submission.Proof.Work.NullAdjacency16
import Submission.Proof.Work.CarrierSubtype16
import Submission.Proof.Work.CanonicalBill

/-! .                                                                       

                                                                                     
                                                                                          
-/

noncomputable section
namespace Erdos1083.NullAdjacency16
open Module Submodule QuadraticMap PolarClaims5
variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

open Classical in
/-- .                                                                 -/
def red (B : LinearMap.BilinForm ℝ V) (K : Space V) (X : Finset (Space V)) :
    Finset (Space (Module.Dual ℝ (B.orthogonal K))) := X.image (Submodule.map (proj B K))

theorem good_red {B : LinearMap.BilinForm ℝ V} {K : Space V} {d e R : ℕ} {X : Finset (Space V)}
    (hs : B.IsSymm) (hn : B.Nondegenerate) (hR : 1 ≤ R) (hK : finrank ℝ K = e+1)
    (hX : Good (RealCanon B) d e R X) (hp : ∀ U ∈ X, Page B K e U) :
    Good LinearCarrier (d-e) 0 (2*R) (red B K X) := by
  classical
  have hsize : (red B K X).card ≤ X.card := Finset.card_image_le
  have hline (L) (hm : L ∈ red B K X) : finrank ℝ L = 1 := by
    obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp hm
    exact page_proj_rank hs hn (hp U hu)
  refine ⟨fun L hL => hline L hL, ?_, ?_⟩
  · rw [Nat.sub_zero]
    exact hsize.trans (hX.size.trans (Nat.pow_le_pow_left (by omega) _))
  intro l _ hld L hdL
  rw [Nat.sub_zero]
  by_cases h0 : l = 0
  · subst l
    simp only [pow_zero]
    exact Finset.card_le_one.mpr (fun A ha A' ha' => by
      obtain ⟨hm,hle⟩ := mem_inside.mp ha
      obtain ⟨hm',hle'⟩ := mem_inside.mp ha'
      have h1 : finrank ℝ L = 1 := hdL
      exact (eq_of_le_of_finrank_eq hle ((hline A hm).trans h1.symm)).trans
        (eq_of_le_of_finrank_eq hle' ((hline A' hm').trans h1.symm)).symm)
  let J := L.comap (proj B K)
  have hrk : finrank ℝ J = l+e+2 := preimage_rank hs hn hK hdL
  have htr : inside (red B K X) L ⊆ (inside X J).image (Submodule.map (proj B K)) := by
    intro L' hL'
    obtain ⟨hmem,hle⟩ := mem_inside.mp hL'
    obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp hmem
    exact Finset.mem_image.mpr ⟨U, mem_inside.mpr ⟨hu, map_le_iff_le_comap.mp hle⟩,rfl⟩
  by_cases hne : (inside X J).Nonempty
  · obtain ⟨U,hu⟩ := hne
    obtain ⟨hx,hle⟩ := mem_inside.mp hu
    have hnu := preimage_not_null hs hn (hp U hx) (map_le_iff_le_comap.mpr hle)
    have hcut : CanonicalBill.RankCut B (e+l) J := Or.inr ⟨by omega, fun h => hnu ((perp_iff ..).mpr h)⟩
    have hc := CanonicalBill.canonical_inside (t := e+l) hs hR hX (by omega) hcut
    rw [Nat.add_sub_cancel_left] at hc
    refine (Finset.card_le_card htr).trans (Finset.card_image_le.trans (hc.trans ?_))
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by simpa using (Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ l by omega)))
  · have hz := Finset.not_nonempty_iff_eq_empty.mp hne
    apply (Finset.card_le_card htr).trans
    simp [hz]

private theorem sigPos_restrict_sub (Q : QuadraticForm ℝ V) (W : Space V) :
    sigPos Q + finrank ℝ W ≤ finrank ℝ V + sigPos (Q.restrict W) := by
  obtain ⟨P,hP,hpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
  let S := P.submoduleOf W
  have hs : ((Q.restrict W).restrict S).PosDef := by
    intro x hx
    apply hpos ⟨x.val.val,x.property⟩
    exact fun h => hx (Subtype.ext (Subtype.ext (congrArg (fun y : P => (y : V)) h)))
  have hr := le_sigPos_of_posDef (Q.restrict W) hs
  have hmap : S.map W.subtype = W ⊓ P := map_comap_subtype W P
  have hdim : finrank ℝ S = finrank ℝ (W ⊓ P : Space V) := by
    rw [← finrank_map_subtype_eq W S, hmap]
  have := finrank_sup_add_finrank_inf_eq W P
  have := (W ⊔ P).finrank_le
  omega

private theorem associated_nondegenerate {Q : QuadraticForm ℝ V} {d : ℕ}
    (h : finrank ℝ V = 2*d+2) (p : sigPos Q = d+1) (n : sigNeg Q = d+1) :
    (associated Q).Nondegenerate := by
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  apply Q.nondegenerate_associated_iff.mpr
  apply Q.nondegenerate_iff_radical_eq_bot.mpr
  apply Submodule.finrank_eq_zero.mp
  omega

/-- .                                                                                   
                                                                                       
                              -/
theorem adjacent_bound {d e : ℕ} {ε : ℝ}
    (ht : TermClaim RealCanon .witt (d-e) d 0 0 ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V), finrank ℝ V = 2*d+2 → sigPos Q = d+1 → sigNeg Q = d+1 →
    ∀ (K : Space V), finrank ℝ K = e+1 → IsNull (associated Q) K →
    ∀ (R : ℕ), 1 ≤ R → ∀ (X Y : Finset (Space V)), Good (RealCanon (associated Q)) d e R X →
    Good (RealCanon (associated Q)) d 0 R Y → (∀ U ∈ X, Page (associated Q) K e U) →
    ((flags (Perp (associated Q)) X (inside Y (LinearMap.BilinForm.orthogonal (associated Q) K))).card : ℝ) ≤
      C * price (d-e) d R ε := by
  rcases ht with ⟨C,hC,H⟩
  refine ⟨C * price (d-e) d 2 ε, mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro E _ _ _ Q hd hp hn K hK hk R hR X Y hX hY hpage
  let B : LinearMap.BilinForm ℝ E := associated Q
  let W := B.orthogonal K
  have hsym : B.IsSymm := ⟨QuadraticMap.associated_isSymm ℝ Q⟩
  have hnd : B.Nondegenerate := associated_nondegenerate hd hp hn
  have hrW : finrank ℝ W = d-e+d+1 := by
    have h1 := LinearMap.BilinForm.finrank_orthogonal hnd K
    change finrank ℝ (B.orthogonal K) = _
    have hkdim := K.finrank_le
    rw [hd,hK] at hkdim h1
    have he := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := Q) (V := K)
      (fun x hx => by simpa only [QuadraticMap.associated_eq_self_apply] using (hk hx x hx).le)
    omega
  have hdim := fun (Z : QuadraticForm ℝ E) => sigPos_restrict_sub Z W
  have hmin : d-e ≤ min (sigPos (Q.restrict W)) (sigNeg (Q.restrict W)) := by
    refine le_min ?_ ?_
    · have h1 := hdim Q; omega
    · have h1 : sigNeg Q + finrank ℝ W ≤ finrank ℝ E + sigNeg (Q.restrict W) := hdim (-Q)
      omega
  let X' := red B K X
  let Y' := CarrierSubtype16.blue W Y
  have had : Admissible .witt (d-e) d (Q.restrict W) X' := by
    refine ⟨hmin, Or.inr ?_⟩
    intro L hL
    obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp hL
    rw [QuadraticMap.radical_eq_ker_associated]
    change ¬ U.map (proj B K) ≤ (LinearMap.ker (B.restrict W)).dualAnnihilator
    rw [ker_restrict_polar hsym hnd]
    exact proj_transverse hsym hk (hpage U hu)
  have hy' := CarrierSubtype16.good_blue_restrict Q W hY
  have hy2 : Good (RealCanon (associated (Q.restrict W))) d 0 (2*R) Y' := by
    refine ⟨hy'.mem_carrier,hy'.size.trans (Nat.pow_le_pow_left (by omega) _), ?_⟩
    intro l hl hl' J hJ
    exact (hy'.cap l hl hl' J hJ).trans (Nat.pow_le_pow_left (by omega) _)
  have hb := H W (Q.restrict W) hrW (2*R) (by omega) X' Y' (good_red hsym hnd hR hK hX hpage) hy2 had
  simp only [Nat.sub_zero] at hb
  have hi : Set.InjOn (Submodule.map (proj B K)) X :=
    fun _ hu _ hv huv => proj_inj_on_pages hsym hnd hk hK (hpage _ hu) (hpage _ hv) huv
  have heq := CarrierSubtype16.card_perp_flags B W X Y hi
  rw [heq]
  apply hb.trans
  simp only [price,Nat.cast_mul,Nat.cast_ofNat]
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg R), mul_assoc]

end Erdos1083.NullAdjacency16
