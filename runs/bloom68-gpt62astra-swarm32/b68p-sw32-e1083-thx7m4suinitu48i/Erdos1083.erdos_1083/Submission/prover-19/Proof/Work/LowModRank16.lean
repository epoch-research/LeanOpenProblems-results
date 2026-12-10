import Submission.Proof.Work.AdjacentPromote16
import Submission.Proof.Work.CommonNullStar16
import Submission.Proof.Work.NullAdjacentClaim16

/-! .                                                     

                                                                              
                                                                                   
                                                                                 
                                                                        
                                                                              
-/

noncomputable section
namespace Erdos1083.LowModRank16
open Module (finrank)
open Submodule QuadraticMap PolarClaims5

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {B : LinearMap.BilinForm ℝ V} {K : Space V} {e : ℕ}

/-- .                                                                               
                                                                                     
                                                                                    
                                      -/
theorem null_hyperplanes_card (hs : B.IsSymm) (he : 0 < e) (hK : finrank ℝ K = e+1)
    (hk : ¬ Perp B K K) {T : Finset (Space V)}
    (hT : ∀ H ∈ T, H ≤ K ∧ Perp B H H ∧ finrank ℝ H = e) : T.card ≤ 2 := by
  classical
  by_contra! ht
  have hc (H) (hH : H ∈ T) : QuadricCore.Carrier B (e-1) H :=
    Or.inl ⟨(perp_iff ..).mp (hT H hH).2.1, by rw [(hT H hH).2.2]; omega⟩
  have hpr := (QuadricCore.promote_block hs T ht hc).1
  let J := T.sup id
  have hJK : J ≤ K := Finset.sup_le fun H hH => (hT H hH).1
  have hle := finrank_mono hJK
  change e-1 < QuadricCore.geomOrder B J at hpr
  unfold QuadricCore.geomOrder at hpr
  split_ifs at hpr with hJ
  · have heq : J = K := eq_of_le_of_finrank_le hJK (by omega)
    apply hk
    rw [← heq]
    exact (perp_iff ..).mpr hJ
  · omega

/-- .                                                                                   
                                                                                     -/
theorem alternatives (hs : B.IsSymm) (he : 0 < e) (hK : finrank ℝ K ≤ e+1)
    {Z : Finset (Space V)} (hz : ∀ U ∈ Z, Perp B U U ∧ finrank ℝ U = e+1)
    (hr : ∀ U ∈ Z, finrank ℝ (U.map K.mkQ) ≤ 1) :
    (∃ cores : Finset (Space V), cores.card ≤ 2 ∧
      (∀ H ∈ cores, finrank ℝ H = e ∧ Perp B H H) ∧ (∀ U ∈ Z, ∃ H ∈ cores, H ≤ U)) ∨
    (finrank ℝ K = e+1 ∧ Perp B K K ∧ ∀ U ∈ Z, U = K ∨ finrank ℝ (U ⊓ K : Space V) = e) := by
  classical
  by_cases hn : Z.Nonempty
  · have hmeet (U) (hU : U ∈ Z) : e ≤ finrank ℝ (U ⊓ K : Space V) := by
      have h := NullAdjacency16.rank_map_add_inf_ker K.mkQ U
      rw [Submodule.ker_mkQ,(hz U hU).2] at h
      have := hr U hU
      omega
    by_cases hd : finrank ℝ K = e+1
    · have hclass (U) (hU : U ∈ Z) : U = K ∨ finrank ℝ (U ⊓ K : Space V) = e := by
        by_cases hm : finrank ℝ (U ⊓ K : Space V) = e
        · exact Or.inr hm
        · have hsub := finrank_mono (inf_le_left : U ⊓ K ≤ U)
          have heq : U ⊓ K = U := eq_of_le_of_finrank_le inf_le_left (by have := hmeet U hU; have := (hz U hU).2; omega)
          exact Or.inl (eq_of_le_of_finrank_eq (inf_eq_left.mp heq) ((hz U hU).2.trans hd.symm))
      by_cases hk : Perp B K K
      · exact Or.inr ⟨hd,hk,hclass⟩
      · let T := Z.image (fun U => U ⊓ K)
        have hT (H) (hH : H ∈ T) : H ≤ K ∧ Perp B H H ∧ finrank ℝ H = e := by
          obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp hH
          refine ⟨inf_le_right,(perp_iff ..).mpr (fun u hu' v hv' => (perp_iff ..).mp (hz U hu).1 u hu'.1 v hv'.1),?_⟩
          exact (hclass U hu).resolve_left (fun h => hk (h ▸ (hz U hu).1))
        exact Or.inl ⟨T,null_hyperplanes_card hs he hd hk hT,fun H h => ⟨(hT H h).2.2,(hT H h).2.1⟩,
          fun U hU => ⟨U ⊓ K,Finset.mem_image_of_mem _ hU,inf_le_left⟩⟩
    · obtain ⟨U₀,hU₀⟩ := hn
      have hcore (U) (hU : U ∈ Z) : K ≤ U := by
        have heq : U ⊓ K = K := eq_of_le_of_finrank_le inf_le_right (by have := hmeet U hU; omega)
        exact inf_eq_right.mp heq
      have hkdim : finrank ℝ K = e := by
        have := (hmeet U₀ hU₀).trans (finrank_mono (inf_le_right : U₀ ⊓ K ≤ K))
        omega
      refine Or.inl ⟨{K},by simp,?_,fun U hU => ⟨K,by simp,hcore U hU⟩⟩
      intro H hH
      obtain rfl := Finset.mem_singleton.mp hH
      exact ⟨hkdim,(perp_iff ..).mpr (fun x hx y hy => (perp_iff ..).mp (hz U₀ hU₀).1 x (hcore _ hU₀ hx) y (hcore _ hU₀ hy))⟩
  · left
    refine ⟨∅,by simp,by simp,?_⟩
    simp [Finset.not_nonempty_iff_eq_empty.mp hn]

/-- .                                                                                  
                                                                                              
                                                                                   
                                -/
theorem selected_price {d e L : ℕ} {ε : ℝ} (he : 0 < e) (hd' : e+1 < d) (hL : 2 ≤ L) (hε : 0 ≤ ε)
    (higher : SplitClaim RealCanon d (e+1) 0 L ε)
    (term : TermClaim RealCanon .witt (d-e) d 0 0 ε)
    (single : ∃ C : ℝ, 0 < C ∧ CommonNullStar16.RedStarPrice d e L ε C) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (Q : QuadraticForm ℝ V), finrank ℝ V = 2*d+2 → sigPos Q = d+1 → sigNeg Q = d+1 →
      ∀ (K : Space V), finrank ℝ K ≤ e+1 → ∀ (R : ℕ), 1 ≤ R →
      ∀ (X Y Z : Finset (Space V)), Good (RealCanon (associated Q)) d e R X →
      Good (RealCanon (associated Q)) d 0 R Y → Z ⊆ X →
      (∀ U ∈ Z, Perp (associated Q) U U ∧ finrank ℝ U = e+1) →
      (∀ U ∈ Z, finrank ℝ (U.map K.mkQ) ≤ 1) →
      ∀ E ⊆ ordinary (associated Q) d e 0 R L X Y,
        (∀ z ∈ E, z.1 ∈ Z ∧ z.2 ≤ LinearMap.BilinForm.orthogonal (associated Q) K) →
        (E.card : ℝ) ≤ C * price (d-e) d R ε := by
  classical
  obtain ⟨C,hC,H⟩ := single
  obtain ⟨D,hD,Hper⟩ := AdjacentPromote16.selected_price hd' hL hε higher
  obtain ⟨F,hF,Htr⟩ := NullAdjacency16.adjacent_bound term
  refine ⟨2*C + 1 + D + F,by positivity,?_⟩
  intro V _ _ _ Q hd hp hn K hK R hR X Y Z hX hY hZ hpage hlr E hE hsel
  let B : LinearMap.BilinForm ℝ V := associated Q
  let W := B.orthogonal K
  let P := price (d-e) d R ε
  have hP : 0 ≤ P := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases alternatives (show B.IsSymm from ⟨QuadraticMap.associated_isSymm ℝ Q⟩) he hK hpage hlr with
    ⟨names,hnum,hvalid,hcover⟩ | ⟨hrk,hnull,hclass⟩
  · have hpaid := CommonNullStar16.finite_core_selected H hC.le Q hd hp hn hR hX hY hZ names hnum
      hvalid hpage hcover hE (fun z hz => (hsel z hz).1)
    simp only [Nat.cast_ofNat] at hpaid
    change (E.card : ℝ) ≤ (2*C+1+D+F)*P
    exact hpaid.trans (mul_le_mul_of_nonneg_right (by linarith) hP)
  let A := E.filter fun z => z.1 = K
  let E' := E.filter fun z => ¬ z.1 = K
  let E₁ := E'.filter fun z => z.1 ≤ W
  let E₂ := E'.filter fun z => ¬ z.1 ≤ W
  have heq : A.card + (E₁.card + E₂.card) = E.card := by
    rw [show E₁.card + E₂.card = E'.card from Finset.card_filter_add_card_filter_not ..]
    exact Finset.card_filter_add_card_filter_not ..
  have ha : A ⊆ {K} ×ˢ Y := by
    intro z hz
    obtain ⟨hz,heq'⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr heq',(mem_flags.mp (hE hz)).2.1⟩
  have ha' : A.card ≤ R^d := by
    have := Finset.card_le_card ha
    simp only [Finset.card_product,Finset.card_singleton,one_mul] at this
    exact this.trans (by simpa using hY.size)
  have hap : (A.card:ℝ) ≤ P := by
    apply (show (A.card:ℝ) ≤ (R:ℝ)^d by exact_mod_cast ha').trans
    change (R:ℝ)^d ≤ (R:ℝ)^((((d-e+d-1):ℕ):ℝ)+ε)
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR)
    have hde : d ≤ d-e+d-1 := by omega
    exact le_add_of_le_of_nonneg (by exact_mod_cast hde) hε
  let Z₁ := Z.filter fun U => U ≠ K ∧ U ≤ W
  let Z₂ := Z.filter fun U => U ≠ K ∧ ¬ U ≤ W
  have h1 (z) (hz : z ∈ E₁) : z ∈ E ∧ z.1 ∈ Z₁ ∧ z.2 ≤ W := by
    obtain ⟨hh,hle⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz,hne⟩ := Finset.mem_filter.mp hh
    exact ⟨hz,Finset.mem_filter.mpr ⟨(hsel z hz).1,hne,hle⟩,(hsel z hz).2⟩
  have h2 (z) (hz : z ∈ E₂) : z ∈ E ∧ z.1 ∈ Z₂ ∧ z.2 ≤ W := by
    obtain ⟨hh,hle⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz,hne⟩ := Finset.mem_filter.mp hh
    exact ⟨hz,Finset.mem_filter.mpr ⟨(hsel z hz).1,hne,hle⟩,(hsel z hz).2⟩
  have hp₁ := Hper V Q hd hp hn K hrk hnull R hR X Y Z₁ hX hY ((Z.filter_subset _).trans hZ) (by
    intro U hU
    obtain ⟨hu,hne,hl⟩ := Finset.mem_filter.mp hU
    exact ⟨(hpage U hu).1,(hpage U hu).2,(hclass U hu).resolve_left hne,hl⟩) E₁
    (fun z hz => hE (h1 z hz).1) (fun z hz => (h1 z hz).2)
  have htr := Htr V Q hd hp hn K hrk hnull R hR Z₂ Y (hX.mono ((Z.filter_subset _).trans hZ)) hY (by
    intro U hU
    obtain ⟨hu,hne,hl⟩ := Finset.mem_filter.mp hU
    exact ⟨(hpage U hu).1,(hpage U hu).2,(hclass U hu).resolve_left hne,hl⟩)
  have hsub : E₂ ⊆ flags (Perp B) Z₂ (inside Y W) := by
    intro z hz
    obtain ⟨hEz,hz₂,hs⟩ := h2 z hz
    obtain ⟨_,hy,hperp,_⟩ := mem_flags.mp (hE hEz)
    exact mem_flags.mpr ⟨hz₂,mem_inside.mpr ⟨hy,hs⟩,hperp⟩
  have hp₂ : (E₂.card:ℝ) ≤ F*P := (by exact_mod_cast Finset.card_le_card hsub : (E₂.card:ℝ) ≤ _).trans htr
  change (E.card:ℝ) ≤ (2*C+1+D+F)*P
  rw [← heq, Nat.cast_add,Nat.cast_add]
  have hC' := mul_nonneg hC.le hP
  change (E₁.card:ℝ) ≤ D*P at hp₁
  linarith

end Erdos1083.LowModRank16
