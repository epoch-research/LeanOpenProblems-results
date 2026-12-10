import Submission.Proof.Work.NonNullOrient16
import Submission.Proof.Work.CarrierSubtype16

/-! .                                                             

                                                                                        
                                                                                            
                                                                                         
                                  
-/

noncomputable section
namespace Erdos1083.NonNullStar16
open Module Submodule QuadraticMap
open PolarClaims5
open NullAdjacency16 (proj)

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {B : LinearMap.BilinForm ℝ V} {K U S : Space V} {d e f R : ℕ}

open Classical in
/-- .                                                                      -/
def red (B : LinearMap.BilinForm ℝ V) (K : Space V) (X : Finset (Space V)) :=
  X.image (Submodule.map (proj B K))

theorem map_rank (hs : B.IsSymm) (hn : B.Nondegenerate) (hKU : K ≤ U) :
    finrank ℝ (U.map (proj B K)) + finrank ℝ K = finrank ℝ U := by
  have hh := NullAdjacency16.rank_map_add_inf_ker (proj B K) U
  rwa [NullAdjacency16.ker_proj hs hn, inf_eq_right.mpr hKU] at hh

theorem map_inj_on_star (hs : B.IsSymm) (hn : B.Nondegenerate) {X : Finset (Space V)}
    (hstar : ∀ U ∈ X, K ≤ U) : Set.InjOn (Submodule.map (proj B K)) X := by
  intro U hu S hS heq
  have h := congrArg (Submodule.comap (proj B K)) heq
  rwa [comap_map_eq,comap_map_eq,NullAdjacency16.ker_proj hs hn,sup_eq_left.mpr (hstar U hu),
    sup_eq_left.mpr (hstar S hS)] at h

/-- .                                                                                   
                                                      -/
theorem nonflat_extension {U J : Space V} {g : ℕ} (hU : RealCanon B e U)
    (hUdim : finrank ℝ U = e+2) (hle : U ≤ J) (hJdim : finrank ℝ J = g+2) :
    RealCanon B g J := by
  rcases hU with ⟨_,hr⟩ | ⟨⟨G⟩,_⟩
  · omega
  · exact Or.inr ⟨⟨G.transfer (Submodule.inclusion hle) (fun _ _ => rfl)⟩, hJdim⟩

/-- .                                                            -/
theorem good_red {X : Finset (Space V)} (hs : B.IsSymm) (hn : B.Nondegenerate)
    (hK : finrank ℝ K = e+1) (hX : Good (RealCanon B) d e R X)
    (hstar : ∀ U ∈ X, K ≤ U ∧ finrank ℝ U = e+2) :
    Good LinearCarrier (d-e) 0 R (red B K X) := by
  classical
  have hline (L) (h : L ∈ red B K X) : finrank ℝ L = 1 := by
    obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp h
    have := map_rank hs hn (hstar U hu).1
    have := (hstar U hu).2
    omega
  refine ⟨hline, ?_, ?_⟩
  · rw [Nat.sub_zero]
    have hsize : (red B K X).card ≤ X.card := Finset.card_image_le
    exact hsize.trans hX.size
  intro l _ hld L hL
  rw [Nat.sub_zero]
  let J := L.comap (proj B K)
  have hrk : finrank ℝ J = l+e+2 := NullAdjacency16.preimage_rank hs hn hK hL
  have htr : inside (red B K X) L ⊆ (inside X J).image (Submodule.map (proj B K)) := by
    intro H hH
    obtain ⟨hm,hHL⟩ := mem_inside.mp hH
    obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_image.mpr ⟨U,mem_inside.mpr ⟨hu,map_le_iff_le_comap.mp hHL⟩,rfl⟩
  apply (Finset.card_le_card htr).trans
  apply Finset.card_image_le.trans
  by_cases hne : (inside X J).Nonempty
  · obtain ⟨U,hU⟩ := hne
    obtain ⟨hu,hUJ⟩ := mem_inside.mp hU
    have hJ : RealCanon B (e+l) J := nonflat_extension (hX.mem_carrier _ hu) (hstar U hu).2 hUJ (by omega)
    simpa using hX.cap (e+l) (by omega) (by omega) J hJ
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

omit [FiniteDimensional ℝ V] in
/-- .                                                                               -/
theorem flags_inside {X Y : Finset (Space V)} (hstar : ∀ U ∈ X, K ≤ U) :
    flags (Perp B) X Y = flags (Perp B) X (inside Y (B.orthogonal K)) := by
  ext z
  simp only [mem_flags,mem_inside]
  constructor
  · rintro ⟨hx,hy,hf⟩
    exact ⟨hx,⟨hy,hf.trans (LinearMap.BilinForm.orthogonal_le (hstar _ hx))⟩,hf⟩
  · exact fun h => ⟨h.1,h.2.1.1,h.2.2⟩

/-- .                                                                               
                                                                                           
                                                                            -/
theorem star_bound {d e : ℕ} {ε : ℝ} (he : e < d) (hε : 0 ≤ ε)
    (witt : TermClaim RealCanon .witt (d-e) d 0 0 ε)
    (neg : ∀ r ≤ e, TermClaim RealCanon .neg (d-e) (d-r) 0 0 ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (Q : QuadraticForm ℝ E), finrank ℝ E = 2*d+2 → sigPos Q = d+1 → sigNeg Q = d+1 →
    ∀ (K : Space E), finrank ℝ K = e+1 → ∀ (R : ℕ), 1 ≤ R →
    ∀ (X Y : Finset (Space E)), Good (RealCanon (associated Q)) d e R X →
    Good (RealCanon (associated Q)) d 0 R Y → (∀ U ∈ X, K ≤ U ∧ finrank ℝ U = e+2) →
    ((flags (Perp (associated Q)) X Y).card : ℝ) ≤ C * price (d-e) d R ε := by
  obtain ⟨C,hC,H⟩ := NonNullOrient16.oriented_point_bound he hε witt neg
  refine ⟨C,hC,?_⟩
  intro E _ _ _ Q hd hp hn K hK R hR X Y hX hY hstar
  by_cases hne : X.Nonempty
  · let B : LinearMap.BilinForm ℝ E := associated Q
    let W := B.orthogonal K
    let A := Q.restrict W
    have hsym : B.IsSymm := ⟨QuadraticMap.associated_isSymm ℝ Q⟩
    have hnd : B.Nondegenerate := NonNullInertia16.split_nondegenerate hd hp hn
    have hrW : finrank ℝ W = d-e+d+1 := (NonNullInertia16.split_inertia he.le hd hp hn hK).1
    obtain ⟨hr,cases⟩ := NonNullInertia16.star_cases he.le hd hp hn hK hne hX.mem_carrier hstar
    have hb := H W A hrW R hR (red B K X) (CarrierSubtype16.blue W Y) (good_red hsym hnd hK hX hstar)
      (CarrierSubtype16.good_blue_restrict Q W hY) hr (by
        rcases cases with hw | ⟨T,hT,hrad,hp,hn,hreps⟩
        · exact Or.inl hw
        · refine Or.inr ⟨T,hT,hrad,hp,hn,?_⟩
          intro L hL hk
          obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp hL
          exact hreps U hu hk)
    have hs := fun U hu => (hstar U hu).1
    rw [flags_inside hs,CarrierSubtype16.card_perp_flags _ _ _ _ (map_inj_on_star hsym hnd hs)]
    exact hb
  · have h := Finset.not_nonempty_iff_eq_empty.mp hne
    subst X
    have hp' := mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg R) (((d-e+d-1:ℕ):ℝ)+ε))
    simpa only [price,flags,Finset.empty_product,Finset.filter_empty,Finset.card_empty,Nat.cast_zero] using hp'

end Erdos1083.NonNullStar16
