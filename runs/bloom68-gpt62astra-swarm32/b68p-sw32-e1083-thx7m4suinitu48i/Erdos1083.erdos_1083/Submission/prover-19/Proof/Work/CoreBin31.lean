import Submission.Proof.Work.CoreSample31
import Submission.Proof.Work.CoreHigh31
import Submission.Proof.Work.CoreMasks31

/-!
.                                                   

                                                                                    
                                                                                   
                                                                                        
                                                                                       
                                                                                 
-/

namespace Erdos1083.CoreBin31

open Finset Module QuadraticMap PolarClaims5 CoreSetup31
open CoreSample31 (fiberCard BlueSafe)

section
variable {A : Type} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
variable (Q : QuadraticForm ℝ A) (K : Space A) {e d k t R L : ℕ}

omit [FiniteDimensional ℝ A] in
open Classical in
/-- .                                                                            
                      -/
theorem mass_inside (Z : Finset (Space A)) (hZ : ∀ U ∈ Z, U ≤ H Q K) (J : Space (W Q K)) :
    ∑ T ∈ inside (Z.image (push Q K)) J, fiberCard Z (push Q K) T = (inside Z (lift Q K J)).card := by
  classical
  calc
    _ = (Z.filter fun U => push Q K U ∈ inside (Z.image (push Q K)) J).card :=
      sum_card_fiberwise_eq_card_filter _ _ _
    _ = _ := by
      apply congrArg Finset.card
      ext U
      simp only [mem_filter,mem_inside]
      exact ⟨fun h => ⟨h.1,(push_le_iff Q K (hZ _ h.1) J).1 h.2.2⟩,
        fun h => ⟨h.1, mem_image_of_mem _ h.1,(push_le_iff Q K (hZ _ h.1) J).2 h.2⟩⟩

open Classical in
/-- .                                                                            
                                                         -/
theorem weighted_image (hK : K ≤ H Q K) (hr : finrank ℝ K = k)
    (het : e ≤ t+k) (ht : t < d-k) (hR : 1 ≤ R)
    (Z : Finset (Space A)) (hZ : Good (RealCanon (associated Q)) d e R Z)
    (hbin : ∀ U ∈ Z, U ≤ H Q K ∧ ¬U ≤ K ∧ e-finrank ℝ (U ⊓ K : Space A) = t) :
    GoodSample13.WeightedGood (RealCanon (associated (quotQ Q K hK))) (d-k) t R 1 (d-e)
      (Z.image (push Q K)) (fun T => (fiberCard Z (push Q K) T : ℝ) / (R^(k+t-e) : ℕ)) := by
  classical
  rw [associated_quotQ]
  have hmem (T) (hT : T ∈ Z.image (push Q K)) : RealCanon (C Q K hK) t T := by
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hT
    obtain ⟨hH,hnot,hord⟩ := hbin U hU
    rw [← hord]
    exact CoreCarrier31.carrier_project_from (H Q K) K _ (C_project_project Q K hK)
      (CorePairing21.ker_project _ K) (hZ.mem_carrier U hU) hH hnot
  have htr (l) (htl : t ≤ l) (hl : l < d-k) (J) (hJ : RealCanon (C Q K hK) l J) :
      ∑ T ∈ inside (Z.image (push Q K)) J, fiberCard Z (push Q K) T ≤ R^(l+k-e) := by
    rw [mass_inside Q K Z (fun U hU => (hbin U hU).1)]
    apply hZ.cap (l+k) (by omega) (by omega)
    rw [← hr]
    exact (CoreCarrier31.carrier_lift_iff (H Q K) K _ (C_project_project Q K hK)
      (CorePairing21.project_surjective _ _) (CorePairing21.ker_project _ _) hK J l).2 hJ
  refine WeightPrice13.of_counts (R^(k+t-e)) (pow_pos hR _) (fiberCard Z (push Q K)) ?_
    hmem ?_ (card_image_le.trans hZ.size) ?_ ?_
  · intro T hT
    calc
      _ ≤ ∑ T' ∈ inside (Z.image (push Q K)) T, fiberCard Z (push Q K) T' :=
        single_le_sum (f := fiberCard Z (push Q K)) (fun _ _ => Nat.zero_le _) (mem_inside.mpr ⟨hT,le_rfl⟩)
      _ ≤ _ := by simpa only [Nat.add_comm k t] using htr t le_rfl ht T (hmem T hT)
  · intro J hJ
    apply card_le_one_iff_subset_singleton.mpr
    refine ⟨J,fun T hT => mem_singleton.mpr ?_⟩
    obtain ⟨hT,hle⟩ := mem_inside.mp hT
    exact QuadricCore.Carrier.eq_of_le_of_same_order (hmem T hT) hJ (C_isSymm Q K hK) hle
  · rw [← card_eq_sum_card_image (push Q K) Z, mul_one, ←pow_add]
    simpa only [show (k+t-e)+(d-k-t)=d-e by omega] using hZ.size
  · intro l htl hl J hJ
    rw [mul_one,←pow_add,show (k+t-e)+(l-t)=l+k-e by omega]
    exact htr l htl.le hl J hJ

open Classical in
/-- .                                                                                    
                                                                                     -/
theorem protected_image (hK : K ≤ H Q K) (hr : finrank ℝ K = k) (hk : k ≤ d)
    (Y : Finset (Space A)) (hY : ∀ V ∈ Y, V ≤ H Q K) (S : Finset (Space A × Space A))
    (hS : ∀ z ∈ S, z.1 ≤ H Q K ∧ z.2 ≤ H Q K ∧ Perp (associated Q) z.1 z.2)
    (hsafe : ∀ z ∈ S, ∀ M, MaxNull (associated Q) d M → z.1 ≤ M → z.2 ≤ M → ¬Rich Y (d-k) R L M) :
    BlueSafe (associated (quotQ Q K hK)) (d-k) R L (Y.image (push Q K)) (S.image (Prod.map (push Q K) (push Q K))) := by
  classical
  rw [associated_quotQ]
  intro w hw
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
  obtain ⟨hx,hy,hperp⟩ := hS z hz
  refine ⟨(perp_iff_push Q K hK hx hy).1 hperp,?_⟩
  intro M hm h1 h2 rich
  have h := hsafe z hz _ ((maxNull_lift_iff Q K hK hr hk M).2 hm)
    ((push_le_iff Q K hx M).1 h1) ((push_le_iff Q K hy M).1 h2)
  apply h
  unfold Rich at rich ⊢
  rw [← image_inside Q K Y hY M] at rich
  exact rich.trans_le card_image_le

end

/-- .                                                       -/
theorem restore_price {d e k t R : ℕ} (ε : ℝ) (hR : 1 ≤ R) (hk : k < d) (ht : t < d-k)
    (he : e ≤ t+k) :
    (R^(k+t-e) : ℕ) * price (d-k-t) (d-k) R ε = price (d-e) (d-k) R ε := by
  have hp : 0 < (R:ℝ) := by exact_mod_cast hR
  have hm : ((k+t-e)+((d-k-t)+(d-k)-1)) = (d-e)+(d-k)-1 := by omega
  unfold price
  rw [Nat.cast_pow, ←Real.rpow_natCast, ←Real.rpow_add hp, ←add_assoc, ←Nat.cast_add, hm]

/-- .                                                                        
                                                                            -/
theorem low_price {d e k t L : ℕ} {ε : ℝ} (hk : k < d) (ht : t < d-k) (he : e ≤ t+k)
    (lower : SplitClaim RealCanon (d-k) t 0 L ε) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (A : Type) [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
      (Q : QuadraticForm ℝ A) (K : Space A) (_hK : K ≤ H Q K), finrank ℝ A = 2*d+2 → sigPos Q = d+1 →
      sigNeg Q = d+1 → finrank ℝ K = k → ∀ R : ℕ, 1 ≤ R → ∀ (Z Y : Finset (Space A)),
      Good (RealCanon (associated Q)) d e R Z → Good (RealCanon (associated Q)) d k R Y →
      (∀ V ∈ Y, K ≤ V ∧ Perp (associated Q) V V) →
      (∀ U ∈ Z, U ≤ H Q K ∧ ¬U ≤ K ∧ e-finrank ℝ (U ⊓ K : Space A) = t) →
      ∀ S : Finset (Space A × Space A), S ⊆ flags (Perp (associated Q)) Z Y →
      (∀ z ∈ S, ∀ M, MaxNull (associated Q) d M → z.1 ≤ M → z.2 ≤ M → ¬Rich Y (d-k) R L M) →
      (S.card:ℝ) ≤ C₀ * price (d-e) (d-k) R ε := by
  classical
  obtain ⟨C₀,hC,en⟩ := CoreSample31.integral_price ht lower d
  refine ⟨C₀,hC,?_⟩
  intro A _ _ _ Q K hK hN hp hn hr R hR Z Y hZ hY hstar hbin S hS hsafe
  obtain ⟨hN',hp',hn'⟩ := split_quotient Q K hK hN hp hn hr hk.le
  have hyH (V) (hV : V ∈ Y) : V ≤ H Q K := fun _ hv l hl => (hstar V hV).2 hv l ((hstar V hV).1 hl)
  have inj : Set.InjOn (push Q K) (Y : Set (Space A)) := (push_injOn Q K).mono
    (show (Y : Set (Space A)) ⊆ Set.Icc K (H Q K) from fun V hV => ⟨(hstar V hV).1,hyH V hV⟩)
  have hm := en (W Q K) (quotQ Q K hK) hN' hp' hn' R hR (d-e) (Nat.sub_le _ _) Z Y (push Q K)
    (push Q K) (Y.image (push Q K)) (R^(k+t-e) : ℕ) S (by positivity)
    (fun z hz => mem_product.mpr ⟨(mem_flags.mp (hS hz)).1,(mem_flags.mp (hS hz)).2.1⟩)
    inj Subset.rfl
    (weighted_image Q K hK hr he ht hR Z hZ hbin) (CoreMasks31.blue_good Q K hK hr Y hY hstar)
    (protected_image Q K hK hr hk.le Y hyH S (fun z hz => by
      obtain ⟨h1,h2,hp2⟩ := mem_flags.mp (hS hz)
      exact ⟨(hbin _ h1).1,hyH _ h2,hp2⟩) hsafe)
  calc _ ≤ _ := hm
       _ = C₀ * ((R^(k+t-e):ℕ) * price (d-k-t) (d-k) R ε) := by ring
       _ = _ := by rw [restore_price ε hR hk ht he]

end Erdos1083.CoreBin31
