import Submission.Proof.Work.RadicalClaim22
import Submission.Proof.Work.NonNullInertia16

/-! .                                                                        

                                                                                     
                                                                                    
                                                                              
                                                                                 
                                                                                    
-/

noncomputable section
namespace Erdos1083.NonNullOrient16
open Module (finrank)
open QuadraticMap Submodule PolarClaims5

section Quotient
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- .                                                                                
                                                                    -/
theorem dualMap_lift_associated (Q : QuadraticForm ℝ W) {L : Space W} (hL : L ≤ Q.radical) (v : W) :
    L.mkQ.dualMap (associated (Q.lift L hL) (L.mkQ v)) = associated Q v := by
  ext w
  exact (LinearMap.congr_fun (LinearMap.congr_fun (associated_comp ℝ (Q.lift L hL) L.mkQ) v) w).symm

/-- .                                                                                            
                                                          -/
theorem point_kills_radical (Q : QuadraticForm ℝ W) {U : Space (Dual W)} (hline : LinearCarrier 0 U)
    {v : W} (hv : Q v < 0) (hmem : associated Q v ∈ U) : U ≤ Q.radical.dualAnnihilator := by
  have hn : associated Q v ≠ 0 := by
    intro h0
    have hz := LinearMap.congr_fun h0 v
    change associated Q v v = 0 at hz
    rw [associated_eq_self_apply] at hz
    exact hv.ne hz
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hline hmem hn, span_singleton_le_iff_mem,
    ← range_dualMap_mkQ_eq]
  exact ⟨_, dualMap_lift_associated Q le_rfl v⟩

/-- .                                                                                      
                                                                                         -/
theorem admissible_neg_quotient [FiniteDimensional ℝ W] {a b : ℕ} (Q : QuadraticForm ℝ W)
    {X : Finset (Space (Dual W))} (hp : sigPos Q = a) (hn : sigNeg Q = b+1)
    (hreps : ∀ U ∈ X, ∃ v : W, Q v < 0 ∧ associated Q v ∈ U) :
    Admissible .neg a b (Q.lift Q.radical le_rfl) (RadicalClaim22.red Q.radical.mkQ X) := by
  classical
  obtain ⟨hpq, hnq, _⟩ := CoreSignature.inertia_quotient Q (le_refl _)
  refine ⟨hpq.trans hp, hnq.trans hn, ?_⟩
  intro Z hZ
  obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hZ
  obtain ⟨v,hv,hvU⟩ := hreps U hU
  exact ⟨Q.radical.mkQ v, hv, show Q.radical.mkQ.dualMap _ ∈ U by
    rw [dualMap_lift_associated]; exact hvU⟩

end Quotient

/-- .                                                                                    
                                                                                            
                                                      -/
theorem neg_bound {a d r : ℕ} {ε : ℝ} (ha : 0 < a) (hrd : r < d) (hε : 0 ≤ ε)
    (lower : TermClaim RealCanon .neg a (d-r) 0 0 ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : Type) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
      (Q : QuadraticForm ℝ W), finrank ℝ Q.radical = r → sigPos Q = a → sigNeg Q = d+1-r →
      ∀ R : ℕ, 1 ≤ R → ∀ (X : Finset (Space (Dual W))) (Y : Finset (Space W)),
        Good LinearCarrier a 0 R X → Good (RealCanon (associated Q)) d 0 R Y →
        (∀ U ∈ X, ∃ v : W, Q v < 0 ∧ associated Q v ∈ U) →
        ((flags Annihilates X Y).card : ℝ) ≤ C * price a d R ε := by
  obtain ⟨C,hC,H⟩ := RadicalClaim22.collapse_bound (r := r) .neg ha (Nat.sub_pos_of_lt hrd) hε lower
  refine ⟨C,hC,?_⟩
  intro W _ _ _ Q hr hp hn R hR X Y hX hY hreps
  let F := Q.radical
  let π := F.mkQ
  let q := Q.lift F le_rfl
  have hker : π.ker = F := F.ker_mkQ
  have hs := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  have hdim : finrank ℝ (W ⧸ F) = a+(d-r)+1 := by
    have hd := F.finrank_quotient_add_finrank
    dsimp only [F] at hd ⊢
    omega
  have hsig : sigNeg Q = d-r+1 := by omega
  have hsum : d-r+r = d := by omega
  have hkill (U) (hU : U ∈ X) : U ≤ π.ker.dualAnnihilator := by
    obtain ⟨v,hv,hvU⟩ := hreps U hU
    rw [hker]
    exact point_kills_radical Q (hX.mem_carrier _ hU) hv hvU
  have hform (x y : W) : associated Q x y = associated q (π x) (π y) :=
    (LinearMap.congr_fun (dualMap_lift_associated Q (le_refl F) x) y).symm
  have hh := H W (W ⧸ F) π F.mkQ_surjective (by rw [hker]; exact hr) (associated Q) q hform hdim
    R hR X Y hX (by simpa only [hsum] using hY) hkill (admissible_neg_quotient Q hp hsig hreps)
  simpa only [Nat.sub_zero,hsum] using hh

/-- .                                                                                 
                                                                                     
                        -/
theorem neg_bound_uniform {a d e : ℕ} {ε : ℝ} (ha : 0 < a) (he : e < d) (hε : 0 ≤ ε)
    (lower : ∀ r ≤ e, TermClaim RealCanon .neg a (d-r) 0 0 ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : Type) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
      (Q : QuadraticForm ℝ W), finrank ℝ Q.radical ≤ e → sigPos Q = a → sigNeg Q = d+1-finrank ℝ Q.radical →
      ∀ R : ℕ, 1 ≤ R → ∀ (X : Finset (Space (Dual W))) (Y : Finset (Space W)),
        Good LinearCarrier a 0 R X → Good (RealCanon (associated Q)) d 0 R Y →
        (∀ U ∈ X, ∃ v : W, Q v < 0 ∧ associated Q v ∈ U) →
        ((flags Annihilates X Y).card : ℝ) ≤ C * price a d R ε := by
  classical
  have bounds (j : Fin (e+1)) := neg_bound ha (r := j.val) (by have := j.isLt; omega) hε
    (lower j (by have := j.isLt; omega))
  choose C hC H using bounds
  let M := ∑ j, C j
  have hle (j) : C j ≤ M := Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ j)
  refine ⟨M, (hC 0).trans_le (hle 0), ?_⟩
  intro W _ _ _ Q hr hp hn R hR X Y hX hY hreps
  let j : Fin (e+1) := ⟨finrank ℝ Q.radical, by omega⟩
  exact (H j W Q rfl hp hn R hR X Y hX hY hreps).trans
    (mul_le_mul_of_nonneg_right (hle j) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

section Orientation
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- .                                                                         -/
theorem perp_neg (B : LinearMap.BilinForm ℝ V) (U S : Space V) : Perp (-B) U S ↔ Perp B U S := by
  simp only [perp_iff, LinearMap.neg_apply, neg_eq_zero]

theorem flags_perp_neg (B : LinearMap.BilinForm ℝ V) (X Y : Finset (Space V)) :
    flags (Perp (-B)) X Y = flags (Perp B) X Y := by
  ext z
  simp only [mem_flags, perp_neg]

/-- .                                                                                      -/
theorem ordinary_neg (B : LinearMap.BilinForm ℝ V) (d e f R L : ℕ) (X Y : Finset (Space V)) :
    ordinary (-B) d e f R L X Y = ordinary B d e f R L X Y := by
  ext z
  simp only [ordinary, mem_flags, perp_neg, Exempt, MaxNull]

/-- .                                                                                        -/
theorem good_oriented {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {Q T : QuadraticForm ℝ W} (hor : T = Q ∨ T = -Q) {b f R : ℕ} {Y : Finset (Space W)}
    (hY : Good (RealCanon (associated Q)) b f R Y) : Good (RealCanon (associated T)) b f R Y := by
  rcases hor with rfl | rfl
  · exact hY
  · rwa [NonNullInertia16.realCanon_neg]

open Classical in
/-- .                                                                                        -/
theorem card_flags_partition {W : Type*} [AddCommGroup W] [Module ℝ W] (rel : Space V → Space W → Prop)
    (p : Space V → Prop) (X : Finset (Space V)) (Y : Finset (Space W)) :
    (flags rel (X.filter p) Y).card + (flags rel (X.filter fun U => ¬ p U) Y).card = (flags rel X Y).card := by
  classical
  have hf (q : Space V → Prop) [DecidablePred q] [DecidablePred fun z : Space V × Space W => q z.1] :
      flags rel (X.filter q) Y = (flags rel X Y).filter fun z => q z.1 := by
    ext z; simp only [mem_flags, Finset.mem_filter]; tauto
  rw [hf p, hf (fun U => ¬ p U)]
  exact Finset.card_filter_add_card_filter_not _

end Orientation

/-- .                                                                                     
                                                                                            
                                                                                           
                                                                                         
                               -/
theorem oriented_point_bound {d e : ℕ} {ε : ℝ} (he : e < d) (hε : 0 ≤ ε)
    (witt : TermClaim RealCanon .witt (d-e) d 0 0 ε)
    (neg : ∀ r ≤ e, TermClaim RealCanon .neg (d-e) (d-r) 0 0 ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : Type) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
      (A : QuadraticForm ℝ W), finrank ℝ W = d-e+d+1 → ∀ R : ℕ, 1 ≤ R →
      ∀ (X : Finset (Space (Dual W))) (Y : Finset (Space W)),
        Good LinearCarrier (d-e) 0 R X → Good (RealCanon (associated A)) d 0 R Y →
        finrank ℝ A.radical ≤ e →
        (d-e < min (sigPos A) (sigNeg A) ∨
          ∃ T : QuadraticForm ℝ W, (T = A ∨ T = -A) ∧ T.radical = A.radical ∧
            sigPos T = d-e ∧ sigNeg T = d+1-finrank ℝ A.radical ∧
            ∀ U ∈ X, U ≤ T.radical.dualAnnihilator → ∃ v : W, T v < 0 ∧ associated T v ∈ U) →
        ((flags Annihilates X Y).card : ℝ) ≤ C * price (d-e) d R ε := by
  classical
  obtain ⟨N,hN,HN⟩ := neg_bound_uniform (Nat.sub_pos_of_lt he) he hε neg
  obtain ⟨K,hK,HW⟩ := witt
  refine ⟨K+N,add_pos hK hN,?_⟩
  intro W _ _ _ A hdim R hR X Y hX hY hr cases
  rcases cases with hi | ⟨T,hor,hrad,hp,hn,hrep⟩
  · have h := HW W A hdim R hR X Y hX hY ⟨hi.le, Or.inl hi⟩
    simp only [Nat.sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hN.le)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · let p (U : Space (Dual W)) := U ≤ T.radical.dualAnnihilator
    let Xn := X.filter p
    let Xt := X.filter fun U => ¬ p U
    have hYT := good_oriented hor hY
    have hneg := HN W T (hrad ▸ hr) hp (by rwa [hrad]) R hR Xn Y
      (hX.mono (X.filter_subset p)) hYT fun U hU =>
        hrep U (Finset.mem_filter.mp hU).1 (Finset.mem_filter.mp hU).2
    have had : Admissible .witt (d-e) d T Xt :=
      ⟨le_min hp.ge (by omega), Or.inr fun U hU => (Finset.mem_filter.mp hU).2⟩
    have htrans := HW W T hdim R hR Xt Y (hX.mono (X.filter_subset _)) hYT had
    simp only [Nat.sub_zero] at htrans
    have hsplit : ((flags Annihilates Xn Y).card : ℝ) + (flags Annihilates Xt Y).card =
        (flags Annihilates X Y).card := by exact_mod_cast card_flags_partition Annihilates p X Y
    rw [← hsplit]
    calc
      _ ≤ N * price (d-e) d R ε + K * price (d-e) d R ε := add_le_add hneg htrans
      _ = _ := by ring

end Erdos1083.NonNullOrient16
