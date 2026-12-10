import Submission.Proof.Work12.BlueNegLift
import Submission.Proof.Work12.BlueWittGeometry

/-! # The blue budget-one case of both compressed polar estimates

For both `.witt` and `.neg`, all incidences have a direct accounting when `B-f=1`.
The actual blue columns are divided into the nonnull columns (a proper red flat) and
incident null columns. In the latter case the donor count is controlled by small-list
packing of a two-color family with true codimension-two red overlap; at most two
tags per null blue column are needed. No higher-dimensional incidence estimate enters.
-/

namespace Erdos1083.BlueBase
open Finset Module QuadraticMap PolarClaims5
open QuadricCore (TotallyNull Carrier)

/-- A linear cap applies to any vector subspace whose rank is at most `k+1`,
including the case of rank too small to contain a single red object. -/
theorem linear_cap {D : Type*} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    {X : Finset (Space D)} {P e k R : ℕ} (hX : Good LinearCarrier P e R X)
    (hR : 1 ≤ R) (hk : k < P) (J : Space D) (hJ : finrank ℝ J ≤ k+1) :
    (inside X J).card ≤ R^(k-e) := by
  by_cases ht : e+1 ≤ finrank ℝ J
  · let l := finrank ℝ J - 1
    have he : e ≤ l := by dsimp [l]; omega
    have hl : l ≤ k := by dsimp [l]; omega
    exact (hX.cap l he (hl.trans_lt hk) J (show finrank ℝ J = l+1 by dsimp [l]; omega)).trans
      (Nat.pow_le_pow_right hR (by omega))
  · have h0 : inside X J = ∅ := by
      apply eq_empty_of_forall_notMem
      intro U hU
      obtain ⟨hUX,hle⟩ := mem_inside.mp hU
      exact ht ((show finrank ℝ U = e+1 from hX.mem_carrier U hUX).ge.trans (Submodule.finrank_mono hle))
    simp [h0]

open Classical in
/-- Colored packing including the small traces, at a list-size cap `2 R` and a
one-unit codimension improvement on each off-diagonal pair. -/
theorem small_list_packing {D ι : Type*} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    {X : Finset (Space D)} {P e R : ℕ} (hX : Good LinearCarrier P e R X)
    (hR : 1 ≤ R) (ha : 2 ≤ P-e) (I : Finset ι) (color : ι → Bool) (A : ι → Finset (Space D))
    (hI : I.card ≤ 2*R) (hsub : ∀ i ∈ I, A i ⊆ X)
    (hov : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → color i = color j →
      ∃ W : Space D, finrank ℝ W + 1 ≤ P ∧ A i ∩ A j ⊆ inside X W) :
    (∑ i ∈ I, (A i).card) ≤ 8*R^(P-e) := by
  let a := R^(P-e-1)
  have hra : R*a = R^(P-e) := by
    dsimp only [a]; nth_rw 2 [show P-e = (P-e-1)+1 by omega]; rw [pow_succ,mul_comm]
  have side : CliqueMerge.SideBounds I X A color R a := by
    refine ⟨hsub, hX.size.trans_eq hra.symm, R^(P-e-2), ?_, ?_⟩
    · dsimp only [a]; rw [show P-e-1 = (P-e-2)+1 by omega, pow_succ,mul_comm]
    · intro i hi j hj hne hcol
      obtain ⟨W,hW,hcard⟩ := hov i hi j hj hne hcol
      apply (card_le_card hcard).trans
      rw [show P-e-2=P-2-e by omega]
      exact linear_cap hX hR (show P-2<P by omega) W (by omega)
  let H := I.filter fun i => 2*a ≤ (A i).card
  have hh := ((side.of_subset (filter_subset _ _ : H ⊆ I)).of_rich univ
    (fun _ _ => mem_univ _) (fun i hi => (mem_filter.mp hi).2)).1
  rw [card_univ,Fintype.card_bool] at hh
  have small : (∑ i ∈ I \ H, (A i).card) ≤ 4 * R * a := by
    calc
      _ ≤ (I\H).card * (2*a) := sum_le_card_nsmul _ _ _ (by
        intro i hi
        have h := mem_sdiff.mp hi
        exact le_of_not_ge (fun hr => h.2 (mem_filter.mpr ⟨h.1,hr⟩)))
      _ ≤ (2*R) * (2*a) := Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans hI)
      _ = _ := by ring
  rw [← sum_sdiff (f := fun i => (A i).card) (filter_subset _ _ : H ⊆ I), ← hra]
  exact (Nat.add_le_add small hh).trans_eq (by ring)

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private theorem flags_le_of_cols (X : Finset (Space (Dual V))) (Y : Finset (Space V)) :
    (flags Annihilates X Y).card ≤ ∑ S ∈ Y, (inside X S.dualAnnihilator).card := by
  classical
  let t := fun S : Space V => (inside X S.dualAnnihilator).image (fun U => (U,S))
  have hsub : flags Annihilates X Y ⊆ Y.biUnion t := by
    rintro ⟨U,S⟩ h
    obtain ⟨hx,hy,hi⟩ := mem_flags.mp h
    exact mem_biUnion.mpr ⟨S,hy,mem_image.mpr ⟨U,mem_inside.mpr ⟨hx,hi⟩,rfl⟩⟩
  exact (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))

open Classical in
private theorem null_price {P B e R : ℕ} (Q : QuadraticForm ℝ V) (hd : finrank ℝ V = P+B+1)
    (m : Mode) (hPB : P ≤ B) (ha : 2 ≤ P-e) (hR : 1 ≤ R)
    {X : Finset (Space (Dual V))} {Y : Finset (Space V)} (hX : Good LinearCarrier P e R X)
    (hY : ∀ S ∈ Y, finrank ℝ S = B ∧ TotallyNull (associated Q) S ∧ ∃ U ∈ X, U ≤ S.dualAnnihilator)
    (hsize : Y.card ≤ R) (hA : Admissible m P B Q X) :
    (flags Annihilates X Y).card ≤ 8*R^(P-e) := by
  cases m with
  | witt =>
    obtain ⟨color,hcol⟩ := BlueWittGeometry.exists_color Q (by omega) hd hA hY
    refine (flags_le_of_cols X Y).trans <| small_list_packing hX hR ha Y color
      (fun S => inside X S.dualAnnihilator) (by omega) (fun _ _ _ h => (mem_inside.mp h).1) ?_
    intro i hi j hj hne hc
    obtain h0 | hW := hcol i hi j hj hne hc
    · exact ⟨⊥, by simp; omega, h0 ▸ empty_subset _⟩
    · refine ⟨(i⊔j : Space V).dualAnnihilator, hW, ?_⟩
      intro U hU
      obtain ⟨hi,hj⟩ := mem_inter.mp hU
      exact mem_inside.mpr ⟨(mem_inside.mp hi).1, Submodule.dualAnnihilator_sup_eq i j ▸
        le_inf (mem_inside.mp hi).2 (mem_inside.mp hj).2⟩
  | neg =>
    rcases Y.eq_empty_or_nonempty with rfl | ⟨S,hS⟩
    · have h := flags_le_of_cols X (∅ : Finset (Space V)); simpa using h.trans (Nat.zero_le _)
    · have hidx : sigNeg Q = B+1 := hA.2.1
      have hbound := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -Q) (V := S) (by
        intro s hs
        have h0 : Q s = 0 := (associated_eq_self_apply ℝ Q s).symm.trans ((hY S hS).2.1 s hs s hs)
        simp [h0])
      rw [sigPos_neg, hidx, (hY S hS).1, hd] at hbound
      obtain rfl : B = P := by omega
      obtain ⟨I,χ,A,H⟩ := BlueNegLift.exists_tags_of_admissible Q (by omega) hd hA
        (fun S hS => ⟨(hY S hS).1, (hY S hS).2.1⟩)
      rw [H.flags_eq]
      exact card_biUnion_le.trans <| (sum_le_sum fun _ _ => card_image_le).trans <|
        small_list_packing hX hR ha I χ A (H.card_le.trans (Nat.mul_le_mul_left _ hsize))
          H.donors_subset H.overlap

/-- Epsilon-free count on both compressed modes, with an arbitrary-rank good red family. -/
theorem card_flags_b_one {P B e f R : ℕ} (Q : QuadraticForm ℝ V) (m : Mode) (hPB : P ≤ B)
    (hb : B-f = 1) (he : e < P) (hd : finrank ℝ V = P+B+1) (hR : 1 ≤ R)
    {X : Finset (Space (Dual V))} {Y : Finset (Space V)} (hX : Good LinearCarrier P e R X)
    (hY : Good (RealCanon (associated Q)) B f R Y) (hA : Admissible m P B Q X) :
    (flags Annihilates X Y).card ≤ 9 * R^(P-e) := by
  classical
  have hsize : Y.card ≤ R := by simpa [hb] using hY.size
  have hr (S) (hS : S∈Y) : Carrier (associated Q) f S := hY.mem_carrier S hS
  by_cases ha : P-e = 1
  · have hh := card_flags_a_one ha hPB (by omega : f<B) hd hR hX hY hA
    rw [ha, hb, pow_one] at *; omega
  let Z := Y.filter fun S => TotallyNull (associated Q) S ∧ ∃ U ∈ X, U ≤ S.dualAnnihilator
  let N := Y.filter fun S => ¬TotallyNull (associated Q) S
  have hsplit : flags Annihilates X Y ⊆ flags Annihilates X Z ∪ flags Annihilates X N := by
    rintro ⟨U,S⟩ hz
    obtain ⟨hx,hy,hi⟩ := mem_flags.mp hz
    by_cases h : TotallyNull (associated Q) S
    · exact mem_union_left _ (mem_flags.mpr ⟨hx,mem_filter.mpr ⟨hy,h,U,hx,hi⟩,hi⟩)
    · exact mem_union_right _ (mem_flags.mpr ⟨hx,mem_filter.mpr ⟨hy,h⟩,hi⟩)
  have hZ : (flags Annihilates X Z).card ≤ 8 * R^(P-e) := by
    apply null_price Q hd m hPB (by omega) hR hX _ ((card_le_card (filter_subset ..)).trans hsize) hA
    intro S hS
    obtain ⟨hS',hn,hi⟩ := mem_filter.mp hS
    refine ⟨?_,hn,hi⟩
    rcases hr S hS' with h | ⟨⟨G⟩,_⟩
    · omega
    · exact (G.not_totallyNull_restrict hn).elim
  have hN : (flags Annihilates X N).card ≤ R^(P-e) := by
    apply (flags_le_of_cols X N).trans
    calc
      _ ≤ N.card * R^(P-1-e) := sum_le_card_nsmul _ _ _ (by
        intro S hS
        obtain ⟨hs, hns⟩ := mem_filter.mp hS
        obtain ⟨_,hfull⟩ := (hr S hs).resolve_left fun h => hns h.1
        have hdS := Subspace.finrank_add_finrank_dualAnnihilator_eq S
        rw [hfull, hd] at hdS
        have hD : finrank ℝ S.dualAnnihilator = P := by omega
        exact linear_cap hX hR (show P-1<P by omega) S.dualAnnihilator
          (hD.trans_le (by omega)))
      _ ≤ R * R^(P-1-e) := Nat.mul_le_mul_right _ ((card_le_card (filter_subset ..)).trans hsize)
      _ = _ := by rw [show P-e=(P-1-e)+1 by omega, pow_succ, mul_comm]
  exact (card_le_card hsplit).trans ((card_union_le ..).trans ((Nat.add_le_add hZ hN).trans_eq (by ring)))

end Erdos1083.BlueBase

namespace Erdos1083.PolarClaims5

/-- The blue budget-one base of the compressed (`TermClaim`) recurrence, with the
coefficient fixed before the ambient form, radius, admissibility, or labels. -/
theorem termClaim_b_one (m : Mode) {P B e f : ℕ} {ε : ℝ}
    (hPB : P ≤ B) (hb : B-f=1) (he : e<P) (hε : 0 ≤ ε) : TermClaim RealCanon m P B e f ε := by
  refine ⟨9, by norm_num, ?_⟩
  intro V _ _ _ Q hd R hR X Y hX hY hA
  have hr : ((flags Annihilates X Y).card : ℝ) ≤ 9*(R : ℝ)^(P-e) := by
    exact_mod_cast BlueBase.card_flags_b_one Q m hPB hb he hd hR hX hY hA
  refine hr.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [price, hb, show (P-e)+1-1=P-e by omega, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR) (le_add_of_nonneg_right hε)

end Erdos1083.PolarClaims5
