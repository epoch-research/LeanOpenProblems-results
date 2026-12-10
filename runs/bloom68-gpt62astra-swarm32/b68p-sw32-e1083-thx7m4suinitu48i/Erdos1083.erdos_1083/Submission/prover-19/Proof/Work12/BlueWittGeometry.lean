import Submission.Proof.Work12.SplitPacking

/-! # Same-color overlaps of incident null blue spaces in Witt mode

Quotienting by the radical sends every listed blue space to a maximal null in a
balanced nondegenerate space. Distinct images of one color have intersection of
codimension at least two. Equal images of distinct blue spaces occur only at the
Witt boundary; their sum then contains the radical, so no actual red is in both
annihilators.
-/

namespace Erdos1083.BlueWittGeometry

open Module (finrank)
open QuadraticMap PolarClaims5
open QuadricCore (TotallyNull)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Rank-nullity on `S` for the quotient map with kernel `K`. -/
private theorem rank_image (K S : Space V) :
    finrank ℝ (S.map K.mkQ) + finrank ℝ (S ⊓ K : Space V) = finrank ℝ S := by
  have h := (K.mkQ.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at h
  rwa [← Submodule.map_comap_subtype S K, Submodule.finrank_map_subtype_eq]

private theorem null_bounds {Q : QuadraticForm ℝ V} {S : Space V} (hS : ∀ x ∈ S, Q x = 0) :
    sigPos Q + finrank ℝ S ≤ finrank ℝ V ∧ sigNeg Q + finrank ℝ S ≤ finrank ℝ V := by
  refine ⟨QuadraticForm.sigPos_add_finrank_le_of_nonpos (fun x hx => (hS x hx).le), ?_⟩
  exact QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -Q) (V := S)
    (fun x hx => by simp [hS x hx])

private abbrev reduced (Q : QuadraticForm ℝ V) : QuadraticForm ℝ (V ⧸ Q.radical) :=
  Q.lift Q.radical le_rfl

omit [FiniteDimensional ℝ V] in
private theorem radical_reduced (Q : QuadraticForm ℝ V) : (reduced Q).radical = ⊥ := by
  apply eq_bot_iff.mpr
  intro x
  obtain ⟨v, rfl⟩ := Q.radical.mkQ_surjective x
  intro hv
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rw [mem_radical_iff'] at hv ⊢
  exact ⟨hv.1, fun y => hv.2 (Q.radical.mkQ y)⟩

omit [FiniteDimensional ℝ V] in
private theorem null_image {Q : QuadraticForm ℝ V} {S : Space V}
    (hn : TotallyNull (associated Q) S) :
    TotallyNull (associated (reduced Q)) (S.map Q.radical.mkQ) := by
  apply QuadricCore.totallyNull_of_nulls ⟨associated_isSymm ℝ _⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [associated_eq_self_apply]
  exact (associated_eq_self_apply ℝ Q x).symm.trans (hn x hx x hx)

/-- Record exactly what we will need from the surplus/boundary dimension calculation. -/
private structure BlueShape (P B : ℕ) (Q : QuadraticForm ℝ V) (S : Space V) : Prop where
  balanced : sigPos Q = sigNeg Q
  image_rank : finrank ℝ (S.map Q.radical.mkQ) = sigPos Q
  saturation_le : finrank ℝ (S ⊔ Q.radical : Space V) ≤ B + 1
  contains_of_surplus : P < min (sigPos Q) (sigNeg Q) → Q.radical ≤ S

private theorem blueShape {P B : ℕ} {Q : QuadraticForm ℝ V} {S : Space V}
    {X : Finset (Space (Dual V))} (hdim : finrank ℝ V = P + B + 1)
    (hA : Admissible .witt P B Q X) (hS : finrank ℝ S = B)
    (hn : TotallyNull (associated Q) S) (hinc : ∃ U ∈ X, U ≤ S.dualAnnihilator) :
    BlueShape P B Q S := by
  obtain ⟨hw, hred⟩ := hA
  have hp := hw.trans (min_le_left ..)
  have hq := hw.trans (min_le_right ..)
  -- Adjoining the entire radical does not spoil nullity.
  have hz : ∀ z ∈ S ⊔ Q.radical, Q z = 0 := by
    rintro _ hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
    rw [add_comm, (mem_radical_iff'.mp hy).2, ← associated_eq_self_apply ℝ Q]
    exact hn x hx x hx
  obtain ⟨hpos, hneg⟩ := null_bounds hz
  have htotal := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq S Q.radical
  have himg := rank_image Q.radical S
  by_cases hs : P < min (sigPos Q) (sigNeg Q)
  · -- Surplus: both indices are `P+1`, and the radical already lies in `S`.
    have hsle := Submodule.finrank_mono (le_sup_left : S ≤ S ⊔ Q.radical)
    have ep : sigPos Q = P + 1 := by omega
    have en : sigNeg Q = P + 1 := by omega
    have heq : S = S ⊔ Q.radical := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
    exact ⟨ep.trans en.symm, by omega, by omega, fun _ => le_sup_right.trans heq.ge⟩
  · -- Boundary: the incident red prevents `S` from containing the radical.
    obtain ⟨U, hU, hUS⟩ := hinc
    have hk : ¬ Q.radical ≤ S := fun h =>
      hred.resolve_left hs U hU (hUS.trans (Submodule.dualAnnihilator_anti h))
    have hlt := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne le_sup_left (fun e => hk (le_sup_right.trans e.ge)) : S < S ⊔ Q.radical)
    have ep : sigPos Q = P := by omega
    have en : sigNeg Q = P := by omega
    have hsat : finrank ℝ (S ⊔ Q.radical : Space V) = B + 1 := by omega
    have hker : finrank ℝ (S ⊓ Q.radical : Space V) + 1 = finrank ℝ Q.radical := by omega
    exact ⟨ep.trans en.symm, by omega, hsat.le, fun h => (hs h).elim⟩

/-- In the quotient the two inertia indices are forced by a null of half dimension:
     each is at most that half, and the radical contributes nothing to their sum. -/
private theorem reduced_signature {Q : QuadraticForm ℝ V} {d : ℕ} {M : Space (V ⧸ Q.radical)}
    (hdim : finrank ℝ (V ⧸ Q.radical) = 2 * d + 2)
    (hM : MaxNull (associated (reduced Q)) d M) :
    sigPos (reduced Q) = d + 1 ∧ sigNeg (reduced Q) = d + 1 := by
  obtain ⟨hrank, hperp⟩ := hM
  have hn := (perp_iff ..).mp hperp
  obtain ⟨hp, hq⟩ := null_bounds (Q := reduced Q) (S := M) (fun x hx =>
    (associated_eq_self_apply ℝ (reduced Q) x).symm.trans (hn x hx x hx))
  have htotal := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := reduced Q)
  rw [radical_reduced, finrank_bot] at htotal
  omega

/-- A gap of two in the quotient lifts to the same gap upstairs: intersecting
with `T` cannot increase the part of `S` in the kernel. -/
private theorem annihilator_bound_of_image_gap {P B : ℕ} {K S T : Space V}
    (hdim : finrank ℝ V = P + B + 1) (hS : finrank ℝ S = B) (hT : finrank ℝ T = B)
    (hgap : finrank ℝ (S.map K.mkQ ⊓ T.map K.mkQ : Space (V ⧸ K)) + 2 ≤
      finrank ℝ (S.map K.mkQ)) :
    finrank ℝ (S ⊔ T : Space V).dualAnnihilator + 1 ≤ P := by
  have hinter : finrank ℝ (S ⊓ T : Space V) + 2 ≤ B := by
    have h₁ := Submodule.finrank_mono (Submodule.map_inf_le K.mkQ (p := S) (q := T))
    have h₂ := Submodule.finrank_mono (inf_le_inf_right K (inf_le_left : S ⊓ T ≤ S))
    have hi := rank_image K (S ⊓ T)
    have hs := rank_image K S
    omega
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq S T
  have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq (S ⊔ T)
  omega

open Classical in
private theorem empty_of_image_eq {P B : ℕ} {Q : QuadraticForm ℝ V} {S T : Space V}
    {X : Finset (Space (Dual V))} (hA : Admissible .witt P B Q X)
    (hS : finrank ℝ S = B) (hT : finrank ℝ T = B)
    (s : BlueShape P B Q S) (t : BlueShape P B Q T) (hne : S ≠ T)
    (heq : S.map Q.radical.mkQ = T.map Q.radical.mkQ) :
    inside X S.dualAnnihilator ∩ inside X T.dualAnnihilator = ∅ := by
  have hsat : S ⊔ Q.radical = T ⊔ Q.radical := by
    simpa only [Submodule.comap_map_mkQ, sup_comm] using
      congrArg (Submodule.comap Q.radical.mkQ) heq
  by_cases hs : P < min (sigPos Q) (sigNeg Q)
  · -- In surplus, the preimage of each image is the space itself.
    rw [sup_eq_left.mpr (s.contains_of_surplus hs), sup_eq_left.mpr (t.contains_of_surplus hs)] at hsat
    exact (hne hsat).elim
  · -- Two distinct hyperplanes of the common saturation span it.
    have hlt : S < S ⊔ T := by
      refine lt_of_le_of_ne le_sup_left (fun e => hne ?_)
      exact (Submodule.eq_of_le_of_finrank_le (le_sup_right.trans e.ge) (hS.trans hT.symm).le).symm
    have hdim := Submodule.finrank_lt_finrank_of_lt hlt
    have hcap := s.saturation_le
    have hsum : S ⊔ T = S ⊔ Q.radical := Submodule.eq_of_le_of_finrank_le
      (sup_le le_sup_left (le_sup_left.trans hsat.ge)) (by omega)
    have hrad : Q.radical ≤ S ⊔ T := hsum ▸ le_sup_right
    apply Finset.eq_empty_of_forall_notMem
    intro U hU
    obtain ⟨hi, hj⟩ := Finset.mem_inter.mp hU
    obtain ⟨hUX, hUS⟩ := mem_inside.mp hi
    have hboth : U ≤ (S ⊔ T).dualAnnihilator := by
      rw [Submodule.dualAnnihilator_sup_eq]
      exact le_inf hUS (mem_inside.mp hj).2
    exact hA.2.resolve_left hs U hUX (hboth.trans (Submodule.dualAnnihilator_anti hrad))

open Classical in
/-- Color the actual incident rank-`B` null blue spaces of a Witt-admissible family.
Distinct spaces of one color have either no common red or a joint annihilator of
rank strictly below `P`. No hypotheses on the red ranks or population are needed. -/
theorem exists_color {P B : ℕ} (Q : QuadraticForm ℝ V)
    {X : Finset (Space (Dual V))} {Y : Finset (Space V)} (hP : 1 ≤ P)
    (hdim : finrank ℝ V = P + B + 1) (hA : Admissible .witt P B Q X)
    (hY : ∀ S ∈ Y, finrank ℝ S = B ∧ TotallyNull (associated Q) S ∧
      ∃ U ∈ X, U ≤ S.dualAnnihilator) :
    ∃ χ : Space V → Bool, ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → χ i = χ j →
      inside X i.dualAnnihilator ∩ inside X j.dualAnnihilator = ∅ ∨
        finrank ℝ (i ⊔ j : Space V).dualAnnihilator + 1 ≤ P := by
  rcases Y.eq_empty_or_nonempty with rfl | ⟨S₀, h₀⟩
  · exact ⟨fun _ => false, by simp⟩
  have shape (S) (hS : S ∈ Y) := blueShape hdim hA (hY S hS).1 (hY S hS).2.1 (hY S hS).2.2
  let d := sigPos Q - 1
  have hp : 1 ≤ sigPos Q := hP.trans (hA.1.trans (min_le_left ..))
  have hd : d + 1 = sigPos Q := by dsimp [d]; omega
  have hquot : finrank ℝ (V ⧸ Q.radical) = 2 * d + 2 := by
    have hb := (shape _ h₀).balanced
    have ht := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
    have hr := Q.radical.finrank_quotient_add_finrank
    omega
  have hm (S) (hS : S ∈ Y) : MaxNull (associated (reduced Q)) d (S.map Q.radical.mkQ) :=
    ⟨(shape S hS).image_rank.trans hd.symm, (perp_iff ..).mpr (null_image (hY S hS).2.1)⟩
  obtain ⟨hp', hn'⟩ := reduced_signature hquot (hm _ h₀)
  obtain ⟨color, hc⟩ := SplitPacking.exists_color (reduced Q) hquot hp' hn'
  refine ⟨fun S => color (S.map Q.radical.mkQ), ?_⟩
  intro S hS T hT hne hχ
  by_cases heq : S.map Q.radical.mkQ = T.map Q.radical.mkQ
  · exact Or.inl (empty_of_image_eq hA (hY _ hS).1 (hY _ hT).1 (shape _ hS) (shape _ hT) hne heq)
  · right
    apply annihilator_bound_of_image_gap (K := Q.radical) hdim (hY _ hS).1 (hY _ hT).1
    rw [(hm S hS).1]
    exact hc _ _ (hm _ hS) (hm _ hT) heq hχ

end Erdos1083.BlueWittGeometry
