import Submission.Proof.Work.PolarInputs32

/-! # Strict-leaf billing for the compressed (dual, canonical) recurrence -/
noncomputable section
namespace Erdos1083.PolarPeel32
open Finset PolarClaims5 PolarForest32 QuadraticMap

variable {m : Mode} {P B e f M k : ℕ} {ε : ℝ}

private def RedQueryBound (m : Mode) (P B e f M k : ℕ) (ε H : ℝ) : Prop :=
  ∀ (i : TermInput RealCanon m P B e f) (c : StrictLeaf (termFamily RealCanon m P B e f) M i)
    (C : PeelCert LinearCarrier P e c.r c.Xc), ((queries C k Annihilates c.E c.Yc).card : ℝ) ≤
        H * price (P-(e+k)) (B-f) (expansion P M*i.R) ε

private def BlueQueryBound (m : Mode) (P B e f M k : ℕ) (ε H : ℝ) : Prop :=
  ∀ (i : TermInput RealCanon m P B e f) (c : StrictLeaf (termFamily RealCanon m P B e f) M i)
    (D : PeelCert (RealCanon (associated i.A.Q)) B f c.r c.Yc),
    ((queries D k (flip Annihilates) (transpose c.E) c.Xc).card : ℝ) ≤
        H * price (B-(f+k)) (P-e) (expansion B M*i.R) ε

private theorem red_query_bill (hk : e+k<P) (claim : TermClaim RealCanon m P B (e+k) f ε) :
    ∃ H : ℝ, 0<H ∧ RedQueryBound m P B e f M k ε H := by
  obtain ⟨H,hH,claim⟩ := claim
  refine ⟨H,hH,fun i c C => ?_⟩
  have gX := batch_good C unique_linear c.comparable c.X_sub i.hX hk
  have hR := expansion_le_scale P M i.R
  have gY := good_enlarge (i.hY.mono c.Y_sub) hR
  have ha : Admissible m P B i.A.Q (batch C k) := admissible_extends i.hadm fun J hJ => by
    obtain ⟨U,hU,hUJ⟩ := mem_batch_has_source C hJ
    exact ⟨U,c.X_sub hU,hUJ⟩
  exact (Nat.cast_le.mpr (card_le_card (queries_sub C))).trans <|
    claim i.A.V i.A.Q i.hdim _ (i.R_one.trans hR) _ _ gX gY ha

private theorem blue_query_bill (hk : f+k<B) (claim : TermClaim RealCanon m P B e (f+k) ε) :
    ∃ H : ℝ, 0<H ∧ BlueQueryBound m P B e f M k ε H := by
  obtain ⟨H,hH,claim⟩ := claim
  refine ⟨H,hH,fun i c D => ?_⟩
  have hs : LinearMap.BilinForm.IsSymm (associated i.A.Q) := ⟨associated_isSymm ℝ i.A.Q⟩
  have gY := batch_good D (unique_realCanon hs) c.comparable c.Y_sub i.hY hk
  have hR := expansion_le_scale B M i.R
  have gX := good_enlarge (i.hX.mono c.X_sub) hR
  have ha : Admissible m P B i.A.Q c.Xc := admissible_extends i.hadm fun _ h => ⟨_,c.X_sub h,le_rfl⟩
  have h := claim i.A.V i.A.Q i.hdim _ (i.R_one.trans hR) _ _ gX gY ha
  rw [price_comm (P-e) (B-(f+k))]
  refine le_trans ?_ h
  apply Nat.cast_le.mpr
  rw [← card_transpose (flags Annihilates c.Xc (batch D k)),flags_transpose]
  exact card_le_card (queries_sub D)

/-- Only the smaller total-budget good-input claims are needed; the one geometry
used here is the unconditional algebraic classification of one canonical cut.
`R ≤ M*r` and all inherited caps refer to the *good parent*, not to the leaf.
The two promoted lists carry the actual negative/transversality witnesses when needed. -/
theorem term_dirty (he : e < P) (hf : f < B) (hε : 0 ≤ ε)
    (lower : ∀ e' f' : ℕ, e' < P → f' < B →
      (P-e') + (B-f') < (P-e) + (B-f) → TermClaim RealCanon m P B e' f' ε) :
    DirtyBill (termFamily RealCanon m P B e f) ε := by
  intro M
  obtain ⟨Hx,hHx,px⟩ := costs (s := Ioo 0 (P-e)) (P := fun k => RedQueryBound m P B e f M k ε) (by
    intro k h
    obtain ⟨h0,hk⟩ := mem_Ioo.mp h
    have hk' : e+k < P := by omega
    exact red_query_bill hk' (lower (e+k) f hk' hf (by omega)))
  obtain ⟨Hy,hHy,py⟩ := costs (s := Ioo 0 (B-f)) (P := fun k => BlueQueryBound m P B e f M k ε) (by
    intro k h
    obtain ⟨h0,hk⟩ := mem_Ioo.mp h
    have hk' : f+k < B := by omega
    exact blue_query_bill hk' (lower e (f+k) he hk' (by omega)))
  let A := promotionBill P e (B-f) M ε Hx
  let D := promotionBill B f (P-e) M ε Hy
  have hA : 0 ≤ A := promotionBill_nonneg Hx hHx
  have hD : 0 ≤ D := promotionBill_nonneg Hy hHy
  refine ⟨0 + ((1+2 : ℕ) : ℝ) + A + D, by positivity, ?_⟩
  intro i c K _ ih
  change TermInput RealCanon m P B e f at i
  let β := RealCanon (associated i.A.Q)
  have hs : LinearMap.BilinForm.IsSymm (associated i.A.Q) := ⟨associated_isSymm ℝ i.A.Q⟩
  obtain ⟨C⟩ : Nonempty (PeelCert LinearCarrier P e c.r c.Xc) := OwnPeel.exists_cert _ _ _ _
  obtain ⟨T⟩ : Nonempty (PeelCert β B f c.r c.Yc) := OwnPeel.exists_cert _ _ _ _
  have hrR : c.r ≤ i.R := by have hh : 2*c.r ≤ i.R := c.half; omega
  have hE : c.E ⊆ flags Annihilates c.Xc c.Yc := by
    intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp (c.ends hz)
    exact mem_flags.mpr ⟨hx,hy,(mem_flags.mp (c.eligible hz)).2.2⟩
  have gx := residual_good C (fun U h => i.hX.mem_carrier U (c.X_sub h)) c.X_size
  have gy := residual_good T (fun S h => i.hY.mem_carrier S (c.Y_sub h)) c.Y_size
  have ha := admissible_extends (X' := C.rest) i.hadm fun _ h => ⟨_,c.X_sub (C.rest_subset h),le_rfl⟩
  have hc : ((flags Annihilates C.rest T.rest).card : ℝ) ≤ K * price (P-e) (B-f) c.r ε :=
    ih (i.child c.r c.r_one C.rest T.rest gx gy ha) c.half
  have res : ((subslice c.E C.rest T.rest).card : ℝ) ≤
      0 * price (P-e) (B-f) i.R ε + K * price (P-e) (B-f) c.r ε := by
    rw [zero_mul,zero_add]
    refine (Nat.cast_le.mpr <| card_le_card (fun z hz => ?_)).trans hc
    obtain ⟨hz,hx,hy⟩ := mem_subslice.mp hz
    exact mem_flags.mpr ⟨hx,hy,(mem_flags.mp (hE hz)).2.2⟩
  exact leaf_price C T unique_linear (unique_realCanon hs) c.E hE cutLaw_annihilates
    (cutLaw_flip_annihilates hs) c.r_one hrR he hf hε c.X_size c.Y_size i.hX i.hY c.X_sub c.Y_sub
    res hHx hHy (fun k hk => px k hk i c C) (fun k hk => py k hk i c T)

end Erdos1083.PolarPeel32
