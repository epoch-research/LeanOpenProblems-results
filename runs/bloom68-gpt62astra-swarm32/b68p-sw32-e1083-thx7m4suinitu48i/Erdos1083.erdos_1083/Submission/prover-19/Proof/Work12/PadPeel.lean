import Submission.Proof.Work12.PadModel
import Submission.Proof.Work.CanonicalPromote
import Submission.Proof.Work.OwnPeel

/-! # One-shore peel of a padded red family

Test the lift for containment, but peel and count the *original* red labels. The
full-column test of a removed block is annihilation of its actual original span.
For a nonfull column, one vector of that very blue space gives a proper hyperplane
cut in the completion. The least-overfull-order rule prices its two pieces on the
population present just before the removal, not on a hypothetical good lift.
-/

noncomputable section
namespace Erdos1083.Pad12
open PolarClaims5 QuadraticMap Finset

variable {V : Type} [AddCommGroup V] [Module ℝ V]
  {P B e : ℕ} {Q : QuadraticForm ℝ V} {X : Finset (Space (Dual V))}

/-- Include the orders below the label order as well: these have excess zero and
cannot be overfull. Every piece of a proper cut is then another available test. -/
private structure Container (C : Model P B e Q X) where
  ord : ℕ
  box : Space C.W
  lt_budget : ord < B
  car : QuadricCore.Carrier (associated C.Q') ord box

private def test (C : Model P B e Q X) (t : Container C) (U : Space (Dual V)) : Prop :=
  C.lift U ≤ t.box

variable {C : Model P B e Q X} {L : ℕ}

private def excess (t : Container C) := t.ord - (B-P+e)

private abbrev Peel (C : Model P B e Q X) (L : ℕ) :=
  OwnPeel.Cert (test C) (fun t => L ^ excess t) excess X

private def full (A : Peel C L) (t : Container C) (S : Space V) : Prop :=
  Annihilates ((A.support t).sup id) S

/-- In a zero-excess container every listed lift inside must equal the container.
Recovery then gives equality of the original labels, so this test cannot fire. -/
private theorem excess_pos (A : Peel C L) {t : Container C} (ht : t ∈ A.names) :
    0 < excess t := by
  by_contra! hn
  have hz := Nat.eq_zero_of_le_zero hn
  have ho : t.ord ≤ B-P+e := Nat.sub_eq_zero_iff_le.mp hz
  have eq (U : Space (Dual V)) (hu : U ∈ A.support t) : U = t.box.map C.pi := by
    have hc : QuadricCore.Carrier (associated C.Q') (B-P+e) (C.lift U) := C.canon U (A.inside ht hu)
    have hle : C.lift U ≤ t.box := (OwnPeel.mem_trace.mp hu).2
    have heq := eq_of_le_of_not_lt hle fun hlt => ho.not_gt
      (hc.order_lt_of_lt t.car ⟨associated_isSymm ℝ C.Q'⟩ hlt)
    exact (C.recover U (A.inside ht hu)).symm.trans (congrArg (Submodule.map C.pi) heq)
  have hr := A.rich t ht
  change L ^ excess t < (A.support t).card at hr
  rw [hz, pow_zero] at hr
  exact hr.not_ge (card_le_one.mpr fun U hu U' hu' => (eq U hu).trans (eq U' hu').symm)

/-- The offending functional is supplied by a vector of the given opposite space:
if every such vector killed the box, it would kill every recovered donor. -/
private theorem proper_column (A : Peel C L) {t : Container C} (ht : t ∈ A.names)
    {S : Space V} (hn : ¬full A t S) :
    ∃ v ∈ S, ¬ t.box ≤ ((associated C.Q').flip (C.j v)).ker := by
  by_contra! h
  apply hn
  apply Finset.sup_le
  intro U hu
  apply (annihilates_iff U S).mpr
  intro u huU v hv
  rw [← C.recover U (A.inside ht hu)] at huU
  obtain ⟨w, hw, rfl⟩ := huU
  have hbox : C.lift U ≤ t.box := (OwnPeel.mem_trace.mp hu).2
  exact (C.pair w v).symm.trans (h v hv (hbox hw))

/-- At one removal of excess `k`, count all nonfull incident labels of any blue
space by at most two lower-order traces from the *current* population. -/
private theorem column_bound (A : Peel C L) (hL : 1 ≤ L) {t : Container C} (ht : t ∈ A.names)
    (S : Space V) :
    (A.cheapSites Annihilates (full A) t S).card ≤ 2 * L ^ (excess t - 1) := by
  classical
  by_cases hann : full A t S
  · have hem : A.cheapSites Annihilates (full A) t S = ∅ := by ext; simp [hann]
    simp [hem]
  obtain ⟨v, hv, hproper⟩ := proper_column A ht hann
  let l := (associated C.Q').flip (C.j v)
  obtain ⟨T, hnum, hpiece, hcover⟩ := t.car.hyperplane_pieces ⟨associated_isSymm ℝ C.Q'⟩
    (l := l) hproper
  let hits (J : Space C.W) := (A.before t).filter fun U => C.lift U ≤ J
  have sub : A.cheapSites Annihilates (full A) t S ⊆ T.biUnion hits := by
    intro U hu
    obtain ⟨hin, hedge, -⟩ := A.mem_cheapSites.mp hu
    have hx := A.inside ht hin
    have hk : C.lift U ≤ l.ker := by
      intro w hw
      change associated C.Q' w (C.j v) = 0
      rw [C.pair]
      apply (annihilates_iff U S).mp hedge _ _ v hv
      rw [← C.recover U hx]
      exact Submodule.mem_map_of_mem hw
    obtain ⟨J, hJ, hle⟩ := hcover (B-P+e) (C.lift U) (C.canon U hx)
      (le_inf (OwnPeel.mem_trace.mp hin).2 hk)
    exact mem_biUnion.mpr ⟨J, hJ, mem_filter.mpr ⟨(OwnPeel.mem_trace.mp hin).1, hle⟩⟩
  have bound (J : Space C.W) (hJ : J ∈ T) : (hits J).card ≤ L ^ (excess t - 1) := by
    obtain ⟨-, k, hkt, hc⟩ := hpiece J hJ
    let s : Container C := ⟨k, J, hkt.trans t.lt_budget, hc⟩
    have hp := excess_pos A ht
    have hs : excess s < excess t := by
      change k - (B-P+e) < t.ord - (B-P+e)
      change 0 < t.ord - (B-P+e) at hp
      omega
    exact (A.lower_good t ht s hs).trans (Nat.pow_le_pow_right hL (by omega))
  calc
    _ ≤ (T.biUnion hits).card := card_le_card sub
    _ ≤ ∑ J ∈ T, (hits J).card := card_biUnion_le
    _ ≤ ∑ _J ∈ T, L ^ (excess t - 1) := sum_le_sum bound
    _ ≤ _ := by simpa only [sum_const, Nat.nsmul_eq_mul] using Nat.mul_le_mul_right (L ^ (excess t - 1)) hnum

private theorem nonfull_bill (A : Peel C L) (hL : 1 ≤ L) (Y : Finset (Space V)) :
    L * (A.cheapEdges Y Annihilates (full A)).card ≤ 2 * X.card * Y.card := by
  apply A.cheapEdges_bound
  intro t ht S _
  have hp := excess_pos A ht
  calc
    L * _ ≤ L * (2 * L ^ (excess t - 1)) := Nat.mul_le_mul_left _ (column_bound A hL ht S)
    _ = 2 * (L ^ (excess t - 1) * L) := by ac_rfl
    _ = 2 * L ^ excess t := by rw [← pow_succ, Nat.sub_add_cancel hp]
    _ ≤ _ := Nat.mul_le_mul_left _ (A.rich t ht).le

open Classical in
private theorem residual_good {R : ℕ} (A : Peel C (2*R)) (hPB : P ≤ B)
    (hX : Good LinearCarrier P e R X) :
    Good (RealCanon (associated C.Q')) B (B-P+e) (2*R) (A.rest.image C.lift) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro W hw
    obtain ⟨U, hu, rfl⟩ := mem_image.mp hw
    exact C.canon U (A.rest_subset hu)
  · calc
      (A.rest.image C.lift).card ≤ A.rest.card := card_image_le
      _ ≤ X.card := card_le_card A.rest_subset
      _ ≤ R ^ (P-e) := hX.size
      _ ≤ (2*R) ^ (P-e) := Nat.pow_le_pow_left (by omega) _
      _ = (2*R) ^ (B-(B-P+e)) := by rw [show B-(B-P+e) = P-e by omega]
  · intro l _ hl J hJ
    let t : Container C := ⟨l, J, hl, hJ⟩
    rw [inside, filter_image]
    exact card_image_le.trans (A.good t)

open Classical in
/-- One-shore peel at doubled scale. The good red residual is asserted only after
lifting. Each removed block is instead a finset of actual original reds and can
be passed to `block_price` with the identity indexing map. No cap assumption is
made on either lifted family, and the blue family is never peeled. -/
theorem exists_pad_peel [FiniteDimensional ℝ V] {f R : ℕ} {Y : Finset (Space V)}
    (C : Model P B e Q X) (hPB : P ≤ B) (he : e < P) (hf : f < B) (hR : 1 ≤ R)
    (hX : Good LinearCarrier P e R X) (hY : Good (RealCanon (associated Q)) B f R Y) :
    ∃ (X0 : Finset (Space (Dual V))) (blocks : Finset (Finset (Space (Dual V)))),
      X0 ⊆ X ∧ Good (RealCanon (associated C.Q')) B (B-P+e) (2*R) (X0.image C.lift) ∧
      (∀ F ∈ blocks, F ⊆ X ∧ 2 ≤ F.card) ∧ (blocks : Set (Finset (Space (Dual V)))).PairwiseDisjoint id ∧
      (flags Annihilates X Y).card ≤ (flags Annihilates X0 Y).card +
        (∑ F ∈ blocks, F.card * (Y.filter (Annihilates (F.sup id))).card) +
        2 * R ^ ((P-e)+(B-f)-1) := by
  classical
  obtain ⟨A⟩ : Nonempty (Peel C (2*R)) := OwnPeel.exists_cert ..
  let blocks := A.names.image A.support
  refine ⟨A.rest, blocks, A.rest_subset, residual_good A hPB hX, ?_, ?_, ?_⟩
  · intro F hF
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hF
    refine ⟨A.inside ht, ?_⟩
    calc
      2 ≤ 2*R := by omega
      _ = (2*R)^1 := (pow_one _).symm
      _ ≤ (2*R)^(excess t) := Nat.pow_le_pow_right (by omega) (excess_pos A ht)
      _ ≤ _ := (A.rich t ht).le
  · intro F hF G hG hne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hF
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hG
    exact A.disj hi hj (fun hij => hne (congrArg A.support hij))
  · let rect (F : Finset (Space (Dual V))) := F ×ˢ Y.filter (Annihilates (F.sup id))
    let err := A.cheapEdges Y Annihilates (full A)
    have cover : flags Annihilates X Y ⊆ flags Annihilates A.rest Y ∪ blocks.biUnion rect ∪ err := by
      rintro ⟨U, S⟩ hUS
      obtain ⟨hx, hy, hedge⟩ := mem_flags.mp hUS
      rcases A.split_edge (full A) hx hy hedge with hr | ⟨t, ht, hu, hall⟩ | hc
      · exact mem_union_left _ <| mem_union_left _ <| mem_flags.mpr ⟨hr, hy, hedge⟩
      · exact mem_union_left _ <| mem_union_right _ <| mem_biUnion.mpr
          ⟨A.support t, mem_image_of_mem _ ht, mem_product.mpr ⟨hu, mem_filter.mpr ⟨hy, hall⟩⟩⟩
      · exact mem_union_right _ hc
    have hrect : (blocks.biUnion rect).card ≤
        ∑ F ∈ blocks, F.card * (Y.filter (Annihilates (F.sup id))).card := by
      simpa only [rect, card_product] using (card_biUnion_le (s := blocks) (t := rect))
    have hscaled : (2*R) * err.card ≤ 2 * X.card * Y.card := nonfull_bill A (by omega) Y
    have herr : err.card ≤ 2 * R ^ ((P-e)+(B-f)-1) :=
      OwnPeel.pow_bill hR (add_pos (Nat.sub_pos_of_lt he) (Nat.sub_pos_of_lt hf)) hX.size hY.size
        ((Nat.mul_le_mul_right err.card (by omega : R ≤ 2*R)).trans hscaled)
    calc
      _ ≤ (flags Annihilates A.rest Y ∪ blocks.biUnion rect ∪ err).card := card_le_card cover
      _ ≤ (flags Annihilates A.rest Y ∪ blocks.biUnion rect).card + err.card := card_union_le ..
      _ ≤ (flags Annihilates A.rest Y).card + (blocks.biUnion rect).card + err.card :=
        Nat.add_le_add_right (card_union_le ..) _
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add_left hrect _) herr

end Erdos1083.Pad12
