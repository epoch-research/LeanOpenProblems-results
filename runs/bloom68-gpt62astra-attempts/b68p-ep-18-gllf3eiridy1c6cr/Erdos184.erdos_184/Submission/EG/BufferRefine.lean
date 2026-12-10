import Submission.EG.BufferCuts
import Submission.EG.BufferPotential

/-! # Density-preserving refinement at one width

The density test includes the full splitting allowance in advance. At a
failed robustness test one of the two disjoint children must still pass the
test with its own (smaller) potential. Following just that child suffices.
This is a search certificate, not a cover or a paid decomposition. -/

namespace EG.Buffer
open Finset

structure AtWidth (E : Ed) (P Q X : Vs) (b s a d : ℕ) : Prop where
  child : Q ⊆ P
  removed : X ⊆ P
  apart : Disjoint Q X
  robust : Robust Q (inside E Q) b s
  dense : d*Q.card < a*b*(inside E Q).card
  sep : b*X.card ≤ charge P.card
  thin : (fringe E P Q X).card ≤ s*charge P.card

private theorem scaled_loss {a b s n p e f g z k t : ℕ} (hp : p ≤ n)
    (he : e ≤ f+g+t+p*z) (ht : t ≤ s*k) (hz : b*z ≤ k) :
    a*b*e ≤ a*b*f + a*b*g + a*(b*s+n)*k := by
  nlinarith only [Nat.mul_le_mul_left (a*b) he, Nat.mul_le_mul_left (a*b) ht,
    Nat.mul_le_mul_right (a*b*z) hp, Nat.mul_le_mul_left (a*n) hz]

/-- The maximum number of edges that might be lost incident to `Z` is
`n * Z.card`. In the density comparison scaled by `b`, this costs at most
`n * S.card`. The other losses cost at most `b * s * S.card`. -/
theorem refine_dense (E : Ed) (P : Vs) {n b s a d : ℕ} :
    P.card ≤ n → d*P.card + a*(b*s+n)*charge P.card < a*b*(inside E P).card →
    ∃ Q X : Vs, AtWidth E P Q X b s a d := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    intro hp hd
    by_cases hr : Robust P (inside E P) b s
    · exact ⟨P, ∅, Subset.rfl, empty_subset _, by simp, hr, by omega, by simp, by simp⟩
    simp only [Robust, not_forall, not_le] at hr
    obtain ⟨S,hS,hk,hhalf,Z,hZ,hz,hweak⟩ := hr
    let T := P \ (S ∪ Z)
    have hT : T ⊆ P := sdiff_subset
    have hZP := hZ.trans sdiff_subset
    have hdSZ : Disjoint S Z := disjoint_left.mpr fun _ hs hz' => (mem_sdiff.mp (hZ hz')).2 hs
    have hdTZ : Disjoint T Z := disjoint_left.mpr fun _ ht hz' => (mem_sdiff.mp ht).2 (mem_union_right _ hz')
    have hsum : S.card + T.card ≤ P.card := by
      have h := card_sdiff_add_card_eq_card (union_subset hS hZP)
      rw [card_union_of_disjoint hdSZ] at h
      change T.card + (S.card+Z.card) = P.card at h
      omega
    have drop := charge_split hsum hhalf hk
    change (cross (inside E P) S T).card < s*S.card at hweak
    rw [cross_induced hS hT] at hweak
    have hloss := scaled_loss (a := a) hp (split_edge_count E P S Z) hweak.le hz.le
    have descend (C : Vs) (hc : C ⊆ P) (hlt : C.card < P.card) (hoff : Disjoint C Z)
        (hcden : d*C.card + a*(b*s+n)*charge C.card < a*b*(inside E C).card)
        (hpot : charge C.card + S.card ≤ charge P.card)
        (hcut : (fringe E P C Z).card ≤ s*S.card) : ∃ Q X : Vs, AtWidth E P Q X b s a d := by
      have hss := Finset.ssubset_iff_subset_ne.mpr ⟨hc, fun e => hlt.ne (congrArg card e)⟩
      obtain ⟨Q,Y,w⟩ := ih C hss ((card_le_card hc).trans hp) hcden
      refine ⟨Q, Z ∪ Y, w.child.trans hc, union_subset hZP (w.removed.trans hc),
        disjoint_union_right.mpr ⟨hoff.mono_left w.child,w.apart⟩, w.robust, w.dense, ?_, ?_⟩
      · have h := Nat.mul_le_mul_left b (card_union_le Z Y)
        rw [Nat.mul_add] at h
        have := w.sep; omega
      · have h := fringe_card_nested (V := P) (X := Z) (Y := Y) (E := E) w.child
        have := w.thin
        have hs := Nat.mul_le_mul_left s hpot
        rw [Nat.mul_add] at hs; omega
    rcases dense_side hsum drop hloss hd with h | h
    · exact descend S hS (by omega) hdSZ h (by omega) hweak.le
    · exact descend T hT (by omega) hdTZ h (by omega) ((card_le_card (right_fringe E P S Z)).trans hweak.le)

end EG.Buffer
