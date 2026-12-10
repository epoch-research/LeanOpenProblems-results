import Submission.SplitApexRichFinite
import Submission.OrientedThetaCounting

/-! # Dense finite relations by fixed-left-subset pigeonhole -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Erdos571.SplitApex.Forcing
open Finset OrientedTheta
variable {U V : Type*}

/-- Double counting leaves a positive fraction of right vertices with many
left neighbours. All arithmetic is integral. -/
theorem high_right_density (P : Finset U) (X : Finset V) (E : U → V → Prop)
    (B t : ℕ) (hB : 0 < B) (ht : 0 < t) (hP : 2*B*t ≤ P.card)
    (hd : ∀ p ∈ P, X.card ≤ B*(X.filter (E p)).card) :
    X.card ≤ 2*B*(X.filter (fun x => t ≤ (P.filter (fun p => E p x)).card)).card := by
  let H := X.filter (fun x => t ≤ (P.filter (fun p => E p x)).card)
  let e := ∑ p ∈ P, (X.filter (E p)).card
  have heq : e = ∑ x ∈ X, (P.filter (fun p => E p x)).card := by
    dsimp [e]
    simp only [card_filter]
    rw [sum_comm]
  have hl : P.card*X.card ≤ B*e := by
    have hh := sum_le_sum (s := P) (fun p hp => hd p hp)
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,←mul_sum,e] using hh
  have hu : e ≤ P.card*H.card+t*X.card := by
    rw [heq]
    calc
      _ ≤ ∑ x ∈ X, ((if x ∈ H then P.card else 0)+t) := by
        apply sum_le_sum
        intro x hx
        by_cases hh : x ∈ H
        · simp only [if_pos hh]
          exact (card_filter_le _ _).trans (Nat.le_add_right _ _)
        · have hn : (P.filter (fun p => E p x)).card < t := by
            by_contra hn
            exact hh (mem_filter.mpr ⟨hx,by omega⟩)
          simp only [if_neg hh,zero_add]
          omega
      _ = P.card*H.card+t*X.card := by
        rw [sum_add_distrib]
        have hsum : (∑ x ∈ X, if x ∈ H then P.card else 0) = H.card*P.card := by
          rw [←sum_filter]
          have hf : X.filter (fun x => x ∈ H) = H := by
            ext x
            simp only [H,mem_filter]
            tauto
          rw [hf,sum_const,nsmul_eq_mul,Nat.cast_id]
        rw [hsum,sum_const,nsmul_eq_mul,Nat.cast_id]
        ring
  have hp0 : 0 < P.card := lt_of_lt_of_le (by positivity) hP
  have hupper : P.card*X.card ≤ B*(P.card*H.card+t*X.card) := hl.trans (Nat.mul_le_mul_left _ hu)
  have hmargin := Nat.mul_le_mul_right X.card hP
  have hf : P.card*X.card ≤ P.card*(2*B*H.card) := by nlinarith only [hupper,hmargin]
  exact (Nat.mul_le_mul_left_iff hp0).mp hf

/-- A genuine `K_(u,v)` in a finite dense relation. The pigeonhole labels
are fixed `u`-subsets of the ACTUAL left set. The deliberately larger `2^|P|`
constant is used instead of a binomial coefficient. -/
theorem dense_complete_bipartite (P : Finset U) (X : Finset V) (E : U → V → Prop)
    (B u v : ℕ) (hB : 0 < B) (hu : 0 < u) (hv : 0 < v)
    (hP : 2*B*u ≤ P.card) (hX : 2*B*v*2^P.card ≤ X.card)
    (hd : ∀ p ∈ P, X.card ≤ B*(X.filter (E p)).card) :
    ∃ A ⊆ P, ∃ Y ⊆ X, A.card = u ∧ Y.card = v ∧ ∀ p ∈ A, ∀ x ∈ Y, E p x := by
  let H := X.filter (fun x => u ≤ (P.filter (fun p => E p x)).card)
  have hH : X.card ≤ 2*B*H.card := high_right_density P X E B u hB hu hP hd
  have hmass : v*2^P.card ≤ H.card := by nlinarith
  have hchoose (x : H) : ∃ A ⊆ P.filter (fun p => E p x.val), A.card = u :=
    exists_subset_card_eq (mem_filter.mp x.property).2
  choose select hselect hcard using hchoose
  have hmap (x : H) (_hx : x ∈ (univ : Finset H)) : select x ∈ P.powerset := by
    rw [mem_powerset]
    exact (hselect x).trans (filter_subset _ _)
  have hpowers : P.powerset.Nonempty := ⟨∅,by simp⟩
  have hlarge : P.powerset.card*v ≤ (univ : Finset H).card := by
    simpa only [card_powerset,card_univ,Fintype.card_coe,mul_comm] using hmass
  obtain ⟨A,hAP,hA⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hmap hpowers hlarge
  obtain ⟨J,hJ,hJcard⟩ := exists_subset_card_eq hA
  have hJne : J.Nonempty := card_pos.mp (by omega)
  obtain ⟨z,hz⟩ := hJne
  have hAz : select z = A := (mem_filter.mp (hJ hz)).2
  let Y := J.image (Subtype.val : H → V)
  refine ⟨A,mem_powerset.mp hAP,Y,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp y.property).1
  · rw [←hAz]
    exact hcard z
  · rw [card_image_of_injective _ Subtype.val_injective,hJcard]
  · intro p hp x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have hsel : select y = A := (mem_filter.mp (hJ hy)).2
    exact (mem_filter.mp (hselect y (hsel.symm ▸ hp))).2

end Erdos571.SplitApex.Forcing
