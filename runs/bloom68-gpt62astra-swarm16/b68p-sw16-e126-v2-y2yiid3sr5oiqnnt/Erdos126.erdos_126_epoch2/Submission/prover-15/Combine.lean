import Submission.Normalize
import Submission.Partners
import Submission.Height
import Submission.Bad
import Submission.GoodSum

/-! # A polynomial bound for sets having smooth restricted sums

For a normalized set, take the maximum `M` and one witness not divisible by
each prime in `S`. Outside the few exceptional neighborhoods of these points,
`c` has both large logarithm (using `M`) and small prime-power weights (using
the witnesses). Together the inequalities force the maximum to be bounded.
-/

namespace Erdos126.Poly

theorem normalized_card_le (A S : Finset ℕ) (hpos : ∀ x ∈ A, 0 < x)
    (hS : ∀ p ∈ S, p.Prime) (hprim : ∀ p, p.Prime → ∃ x ∈ A, ¬p ∣ x)
    (hs : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x+y).primeFactors ⊆ S) :
    A.card ≤ 256 * (S.card+1)^5 := by
  classical
  let K := 20*(S.card+1)^2
  have hK : 0<K := by dsimp [K]; positivity
  by_cases hsmall : A.card ≤ (S.card+1)*(1+S.card*(S.card*K))
  · exact hsmall.trans (by dsimp [K]; ring_nf; omega)
  have hlarge := lt_of_not_ge hsmall
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  let M := A.max' hne
  have hM : M∈A := A.max'_mem hne
  have hm : 0<M := hpos M hM
  have hA (x) (hx:x∈A) : 0<x ∧ x≤M := ⟨hpos _ hx, A.le_max' _ hx⟩
  let w : ℕ → ℕ := fun p => if hp : p∈S then (hprim p (hS p hp)).choose else M
  have hw (p) (hp : p∈S) : w p ∈ A ∧ ¬ p ∣ w p := by
    simpa only [w, dif_pos hp] using (hprim p (hS p hp)).choose_spec
  let X := insert M (S.image w)
  have hMX : M∈X := Finset.mem_insert_self ..
  have hwX (p) (hp : p∈S) : w p ∈ X := Finset.mem_insert_of_mem (Finset.mem_image_of_mem w hp)
  have hX : X ⊆ A := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact hM
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha'
      exact (hw _ hp).1
  have hxcard : X.card ≤ S.card+1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
  obtain ⟨c, hc, hcX, hg⟩ := exists_good A S X M K hX hxcard
    (fun p hp x hx => bad_card A S M K p x hm hK hp (hX hx) hA hS hs) hlarge
  let D := (S.card:ℝ) * (ht M / (K:ℝ))
  have hh : 0 ≤ ht M := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*M by omega))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have bounds (x) (hx : x∈X) :
      (Real.log x ≤ Real.log c + D + Real.log 2) ∧
      (Real.log c ≤ ∑ p∈S, wt p c + D + Real.log 2) ∧
      (∀ p ∈ S, ¬p ∣ x → wt p c ≤ D + Real.log 2) := by
    have hneq : x ≠ c := fun e => hcX (e ▸ hx)
    exact bounds_of_good S x c (hpos _ (hX hx)) (hpos _ hc) D
      (good_sum S M K x c hm hK (hpos _ (hX hx)) (hpos _ hc) hS
        (hs _ (hX hx) _ hc hneq) (hg _ hx))
  obtain ⟨h1, h2, _⟩ := bounds M hMX
  have hheight := kernel_height_absorb S hS h1 h2
    (fun p hp => (bounds _ (hwX p hp)).2.2 _ hp (hw _ hp).2) hD
  have hsM := small_max_of_height M S.card hm (by simpa [ht,D,K] using hheight)
  have hI : A ⊆ Finset.Icc 1 M := fun x hx => Finset.mem_Icc.mpr (hA x hx)
  have hcardM : A.card ≤ M := by simpa using Finset.card_le_card hI
  exact (hcardM.trans hsM).trans (by ring_nf; omega)

theorem card_poly (A : Finset ℕ) : A.card ≤ 257*((original A).primeFactors.card+1)^5 := by
  by_cases hA : 2 ≤ A.card
  · rcases normalized A hA with ⟨B, hcard, hpos, hprim, hsmooth⟩
    have hB := normalized_card_le B (original A).primeFactors hpos
      (fun _ hp => Nat.prime_of_mem_primeFactors hp) hprim hsmooth
    have hone : 1 ≤ ((original A).primeFactors.card+1)^5 := Nat.one_le_pow _ _ (by omega)
    omega
  · have hone : 1 ≤ ((original A).primeFactors.card+1)^5 := Nat.one_le_pow _ _ (by omega)
    omega
end Erdos126.Poly
