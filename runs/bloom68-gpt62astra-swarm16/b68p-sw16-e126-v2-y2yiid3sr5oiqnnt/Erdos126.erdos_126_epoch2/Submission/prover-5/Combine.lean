import Submission.Normalize
import Submission.Partners
import Submission.Height
import Submission.Exceptional
import Submission.GoodSum
import Submission.WitnessHeight

/-! # A polynomial bound for sets having smooth restricted sums -/

namespace Erdos126.Poly

/-- For the chosen exceptional threshold, the remaining term from the real height
comparison can absorb at most half the height. -/
private lemma small_max (M k : ℕ) (hm : 0 < M)
    (h : ht M ≤ (3*(k:ℝ)+2) * ((k:ℝ) * (ht M / (10*((k:ℝ)+1)^2))) + 4*Real.log 2) :
    M ≤ 128 := by
  have hh : 0 ≤ ht M := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*M by omega))
  have hden : 0 < 10*((k:ℝ)+1)^2 := by positivity
  have hnum : (3*(k:ℝ)+2)*k*2 ≤ 10*((k:ℝ)+1)^2 := by nlinarith
  have hhalf : (3*(k:ℝ)+2) * ((k:ℝ) * (ht M / (10*((k:ℝ)+1)^2))) ≤ ht M / 2 := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hden (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right hnum hh]
  have hlog : Real.log ((2*M:ℕ):ℝ) ≤ Real.log ((2:ℝ)^8) := by
    change ht M ≤ _
    rw [Real.log_pow]; norm_num; linarith
  have hle := (Real.log_le_log_iff (by positivity) (by norm_num)).mp hlog
  norm_num at hle
  exact_mod_cast (by linarith : (M:ℝ) ≤ 128)

/-- Polynomial bound for a positive set with no common prime factor. -/
theorem normalized_card_le (A S : Finset ℕ) (hpos : ∀ x ∈ A, 0 < x)
    (hS : ∀ p ∈ S, p.Prime) (hprim : ∀ p, p.Prime → ∃ x ∈ A, ¬p ∣ x)
    (hs : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x+y).primeFactors ⊆ S) :
    A.card ≤ 256 * (S.card+1)^5 := by
  classical
  let K := 10*(S.card+1)^2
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
  have hsM := small_max M S.card hm (by simpa [D,K] using hheight)
  have hI : A ⊆ Finset.Icc 1 M := fun x hx => Finset.mem_Icc.mpr (hA x hx)
  have hcardM : A.card ≤ M := by simpa using Finset.card_le_card hI
  exact (hcardM.trans hsM).trans (by ring_nf; omega)

/-- The original restricted sum product controls the cardinality polynomially. -/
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
