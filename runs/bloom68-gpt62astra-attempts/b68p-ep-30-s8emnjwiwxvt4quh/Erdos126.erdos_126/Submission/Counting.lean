import Submission.Heights
import Submission.Congruences
import Submission.Energy
import Submission.Cluster

/-!
# Covering the set by congruence classes

Choose two anchors of maximal relative height `H`. The points having a large
prime-power part of their reduced sum with the same anchor, at the same prime,
form a cluster. Within that cluster, the excess at the chosen prime gives a
gain for the distances over the sums; the energy bound controls the losses at
all other primes. This yields a polynomial bound independent of `H`.
-/

namespace E126

open Finset

private def excess (x p y : ℕ) := (x+y).factorization p - (2*x).factorization p

private theorem fiber_card {B S : Finset ℕ} {H x p : ℕ} (hH : 16 ≤ H) (hx : 0 < x)
    (hpr : ∀ q ∈ S, Nat.Prime q) (hp : p ∈ S) (hpos : ∀ y ∈ B, 0 < y)
    (hheight : ∀ y ∈ B, ∀ z ∈ B, (y+z) / Nat.gcd y z ≤ 2*H)
    (hS : ∀ z ∈ B.offDiag, (z.1+z.2).primeFactors ⊆ S)
    (hlarge : ∀ y ∈ B, H ≤ (p ^ excess x p y)^(4*S.card)) :
    B.card ≤ 1 + 8*S.card^2 := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  obtain ⟨w, hw, hmin⟩ := B.exists_min_image (excess x p) hB
  have hsize := hlarge w hw
  have he : 0 < excess x p w := by
    by_contra! hz
    have : excess x p w = 0 := by omega
    rw [this, pow_zero, one_pow] at hsize
    omega
  have hval (y : ℕ) (hy : y ∈ B) : (2*x).factorization p + excess x p w ≤ (x+y).factorization p := by
    have h := hmin y hy
    change excess x p w ≤ (x+y).factorization p - (2*x).factorization p at h
    omega
  apply cluster_card hpr hp hH hsize hS (fun q hq => energy B q H (hpr q hq) hpos hheight)
  intro z hz
  obtain ⟨hy, hz', hne⟩ := mem_offDiag.mp hz
  exact cluster_val hx hne (hpr _ hp) he (hval _ hy) (hval _ hz')

private theorem positive_card_le {A S : Finset ℕ} (hpos : ∀ x ∈ A, 0 < x)
    (hpr : ∀ q ∈ S, Nat.Prime q) (hS : ∀ z ∈ A.offDiag, (z.1+z.2).primeFactors ⊆ S) :
    A.card ≤ 256 + 2*S.card*(1 + 8*S.card^2) := by
  rcases anchors A hpos with hsmall | ⟨H, a, b, hH, ha, hb, hheight, hfar⟩
  · omega
  let X : Finset ℕ := {a,b}
  have hXA : X ⊆ A := by
    intro x hx
    simp only [X, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  let I := X ×ˢ S
  let C (i : ℕ × ℕ) := A.filter fun y => H ≤ (i.2 ^ excess i.1 i.2 y)^(4*S.card)
  have hsub : A ⊆ I.biUnion C := by
    intro y hy
    obtain ⟨x, hx, hne, hxy⟩ := hfar y hy
    have hx' := hXA hx
    have hSxy := hS (x,y) (mem_offDiag.mpr ⟨hx',hy,hne⟩)
    obtain ⟨p, hp, hlarge⟩ := large_factor hH (hpos _ hx') (hpos _ hy) hxy hSxy
    apply mem_biUnion.mpr
    exact ⟨(x,p), mem_product.mpr ⟨hx,hp⟩, mem_filter.mpr ⟨hy,hlarge⟩⟩
  have hbound (i : ℕ × ℕ) (hi : i ∈ I) : (C i).card ≤ 1 + 8*S.card^2 := by
    obtain ⟨hx, hp⟩ := mem_product.mp hi
    have hCA : C i ⊆ A := filter_subset _ _
    exact fiber_card hH (hpos _ (hXA hx)) hpr hp (fun _ hy => hpos _ (hCA hy))
      (fun _ hy _ hz => hheight _ (hCA hy) _ (hCA hz))
      (fun z hz => hS z (offDiag_mono hCA hz)) (fun _ hy => (mem_filter.mp hy).2)
  have hX : X.card ≤ 2 := by simpa [X] using card_insert_le a ({b} : Finset ℕ)
  calc
    A.card ≤ (I.biUnion C).card := card_le_card hsub
    _ ≤ I.card * (1+8*S.card^2) := card_biUnion_le_card_mul I C _ hbound
    _ ≤ (2*S.card) * (1+8*S.card^2) := by
      rw [show I.card = X.card * S.card from card_product ..]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hX)
    _ ≤ _ := Nat.le_add_left ..

/-- All primes occurring in off-diagonal sums. -/
def sumSupport (A : Finset ℕ) := (∏ z ∈ A.offDiag, (z.1 + z.2)).primeFactors

/-- With `s` distinct prime divisors of its off-diagonal sums, `A` has `O(s^3)` elements. -/
theorem card_le_poly (A : Finset ℕ) :
    A.card ≤ 257 + 2*(sumSupport A).card*(1 + 8*(sumSupport A).card^2) := by
  let T := A.erase 0
  have ht : T ⊆ A := erase_subset ..
  have hpos (x : ℕ) (hx : x ∈ T) : 0 < x := Nat.pos_of_ne_zero (ne_of_mem_erase hx)
  have hprod : (∏ z ∈ A.offDiag, (z.1+z.2)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro z hz
    have h := (mem_offDiag.mp hz).2.2
    omega
  have hS (z : ℕ × ℕ) (hz : z ∈ T.offDiag) : (z.1+z.2).primeFactors ⊆ sumSupport A :=
    Nat.primeFactors_mono (dvd_prod_of_mem (fun u : ℕ × ℕ => u.1+u.2) (offDiag_mono ht hz)) hprod
  have h := positive_card_le (S := sumSupport A) hpos (fun _ hq => Nat.prime_of_mem_primeFactors hq) hS
  have herase : A.card - 1 ≤ T.card := pred_card_le_card_erase
  omega

end E126
