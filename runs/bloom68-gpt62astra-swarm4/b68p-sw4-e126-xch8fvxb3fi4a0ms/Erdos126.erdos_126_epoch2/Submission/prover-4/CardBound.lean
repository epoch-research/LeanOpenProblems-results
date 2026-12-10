import Submission.Far

/-! A polynomial upper bound on the number of elements of a set in terms of the number of prime divisors of its pair sums. -/

namespace Erdos126
open Finset

lemma norm_card_bound (A S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (hpos : ∀ a ∈ A, 0 < a) (hnorm : A.gcd id = 1)
    (hsm : ∀ x∈A, ∀ y∈A, x≠y → (x+y).primeFactors ⊆ S) : A.card ≤ 1023 * (S.card+2)^4 := by
  by_cases hsmall : A.card ≤ 1
  · have hpow : 0 < (S.card+2)^4 := by positivity
    omega
  have hn : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨⟨a,b⟩, hmem, hdom⟩ := (A.product A).exists_max_image (fun z ↦ pdist z.1 z.2) (hn.product hn)
  have ha := (mem_product.mp hmem).1
  have hb := (mem_product.mp hmem).2
  let D := pdist a b
  have hd (x : ℕ) (hx : x∈A) (y : ℕ) (hy : y∈A) : pdist x y ≤ D := hdom (x,y) (mem_product.mpr ⟨hx,hy⟩)
  have hl : Real.log 2 ≤ D := by
    obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hsmall)
    exact (log_two_le_pdist (hpos _ hu) (hpos _ hv) huv).trans (hd _ hu _ hv)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 < D := by linarith
  let M := A.max' hn
  have hM := A.max'_mem hn
  have HM (x : ℕ) (hx : x ∈ A) : x + x ≤ 2*M := by have := A.le_max' x hx; dsimp [M]; omega
  have lM : Real.log (2*M : ℕ) ≤ (S.card + 2 : ℝ)*D := by
    have hm0 : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos M hM).ne'
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hm0]
    have := log_height_le A S D (by omega) hpos hnorm hsm hd hM
    change Real.log 2 + Real.log M ≤ _
    dsimp only [M] at *; linarith
  let B (x : ℕ) := A.filter fun y => D/2 ≤ pdist x y
  have hB (x : ℕ) (hx : x ∈ A) : (B x).card ≤ S.card * (1+4*S.card^2*(S.card+2)) := far_card A S (2*M) D hD lM hS hsm HM hpos hx
  have hcover : A ⊆ B a ∪ B b := by
    intro y hy
    have ht : D ≤ pdist a y + pdist b y := (pdist_comm y b) ▸ pdist_triangle (a:=a) (b:=y) (c:=b) (hpos _ ha) (hpos _ hy) (hpos _ hb)
    by_cases hf : D/2 ≤ pdist a y
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,hf⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hy,by linarith⟩)
  have hG := (Finset.card_le_card hcover).trans (card_union_le (B a) (B b))
  have hA := hB a ha; have hB' := hB b hb
  have hnum (r : ℕ) : 2 * (r * (1+4*r^2*(r+2))) ≤ 1023 * (r+2)^4 := by ring_nf; omega
  exact (by omega : A.card ≤ 2*(S.card*(1+4*S.card^2*(S.card+2)))).trans (hnum S.card)

lemma univ_card_bound (A : Finset ℕ) :
    A.card ≤ 1024 * (((∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)).primeFactors.card)+2)^4 := by
  let P := ∏ z ∈ A.offDiag, (z.1+z.2)
  let S := P.primeFactors
  change A.card ≤ 1024 * (S.card+2)^4
  have hP : P ≠ 0 := prod_ne_zero_iff.mpr (fun z hz ↦ by have := (mem_offDiag.mp hz).2.2; omega)
  let B := A.erase 0
  have hB : A.card ≤ B.card + 1 := by have := pred_card_le_card_erase (a:=0) (s:=A); dsimp [B]; omega
  have hpow : 0 < (S.card+2)^4 := by positivity
  by_cases hb : B.Nonempty
  · have hp (x : ℕ) (hx : x∈B) : 0<x := Nat.pos_of_ne_zero (mem_erase.mp hx).1
    have hm (x : ℕ) (hx : x∈B) (y : ℕ) (hy : y∈B) (hne : x≠y) : (x+y).primeFactors ⊆ S := by
      have hz : (x,y) ∈ A.offDiag := mem_offDiag.mpr ⟨(mem_erase.mp hx).2, (mem_erase.mp hy).2, hne⟩
      exact Nat.primeFactors_mono (dvd_prod_of_mem (fun z : ℕ × ℕ ↦ z.1+z.2) hz) hP
    obtain ⟨C,hCB,hpC,hnC,hmC⟩ := normalize_set B S hb hp hm
    have h := norm_card_bound C S (fun _ hq ↦ Nat.prime_of_mem_primeFactors hq) hpC hnC hmC
    omega
  · have := not_nonempty_iff_eq_empty.mp hb; have : B.card = 0 := by simp [this]
    omega

end Erdos126
