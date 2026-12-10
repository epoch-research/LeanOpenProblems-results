import Submission.Geometry
import Submission.Packing
import Submission.PrimeSupport

/-! Two centers suffice to cover the positive elements by pole neighborhoods.
Combining this cover with the packing bound gives a cubic bound for the size
of the set in terms of the number of primes. -/

namespace Erdos126.Aux

private theorem positive_card_bound {A S : Finset ℕ} (hcard : 1 < A.card)
    (hA : ∀ a ∈ A, 0 < a) (hS : ∀ p ∈ S, Nat.Prime p)
    (hsupp : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S) :
    A.card ≤ 10 * S.card ^ 3 := by
  classical
  have hne : A.offDiag.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
    exact ⟨(a,b), Finset.mem_offDiag.mpr ⟨ha,hb,hab⟩⟩
  -- Use a pair with the largest reduced denominator as the two centers.
  obtain ⟨⟨u,v⟩, huv, hpeak⟩ := A.offDiag.exists_max_image (fun a => height a.1 a.2) hne
  obtain ⟨hu, hv, hdiff⟩ := Finset.mem_offDiag.mp huv
  let L := height u v
  have hLpos : 0 < L := height_pos (hA u hu) (hA v hv) hdiff
  have hsum : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 0 < ∑ p ∈ S, weight p x y :=
    fun x hx y hy hxy => global_pos hS (hA x hx) (hA y hy) hxy (hsupp x hx y hy hxy)
  have hSne : S.Nonempty := by
    by_contra! he
    have := hsum u hu v hv hdiff
    simp [he] at this
  have hSp : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hSne
  let w := L / (4 * S.card)
  have hw : 0 < w := div_pos hLpos (by positivity)
  have heq : L = 4 * (S.card : ℝ) * w := by
    dsimp only [w]
    field_simp
  have hmax : ∀ p ∈ S, ∀ x ∈ A, ∀ y ∈ A, weight p x y ≤ L := by
    intro p hp x hx y hy
    by_cases he : x = y
    · simpa [he] using hLpos.le
    · exact (weight_le_height (hS p hp) x y).trans
        (hpeak (x,y) (Finset.mem_offDiag.mpr ⟨hx,hy,he⟩))
  let balls (z : ℕ) (p : ℕ) := A.filter (fun x => w ≤ weight p x z)
  let cover (z : ℕ) := S.biUnion (balls z)
  have hsize (z : ℕ) (hz : z ∈ A) : (cover z).card ≤ S.card * (1 + 4 * S.card ^ 2) := by
    apply Finset.card_biUnion_le.trans
    calc
      ∑ p ∈ S, (balls z p).card ≤ ∑ _p ∈ S, (1 + 4 * S.card ^ 2) := by
        apply Finset.sum_le_sum
        intro p hp
        exact cluster_bound hw heq hmax hsum (fun q hq x hx y hy t ht =>
          local_triangle (hS q hq) (hA x hx) (hA y hy) (hA t ht)) hp hz
      _ = _ := by simp
  -- A denominator of height at least L/4 must have a contribution of at
  -- least w = L/(4|S|) at some prime in S.
  have hlarge (a : ℕ) (ha : a ∈ A) (z : ℕ) (hz : z ∈ A) (hd : L ≤ 4 * height a z) :
      z ∈ cover a := by
    have haz : a ≠ z := by
      rintro rfl
      simp only [height_self, mul_zero] at hd
      exact hLpos.not_ge hd
    have hh := height_le_sum hS (hA a ha) (hA z hz) haz (hsupp a ha z hz haz)
    obtain ⟨p, hp, hweight⟩ : ∃ p ∈ S, w ≤ weight p a z := by
      by_contra! h
      have hlt := Finset.sum_lt_sum_of_nonempty hSne
        (fun p hp => (max_lt (h p hp) hw : max (weight p a z) 0 < w))
      simp only [Finset.sum_const, nsmul_eq_mul] at hlt
      linarith only [hh, hlt, hd, heq]
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr
      ⟨hz, (weight_swap p a z) ▸ hweight⟩⟩
  -- The denominator comparison puts every vertex in one of the two covers.
  have hcov : A ⊆ cover u ∪ cover v := by
    intro z hz
    have hd := height_diameter (hA u hu) (hA v hv) (hA z hz) hdiff
    change L ≤ 4 * max (height u z) (height v z) at hd
    rcases le_total (height u z) (height v z) with h | h
    · rw [max_eq_right h] at hd
      exact Finset.mem_union_right _ (hlarge v hv z hz hd)
    · rw [max_eq_left h] at hd
      exact Finset.mem_union_left _ (hlarge u hu z hz hd)
  calc
    A.card ≤ (cover u ∪ cover v).card := Finset.card_le_card hcov
    _ ≤ (cover u).card + (cover v).card := Finset.card_union_le _ _
    _ ≤ S.card * (1 + 4 * S.card^2) + S.card * (1 + 4 * S.card^2) :=
      Nat.add_le_add (hsize u hu) (hsize v hv)
    _ = 2 * S.card * (1 + 4 * S.card^2) := by ring
    _ ≤ 2 * S.card * (S.card^2 + 4 * S.card^2) := by
      have h : 0 < S.card := Finset.card_pos.mpr hSne
      gcongr
      exact Nat.pow_pos h
    _ = _ := by ring

abbrev pairProduct (A : Finset ℕ) : ℕ := ∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)

theorem card_le_cubic (A : Finset ℕ) (hcard : 3 ≤ A.card) :
    A.card ≤ 1 + 10 * (pairProduct A).primeFactors.card ^ 3 := by
  let B := A.erase 0
  have hAB : A.card ≤ B.card + 1 := by
    by_cases h : 0 ∈ A
    · exact (Finset.card_erase_add_one h).ge
    · simp [B, Finset.erase_eq_of_notMem h]
  have hB : ∀ b ∈ B, 0 < b := fun b hb => Nat.pos_of_ne_zero (Finset.mem_erase.mp hb).1
  have hBA : B ⊆ A := Finset.erase_subset _ _
  have hP : 0 < pairProduct A := by
    apply Finset.prod_pos
    rintro ⟨x,y⟩ hxy
    have hn : x ≠ y := (Finset.mem_offDiag.mp hxy).2.2
    change 0 < x+y
    omega
  have hs : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (a+b).primeFactors ⊆ (pairProduct A).primeFactors := by
    intro a ha b hb hab
    apply Nat.primeFactors_mono _ hP.ne'
    exact Finset.dvd_prod_of_mem (fun z : ℕ × ℕ => z.1 + z.2)
      (Finset.mem_offDiag.mpr ⟨hBA ha,hBA hb,hab⟩ : (a,b) ∈ A.offDiag)
  have := positive_card_bound (by omega : 1 < B.card) hB
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) hs
  omega

end Erdos126.Aux
