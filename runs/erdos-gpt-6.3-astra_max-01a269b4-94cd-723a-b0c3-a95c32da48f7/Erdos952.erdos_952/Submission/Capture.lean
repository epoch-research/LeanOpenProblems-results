import Submission.InvData
/-! Selecting a common value using CRT spacing. -/
noncomputable section
namespace Moat.Inv
open Finset
open scoped BigOperators

variable {α : Type} {j q k L : ℕ} {I : Finset SP} {S : Finset α}

/-- Pigeonhole a positive mass among at most `E a` choices. -/
private theorem capture_popular {β : Type} {B : Finset β} {a b : ℤ} {m : ℝ}
    (hm : 0 < m) (hB : (B.card : ℝ) ≤ E a) (f : β → ℝ)
    (hs : E b * m ≤ ∑ i ∈ B, f i) : ∃ i ∈ B, E (b-a) * m ≤ f i := by
  have hne : B.Nonempty := by
    have hpos := (mul_pos (E_pos _) hm).trans_le hs
    by_contra! he
    simp [he] at hpos
  refine exists_le_of_sum_le (f := fun _ ↦ E (b-a) * m) hne (le_trans ?_ hs)
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hB (by positivity)).trans_eq ?_
  rw [← mul_assoc, E_mul, add_comm a, sub_add_cancel]

/-- After excluding the primes already selected, count hits in both orders,
then choose a popular remaining prime and a popular residue for it. -/
private theorem capture_step (hI : Band j I) (hS : S.Nonempty)
    (W : α → GaussianInt) (A : (i : SP) → Finset (F i))
    (hA : ∀ i ∈ I, ((A i).card:ℝ) ≤ E ((j:ℤ)-L))
    (hfreq : ∀ t ∈ S, E ((j:ℤ)-q) ≤ ((I.filter fun i ↦ red i (W t) ∈ A i).card:ℝ))
    {J : Finset SP} (hJ : (2:ℝ)*J.card ≤ E ((j:ℤ)-q)) :
    ∃ i ∈ I \ J, ∃ V ⊆ S, V.Nonempty ∧
      (∀ x ∈ V, ∀ y ∈ V, red i (W x) = red i (W y)) ∧
      (S.card:ℝ) ≤ E ((j:ℤ)+q+2-L) * V.card := by
  have hleft (t) (ht : t ∈ S) : E ((j:ℤ)-q-1) ≤
      (((I \ J).filter fun i ↦ red i (W t) ∈ A i).card:ℝ) := by
    let H := I.filter fun i ↦ red i (W t) ∈ A i
    have hsub : H \ J ⊆ (I \ J).filter fun i ↦ red i (W t) ∈ A i := by
      intro i hi
      obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
      obtain ⟨hi, ha⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi, hn⟩, ha⟩
    have h : E ((j:ℤ)-q) ≤ ((H \ J).card:ℝ) + J.card := by
      refine (hfreq t ht).trans ?_
      exact_mod_cast card_le_card_sdiff_add_card (s := H) (t := J)
    refine le_trans ?_ (Nat.cast_le.mpr (card_le_card hsub))
    have he := E_mul_two ((j:ℤ)-q-1)
    rw [sub_add_cancel] at he
    linarith only [h, hJ, he]
  have hsum : E ((j:ℤ)-q-1) * S.card ≤
      ∑ i ∈ I \ J, ((S.filter fun t ↦ red i (W t) ∈ A i).card:ℝ) := by
    calc
      _ = ∑ _ ∈ S, E ((j:ℤ)-q-1) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ t ∈ S, (((I \ J).filter fun i ↦ red i (W t) ∈ A i).card:ℝ) := sum_le_sum hleft
      _ = _ := by simp only [natCast_card_filter]; rw [sum_comm]
  have hcard : ((I \ J).card:ℝ) ≤ E ((j:ℤ)+1) := by
    rw [← Int.natCast_add_one, ← E_natCast]
    exact_mod_cast (hI.sub (sdiff_subset (t := J))).card
  have hp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hS)
  obtain ⟨i, hi, hhit⟩ := capture_popular hp hcard _ hsum
  have hres : E (-(q:ℤ)-2) * S.card ≤
      ∑ a ∈ A i, ((S.filter fun t ↦ red i (W t) = a).card:ℝ) := by
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter S (A i) (fun t ↦ red i (W t))]
    rw [show (j:ℤ)-q-1-(j+1) = -(q:ℤ)-2 by omega] at hhit
    exact hhit
  obtain ⟨a, _, ha⟩ := capture_popular hp (hA i (mem_sdiff.mp hi).1) _ hres
  refine ⟨i, hi, S.filter (fun t ↦ red i (W t) = a), filter_subset .., ?_, ?_, ?_⟩
  · exact card_pos.mp (Nat.cast_pos.mp ((mul_pos (E_pos _) hp).trans_le ha))
  · exact fun _ hx _ hy ↦ (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (E_nonneg _))
    rw [← mul_assoc, E_mul, show (j:ℤ)+q+2-L + (-q-2-(j-L)) = 0 by omega, E_zero, one_mul]

theorem capture (hI : Band j I) (hS : S.Nonempty)
    (W : α → GaussianInt) (hb : ∀ x ∈ S, ∀ y ∈ S, nn (W x - W y) < 2^(j*k))
    (A : (i : SP) → Finset (F i)) (hA : ∀ i ∈ I, ((A i).card:ℝ) ≤ E ((j:ℤ)-L))
    (hfreq : ∀ t ∈ S, E ((j:ℤ)-q) ≤ ((I.filter fun i ↦ red i (W t) ∈ A i).card:ℝ))
    (hk : (2:ℝ)*k ≤ E ((j:ℤ)-q)) :
    ∃ w : GaussianInt, ∃ U ⊆ S, U.Nonempty ∧ (∀ t ∈ U, W t = w) ∧
      (S.card:ℝ) ≤ E (((j:ℤ)+q+2-L) * k) * U.card := by
  have select (r : ℕ) (hr : r ≤ k) : ∃ J ⊆ I, J.card = r ∧ ∃ U ⊆ S, U.Nonempty ∧
      (∀ i ∈ J, ∀ x ∈ U, ∀ y ∈ U, red i (W x) = red i (W y)) ∧
      (S.card:ℝ) ≤ E (((j:ℤ)+q+2-L) * r) * U.card := by
    induction r with
    | zero => exact ⟨∅, empty_subset _, rfl, S, Subset.rfl, hS, by simp, by simp⟩
    | succ r ih =>
      obtain ⟨J, hJ, hj, U, hU, hne, heq, hsize⟩ := ih (by omega)
      have hsmall : (2:ℝ)*J.card ≤ E ((j:ℤ)-q) := by
        refine le_trans ?_ hk
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (by norm_num)
      obtain ⟨i, hi, V, hV, hne', heq', hsize'⟩ := capture_step hI hne W A hA
        (fun t ht ↦ hfreq t (hU ht)) hsmall
      obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
      refine ⟨insert i J, insert_subset hi hJ, by rw [card_insert_of_notMem hn, hj],
        V, hV.trans hU, hne', ?_, ?_⟩
      · intro p hp x hx y hy
        rcases mem_insert.mp hp with rfl | hp
        · exact heq' x hx y hy
        · exact heq p hp x (hV hx) y (hV hy)
      · refine hsize.trans ((mul_le_mul_of_nonneg_left hsize' (E_nonneg _)).trans_eq ?_)
        rw [← mul_assoc, E_mul, Int.natCast_succ, mul_add, mul_one]
  obtain ⟨J, hJ, hj, U, hU, hne, heq, hsize⟩ := select k le_rfl
  obtain ⟨s, hs⟩ := hne
  refine ⟨W s, U, hU, ⟨s, hs⟩, ?_, hsize⟩
  intro t ht
  by_contra hne'
  have hsep := (hI.sub hJ).spacing hne' (fun i hi ↦ heq i hi t ht s hs)
  rw [hj] at hsep
  exact (hb t (hU ht) s (hU hs)).not_ge hsep

end Moat.Inv
