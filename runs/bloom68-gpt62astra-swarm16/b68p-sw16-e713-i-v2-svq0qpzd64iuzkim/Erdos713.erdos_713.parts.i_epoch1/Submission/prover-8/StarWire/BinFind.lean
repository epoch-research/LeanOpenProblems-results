import FormalConjecturesUtil

/-! # Choosing original-degree dyadic bins in arbitrary multirelations

The multiedge type can be infinite. All counts are on the given finite atom family;
no simplicity or balance is required. `exists_bin` selects a dense subfamily all
of whose endpoints survive the original-degree trim, and with two-sided controls on
both the original degree at each endpoint and the number of supported states.
-/

noncomputable section
open Finset
open scoped Classical
namespace Erdos713.BinFind
variable {M X Y : Type*}

abbrev deg [DecidableEq X] (E : Finset M) (f : M → X) (x : X) :=
  (E.filter fun e => f e = x).card

private theorem below_cost [Fintype X] (E : Finset M) (f : M → X) {v : ℝ} (hv : 0 ≤ v) :
    4 * ((E.filter fun e => 4*(Fintype.card X : ℝ)*(deg E f (f e):ℝ) < v).card : ℝ) ≤ v := by
  classical
  let nx : ℝ := Fintype.card X
  let P (x : X) := 4*nx*(deg E f x : ℝ) < v
  let A := univ.filter P
  have h : ∑ x ∈ A, deg E f x = (E.filter fun e => P (f e)).card := by
    simpa only [A, deg, mem_filter, mem_univ, true_and] using sum_card_fiberwise_eq_card_filter E A f
  have hpos : nx ≠ 0 ∨ IsEmpty X := by
    by_cases hx : Fintype.card X = 0
    · exact Or.inr (Fintype.card_eq_zero_iff.mp hx)
    · left; dsimp [nx]; exact_mod_cast hx
  rcases hpos with hn | hi
  · have hnx : 0 < nx := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hn)
    have hc : (A.card : ℝ) ≤ nx := by dsimp [nx]; exact_mod_cast card_le_univ A
    have hs : 4*nx*((E.filter fun e => P (f e)).card : ℝ) ≤ nx*v := calc
      _ = ∑ x ∈ A, 4*nx*(deg E f x : ℝ) := by rw [← h, Nat.cast_sum, mul_sum]
      _ ≤ ∑ _ ∈ A, v := sum_le_sum fun x hx => le_of_lt (mem_filter.mp hx).2
      _ = A.card*v := by simp
      _ ≤ nx*v := mul_le_mul_of_nonneg_right hc hv
    have h' : 4*((E.filter fun e => P (f e)).card : ℝ) ≤ v := by
      apply le_of_mul_le_mul_left (a := nx) _ hnx
      linarith
    exact h'
  · let _ := hi
    have hem : E = ∅ := eq_empty_iff_forall_notMem.mpr fun e _ => isEmptyElim (f e)
    simpa [hem] using hv

private theorem one_side [DecidableEq X] {E S : Finset M} {f : M → X} {i : ℕ}
    (hSE : S ⊆ E) (hi : ∀ e ∈ S, Nat.log 2 (deg E f (f e)) = i) :
    (S.image f).card * (2^(i+1)) ≤ 2*E.card ∧ ∀ x ∈ S.image f, deg E f x ≤ 2^(i+1) := by
  classical
  have bounds (x) (hx : x ∈ S.image f) : 2^i ≤ deg E f x ∧ deg E f x ≤ 2^(i+1) := by
    obtain ⟨e, he,rfl⟩ := mem_image.mp hx
    have hp : 0 < deg E f (f e) := card_pos.mpr ⟨_,mem_filter.mpr ⟨hSE he, rfl⟩⟩
    rw [← hi e he]
    exact ⟨Nat.pow_log_le_self 2 hp.ne', (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le⟩
  have hs : (S.image f).card * 2^i ≤ E.card := calc
    _ = ∑ _ ∈ S.image f, 2^i := by simp
    _ ≤ ∑ x ∈ S.image f, deg E f x := sum_le_sum fun x hx => (bounds x hx).1
    _ = (E.filter fun e => f e ∈ S.image f).card := sum_card_fiberwise_eq_card_filter E (S.image f) f
    _ ≤ E.card := card_filter_le _ _
  constructor
  · rw [pow_succ]; linarith
  · exact fun x hx => (bounds x hx).2

/-- Select a sub-bin of a positive-density bad family, with large original degree
at *all* surviving states and the correct two density factors for the trace test. -/
theorem exists_bin [Fintype X] [Fintype Y] (E B : Finset M) (f : M → X) (g : M → Y)
    {δ : ℝ} (hδ : 0 < δ) (hE : 0 < E.card) (hB : B ⊆ E) (hd : δ * E.card ≤ B.card) :
    ∃ S : Finset M, ∃ DL DR : ℕ, S ⊆ B ∧ 0 < DL ∧ 0 < DR ∧
      δ * E.card ≤ 2 * (1 + (Nat.log 2 E.card : ℝ))^2 * S.card ∧
      (S.image f).card*DL ≤ 2*E.card ∧ (S.image g).card*DR ≤ 2*E.card ∧
      (∀ x ∈ S.image f, δ*E.card ≤ 4*(Fintype.card X : ℝ)*deg E f x ∧ deg E f x ≤ DL) ∧
      (∀ y ∈ S.image g, δ*E.card ≤ 4*(Fintype.card Y : ℝ)*deg E g y ∧ deg E g y ≤ DR) := by
  classical
  let v := δ*(E.card : ℝ)
  have hv : 0 < v := mul_pos hδ (by exact_mod_cast hE)
  let px e := 4*(Fintype.card X : ℝ)*deg E f (f e) < v
  let py e := 4*(Fintype.card Y : ℝ)*deg E g (g e) < v
  let T := B.filter fun e => ¬ px e ∧ ¬ py e
  have hl : 4*((E.filter px).card : ℝ) ≤ v := below_cost E f hv.le
  have hr : 4*((E.filter py).card : ℝ) ≤ v := below_cost E g hv.le
  have hc : B.card ≤ T.card + (E.filter px).card + (E.filter py).card := by
    have h : B ⊆ (T ∪ E.filter px) ∪ E.filter py := by
      intro e he
      by_cases hp : px e
      · exact mem_union_left _ <| mem_union_right _ <| mem_filter.mpr ⟨hB he,hp⟩
      by_cases hq : py e
      · exact mem_union_right _ <| mem_filter.mpr ⟨hB he,hq⟩
      exact mem_union_left _ <| mem_union_left _ <| mem_filter.mpr ⟨he,hp,hq⟩
    exact (card_le_card h).trans <| (card_union_le ..).trans <| Nat.add_le_add_right (card_union_le ..) _
  have hm : v ≤ 2*T.card := by
    have hcr : (B.card:ℝ) ≤ T.card + (E.filter px).card + (E.filter py).card := by exact_mod_cast hc
    change v ≤ B.card at hd
    linarith
  have hT : T.Nonempty := by
    apply card_pos.mp
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero] at hm
    exact hv.not_ge hm
  let D := 1+Nat.log 2 E.card
  let ℓ e := (Nat.log 2 (deg E f (f e)), Nat.log 2 (deg E g (g e)))
  let box := range D ×ˢ range D
  have hℓ (e : M) : ℓ e ∈ box := by
    apply mem_product.mpr; constructor <;> apply mem_range.mpr <;> dsimp [ℓ,D]
    · have : deg E f (f e) ≤ E.card := card_filter_le _ _
      simpa [Nat.add_comm] using Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) this)
    · have : deg E g (g e) ≤ E.card := card_filter_le _ _
      simpa [Nat.add_comm] using Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) this)
  obtain ⟨ij,_,hmax⟩ := box.exists_max_image (fun k => (T.filter fun e => ℓ e = k).card)
      (hT.elim fun e _ => ⟨ℓ e, hℓ e⟩)
  let S := T.filter fun e => ℓ e = ij
  have hST : S ⊆ T := filter_subset _ _
  have hSB : S ⊆ B := hST.trans (filter_subset _ _)
  have hds : T.card ≤ D^2 * S.card := calc
    _ = ∑ k ∈ box, (T.filter fun e => ℓ e = k).card := card_eq_sum_card_fiberwise fun e _ => hℓ e
    _ ≤ ∑ _ ∈ box, S.card := sum_le_sum hmax
    _ = _ := by simp [box,pow_two]
  obtain ⟨bx,dx⟩ := one_side (f := f) (S := S) (i := ij.1) (hSB.trans hB)
    (fun e he => show (ℓ e).1 = ij.1 from congrArg Prod.fst (show ℓ e = ij from (mem_filter.mp he).2))
  obtain ⟨by',dy⟩ := one_side (f := g) (S := S) (i := ij.2) (hSB.trans hB)
    (fun e he => show (ℓ e).2 = ij.2 from congrArg Prod.snd (show ℓ e = ij from (mem_filter.mp he).2))
  refine ⟨S, _, _, hSB, by positivity, by positivity, ?_, bx, by', ?_, ?_⟩
  · have hdr : (T.card : ℝ) ≤ (1 + (Nat.log 2 E.card : ℝ))^2 * S.card := by exact_mod_cast hds
    change v ≤ _
    linarith
  · intro x hx
    have hdx := dx x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact ⟨le_of_not_gt (mem_filter.mp (hST he)).2.1, hdx⟩
  · intro y hy
    have hdy := dy y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact ⟨le_of_not_gt (mem_filter.mp (hST he)).2.2, hdy⟩

end Erdos713.BinFind
