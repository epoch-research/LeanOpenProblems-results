import FormalConjecturesUtil

/-! A local ordered matching for balancing a transition system. -/

namespace Erdos184.Winding

open Finset

private lemma count_below_orderEmb {α : Type*} [LinearOrder α] (S : Finset α)
    {k : ℕ} (hc : S.card = k) (i : Fin k) :
    (S.filter (· < S.orderEmbOfFin hc i)).card = i.val := by
  classical
  have he : S.filter (· < S.orderEmbOfFin hc i) =
      (Finset.Iio i).map (S.orderEmbOfFin hc).toEmbedding := by
    ext x
    simp only [mem_filter, mem_map, mem_Iio]
    constructor
    · rintro ⟨hx, hl⟩
      let j := (S.orderIsoOfFin hc).symm ⟨x, hx⟩
      have hj : S.orderEmbOfFin hc j = x := by
        change ((S.orderIsoOfFin hc) j).val = x
        simp [j]
      exact ⟨j, (S.orderEmbOfFin hc).lt_iff_lt.mp (hj ▸ hl), hj⟩
    · rintro ⟨j, hji, rfl⟩
      exact ⟨S.orderEmbOfFin_mem hc j, (S.orderEmbOfFin hc).strictMono hji⟩
  simp [he, Fin.card_Iio]

private lemma count_le_orderEmb {α : Type*} [LinearOrder α] (S : Finset α)
    {k : ℕ} (hc : S.card = k) (i : Fin k) :
    (S.filter (· ≤ S.orderEmbOfFin hc i)).card = i.val + 1 := by
  classical
  have hlt := count_below_orderEmb S hc i
  have hsplit : S.filter (· ≤ S.orderEmbOfFin hc i) =
      insert (S.orderEmbOfFin hc i) (S.filter (· < S.orderEmbOfFin hc i)) := by
    ext x
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨h, h'⟩
      exact Or.imp_right (And.intro h) (eq_or_lt_of_le h')
    · rintro (rfl | ⟨hx, hl⟩)
      · simp
      · exact ⟨hx, hl.le⟩
  simp [hsplit, hlt]

/-- In the sorted lists of inputs and outputs of equal size, match the `j`-th input
    with the `(j+1)`-th output (indices modulo the common size). The cut condition
    ensures that only the input at the last index can be matched backward. -/
theorem exists_matching_one_descent {α : Type*} [LinearOrder α]
    (I O : Finset α) (hc : I.card = O.card)
    (hcut : ∀ t : α, (O.filter (· ≤ t)).card ≤ (I.filter (· ≤ t)).card + 1) :
    ∃ f : I ≃ O, (univ.filter fun i : I => (f i).val < i.val).card ≤ 1 := by
  classical
  obtain ⟨k, hi⟩ : ∃ k, I.card = k := ⟨_, rfl⟩
  have ho := hc.symm.trans hi
  let p := I.orderIsoOfFin hi
  let q := O.orderIsoOfFin ho
  let f : I ≃ O := p.symm.toEquiv.trans ((finRotate k).trans q.toEquiv)
  refine ⟨f, card_le_one_iff.mpr ?_⟩
  intro x y hx hy
  rcases k with _ | k
  · exact (p.symm x).elim0
  · have last_of_back : ∀ (x : I), (f x).val < x.val → p.symm x = Fin.last k := by
      intro x h
      by_contra hn
      let j := p.symm x
      let l := finRotate (k + 1) j
      have hj : I.orderEmbOfFin hi j = x.val := by
        change (p (p.symm x)).val = x.val
        simp
      have hl : O.orderEmbOfFin ho l = (f x).val := rfl
      have hlt := count_below_orderEmb I hi j
      have hle := count_le_orderEmb O ho l
      have hs : I.filter (· ≤ (f x).val) ⊆ I.filter (· < x.val) :=
        by intro z hz; exact mem_filter.mpr ⟨(mem_filter.mp hz).1, lt_of_le_of_lt (mem_filter.mp hz).2 h⟩
      rw [hj] at hlt
      rw [hl] at hle
      have hcut' := hcut (f x).val
      have hsucc : l.val = j.val + 1 := coe_finRotate_of_ne_last hn
      have := card_le_card hs
      omega
    exact p.symm.injective ((last_of_back x (mem_filter.mp hx).2).trans
      (last_of_back y (mem_filter.mp hy).2).symm)

/-- Clockwise distance on a labelled circle. -/
def cwDist {N : ℕ} (x y : Fin N) : ℕ :=
  if y < x then N + y.val - x.val else y.val - x.val

private lemma sum_val_add_prefix {N : ℕ} (S : Finset (Fin N)) :
    (∑ i : S, i.val.val) + (∑ t : Fin N, (S.filter (· ≤ t)).card) = S.card * N := by
  classical
  have hper (i : Fin N) : ∑ t : Fin N, (if i ≤ t then 1 else 0) = N - i.val := by
    rw [← card_filter, filter_le_eq_Ici, Fin.card_Ici]
  rw [univ_eq_attach S, sum_attach S Fin.val]
  simp_rw [card_filter]
  rw [sum_comm (s := univ) (t := S)]
  simp_rw [hper]
  rw [← sum_add_distrib]
  calc
    _ = ∑ _ ∈ S, N := sum_congr rfl fun i _ => by have := i.isLt; omega
    _ = _ := by simp

/-- Under discrepancy one in both directions every input can be assigned a unique output
    using at most two full clockwise rotations in aggregate. -/
theorem exists_matching_short {N : ℕ} (I O : Finset (Fin N)) (hc : I.card = O.card)
    (hcut₁ : ∀ t, (O.filter (· ≤ t)).card ≤ (I.filter (· ≤ t)).card + 1)
    (hcut₂ : ∀ t, (I.filter (· ≤ t)).card ≤ (O.filter (· ≤ t)).card + 1) :
    ∃ f : I ≃ O, (∑ i : I, cwDist i.val (f i).val) ≤ 2*N := by
  classical
  obtain ⟨f, hf⟩ := exists_matching_one_descent I O hc hcut₁
  refine ⟨f, ?_⟩
  have hA := sum_val_add_prefix I
  have hB := sum_val_add_prefix O
  rw [hc] at hA
  have hpre := sum_le_sum (s := univ) fun t _ => hcut₂ t
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hpre
  have hcost (i : I) : cwDist i.val (f i).val + i.val.val =
      (f i).val.val + N*(if (f i).val < i.val then 1 else 0) := by
    unfold cwDist
    have := i.val.isLt
    split_ifs with h
    · simp only [mul_one]
      omega
    · have hle : i.val.val ≤ (f i).val.val := Fin.le_iff_val_le_val.mp (not_lt.mp h)
      simp only [mul_zero, add_zero]
      omega
  have h := sum_congr (s₁ := univ) rfl fun i _ => hcost i
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← card_filter,
      f.sum_comp (fun j : O => j.val.val)] at h
  have hh := Nat.mul_le_mul_left N hf
  simp only [mul_one] at hh
  omega

end Erdos184.Winding
