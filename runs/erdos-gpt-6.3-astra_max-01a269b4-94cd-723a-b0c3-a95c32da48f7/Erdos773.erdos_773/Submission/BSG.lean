import Mathlib

/-! A polynomial Balog–Szemerédi–Gowers lemma for finsets. -/

open Finset
open scoped Pointwise

noncomputable section

namespace E773
namespace BSG

variable {α : Type*}

private lemma count_pairs (s : Finset α) (r : α × α → Prop) [DecidablePred r] :
    (((s ×ˢ s).filter r).card : ℝ) = ∑ x ∈ s, ((s.filter fun y => r (x,y)).card : ℝ) := by
  simp only [card_filter, sum_product, Nat.cast_sum]

variable [DecidableEq α]

/-- Common neighbors in the bipartite graph with neighborhoods `A y` on the left. -/
private def common (s : Finset α) (A : α → Finset α) (x z : α) : Finset α :=
  s.filter fun y => x ∈ A y ∧ z ∈ A y

/-- Bad pairs occur together in few neighborhoods, even counting with multiplicity. -/
private lemma bad_pairs (s : Finset α) (A : α → Finset α) (hA : ∀ y ∈ s, A y ⊆ s)
    (D : ℝ) (r : α × α → Prop) [DecidablePred r]
    (hr : ∀ p, r p → D^2 * ((common s A p.1 p.2).card : ℝ) ≤ s.card) :
    D^2 * (∑ y ∈ s, (((A y ×ˢ A y).filter r).card : ℝ)) ≤ (s.card : ℝ)^3 := by
  let B := (s ×ˢ s).filter r
  have hB : (B.card : ℝ) ≤ (s.card : ℝ)^2 := by
    simpa [sq, card_product] using Nat.cast_le (α := ℝ) |>.mpr (card_filter_le (s ×ˢ s) r)
  calc
    _ ≤ D^2 * (∑ y ∈ s, ((B.filter fun p => p.1 ∈ A y ∧ p.2 ∈ A y).card : ℝ)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun y hy => ?_) (sq_nonneg _)
      refine Nat.cast_le.mpr (card_le_card ?_)
      intro p hp
      obtain ⟨hp,hrp⟩ := mem_filter.mp hp
      obtain ⟨hx,hz⟩ := mem_product.mp hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hA y hy hx, hA y hy hz⟩, hrp⟩, hx, hz⟩
    _ = D^2 * (∑ p ∈ B, ((common s A p.1 p.2).card : ℝ)) := by
      simp only [common, card_filter, Nat.cast_sum]
      rw [sum_comm]
    _ ≤ ∑ _ ∈ B, (s.card : ℝ) := by
      rw [mul_sum]
      exact sum_le_sum fun p hp => hr p (mem_filter.mp hp).2
    _ ≤ (s.card : ℝ)^3 := by
      rw [sum_const, nsmul_eq_mul, pow_succ]
      exact mul_le_mul_of_nonneg_right hB (by positivity)

/-- Choose a neighborhood by averaging its size minus a penalty for bad pairs. -/
private lemma large_row (s : Finset α) (hs : s.Nonempty) (A : α → Finset α)
    (hA : ∀ y ∈ s, A y ⊆ s) (D : ℝ) (hD : 0 < D)
    (hd : 8 * (s.card : ℝ)^2 ≤ D * ∑ y ∈ s, ((A y).card : ℝ))
    (r : α × α → Prop) [DecidablePred r]
    (hr : ∀ p, r p → D^2 * ((common s A p.1 p.2).card : ℝ) ≤ s.card) :
    ∃ u ⊆ s, 2 * (s.card : ℝ) ≤ D * (u.card : ℝ) ∧
      8 * (((u ×ˢ u).filter r).card : ℝ) ≤ (u.card : ℝ)^2 := by
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hav : (∑ _ ∈ s, 4 * (s.card : ℝ)^2) ≤
      ∑ y ∈ s, (D * s.card * (A y).card - 4 * D^2 * ((A y ×ˢ A y).filter r).card) := by
    rw [sum_const, nsmul_eq_mul, sum_sub_distrib, ← mul_sum, ← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left hd hn.le, bad_pairs s A hA D r hr]
  obtain ⟨y, hy, h⟩ := exists_le_of_sum_le hs hav
  have hu : 2 * (s.card : ℝ) ≤ D * (A y).card := by
    apply le_of_mul_le_mul_right _ hn
    have hb : 0 ≤ D^2 * ((A y ×ˢ A y).filter r).card := by positivity
    linarith only [h, hb, sq_nonneg (s.card : ℝ)]
  refine ⟨A y, hA y hy, hu, ?_⟩
  apply le_of_mul_le_mul_left _ (pow_pos hD 2)
  have hdu : 0 ≤ D * (A y).card := by positivity
  linarith only [h, mul_le_mul_of_nonneg_right hu hdu, sq_nonneg (s.card : ℝ)]

/-- Prune vertices incident to too many bad pairs. Two survivors have a large
set of possible intermediate vertices good for both. -/
private lemma prune (u : Finset α) (hu : 0 < (u.card : ℝ))
    (r : α × α → Prop) [DecidablePred r]
    (hb : 8 * (((u ×ˢ u).filter r).card : ℝ) ≤ (u.card : ℝ)^2) :
    ∃ t ⊆ u, (u.card : ℝ) ≤ 2 * t.card ∧ ∀ x ∈ t, ∀ y ∈ t,
      ∃ w : Finset α, (u.card : ℝ) ≤ 2 * w.card ∧ ∀ z ∈ w, ¬ r (x,z) ∧ ¬ r (y,z) := by
  let b (x : α) := u.filter fun z => r (x,z)
  let t := u.filter fun x => 4 * ((b x).card : ℝ) ≤ u.card
  have ht : t ⊆ u := filter_subset _ _
  refine ⟨t, ht, ?_, ?_⟩
  · have h : ((u \ t).card : ℝ) * u.card ≤ 4 * (((u ×ˢ u).filter r).card : ℝ) := by
      calc
        _ = ∑ _ ∈ u \ t, (u.card : ℝ) := by simp
        _ ≤ ∑ x ∈ u \ t, 4 * ((b x).card : ℝ) := by
          refine sum_le_sum fun x hx => ?_
          obtain ⟨hxu, hxt⟩ := mem_sdiff.mp hx
          exact le_of_not_ge fun h => hxt (mem_filter.mpr ⟨hxu, h⟩)
        _ ≤ ∑ x ∈ u, 4 * ((b x).card : ℝ) := by
          exact sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; positivity)
        _ = _ := by rw [← mul_sum, count_pairs]
    rw [card_sdiff_of_subset ht, Nat.cast_sub (card_le_card ht)] at h
    apply le_of_mul_le_mul_right _ hu
    linarith only [h, hb]
  · intro x hx y hy
    have hx' : 4 * ((b x).card : ℝ) ≤ u.card := (mem_filter.mp hx).2
    have hy' : 4 * ((b y).card : ℝ) ≤ u.card := (mem_filter.mp hy).2
    have hbu : b x ∪ b y ⊆ u := union_subset (filter_subset _ _) (filter_subset _ _)
    refine ⟨u \ (b x ∪ b y), ?_, ?_⟩
    · rw [card_sdiff_of_subset hbu, Nat.cast_sub (card_le_card hbu)]
      have hxy : ((b x ∪ b y).card : ℝ) ≤ (b x).card + ((b y).card : ℝ) := by
        exact_mod_cast card_union_le (b x) (b y)
      linarith only [hx', hy', hxy]
    · intro z hz
      obtain ⟨hzu, hzb⟩ := mem_sdiff.mp hz
      exact ⟨fun h => hzb (mem_union_left _ (mem_filter.mpr ⟨hzu, h⟩)),
        fun h => hzb (mem_union_right _ (mem_filter.mpr ⟨hzu, h⟩))⟩

private lemma dense_graph (s : Finset α) (hs : s.Nonempty) (A : α → Finset α)
    (hA : ∀ y ∈ s, A y ⊆ s) (D : ℝ) (hD : 0 < D)
    (hd : 8 * (s.card : ℝ)^2 ≤ D * ∑ y ∈ s, ((A y).card : ℝ)) :
    ∃ t ⊆ s, (s.card : ℝ) ≤ D * t.card ∧ ∀ x ∈ t, ∀ y ∈ t,
      ∃ w : Finset α, (s.card : ℝ) ≤ D * w.card ∧ ∀ z ∈ w,
        (s.card : ℝ) ≤ D^2 * (common s A x z).card ∧
        (s.card : ℝ) ≤ D^2 * (common s A y z).card := by
  let r := fun p : α × α => D^2 * (common s A p.1 p.2).card < s.card
  obtain ⟨u, hus, hu, hb⟩ := large_row s hs A hA D hD hd r (fun _ h => le_of_lt h)
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hu' : 0 < (u.card : ℝ) := by
    by_contra! h
    linarith only [hn, hu, mul_nonpos_of_nonneg_of_nonpos hD.le h]
  obtain ⟨t, htu, ht, h⟩ := prune u hu' r hb
  refine ⟨t, htu.trans hus, ?_, ?_⟩
  · linarith only [hu, mul_le_mul_of_nonneg_left ht hD.le]
  · intro x hx y hy
    obtain ⟨w, hw, hgood⟩ := h x hx y hy
    refine ⟨w, ?_, fun z hz => ⟨not_lt.mp (hgood z hz).1, not_lt.mp (hgood z hz).2⟩⟩
    linarith only [hu, mul_le_mul_of_nonneg_left hw hD.le]

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private def row (s P : Finset G) (y : G) : Finset G :=
  s.filter fun x => y + x ∈ P

/-- Popular sums form a small set and account for many ordered pairs. -/
private lemma popular (s : Finset G) (K : ℝ) (hK : 0 < K) (hs : s.Nonempty)
    (he : (s.card : ℝ)^3 ≤ K * (addEnergy s s : ℝ)) :
    ∃ P : Finset G, (P.card : ℝ) ≤ 16 * K * s.card ∧
      8 * (s.card : ℝ)^2 ≤ 16 * K * ∑ y ∈ s, ((row s P y).card : ℝ) := by
  let r (a : G) := (((s ×ˢ s).filter fun p => p.1 + p.2 = a).card : ℝ)
  let P := (s + s).filter fun a => (s.card : ℝ) ≤ 2 * K * r a
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hr (a : G) : 0 ≤ r a := by unfold r; positivity
  have hmax (a : G) : r a ≤ s.card := by
    refine Nat.cast_le.mpr (card_le_card_of_injOn Prod.fst ?_ ?_)
    · exact fun p hp => (mem_product.mp (mem_filter.mp hp).1).1
    · rintro ⟨x,y⟩ hp ⟨x',y'⟩ hq (h : x = x')
      subst x'
      have h' : x + y = x + y' := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
      exact Prod.ext rfl (add_left_cancel h')
  have total : ∑ a ∈ s + s, r a = (s.card : ℝ)^2 := by
    have h := card_eq_sum_card_fiberwise (s := s ×ˢ s) (t := s + s)
      (f := fun p => p.1 + p.2) fun p hp =>
        add_mem_add (mem_product.mp hp).1 (mem_product.mp hp).2
    rw [card_product] at h
    simp only [r, ← Nat.cast_sum, ← h, Nat.cast_mul, sq]
  have en : (addEnergy s s : ℝ) = ∑ a ∈ s + s, (r a)^2 := by
    rw [addEnergy_eq_sum_sq']
    simp only [r, Nat.cast_sum, Nat.cast_pow]
  refine ⟨P, ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ hn
    calc
      _ = ∑ _ ∈ P, (s.card : ℝ) := by simp
      _ ≤ ∑ a ∈ P, 2 * K * r a := sum_le_sum fun a ha => (mem_filter.mp ha).2
      _ ≤ ∑ a ∈ s + s, 2 * K * r a :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun a _ _ => mul_nonneg (by positivity) (hr a))
      _ ≤ 16 * K * s.card * s.card := by
        rw [← mul_sum, total]
        linarith only [show 0 ≤ K * (s.card : ℝ)^2 by positivity]
  · have hp : 2 * K * (addEnergy s s : ℝ) ≤
        (s.card : ℝ) * (s.card : ℝ)^2 + 2 * K * s.card * ∑ a ∈ P, r a := by
      unfold P
      rw [en, ← total, sum_filter, mul_sum, mul_sum, mul_sum,
        ← sum_add_distrib]
      refine sum_le_sum fun a _ => ?_
      split_ifs with h
      · linarith only [mul_le_mul_of_nonneg_left (hmax a)
          (mul_nonneg (show 0 ≤ 2 * K by positivity) (hr a)), mul_nonneg hn.le (hr a)]
      · linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge h) (hr a)]
    have edges : ∑ a ∈ P, r a = ∑ y ∈ s, ((row s P y).card : ℝ) := by
      simp only [r, ← Nat.cast_sum]
      rw [sum_card_fiberwise_eq_card_filter (s ×ˢ s) P (fun p => p.1 + p.2), count_pairs]
      simp only [row, Nat.cast_sum]
    rw [← edges]
    apply le_of_mul_le_mul_right _ hn
    linarith only [he, hp]

/-- The alternating sum along a length-four path, with both halves starting
from the respective endpoints. -/
private def alt (q : (G × G) × G × G) : G :=
  (q.1.1 - q.1.2) - (q.2.1 - q.2.2)

/-- With endpoints fixed, the four edge sums recover all three internal vertices. -/
private lemma paths_inj (s P w : Finset G) (x y : G) :
    (w.sigma fun z => common s (row s P) x z ×ˢ common s (row s P) y z).card ≤
      (((P ×ˢ P) ×ˢ P ×ˢ P).filter fun q => alt q = x - y).card := by
  let f : (Σ _ : G, G × G) → (G × G) × G × G := fun p =>
    ((p.2.1 + x, p.2.1 + p.1), p.2.2 + y, p.2.2 + p.1)
  refine card_le_card_of_injOn f ?_ ?_
  · rintro ⟨z,u,v⟩ h
    obtain ⟨hu, hv⟩ := mem_product.mp (mem_sigma.mp h).2
    obtain ⟨_, hux, huz⟩ := mem_filter.mp hu
    obtain ⟨_, hvy, hvz⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact mem_product.mpr ⟨(mem_filter.mp hux).2, (mem_filter.mp huz).2⟩
    · exact mem_product.mpr ⟨(mem_filter.mp hvy).2, (mem_filter.mp hvz).2⟩
    · dsimp [f, alt]; abel
  · rintro ⟨z,u,v⟩ _ ⟨z',u',v'⟩ _ h
    simp only [f, Prod.mk.injEq, add_left_inj] at h
    obtain ⟨⟨rfl, hz⟩, rfl, _⟩ := h
    obtain rfl := add_left_cancel hz
    rfl

private lemma many_paths (s P w : Finset G) (x y : G) (D : ℝ) (hD : 0 < D)
    (hw : (s.card : ℝ) ≤ D * w.card)
    (hg : ∀ z ∈ w, (s.card : ℝ) ≤ D^2 * (common s (row s P) x z).card ∧
      (s.card : ℝ) ≤ D^2 * (common s (row s P) y z).card) :
    (s.card : ℝ)^3 ≤ D^5 *
      (((P ×ˢ P) ×ˢ P ×ˢ P).filter fun q => alt q = x - y).card := by
  let C := common s (row s P)
  calc
    _ = (s.card : ℝ) * (s.card : ℝ)^2 := by ring
    _ ≤ D * w.card * (s.card : ℝ)^2 := mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    _ = D * (∑ _ ∈ w, (s.card : ℝ)^2) := by simp [mul_assoc]
    _ ≤ D * ∑ z ∈ w, ((D^2 * (C x z).card) * (D^2 * (C y z).card)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun z hz => ?_) hD.le
      rw [sq (s.card : ℝ)]
      exact mul_le_mul (hg z hz).1 (hg z hz).2 (by positivity) (by positivity)
    _ = D^5 * (w.sigma fun z => C x z ×ˢ C y z).card := by
      simp only [card_sigma, card_product, Nat.cast_sum, Nat.cast_mul, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (paths_inj s P w x y)) (by positivity)

/-- Sum over the disjoint fibers of the alternating sum. -/
private lemma paths_bound (s P t : Finset G) (D : ℝ) (hD : 0 < D)
    (hpaths : ∀ x ∈ t, ∀ y ∈ t,
      ∃ w : Finset G, (s.card : ℝ) ≤ D * w.card ∧ ∀ z ∈ w,
        (s.card : ℝ) ≤ D^2 * (common s (row s P) x z).card ∧
        (s.card : ℝ) ≤ D^2 * (common s (row s P) y z).card) :
    ((t - t).card : ℝ) * (s.card : ℝ)^3 ≤ D^5 * (P.card : ℝ)^4 := by
  let Q := (P ×ˢ P) ×ˢ P ×ˢ P
  calc
    _ = ∑ _ ∈ t - t, (s.card : ℝ)^3 := by simp
    _ ≤ ∑ d ∈ t - t, D^5 * ((Q.filter fun q => alt q = d).card : ℝ) := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hd
      obtain ⟨w, hw, hg⟩ := hpaths x hx y hy
      exact many_paths s P w x y D hD hw hg
    _ ≤ D^5 * (Q.card : ℝ) := by
      rw [← mul_sum, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter Q (t - t) alt]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)
    _ = _ := by simp only [Q, card_product, Nat.cast_mul]; ring

end BSG

open BSG in
/-- Polynomial Balog–Szemerédi–Gowers: a set of high additive energy contains a
large subset with a small difference set. -/
theorem bsg {G : Type*} [AddCommGroup G] [DecidableEq G] (s : Finset G) (K : ℝ)
    (hK : 2 ≤ K) (hs : s.Nonempty)
    (he : (s.card : ℝ)^3 ≤ K * (Finset.addEnergy s s : ℝ)) :
    ∃ t ⊆ s, (s.card : ℝ) ≤ K^100 * (t.card : ℝ) ∧
      ((t - t).card : ℝ) ≤ K^100 * (t.card : ℝ) := by
  let D := 16 * K
  have hK' : 0 < K := by linarith
  have hD : 0 < D := by unfold D; positivity
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  obtain ⟨P, hP, hd⟩ := popular s K hK' hs he
  obtain ⟨t, hts, ht, hpaths⟩ := dense_graph s hs (row s P)
    (fun _ _ => filter_subset _ _) D hD hd
  have hdiff : ((t - t).card : ℝ) ≤ D^9 * (s.card : ℝ) := by
    apply le_of_mul_le_mul_right _ (pow_pos hn 3)
    calc
      _ ≤ D^5 * (P.card : ℝ)^4 := paths_bound s P t D hD hpaths
      _ ≤ D^5 * (D * s.card)^4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hP 4) (by positivity)
      _ = _ := by ring
  have hpow : D ≤ K^10 := by
    rw [pow_succ]
    have h : (16 : ℝ) ≤ K^9 :=
      (show (16 : ℝ) ≤ 2^9 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hK 9)
    exact mul_le_mul_of_nonneg_right h hK'.le
  refine ⟨t, hts, ?_, ?_⟩
  · have h : D ≤ K^100 := hpow.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
    exact ht.trans (mul_le_mul_of_nonneg_right h (by positivity))
  · calc
      _ ≤ D^9 * (D * t.card) := hdiff.trans (mul_le_mul_of_nonneg_left ht (by positivity))
      _ = D^10 * t.card := by ring
      _ ≤ K^100 * (t.card : ℝ) := by
        rw [show (100 : ℕ) = 10 * 10 from rfl, pow_mul]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD.le hpow 10) (by positivity)

end E773
