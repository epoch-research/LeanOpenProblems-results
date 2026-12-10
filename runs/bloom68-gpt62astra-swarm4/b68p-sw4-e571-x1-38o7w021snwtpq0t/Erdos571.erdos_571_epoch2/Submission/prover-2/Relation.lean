import Mathlib

namespace Erdos571.Lift
open Finset

/-- Vertices with large left degree account for a positive fraction of the right side. -/
private theorem many_large_fibers {V : Type} (X Y : Finset V) (R : V → V → Prop)
    [DecidableRel R] (B d n : ℕ) (hd : 0 < d) (hX : X.card ≤ d) (hY : Y.card ≤ n)
    (hE : d*n ≤ B*((X.product Y).filter (fun p => R p.1 p.2)).card) :
    ∃ T : Finset V, T ⊆ Y ∧ n ≤ (2*B)*T.card ∧
      ∀ y ∈ T, d ≤ (2*B)*(X.filter (fun x => R x y)).card := by
  let deg (y : V) := (X.filter (fun x => R x y)).card
  let q := 2*B
  let T := Y.filter (fun y => d ≤ q * deg y)
  have hcount : ((X.product Y).filter (fun p => R p.1 p.2)).card = ∑ y ∈ Y, deg y := by
    simp only [deg, card_filter]
    exact sum_product_right X Y _
  rw [hcount] at hE
  have hbound (y : V) : q*deg y ≤ d + (if d ≤ q*deg y then q*d else 0) := by
    split_ifs with h
    · exact (Nat.mul_le_mul_left q ((card_filter_le X _).trans hX)).trans (Nat.le_add_left _ _)
    · omega
  have hsum : q*(∑ y ∈ Y, deg y) ≤ Y.card*d + T.card*(q*d) := calc
    _ = ∑ y ∈ Y, q*deg y := mul_sum ..
    _ ≤ ∑ y ∈ Y, (d + (if d ≤ q*deg y then q*d else 0)) := sum_le_sum fun y _ => hbound y
    _ = _ := by simp [sum_add_distrib, sum_ite, T]
  refine ⟨T, filter_subset _ _, ?_, fun y hy => (mem_filter.mp hy).2⟩
  change n ≤ q*T.card
  apply Nat.le_of_mul_le_mul_left (c := d) _ hd
  have hlow : 2*(d*n) ≤ q*(∑ y ∈ Y, deg y) := by
    simpa only [q, Nat.mul_assoc] using Nat.mul_le_mul_left 2 hE
  have hsmall := Nat.mul_le_mul_right d hY
  nlinarith only [hlow.trans hsum, hsmall]

/-- Choose distinct left vertices one at a time. The degree hypothesis reserves `a` vertices
in each left fiber, so it survives the deletion of a chosen vertex in the induction step. -/
private theorem select_left {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
    (d K : ℕ) (hd : 0 < d) (a : ℕ) (X Y : Finset V) (hX : X.card ≤ d) (hY : Y.Nonempty)
    (hdeg : ∀ y ∈ Y, d ≤ K*((X.filter (fun x => R x y)).card - a)) :
    ∃ S T : Finset V, S.card = a ∧ Y.card ≤ K^a*T.card ∧ S ⊆ X ∧ T ⊆ Y ∧
      (∀ x ∈ S, ∀ y ∈ T, R x y) := by
  induction a generalizing X Y with
  | zero => exact ⟨∅, Y, by simp, by simp, empty_subset _, Subset.rfl, by simp⟩
  | succ a ih =>
    have hXne : X.Nonempty := by
      by_contra h
      obtain ⟨y, hy⟩ := hY
      have := hdeg y hy
      simp [not_nonempty_iff_eq_empty.mp h, hd.not_ge] at this
    have hsum : (∑ _x ∈ X, Y.card) ≤ ∑ x ∈ X, K*(Y.filter (R x)).card := calc
      _ = X.card*Y.card := by simp
      _ ≤ d*Y.card := Nat.mul_le_mul_right _ hX
      _ = ∑ _y ∈ Y, d := by simp [Nat.mul_comm]
      _ ≤ ∑ y ∈ Y, K*(X.filter (fun x => R x y)).card := sum_le_sum fun y hy =>
        (hdeg y hy).trans (Nat.mul_le_mul_left K (Nat.sub_le ..))
      _ = _ := by
        rw [← mul_sum, ← mul_sum]
        exact congrArg (K * ·) (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s := X) (t := Y) R).symm
    obtain ⟨x, hx, hxcount⟩ := exists_le_of_sum_le hXne hsum
    let Y' := Y.filter (R x)
    change Y.card ≤ K*Y'.card at hxcount
    have hY' : Y'.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.mul_zero] at hxcount
      exact hY.card_pos.not_ge hxcount
    have hdeg' (y : V) (hy : y ∈ Y') :
        d ≤ K*(((X.erase x).filter (fun z => R z y)).card - a) := by
      apply (hdeg y (mem_filter.mp hy).1).trans
      apply Nat.mul_le_mul_left
      rw [filter_erase, card_erase_eq_ite]
      split <;> omega
    obtain ⟨S, T, hSa, hT, hSX, hTY, hR⟩ := ih (X.erase x) Y' (card_erase_le.trans hX) hY' hdeg'
    have hnot : x ∉ S := fun h => (mem_erase.mp (hSX h)).1 rfl
    refine ⟨insert x S, T, by simp [hnot, hSa], ?_, insert_subset hx (hSX.trans (erase_subset _ _)),
      hTY.trans (filter_subset _ _), ?_⟩
    · simpa only [pow_succ', Nat.mul_assoc] using hxcount.trans (Nat.mul_le_mul_left K hT)
    · intro z hz y hy
      rcases mem_insert.mp hz with rfl | hz
      · exact (mem_filter.mp (hTY hy)).2
      · exact hR z hz y hy

/-- A dense relation contains a complete rectangle with exactly `A` left elements and a
constant fraction of the ambient right size. The two selected finsets are disjoint even when
the two original finsets overlap. -/
theorem common_neigh_exact (A B : ℕ) : ∃ C d₀ : ℕ,
    ∀ {V : Type} [DecidableEq V] (X Y : Finset V) (R : V → V → Prop) [DecidableRel R] (d n : ℕ),
      d₀ ≤ d → d₀ ≤ n → X.card ≤ d → Y.card ≤ n →
      d*n ≤ B*((X.product Y).filter (fun p => R p.1 p.2)).card →
      ∃ X₀ Y₀ : Finset V, X₀.card = A ∧ n ≤ C*Y₀.card ∧ X₀ ⊆ X ∧ Y₀ ⊆ Y ∧
        Disjoint X₀ Y₀ ∧ (∀ x ∈ X₀, ∀ y ∈ Y₀, R x y) := by
  let q := 2*B
  let K := 2*q
  let c := q*K^A
  refine ⟨2*c, 2*(q*A) + 2*(c*A) + 1, ?_⟩
  intro V _ X Y R _ d n hd hn hX hY hE
  have hd' : 0 < d := by omega
  have hn' : 0 < n := by omega
  have hdA : 2*(q*A) ≤ d := by omega
  have hnA : 2*(c*A) ≤ n := by omega
  obtain ⟨U, hUY, hU, hdeg⟩ := many_large_fibers X Y R B d n hd' hX hY hE
  change n ≤ q*U.card at hU
  have hUne : U.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hU
    simp at hU
    omega
  have hdeg' (y : V) (hy : y ∈ U) : d ≤ K*((X.filter (fun x => R x y)).card - A) := by
    let m := (X.filter (fun x => R x y)).card
    change d ≤ (2*q)*(m - A)
    have hh : d ≤ q*m := hdeg y hy
    have hm : m ≤ (m - A) + A := by omega
    have hmq := hh.trans (Nat.mul_le_mul_left q hm)
    nlinarith only [hmq, hdA]
  obtain ⟨S, T, hSa, hT, hSX, hTU, hR⟩ := select_left R d K hd' A X U hX hUne hdeg'
  have hnT : n ≤ c*T.card := by
    simpa only [c, Nat.mul_assoc] using hU.trans (Nat.mul_le_mul_left q hT)
  have hcut : T.card ≤ (T \ S).card + A := by
    have := le_card_sdiff S T
    omega
  refine ⟨S, T \ S, hSa, ?_, hSX, sdiff_subset.trans (hTU.trans hUY), ?_,
    fun x hx y hy => hR x hx y (mem_sdiff.mp hy).1⟩
  · have h := hnT.trans (Nat.mul_le_mul_left c hcut)
    nlinarith only [h, hnA]
  · exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx

/-- Density forces a fixed set of at least `A` left vertices with linearly many disjoint
common right neighbors. The constants are independent of the host, `d`, and `n`. -/
theorem common_neigh (A B : ℕ) : ∃ C d₀ : ℕ,
    ∀ {V : Type} [DecidableEq V] (X Y : Finset V) (R : V → V → Prop) [DecidableRel R] (d n : ℕ),
      d₀ ≤ d → d₀ ≤ n → X.card ≤ d → Y.card ≤ n →
      d*n ≤ B*((X.product Y).filter (fun p => R p.1 p.2)).card →
      ∃ X₀ Y₀ : Finset V, A ≤ X₀.card ∧ n ≤ C*Y₀.card ∧ X₀ ⊆ X ∧ Y₀ ⊆ Y ∧
        Disjoint X₀ Y₀ ∧ (∀ x ∈ X₀, ∀ y ∈ Y₀, R x y) := by
  obtain ⟨C, d₀, h⟩ := common_neigh_exact A B
  refine ⟨C, d₀, ?_⟩
  intro V _ X Y R _ d n hd hn hX hY hE
  obtain ⟨S, T, hSa, hST⟩ := h X Y R d n hd hn hX hY hE
  exact ⟨S, T, hSa.ge, hST⟩

end Erdos571.Lift
