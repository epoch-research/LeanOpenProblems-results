import Submission.Frame

/-! Integer double counting for extracting a common marked neighborhood. -/
namespace E571.HeavyTools
open Finset
open scoped Classical

def commonCoeff (a b K t : ℕ) : ℕ := (2*a*K) * (2*(2*a*b)*K)^t

/-- From `d*P/a` incidences on shores of size at most `K*d` and `b*P`,
choose `t` distinct left vertices with a common neighborhood of size `Ω(P)`. -/
theorem common_choice {α β : Type} (X : Finset α) (Y : Finset β) (R : α → β → Prop)
    {a b K d P t : ℕ} (hb : 0 < b) (hP : 0 < P) (hd : 2*(2*a*b)*t < d)
    (hX : X.card ≤ K*d) (hY : Y.card ≤ b*P)
    (hden : d*P ≤ a * ∑ y ∈ Y, (X.filter (fun x => R x y)).card) :
    ∃ (I : Finset α) (T : Finset β), I ⊆ X ∧ I.card = t ∧ T ⊆ Y ∧
      P ≤ commonCoeff a b K t * T.card ∧ ∀ x ∈ I, ∀ y ∈ T, R x y := by
  let C := 2*a*b
  let deg (y : β) := (X.filter (fun x => R x y)).card
  let Rich := Y.filter (fun y => d ≤ C * deg y)
  let Thin := Y.filter (fun y => ¬ d ≤ C * deg y)
  have hd' : 0 < d := by omega
  have hthin : 2*a*(∑ y ∈ Thin, deg y) ≤ d*P := by
    apply Nat.le_of_mul_le_mul_left (c := b) _ hb
    calc
      _ = C * ∑ y ∈ Thin, deg y := by dsimp [C]; ac_rfl
      _ = ∑ y ∈ Thin, C * deg y := mul_sum ..
      _ ≤ ∑ _y ∈ Thin, d := sum_le_sum fun y hy => le_of_lt (lt_of_not_ge (mem_filter.mp hy).2)
      _ = Thin.card * d := by simp
      _ ≤ (b*P)*d := Nat.mul_le_mul_right _ ((card_filter_le ..).trans hY)
      _ = _ := by ac_rfl
  have hsplit : (∑ y ∈ Rich, deg y) + (∑ y ∈ Thin, deg y) = ∑ y ∈ Y, deg y :=
    sum_filter_add_sum_filter_not ..
  have hRich : P ≤ (2*a*K) * Rich.card := by
    change d*P ≤ a * ∑ y ∈ Y, deg y at hden
    rw [← hsplit, Nat.mul_add] at hden
    apply Nat.le_of_mul_le_mul_left (c := d) _ hd'
    calc
      d*P ≤ 2*a*(∑ y ∈ Rich, deg y) := by rw [Nat.mul_assoc] at hthin ⊢; omega
      _ ≤ 2*a*(∑ _y ∈ Rich, K*d) := Nat.mul_le_mul_left _
        (sum_le_sum fun y _ => (card_filter_le ..).trans hX)
      _ = d*((2*a*K)*Rich.card) := by simp only [sum_const, nsmul_eq_mul]; ac_rfl
  -- At each step, fewer than half of each rich vertex's marked neighbors
  -- have been used, even after all `t` choices. Double count the unused incidences.
  have advance (I : Finset α) (T : Finset β) (hi : I.card ≤ t) (hT : T ⊆ Rich)
      (hne : T.Nonempty) : ∃ x ∈ X \ I, T.card ≤ (2*C*K) * (T.filter (R x)).card := by
    let W := X \ I
    have havail (y : β) (hy : y ∈ T) : d ≤ (2*C) * (W.filter (fun x => R x y)).card := by
      have he : (X.filter (fun x => R x y)) \ I = W.filter (fun x => R x y) := by
        ext x; simp [W, and_assoc, and_comm]
      have hcount : deg y ≤ (W.filter (fun x => R x y)).card + I.card := by
        rw [← he]; exact card_le_card_sdiff_add_card
      have h1 : d ≤ C * (deg y) := (mem_filter.mp (hT hy)).2
      have h2 := Nat.mul_le_mul_left C ((hcount.trans (Nat.add_le_add_left hi _)))
      rw [Nat.mul_add] at h2
      change 2*C*t < d at hd
      rw [Nat.mul_assoc] at hd ⊢
      omega
    have hnW : W.Nonempty := by
      obtain ⟨y, hy⟩ := hne
      have hh := havail y hy
      by_contra! hn
      rw [hn] at hh
      simp at hh
      omega
    obtain ⟨x, hx, hmax⟩ := W.exists_max_image (fun x => (T.filter (R x)).card) hnW
    refine ⟨x, hx, Nat.le_of_mul_le_mul_left (c := d) ?_ hd'⟩
    calc
      d*T.card = ∑ _y ∈ T, d := by simp [Nat.mul_comm]
      _ ≤ ∑ y ∈ T, 2*C*(W.filter (fun x => R x y)).card := sum_le_sum havail
      _ = 2*C*(∑ x ∈ W, (T.filter (R x)).card) := by
        rw [← mul_sum]; congr 1
        exact (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R).symm
      _ ≤ 2*C*(∑ _x ∈ W, (T.filter (R x)).card) := Nat.mul_le_mul_left _ (sum_le_sum hmax)
      _ = 2*C*(W.card*(T.filter (R x)).card) := by simp
      _ ≤ 2*C*((K*d)*(T.filter (R x)).card) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans hX))
      _ = _ := by ac_rfl
  have chooseI (n : ℕ) (hn : n ≤ t) : ∃ (I : Finset α) (T : Finset β),
      I ⊆ X ∧ I.card = n ∧ T ⊆ Rich ∧ P ≤ commonCoeff a b K n * T.card ∧
      ∀ x ∈ I, ∀ y ∈ T, R x y := by
    induction n with
    | zero => exact ⟨∅, Rich, empty_subset _, rfl, Subset.rfl, by simpa [commonCoeff] using hRich, by simp⟩
    | succ n ih =>
      obtain ⟨I, T, hI, hcI, hT, hcT, hmark⟩ := ih (by omega)
      have hpos : 0 < T.card := by by_contra! h; simp [show T.card = 0 by omega] at hcT; omega
      obtain ⟨x, hx, hnext⟩ := advance I T (by omega) hT (card_pos.mp hpos)
      obtain ⟨hxX, hxI⟩ := mem_sdiff.mp hx
      refine ⟨insert x I, T.filter (R x), insert_subset hxX hI, by simp [hxI, hcI],
        (filter_subset ..).trans hT, hcT.trans ((Nat.mul_le_mul_left _ hnext).trans_eq ?_), ?_⟩
      · dsimp [commonCoeff, C]; rw [pow_succ]; ac_rfl
      · intro u hu y hy; rcases mem_insert.mp hu with rfl | hu
        · exact (mem_filter.mp hy).2
        · exact hmark u hu y (mem_filter.mp hy).1
  obtain ⟨I, T, hI, hcI, hT, hcT, hmark⟩ := chooseI t (by rfl)
  exact ⟨I, T, hI, hcI, hT.trans (filter_subset ..), hcT, hmark⟩

end E571.HeavyTools
