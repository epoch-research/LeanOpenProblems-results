import Mathlib

namespace Erdos571

open Finset
open scoped Classical

/-- If every column has density at least `1 / m`, some row has at least this density. -/
private theorem exists_dense_row {X Y : Type} (s : Finset X) (t : Finset Y)
    (R : X → Y → Prop) [∀ x y, Decidable (R x y)] (m : ℕ) (hs : s.Nonempty)
    (h : ∀ y ∈ t, #s ≤ m * #(s.filter (fun x => R x y))) :
    ∃ x ∈ s, #t ≤ m * #(t.filter (R x)) := by
  refine exists_le_of_sum_le (f := fun _ => #t)
    (g := fun x => m * #(t.bipartiteAbove R x)) hs ?_
  rw [← mul_sum, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, mul_sum]
  calc
    _ = ∑ _ ∈ t, #s := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum h

/-- A dense relation contains a complete `h` by `h` grid. -/
theorem dense_grid (m h : ℕ) (hm : 0 < m) (hh : 0 < h) :
    ∃ C : ℕ, 0 < C ∧ ∀ {V : Type} (s t : Finset V) (R : V → V → Prop) (D : ℕ),
      C ≤ D → #s ≤ D → C ≤ #t →
      (∀ y ∈ t, D ≤ m * #(s.filter (fun x => R x y))) →
      ∃ u v : Finset V, u ⊆ s ∧ v ⊆ t ∧ #u = h ∧ #v = h ∧
        ∀ x ∈ u, ∀ y ∈ v, R x y := by
  refine ⟨max (2 * m * h) ((2 * m) ^ h * h), by positivity, ?_⟩
  intro V s t R D hD hs ht hR
  have hsize : 2 * m * h ≤ D := (le_max_left _ _).trans hD
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hsize
  obtain ⟨y₀, hy₀⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) ht)
  -- Removing up to h rows costs at most half the guaranteed neighbors of any column.
  have residual (u : Finset V) (hu : #u ≤ h) (y : V) (hy : y ∈ t) :
      D ≤ 2 * m * #((s \ u).filter (fun x => R x y)) := by
    have hdiff : (s \ u).filter (fun x => R x y) = s.filter (fun x => R x y) \ u := by
      ext x
      simp only [mem_filter, mem_sdiff, and_right_comm]
    rw [hdiff, Nat.mul_assoc]
    have hcost := (Nat.mul_le_mul_left (2 * m) hu).trans hsize
    rw [Nat.mul_assoc] at hcost
    have hbound := (hR y hy).trans (Nat.mul_le_mul_left m
      (card_le_card_sdiff_add_card (t := u)))
    rw [Nat.mul_add] at hbound
    omega
  -- Keep at least a 1/(2m) fraction of the remaining common neighbors per step.
  have selectRows (k : ℕ) (hk : k ≤ h) :
      ∃ u v : Finset V, u ⊆ s ∧ v ⊆ t ∧ #u = k ∧ #t ≤ (2 * m) ^ k * #v ∧
        ∀ x ∈ u, ∀ y ∈ v, R x y := by
    induction k with
    | zero => exact ⟨∅, t, empty_subset _, Subset.rfl, rfl, by simp, by simp⟩
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      obtain ⟨u, v, hu, hv, hku, hvsize, huv⟩ := ih hk'
      have hr := residual u (hku.le.trans hk')
      have hne : (s \ u).Nonempty := by
        apply Finset.Nonempty.mono (filter_subset (fun x => R x y₀) _)
        exact card_pos.mp (Nat.pos_of_mul_pos_left (hDpos.trans_le (hr y₀ hy₀)))
      obtain ⟨x, hx, hxv⟩ := exists_dense_row (s \ u) v R (2 * m) hne
        (fun y hy => (card_le_card sdiff_subset).trans (hs.trans (hr y (hv hy))))
      obtain ⟨hxs, hxu⟩ := mem_sdiff.mp hx
      refine ⟨insert x u, v.filter (R x), insert_subset hxs hu, (filter_subset _ _).trans hv,
        ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem hxu, hku]
      · rw [pow_succ, Nat.mul_assoc]
        exact hvsize.trans (Nat.mul_le_mul_left _ hxv)
      · intro z hz y hy
        obtain ⟨hyv, hxy⟩ := mem_filter.mp hy
        rcases mem_insert.mp hz with rfl | hzu
        · exact hxy
        · exact huv z hzu y hyv
  obtain ⟨u, v, hu, hv, hku, hvsize, huv⟩ := selectRows h le_rfl
  have hvh : h ≤ #v := Nat.le_of_mul_le_mul_left
    (((le_max_right _ _).trans ht).trans hvsize) (by positivity)
  obtain ⟨w, hw, hwcard⟩ := exists_subset_card_eq hvh
  exact ⟨u, w, hu, hw.trans hv, hku, hwcard, fun x hx y hy => huv x hx y (hw hy)⟩

/-- One coloring gives the prescribed colors in order on at least a `1 / l^l`
fraction of the injective rows. -/
theorem color_rows {A V : Type} [Fintype V] (s : Finset A) (l : ℕ) (hl : 0 < l)
    (f : A → Fin l → V) (hf : ∀ x ∈ s, Function.Injective (f x)) :
    ∃ (c : V → Fin l) (t : Finset A), t ⊆ s ∧ #s ≤ l ^ l * #t ∧
      ∀ x ∈ t, ∀ i, c (f x i) = i := by
  let colors : Finset (V → Fin l) := univ
  let good (c : V → Fin l) (x : A) := ∀ i, c (f x i) = i
  have hcolors : colors.Nonempty := ⟨fun _ => ⟨0, hl⟩, mem_univ _⟩
  have hcount (x : A) (hx : x ∈ s) :
      #colors ≤ l ^ l * #(colors.filter (fun c => good c x)) := by
    let G := colors.filter (fun c => good c x)
    -- Overwrite the row with the prescribed colors, saving its old colors for recovery.
    let encode : (V → Fin l) → (Fin l → Fin l) × ↥G := fun c =>
      (c ∘ f x, ⟨Function.extend (f x) id c,
        mem_filter.mpr ⟨mem_univ _, fun i => (hf x hx).extend_apply id c i⟩⟩)
    have hinj : Function.Injective encode := by
      intro c d h
      funext v
      by_cases hv : ∃ i, f x i = v
      · obtain ⟨i, rfl⟩ := hv
        exact congrFun (congrArg Prod.fst h) i
      · have he : Function.extend (f x) id c v = Function.extend (f x) id d v :=
          congrArg (fun p => p.2.val v) h
        rwa [Function.extend_apply' id c v hv, Function.extend_apply' id d v hv] at he
    simpa only [G, colors, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe] using Fintype.card_le_of_injective encode hinj
  obtain ⟨c, _, hc⟩ := exists_dense_row colors s good (l ^ l) hcolors hcount
  exact ⟨c, s.filter (good c), filter_subset _ _, hc, fun _ hx => (mem_filter.mp hx).2⟩

end Erdos571
