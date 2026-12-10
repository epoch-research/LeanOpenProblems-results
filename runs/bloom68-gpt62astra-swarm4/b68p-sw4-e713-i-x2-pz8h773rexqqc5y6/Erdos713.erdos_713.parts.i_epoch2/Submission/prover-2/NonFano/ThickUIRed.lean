import Submission.NonFano.ThickUIStar
import Submission.NonFano.ThickUIPack

/-! # Simultaneous red stars with a common rich blue pool

First keep the blue columns of high degree into `X`. In *every* nonempty subpool
of these columns there are still many rich incidences with `X`. Prune red rows
of low degree into the current subpool, and find a column rich to linearly many
remaining rows. `fresh_star` then finds a bounded but large star of such rows.
Pigeonholing their rich neighbourhoods gives four distinct leaves and a common
subpool. Use three of the leaves for the flag and the fourth for the anchor.
-/

namespace NonFano.ThickUI.Aux
open Finset
universe u

abbrev RedLeaf := Option (Fin 3)
abbrev RedGroup := Option RedLeaf

/-- A large star of red candidates gives one four-leaf group with a new pool.
The fourth leaf will serve as the (also red) anchor. -/
private theorem next_red (d K f : ℕ) (hd : 0 < d) :
    ∃ T D : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) (X B F : Finset V),
      0 < X.card → B.Nonempty → F.card ≤ f → T ≤ L → G.maxDegree ≤ K*X.card →
      (∀ b ∈ B, X.card ≤ d*(X.filter (fun u => L ≤ codeg G u b)).card) →
      ∃ (e : RedGroup ↪ V) (B' : Finset V), B'.Nonempty ∧ B' ⊆ B ∧ B.card ≤ D*B'.card ∧
        (∀ j, e j ∉ F) ∧ (∀ i, e (some i) ∈ X ∧ G.Adj (e none) (e (some i))) ∧
        ∀ b ∈ B', ∀ i, L ≤ codeg G (e (some i)) b := by
  let c := 2*d
  let m := 2*c*4
  refine ⟨f + (c*c)*K*(m+f) + 1, 2*c*2^m, ?_⟩
  intro V _ _ G _ L X B F hX hB hF hL hdeg hcols
  classical
  let R := fun u b => L ≤ codeg G u b
  let U := X.filter fun u => B.card ≤ c*(B.filter (R u)).card
  have hmean : X.card*B.card ≤ d*∑ u ∈ X, (B.filter (R u)).card :=
    column_mean B X (fun b u => R u b) d hcols
  have hU : X.card ≤ c*U.card := heavy_count X (fun u => (B.filter (R u)).card)
    (card_pos.mpr hB) (fun _ _ => card_filter_le ..) hmean
  obtain ⟨a,_,ha⟩ := dense_column U B R c hB (fun u hu => (mem_filter.mp hu).2)
  let A := U.filter (R · a)
  have hA : X.card ≤ (c*c)*A.card := by
    rw [mul_assoc]; exact hU.trans (Nat.mul_le_mul_left _ ha)
  have hlarge : F.card + (c*c)*K*(m+F.card) < L := by
    have hh := Nat.add_le_add hF (Nat.mul_le_mul_left ((c*c)*K) (Nat.add_le_add_left hF m))
    omega
  obtain ⟨w,S,hw,_,hS,hsub,hSprop⟩ := fresh_star G A F a hX hA hdeg
    (fun u hu => (codeg_comm G a u) ▸ ((mem_filter.mp hu).2 : R u a)) hlarge
  have hSU : S ⊆ U := hsub.trans (filter_subset ..)
  have hc : 0 < c := by dsimp [c]; omega
  have hSpos : S.Nonempty := by rw [← card_pos, hS]; dsimp [m]; omega
  have hn : 2*c*Fintype.card RedLeaf ≤ S.card := by simp [hS, m, RedLeaf]
  obtain ⟨e,B',he,hB',hsz,hrel⟩ := common_pool S B R hc hSpos hB hn
    (fun u hu => (mem_filter.mp (hSU hu)).2)
  rw [hS] at hsz
  have hadj (i) : G.Adj w (e i) := (hSprop _ (he i)).2
  let g := withCenter w e fun i => (hadj i).ne
  have hne : B'.Nonempty := by
    apply card_pos.mp; by_contra! hh; rw [Nat.eq_zero_of_le_zero hh, mul_zero] at hsz
    exact (not_le_of_gt (card_pos.mpr hB)) hsz
  refine ⟨g,B',hne,hB',hsz,?_,?_,?_⟩
  · rintro (_ | i); exact hw; exact (hSprop _ (he i)).1
  · intro i; exact ⟨(mem_filter.mp (hSU (he i))).1, hadj i⟩
  · intro b hb i; exact hrel i b hb

/-- The red groups and their centers are jointly embedded. They are rich to a
common pool of at least a fixed fraction of `X`. Both constants are independent
of the host, and here the size assumption on `X` is only nonemptiness. -/
theorem red_packing (t K c : ℕ) (hc : 0 < c) :
    ∃ T C : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (L : ℕ),
      0 < X.card → T ≤ L → G.maxDegree ≤ K*X.card →
      X.card*X.card ≤ c*(richPairs G X L).card →
      ∃ (e : (Fin t × RedGroup) ↪ V) (B : Finset V), B ⊆ X ∧ X.card ≤ C*B.card ∧
        (∀ i j, e (i,some j) ∈ X ∧ G.Adj (e (i,none)) (e (i,some j))) ∧
        ∀ i b, b ∈ B → ∀ j, L ≤ codeg G (e (i,some j)) b := by
  let d := 2*c
  obtain ⟨T,D,step⟩ := next_red.{u} d K (t*Fintype.card RedGroup) (by dsimp [d]; omega)
  refine ⟨T,d*D^t,?_⟩
  intro V _ _ G _ X L hX hL hdeg hden
  classical
  let R := fun u b => L ≤ codeg G u b
  let B₀ := X.filter fun b => X.card ≤ d*(X.filter (R · b)).card
  have hnum : (richPairs G X L).card ≤ ∑ b ∈ X, (X.filter (R · b)).card := by
    rw [← transpose_count X X R]
    calc (richPairs G X L).card ≤ ((X ×ˢ X).filter fun p => R p.1 p.2).card := by
           apply card_le_card
           intro p hp; exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.2⟩
         _ = _ := by simp only [card_filter, sum_product]
  have hbase : X.card ≤ d*B₀.card := heavy_count X (fun b => (X.filter (R · b)).card)
    hX (fun _ _ => card_filter_le ..) (hden.trans (Nat.mul_le_mul_left _ hnum))
  let good := fun B : Finset V => B.Nonempty ∧ B ⊆ B₀
  have hg₀ : good B₀ := by
    refine ⟨card_pos.mp ?_,Subset.rfl⟩
    by_contra! hh; rw [Nat.eq_zero_of_le_zero hh, mul_zero] at hbase; omega
  let P := fun e : RedGroup → V => ∀ j, e (some j) ∈ X ∧ G.Adj (e none) (e (some j))
  let Q := fun (e : RedGroup → V) b => ∀ j, R (e (some j)) b
  obtain ⟨e,B,_,hB,hsz,he,hr⟩ := pack_pools t D B₀ good P Q hg₀ (by
    intro B hg F hF
    obtain ⟨g,B',hne,hsub,hsize,hh,hp,hq⟩ := step G L X B F hX hg.1 hF hL hdeg
      (fun b hb => (mem_filter.mp (hg.2 hb)).2)
    exact ⟨g,B',⟨hne,hsub.trans hg.2⟩,hsub,hsize,hh,hp,hq⟩)
  refine ⟨e,B,hB.trans (filter_subset ..),?_,he,hr⟩
  rw [mul_assoc]; exact hbase.trans (Nat.mul_le_mul_left _ hsz)

end NonFano.ThickUI.Aux
