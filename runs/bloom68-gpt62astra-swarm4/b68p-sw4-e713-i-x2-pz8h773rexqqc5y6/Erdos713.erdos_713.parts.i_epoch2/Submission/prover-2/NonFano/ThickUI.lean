import Submission.NonFano.ThickUIRed

/-! # Finite thick-codegree wiring

`NonFano.ThickUI.exists_wiring` produces a pair of disjoint star systems, jointly
injective on their centers and all colored vertices. Every red-blue pair has at
least the requested number of common neighbours. The threshold is uniform over
all finite host types, all host graphs, and all finite sets of candidate leaves.

The proof is unweighted. See `Aux.red_packing` for the red construction. For
each anchor, every vertex of the remaining common blue pool provides many
witnesses inside the anchor neighbourhood. Their incidences force an unused
center with two unused blue leaves, by `Aux.fresh_star`.
-/

namespace NonFano.ThickUI
open Finset
universe u

namespace Aux
abbrev BlueGroup := Option (Fin 2)

/-- Reindex the public slots by group and by position within a star. -/
private def layout (t : ℕ) : Slot t ≃ ((Fin t × RedGroup) ⊕ (Fin t × BlueGroup)) where
  toFun
    | .inl (.inl (.inl (i,j))) => .inl (i,some (some j))
    | .inl (.inl (.inr i)) => .inl (i,some none)
    | .inl (.inr (i,j)) => .inr (i,some j)
    | .inr (.inl i) => .inl (i,none)
    | .inr (.inr i) => .inr (i,none)
  invFun
    | .inl (i,some (some j)) => red (.inl (i,j))
    | .inl (i,some none) => red (.inr i)
    | .inr (i,some j) => blue (i,j)
    | .inl (i,none) => flagCenter i
    | .inr (i,none) => aliasCenter i
  left_inv := by rintro (((⟨i,j⟩ | i) | ⟨i,j⟩) | (i | i)) <;> rfl
  right_inv := by rintro (⟨i, _ | (_ | j)⟩ | ⟨i, _ | j⟩) <;> rfl

private theorem assemble {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {X B : Finset V} {t L : ℕ} (hB : B ⊆ X)
    (r : (Fin t × RedGroup) ↪ V) (b : (Fin t × BlueGroup) ↪ V)
    (sep : ∀ p q, r p ≠ b q)
    (hred : ∀ i j, r (i,some j) ∈ X ∧ G.Adj (r (i,none)) (r (i,some j)))
    (hrich : ∀ i v, v ∈ B → ∀ j, L ≤ codeg G (r (i,some j)) v)
    (hblue : ∀ i, G.Adj (b (i,none)) (r (i,some none)) ∧
      ∀ j, b (i,some j) ∈ B ∧ G.Adj (b (i,none)) (b (i,some j))) :
    Nonempty (Wiring G X L t) := by
  refine ⟨{ vertex := (layout t).toEmbedding.trans (sumEmb r b sep)
            red_mem := ?_, blue_mem := ?_, rich := ?_
            flag_adj := ?_, anchor_adj := ?_, leaf_adj := ?_ }⟩
  · rintro (⟨i,j⟩ | i); exact (hred i (some j)).1; exact (hred i none).1
  · rintro ⟨i,j⟩; exact hB ((hblue i).2 j).1
  · rintro (⟨i,j⟩ | i) ⟨k,l⟩
    · exact hrich i _ ((hblue k).2 l).1 (some j)
    · exact hrich i _ ((hblue k).2 l).1 none
  · intro i j; exact (hred i (some j)).2
  · intro i; exact (hblue i).1
  · intro i j; exact ((hblue i).2 j).2
end Aux

open Aux

/-- Integer version, with reciprocal density parameter `c`. Once `X` is
nonempty only `L` needs to exceed the threshold: the size needed to fit the
wiring is already forced by the other hypotheses. -/
theorem exists_wiring_nat (t K c : ℕ) (hc : 0 < c) :
    ∃ T : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (X : Finset V) (L : ℕ),
      T ≤ L → 0 < X.card → G.maxDegree ≤ K*X.card →
      X.card*X.card ≤ c*(richPairs G X L).card → Nonempty (Wiring G X L t) := by
  obtain ⟨T,C,hred⟩ := red_packing.{u} t K c hc
  let f := t*Fintype.card RedGroup + t*Fintype.card BlueGroup
  refine ⟨max T (f + C*K*(2+f) + 1), ?_⟩
  intro V _ _ G _ X L hT hs hdeg hden
  classical
  obtain ⟨r,B,hB,hpool,hr,hrel⟩ := hred G X L hs ((le_max_left ..).trans hT) hdeg hden
  let F₀ := univ.map r
  let P := fun (i : Fin t) (e : BlueGroup → V) => G.Adj (e none) (r (i,some none)) ∧
    ∀ j, e (some j) ∈ B ∧ G.Adj (e none) (e (some j))
  obtain ⟨b,hfree,hb⟩ := pack_indexed t F₀ P (by
    intro i F hF
    have hcap : F.card ≤ f := by simpa [F₀,f] using hF
    have hL : F.card + C*K*(2+F.card) < L := by
      have hh := Nat.add_le_add hcap (Nat.mul_le_mul_left (C*K) (Nat.add_le_add_left hcap 2))
      have hh' := (le_max_right T (f + C*K*(2+f) + 1)).trans hT
      omega
    obtain ⟨w,S,hw,ha,hS,hsub,hprop⟩ := fresh_star G B F (r (i,some none)) hs hpool hdeg
      (fun v hv => hrel i v hv none) hL
    obtain ⟨e,he⟩ := pick_from (ι := Fin 2) S (by simp [hS])
    have he' (j) := hprop _ (he j)
    let g := withCenter w e fun j => (he' j).2.ne
    refine ⟨g,?_,ha,fun j => ⟨hsub (he j),(he' j).2⟩⟩
    rintro (_ | j); exact hw; exact (he' j).1)
  apply assemble G hB r b _ hr hrel hb
  intro p q he; apply hfree q; rw [← he]; exact mem_map.mpr ⟨p,mem_univ _,rfl⟩

/-- A fixed positive ordered-pair density of large codegrees on `X` forces the
entire wiring. `T` depends **only** on `t`, `K` and `δ`, not on the size of the
host or the size of `X`. Unused groups can supply arbitrary fixed numbers of
additional singleton roles. -/
theorem exists_wiring (t : ℕ) (K δ : ℝ) (hδ : 0 < δ) :
    ∃ T : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (X : Finset V) (L : ℕ),
      T ≤ L → T ≤ X.card → (G.maxDegree : ℝ) ≤ K * X.card →
      δ * (X.card : ℝ)^2 ≤ ((richPairs G X L).card : ℝ) → Nonempty (Wiring G X L t) := by
  let c := ⌈1 / δ⌉₊
  have hc : 0 < c := Nat.ceil_pos.mpr (by positivity)
  have hscale : 1 ≤ (c : ℝ)*δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  obtain ⟨T,hT⟩ := exists_wiring_nat.{u} t ⌈K⌉₊ c hc
  refine ⟨T+1, ?_⟩
  intro V _ _ G _ X L hL hs hdeg hden
  apply hT G X L (by omega) (by omega)
  · exact_mod_cast hdeg.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil K) (Nat.cast_nonneg _))
  · have hh : (X.card : ℝ)*X.card ≤ (c : ℝ)*(richPairs G X L).card := calc
      (X.card : ℝ)*X.card = 1*(X.card : ℝ)^2 := by ring
      _ ≤ ((c : ℝ)*δ)*(X.card : ℝ)^2 := mul_le_mul_of_nonneg_right hscale (sq_nonneg _)
      _ = (c : ℝ)*(δ*(X.card : ℝ)^2) := mul_assoc ..
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg _)
    exact_mod_cast hh

end NonFano.ThickUI
