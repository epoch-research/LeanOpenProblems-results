import Submission.NonFano.GroupWireBase

/-! # Finding disjoint uniform stars from a dense rich-pair relation

Use the common pool of `red_packing`, retaining just one anchor from each of
its red groups. At each anchor find `b` fresh blues sharing a *single* fresh
center with that anchor. The old red centers and auxiliary reds play no role
in the output or even in the forbidden set for this second packing.
-/

namespace NonFano
open Finset StarTest ThickUI.Aux
universe u

/-- The red anchor is packed separately; the center and all blues are packed together. -/
private def groupLayout (r b : ℕ) : Slot r b ≃ Fin r ⊕ (Fin r × Option (Fin b)) where
  toFun
    | (i, none) => .inr (i, none)
    | (i, some none) => .inl i
    | (i, some (some j)) => .inr (i, some j)
  invFun
    | .inl i => (i, some none)
    | .inr (i, none) => (i, none)
    | .inr (i, some j) => (i, some (some j))
  left_inv := by rintro ⟨i, _ | (_ | j)⟩ <;> rfl
  right_inv := by rintro (i | ⟨i, _ | j⟩) <;> rfl

/-- Reciprocal-density form. The threshold depends only on the two arities,
the degree multiplier and the density parameter. Nonemptiness suffices for `X`. -/
theorem exists_groupwire_nat (r b K c : ℕ) (hc : 0 < c) :
    ∃ T : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (X : Finset V) (L : ℕ),
      T ≤ L → 0 < X.card → G.maxDegree ≤ K * X.card →
      X.card * X.card ≤ c * (ThickUI.richPairs G X L).card → Nonempty (GroupWire G X L r b) := by
  obtain ⟨T,C,hred⟩ := red_packing.{u} r K c hc
  let f := r + r * Fintype.card (Option (Fin b))
  refine ⟨max T (f + C*K*(b+f) + 1), ?_⟩
  intro V _ _ G _ X L hT hs hdeg hden
  classical
  obtain ⟨red,B,hBX,hpool,hr,hrel⟩ := hred G X L hs ((le_max_left ..).trans hT) hdeg hden
  let anchor : Fin r ↪ V := ⟨fun i => red (i, some none), fun _ _ h => congrArg Prod.fst (red.injective h)⟩
  let F₀ := univ.map anchor
  let P := fun (i : Fin r) (e : Option (Fin b) → V) => G.Adj (e none) (anchor i) ∧
    ∀ j, e (some j) ∈ B ∧ G.Adj (e none) (e (some j))
  obtain ⟨blue,hfree,hb⟩ := pack_indexed r F₀ P (by
    intro i F hF
    have hcap : F.card ≤ f := by simpa [F₀,f] using hF
    have hL : F.card + C*K*(b+F.card) < L :=
      lt_of_le_of_lt (Nat.add_le_add hcap (Nat.mul_le_mul_left _ (Nat.add_le_add_left hcap b)))
        ((Nat.lt_succ_self _).trans_le ((le_max_right ..).trans hT))
    obtain ⟨w,S,hw,ha,hS,hsub,hprop⟩ := fresh_star G B F (anchor i) hs hpool hdeg
      (fun v hv => hrel i v hv none) hL
    obtain ⟨e,he⟩ := pick_from (ι := Fin b) S (by simp [hS])
    have he' (j) := hprop _ (he j)
    let g := withCenter w e fun j => (he' j).2.ne
    refine ⟨g, ?_, ha, fun j => ⟨hsub (he j), (he' j).2⟩⟩
    rintro (_ | j); exact hw; exact (he' j).1)
  have sep (i q) : anchor i ≠ blue q := fun h => hfree q (h ▸ mem_map.mpr ⟨i, mem_univ _, rfl⟩)
  let packed := (groupLayout r b).toEmbedding.trans (sumEmb anchor blue sep)
  let a : Sample r b V := fun i => ⟨blue (i, none), anchor i, fun u => blue (i, some u)⟩
  have hslot : slot a = (packed : Slot r b → V) := by
    funext ⟨i,p⟩; rcases p with _ | (_ | k) <;> rfl
  refine ⟨{ sample := a, injective := ?_, incident := ?_, leaf_mem := ?_, rich := ?_ }⟩
  · rw [hslot]; exact packed.injective
  · rintro ⟨i, _ | j⟩; exact (hb i).1; exact ((hb i).2 j).2
  · rintro ⟨i, _ | j⟩; exact (hr i none).1; exact hBX ((hb i).2 j).1
  · intro i j u; exact hrel i _ ((hb j).2 u).1 none

/-- Positive real density of ordered off-diagonal rich pairs on `X` forces a
uniform wiring, including every red–blue pair across distinct groups. -/
theorem exists_groupwire (r b : ℕ) (K δ : ℝ) (hδ : 0 < δ) :
    ∃ T : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (X : Finset V) (L : ℕ),
      T ≤ L → T ≤ X.card → (G.maxDegree : ℝ) ≤ K * X.card →
      δ * (X.card : ℝ)^2 ≤ ((ThickUI.richPairs G X L).card : ℝ) → Nonempty (GroupWire G X L r b) := by
  let c := ⌈1 / δ⌉₊
  have hc : 0 < c := Nat.ceil_pos.mpr (by positivity)
  have hscale : 1 ≤ (c : ℝ)*δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  obtain ⟨T,hT⟩ := exists_groupwire_nat.{u} r b ⌈K⌉₊ c hc
  refine ⟨T+1, ?_⟩
  intro V _ _ G _ X L hL hs hdeg hden
  apply hT G X L (by omega) (by omega)
  · exact_mod_cast hdeg.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil K) (Nat.cast_nonneg _))
  · have hh : (X.card : ℝ)*X.card ≤ (c : ℝ)*(ThickUI.richPairs G X L).card := calc
      (X.card : ℝ)*X.card = 1*(X.card : ℝ)^2 := by ring
      _ ≤ ((c : ℝ)*δ)*(X.card : ℝ)^2 := mul_le_mul_of_nonneg_right hscale (sq_nonneg _)
      _ = (c : ℝ)*(δ*(X.card : ℝ)^2) := mul_assoc ..
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg _)
    exact_mod_cast hh

end NonFano
