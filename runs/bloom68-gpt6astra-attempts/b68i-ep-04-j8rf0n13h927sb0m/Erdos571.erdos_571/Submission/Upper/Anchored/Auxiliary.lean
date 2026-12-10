import Submission.Upper.Anchored.Fibre

/-! # The fixed-anchor auxiliary graph and its extremal bound -/

open SimpleGraph Finset
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Erdos571Proof.Anchored
open Paths

/-- Length-`m` version of the auxiliary-model interface. -/
theorem auxiliary_model_of_length {A B E W : Type*} {G : SimpleGraph W} {m : ℕ}
    (l : E → A) (r : E → B) (hm : 1 ≤ m)
    (ι : A ⊕ B → W) (hι : Function.Injective ι)
    (anchor : Fin 2 → W) (ha : Function.Injective anchor)
    (hsep : ∀ u i, ι u ≠ anchor i) (p : E → Path G m)
    (hstart : ∀ e, (p e).start = ι (.inl (l e)))
    (hfinish : ∀ e, (p e).finish = ι (.inr (r e)))
    (hbranch : ∀ e u, ι u ∉ (p e).internal)
    (hanchor : ∀ e i, anchor i ∉ (p e).internal)
    (hp : ∀ e e', e ≠ e' → Disjoint (p e).internal (p e').internal)
    (hspoke : ∀ u, G.Adj (ι u) (anchor (Sum.elim (fun _ => 0) (fun _ => 1) u))) :
    Nonempty (Model (auxiliary l r) (auxiliaryColoring l r) G m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact auxiliary_model l r ι hι anchor ha hsep p hstart hfinish hbranch hanchor hp hspoke

variable {V W : Type*} [Fintype V] [Fintype W] {J : SimpleGraph V}
    {c : J.Coloring (Fin 2)} {G : SimpleGraph W} [DecidableRel G.Adj]

/-- For fixed anchors, greedily chosen clean paths give an ordinary simple
bipartite graph with globally disjoint internal labels. A copy of J would lift
injectively to Bm(J), so its edge count is controlled by the given upper bound. -/
theorem fixed_anchor_bound {m Δ : ℕ} (hm : 1 ≤ m) (hconn : J.Connected)
    (f : ℕ → ℕ) (hf : ∀ k, 1 ≤ f k) (hmono : Monotone f)
    (φ : W → Fin 4) (a b : W) (P : Finset (Path G (m + 2)))
    (hend : ∀ p ∈ P, p.start = a ∧ p.finish = b)
    (hclean : ∀ p ∈ P, Clean f m p) (hrole : ∀ p ∈ P, Retained φ m p)
    (hΔ : ∀ v, G.degree v ≤ Δ) (hfree : (Bm J c m).Free G)
    {x A : ℝ} (hx : 0 ≤ x) (hA : 0 < A)
    (hupper : ∀ n : ℕ, (extremalNumber n J : ℝ) ≤ A * (n : ℝ) ^ (1 + x)) :
    (P.card : ℝ) ≤ (packingLoss f m : ℝ) * A * (2 * (Δ : ℝ)) ^ (1 + x) := by
  by_cases hP : P.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hP]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨p₀, hp₀⟩ := hP
  have ha0 : φ a = 0 := by simpa only [(hend p₀ hp₀).1] using (hrole p₀ hp₀).start
  have hb0 : φ b = 0 := by simpa only [(hend p₀ hp₀).2] using (hrole p₀ hp₀).finish
  have hab : a ≠ b := by simpa only [(hend p₀ hp₀).1, (hend p₀ hp₀).2] using p₀.start_ne_finish (by omega)
  obtain ⟨S, hSP, hpair, hkey, hcount⟩ := select_anchor_fibre f hf hmono P a b hend hclean
  let L : Finset W := (G.neighborFinset a).filter fun w => φ w = 1
  let R : Finset W := (G.neighborFinset b).filter fun w => φ w = 3
  have hleft (p : S) : (middle p.val).start ∈ L := by
    apply Finset.mem_filter.mpr
    constructor
    · rw [mem_neighborFinset]
      simpa only [(hend p.val (hSP p.property)).1] using middle_left_spoke p.val
    · simpa only [middle_start] using (hrole p.val (hSP p.property)).left hm
  have hright (p : S) : (middle p.val).finish ∈ R := by
    apply Finset.mem_filter.mpr
    constructor
    · rw [mem_neighborFinset]
      simpa only [(hend p.val (hSP p.property)).2] using middle_right_spoke p.val
    · simpa only [middle_finish] using (hrole p.val (hSP p.property)).right hm
  let left : S → L := fun p => ⟨(middle p.val).start, hleft p⟩
  let right : S → R := fun p => ⟨(middle p.val).finish, hright p⟩
  let U := L ⊕ R
  let ι : U → W := Sum.elim Subtype.val Subtype.val
  have hιcolor (u : U) : φ (ι u) = 1 ∨ φ (ι u) = 3 := by
    rcases u with u | u
    · exact Or.inl (Finset.mem_filter.mp u.property).2
    · exact Or.inr (Finset.mem_filter.mp u.property).2
  have hι : Function.Injective ι := by
    apply Subtype.val_injective.sumElim Subtype.val_injective
    intro u v huv
    have hh := congrArg φ huv
    rw [(Finset.mem_filter.mp u.property).2, (Finset.mem_filter.mp v.property).2] at hh
    norm_num [Fin.ext_iff] at hh
  let anchor : Fin 2 → W := fun i => if i = 0 then a else b
  have hanchor : Function.Injective anchor := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals try rfl
    all_goals simp only [anchor, Fin.reduceEq, if_true, if_false] at hij
    · exact False.elim (hab hij)
    · exact False.elim (hab hij.symm)
  have hacolor (i : Fin 2) : φ (anchor i) = 0 := by dsimp [anchor]; split_ifs <;> assumption
  have hsep (u : U) (i : Fin 2) : ι u ≠ anchor i := by
    intro hui
    have hh := congrArg φ hui
    rcases hιcolor u with hu | hu <;> rw [hu, hacolor i] at hh <;> norm_num [Fin.ext_iff] at hh
  have hbranch (p : S) (u : U) : ι u ∉ (middle p.val).internal := by
    intro hw
    have hh := (hrole p.val (hSP p.property)).middle_internal hw
    rcases hιcolor u with hu | hu <;> rw [hu] at hh <;> norm_num [Fin.ext_iff] at hh
  have hancavoid (p : S) (i : Fin 2) : anchor i ∉ (middle p.val).internal := by
    intro hw
    have hh := (hrole p.val (hSP p.property)).middle_internal hw
    rw [hacolor] at hh
    norm_num [Fin.ext_iff] at hh
  have hdisjoint (p q : S) (hpq : p ≠ q) : Disjoint (middle p.val).internal (middle q.val).internal :=
    hpair p.property q.property (fun h => hpq (Subtype.ext h))
  have hspoke (u : U) : G.Adj (ι u) (anchor (Sum.elim (fun _ => 0) (fun _ => 1) u)) := by
    rcases u with u | u
    · have hh : G.Adj a u.val := by simpa only [mem_neighborFinset] using (Finset.mem_filter.mp u.property).1
      simpa [ι, anchor] using hh.symm
    · have hh : G.Adj b u.val := by simpa only [mem_neighborFinset] using (Finset.mem_filter.mp u.property).1
      simpa [ι, anchor] using hh.symm
  obtain ⟨D⟩ := auxiliary_model_of_length left right hm ι hι anchor hanchor hsep
    (fun p : S => middle p.val) (fun _ => rfl) (fun _ => rfl) hbranch hancavoid hdisjoint hspoke
  let H := auxiliary left right
  have hHfree : J.Free H := by
    rintro ⟨g⟩
    exact hfree (D.contains_of_copy hconn g)
  have hEdgeInjective : Function.Injective
      (fun p : S => s((Sum.inl (left p) : U), Sum.inr (right p))) := by
    intro p q hpq
    apply Subtype.ext
    apply hkey p.property q.property
    rcases Sym2.eq_iff.mp hpq with ⟨hl, hr⟩ | ⟨hl, _⟩
    · apply Prod.ext
      · exact congrArg Subtype.val (Sum.inl_injective hl)
      · exact congrArg Subtype.val (Sum.inr_injective hr)
    · exact False.elim (Sum.inl_ne_inr hl)
  have hHcard : H.edgeFinset.card = S.card := by
    have hh := presentedGraph_edgeCount (Sum.inl ∘ left) (Sum.inr ∘ right)
      (fun _ => Sum.inl_ne_inr) hEdgeInjective
    change H.edgeSet.ncard = Fintype.card S at hh
    rw [← H.coe_edgeFinset, Set.ncard_coe_finset, Fintype.card_coe] at hh
    exact hh
  have hUcard : Fintype.card U ≤ 2 * Δ := by
    have hL : L.card ≤ G.degree a := by
      exact (Finset.card_filter_le _ _).trans_eq (G.card_neighborFinset_eq_degree a)
    have hR : R.card ≤ G.degree b := by
      exact (Finset.card_filter_le _ _).trans_eq (G.card_neighborFinset_eq_degree b)
    have hda := hΔ a
    have hdb := hΔ b
    simp only [U, Fintype.card_sum, Fintype.card_coe]
    omega
  have hSbound : (S.card : ℝ) ≤ A * (2 * (Δ : ℝ)) ^ (1 + x) := by
    calc
      (S.card : ℝ) = H.edgeFinset.card := by rw [hHcard]
      _ ≤ extremalNumber (Fintype.card U) J := by exact_mod_cast card_edgeFinset_le_extremalNumber hHfree
      _ ≤ A * (Fintype.card U : ℝ) ^ (1 + x) := hupper _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hUcard) (by linarith)) hA.le
  calc
    (P.card : ℝ) ≤ (S.card : ℝ) * packingLoss f m := by exact_mod_cast hcount
    _ ≤ (A * (2 * (Δ : ℝ)) ^ (1 + x)) * packingLoss f m :=
      mul_le_mul_of_nonneg_right hSbound (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Sum the fixed-anchor estimates over ordered anchor pairs. -/
theorem retained_count {m Δ : ℕ} (hm : 1 ≤ m) (hconn : J.Connected)
    (f : ℕ → ℕ) (hf : ∀ k, 1 ≤ f k) (hmono : Monotone f)
    (φ : W → Fin 4) (P : Finset (Path G (m + 2)))
    (hclean : ∀ p ∈ P, Clean f m p) (hrole : ∀ p ∈ P, Retained φ m p)
    (hΔ : ∀ v, G.degree v ≤ Δ) (hfree : (Bm J c m).Free G)
    {x A : ℝ} (hx : 0 ≤ x) (hA : 0 < A)
    (hupper : ∀ n : ℕ, (extremalNumber n J : ℝ) ≤ A * (n : ℝ) ^ (1 + x)) :
    (P.card : ℝ) ≤ (Fintype.card W : ℝ) ^ 2 *
      ((packingLoss f m : ℝ) * A * (2 * (Δ : ℝ)) ^ (1 + x)) := by
  have hcard := Finset.card_eq_sum_card_fiberwise (s := P) (t := (Finset.univ : Finset (W × W)))
    (f := Path.endpoints) (fun p _ => Finset.mem_univ p.endpoints)
  rw [hcard, Nat.cast_sum]
  calc
    _ ≤ ∑ _ab : W × W, ((packingLoss f m : ℝ) * A * (2 * (Δ : ℝ)) ^ (1 + x)) := by
      apply Finset.sum_le_sum
      intro ab _
      apply fixed_anchor_bound hm hconn f hf hmono φ ab.1 ab.2 _ ?_ ?_ ?_ hΔ hfree hx hA hupper
      · intro p hp
        have hh := (Finset.mem_filter.mp hp).2
        exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩
      · intro p hp
        exact hclean p (Finset.mem_filter.mp hp).1
      · intro p hp
        exact hrole p (Finset.mem_filter.mp hp).1
    _ = _ := by simp [Fintype.card_prod, pow_two, Nat.cast_mul]

end Erdos571Proof.Anchored
