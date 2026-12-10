import Submission.VW.Defs
import Submission.VW.GuardTail
import Submission.VW.GuardLLL

/-!
# A finite two-class guard

Color only the finite union of the cells reached by `H`. Each word defines
one bad event, with neighbors the words that visit at least one common cell.
Small words pay the occurrence-based tail; other words pay the injective tail.
-/

namespace VW

open Finset

namespace Guard

private noncomputable def neighbors {α : Type*} {k : ℕ} (H : Finset (Fin k → α))
    (w : Fin k → α) : Finset (Fin k → α) := by
  classical exact univ.biUnion fun t ↦ H.filter fun q ↦ ∃ u, q u = w t

private lemma mem_neighbors {α : Type*} {k : ℕ} {H : Finset (Fin k → α)} {w q : Fin k → α} :
    q ∈ neighbors H w ↔ q ∈ H ∧ ∃ t u, q u = w t := by
  classical simp only [neighbors, mem_biUnion, mem_univ, true_and, mem_filter, exists_and_left]

open Classical in
/-- A word has at most `k` stars, each of which meets at most `M` words of class `C`. -/
private theorem card_neighbors_class {α : Type*} {k M : ℕ} (H : Finset (Fin k → α))
    (C : (Fin k → α) → Prop) (hM : ∀ x, (H.filter fun q ↦ (∃ u, q u = x) ∧ C q).card ≤ M)
    (w : Fin k → α) : ((neighbors H w).filter C).card ≤ k*M := by
  let F (t : Fin k) := H.filter fun q ↦ (∃ u, q u = w t) ∧ C q
  have hsub : (neighbors H w).filter C ⊆ univ.biUnion F := by
    intro q hq
    obtain ⟨hn, hC⟩ := mem_filter.mp hq
    obtain ⟨hqH, t, u, he⟩ := mem_neighbors.mp hn
    exact mem_biUnion.mpr ⟨t, mem_univ _, mem_filter.mpr ⟨hqH, ⟨u, he⟩, hC⟩⟩
  simpa only [card_univ, Fintype.card_fin] using (card_le_card hsub).trans
    (card_biUnion_le_card_mul univ F M fun t _ ↦ hM (w t))

end Guard

open Guard

open Classical in
/-- Local-count version: it suffices to bound, at each cell, the number of
visiting words *in each class*. Only the small class needs an occurrence bound. -/
theorem exists_guard_of_local_counts {α : Type*} {k r P T : ℕ} (H : Finset (Fin k → α))
    (small : (Fin k → α) → Prop) (hk : 0 < k)
    (hocc : ∀ w ∈ H, small w → ∀ x, r * occ w x ≤ 2*k)
    (hinj : ∀ w ∈ H, ¬small w → Function.Injective w)
    (hP : ∀ x, (H.filter fun w ↦ (∃ t, w t = x) ∧ small w).card ≤ P)
    (hT : ∀ x, (H.filter fun w ↦ (∃ t, w t = x) ∧ ¬small w).card ≤ T)
    (hnum : (k : ℝ) * (4*(P : ℝ)*Real.exp (-(r : ℝ)/128) +
      4*(T : ℝ)*Real.exp (-(k : ℝ)/128)) ≤ 1/2) :
    ∃ β : α → Bool, ∀ w ∈ H, ∀ z : Bool,
      k ≤ 3 * (univ.filter fun t ↦ β (w t) = z).card := by
  let V := H.biUnion fun w ↦ univ.image w
  have hV (w) (hw : w ∈ H) (t : Fin k) : w t ∈ V :=
    mem_biUnion.mpr ⟨w, hw, mem_image_of_mem _ (mem_univ t)⟩
  let lift (w) (hw : w ∈ H) (t : Fin k) : V := ⟨w t, hV w hw t⟩
  let s (w : Fin k → α) := univ.filter fun v : V ↦ ∃ t, w t = v.val
  let A (w : Fin k → α) : Finset (V → Bool) := if h : w ∈ H then badColorings (lift w h) else ∅
  have hA (w) (hw : w ∈ H) : A w = badColorings (lift w hw) := dif_pos hw
  have hdep (w) (hw : w ∈ H) : DependsOn (fun f ↦ f ∈ A w) (s w : Set V) := by
    intro f g hfg
    have heq (t : Fin k) : f (lift w hw t) = g (lift w hw t) :=
      hfg _ (mem_filter.mpr ⟨mem_univ _, t, rfl⟩)
    simp only [hA w hw, mem_badColorings, heq]
  have hdis (w) (_ : w ∈ H) (q) (hq : q ∈ H) (h : q ∉ neighbors H w) :
      Disjoint (s w) (s q) := by
    apply disjoint_left.mpr
    intro v hvw hvq
    obtain ⟨t, ht⟩ := (mem_filter.mp hvw).2
    obtain ⟨u, hu⟩ := (mem_filter.mp hvq).2
    exact h (mem_neighbors.mpr ⟨hq, t, u, hu.trans ht.symm⟩)
  let a := Real.exp (-(r : ℝ)/128)
  let b := Real.exp (-(k : ℝ)/128)
  let charge (w : Fin k → α) := if small w then 4*a else 4*b
  have ha : 0 ≤ 4*a := by dsimp [a]; positivity
  have hb : 0 ≤ 4*b := by dsimp [b]; positivity
  have hp (w) (hw : w ∈ H) : ((A w).card : ℝ) ≤ charge w / 2 * Fintype.card (V → Bool) := by
    rw [hA w hw]
    by_cases hs : small w
    · have he (x : V) : occ (lift w hw) x = occ w x.val := by
        unfold occ
        apply congrArg Finset.card
        ext t
        simp only [mem_filter, mem_univ, true_and, Subtype.ext_iff, lift]
      calc
        _ ≤ 2*a * Fintype.card (V → Bool) := card_badColorings_le hk _ (fun x ↦ by
          rw [he]; exact hocc w hw hs x.val)
        _ = _ := by simp only [charge, if_pos hs]; ring
    · have hi : Function.Injective (lift w hw) := fun _ _ h ↦ hinj w hw hs (congrArg Subtype.val h)
      calc
        _ ≤ 2*b * Fintype.card (V → Bool) := card_badColorings_le_of_injective hk _ hi
        _ = _ := by simp only [charge, if_neg hs]; ring
  have hbudget (w : Fin k → α) : (∑ q ∈ neighbors H w, charge q) ≤ 1/2 := by
    let N := neighbors H w
    have h₁ : ((N.filter small).card : ℝ) ≤ (k : ℝ)*P := by
      exact_mod_cast card_neighbors_class H small hP w
    have h₂ : ((N.filter fun q ↦ ¬small q).card : ℝ) ≤ (k : ℝ)*T := by
      have hc : (N.filter fun q ↦ ¬small q).card ≤ k*T := by
        convert! card_neighbors_class (M := T) H (fun q ↦ ¬small q) (fun x ↦ by convert! hT x) w
      exact_mod_cast hc
    calc
      _ = ((N.filter small).card : ℝ)*(4*a) + ((N.filter fun q ↦ ¬small q).card : ℝ)*(4*b) := by
        simp only [N, charge, sum_ite, sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ)*P)*(4*a) + ((k : ℝ)*T)*(4*b) :=
        add_le_add (mul_le_mul_of_nonneg_right h₁ ha) (mul_le_mul_of_nonneg_right h₂ hb)
      _ = (k : ℝ) * (4*(P : ℝ)*a + 4*(T : ℝ)*b) := by ring
      _ ≤ _ := hnum
  let t₀ : Fin k := ⟨0, hk⟩
  obtain ⟨f, hf⟩ := finite_bit_lll H s A (neighbors H) charge hdep
    (fun _ _ _ h ↦ (mem_neighbors.mp h).1) (fun w hw ↦ mem_neighbors.mpr ⟨hw, t₀, t₀, rfl⟩)
    hdis (fun w _ ↦ by dsimp only [charge]; split_ifs <;> assumption) hp (fun w _ ↦ hbudget w)
  let β (x : α) := if hx : x ∈ V then f ⟨x, hx⟩ else false
  refine ⟨β, fun w hw z ↦ le_of_not_gt fun hz ↦ hf w hw ?_⟩
  rw [hA w hw, mem_badColorings]
  exact ⟨z, by simpa only [β, dif_pos (hV w hw _), lift] using hz⟩

open Classical in
/-- Two-class guard with a global bound `T` on the number of words. No finiteness
assumption on `α`, nor a separate largeness assumption on `r` or `k`, is needed. -/
theorem exists_guard {α : Type*} {k r P T : ℕ} (H : Finset (Fin k → α))
    (small : (Fin k → α) → Prop) (hr : 1 ≤ r) (hrk : r ≤ k)
    (hocc : ∀ w ∈ H, ∀ x, r * occ w x ≤ 2*k)
    (hinj : ∀ w ∈ H, ¬small w → Function.Injective w) (hT : H.card ≤ T)
    (hP : ∀ x, (H.filter fun w ↦ (∃ t, w t = x) ∧ small w).card ≤ P)
    (hnum : (k : ℝ) * (4*(P : ℝ)*Real.exp (-(r : ℝ)/128) +
      4*(T : ℝ)*Real.exp (-(k : ℝ)/128)) ≤ 1/2) :
    ∃ β : α → Bool, ∀ w ∈ H, ∀ z : Bool,
      k ≤ 3 * (univ.filter fun t ↦ β (w t) = z).card :=
  exists_guard_of_local_counts H small (by omega) (fun w hw _ ↦ hocc w hw) hinj hP
    (fun _ ↦ (card_filter_le ..).trans hT) hnum

end VW
