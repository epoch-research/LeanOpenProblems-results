import Submission.E138.Common
import Submission.E138.CoarseMaskBounds
import Submission.E138.CoarseMaskCounting

/-! # A single balancing mask for protected coarse words

Injective words are tested at full length. For each protected repeated word we
test disjoint consecutive windows in the first `k.sqrt * k.sqrt` slots. The
charge of such a test is exponentially small in `k.sqrt` and is counted only
at labels of its own word.
-/

open Filter
open scoped Classical

namespace E138
namespace CoarseMask

/-- Enumerate consecutive windows without counting any slot twice. -/
private def slot {k : ℕ} : Fin k.sqrt × Fin k.sqrt ↪ Fin k :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (Nat.sqrt_le k))

private theorem window_injective {k : ℕ} {V : Type*} {w : Fin k → V}
    (hw : NoShort k.sqrt w) (a : Fin k.sqrt) :
    Function.Injective (fun j => w (slot (a, j))) := by
  have h {i j : Fin k.sqrt} (hij : i < j) : w (slot (a,i)) ≠ w (slot (a,j)) := by
    apply hw
    · exact Nat.add_lt_add_right (show i.val < j.val from hij) (k.sqrt * a.val)
    · change j.val + k.sqrt * a.val ≤ i.val + k.sqrt * a.val + k.sqrt
      have := j.isLt; omega
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hji
  · exact (h hij he).elim
  · exact hij
  · exact (h hji he.symm).elim

private theorem balanced_of_windows {k : ℕ} (hr : 2 ≤ k.sqrt) (w : Fin k → Bool)
    (hw : ∀ a : Fin k.sqrt, ∀ c : Bool,
      k.sqrt ≤ 8 * (Finset.univ.filter (fun j => w (slot (a,j)) = c)).card) : Balanced w := by
  intro c
  let P := Finset.univ.filter (fun p : Fin k.sqrt × Fin k.sqrt => w (slot p) = c)
  have hsum : k.sqrt * k.sqrt ≤ 8 * P.card := calc
    _ = ∑ _a : Fin k.sqrt, k.sqrt := by simp
    _ ≤ ∑ a : Fin k.sqrt, 8 * (Finset.univ.filter (fun j => w (slot (a,j)) = c)).card :=
      Finset.sum_le_sum fun a _ => hw a c
    _ = _ := by rw [← Finset.mul_sum]; simp only [P, Finset.card_filter, Fintype.sum_prod_type]
  have hcard : P.card ≤ (Finset.univ.filter (fun i => w i = c)).card :=
    Finset.card_le_card_of_injOn slot (fun p hp => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩) slot.injective.injOn
  have hk := Nat.sqrt_le_add k
  have := Nat.mul_le_mul_right k.sqrt hr
  omega

/-- Finite, two-size version. `G` contains injective global tests and `L`
contains words with no short returns. No finiteness of `V` is required. -/
theorem exists_of_split {k : ℕ} {V : Type*} (G L : Finset (Fin k → V)) (hr : 2 ≤ k.sqrt)
    (hg : ∀ w ∈ G, Function.Injective w) (hl : ∀ w ∈ L, NoShort k.sqrt w)
    (hG : (G.card : ℝ) * charge k ≤ 1/8)
    (hL : ∀ v, ((L.filter (fun w => ∃ i, w i = v)).card : ℝ) * k.sqrt * charge k.sqrt ≤ 1/8) :
    ∃ D : V → Bool, (∀ w ∈ G, Balanced (D ∘ w)) ∧ ∀ w ∈ L, Balanced (D ∘ w) := by
  let I := ↥G ⊕ (↥L × Fin k.sqrt)
  let n : I → ℕ := Sum.elim (fun _ => k) (fun _ => k.sqrt)
  let q : (i : I) → Fin (n i) → V
    | .inl g => g.val
    | .inr z => fun j => z.1.val (slot (z.2,j))
  have hn (i : I) : 0 < n i := by
    cases i with
    | inl g => exact lt_of_lt_of_le (by omega : 0 < k.sqrt) (Nat.sqrt_le_self k)
    | inr z => exact (by omega : 0 < k.sqrt)
  have hq (i : I) : Function.Injective (q i) := by
    cases i with
    | inl g => exact hg _ g.property
    | inr z => exact window_injective (hl _ z.1.property) z.2
  have hbudget (v : V) : (∑ i ∈ Finset.univ.filter (fun i => ∃ j, q i j = v), charge (n i)) ≤
      2 - (7/4 : ℝ) := by
    let hit := Finset.univ.filter (fun z : ↥L × Fin k.sqrt => ∃ j, z.1.val (slot (z.2,j)) = v)
    -- An incident window maps injectively to (anchored word, window number).
    have hhit : hit.card ≤ (L.filter (fun w => ∃ i, w i = v)).card * k.sqrt := calc
      _ ≤ ((L.filter (fun w => ∃ i, w i = v)) ×ˢ (Finset.univ : Finset (Fin k.sqrt))).card := by
        apply Finset.card_le_card_of_injOn (fun z : ↥L × Fin k.sqrt => (z.1.val, z.2))
        · rintro ⟨l,a⟩ hz
          obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hz).2
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨l.property, ⟨slot (a,j), hj⟩⟩,
            Finset.mem_univ _⟩
        · intro x _ y _ he
          exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (@Prod.snd (Fin k → V) (Fin k.sqrt)) he)
      _ = _ := by simp
    have hlocal : (hit.card : ℝ) * charge k.sqrt ≤ 1/8 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hhit) (charge_nonneg _)).trans (hL v)
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    calc
      _ ≤ (∑ _g : G, charge k) + ∑ _z ∈ hit, charge k.sqrt := by
        apply add_le_add
        · apply Finset.sum_le_sum; intro g _
          change (if _ then charge k else 0) ≤ charge k
          split <;> first | rfl | exact charge_nonneg _
        · dsimp only [hit]; rw [Finset.sum_filter]; exact le_rfl
      _ = (G.card : ℝ) * charge k + (hit.card : ℝ) * charge k.sqrt := by simp
      _ ≤ _ := by linarith only [hG, hlocal]
  obtain ⟨X, hX⟩ := exists_avoids hn (by norm_num : 0 < (7/4 : ℝ)) q hq (fun i => bad (n i))
    (fun i => charge (n i)) (fun i => charge_nonneg _) (fun i => charge_pays (hn i)) hbudget
  let D : V → Bool := fun x => decide (x ∈ X)
  have hgood (i : I) (c : Bool) : n i ≤ 8 * (Finset.univ.filter (fun j => D (q i j) = c)).card :=
    eighths_of_avoids (q i) X (hX i) c
  refine ⟨D, ?_, ?_⟩
  · intro w hw c
    have h : k ≤ 8 * (Finset.univ.filter (fun j => (D ∘ w) j = c)).card := hgood (.inl ⟨w,hw⟩) c
    omega
  · intro w hw
    exact balanced_of_windows hr (D ∘ w) fun a c => hgood (.inr (⟨w,hw⟩,a)) c

end CoarseMask

universe u

/-- Explicit rate version. The local bound is only needed for *protected*
repeats containing the anchor. -/
theorem eventually_coarseMask_protected (C : ℕ) : ∀ᶠ k : ℕ in atTop,
    ∀ (α : Type u) (W : Finset (Fin k → α)),
      ((W.filter Function.Injective).card : ℝ) ≤ Real.exp (CoarseMask.rate * k) →
      (∀ v : α, (W.filter (fun w => (∃ i, w i = v) ∧ ¬ Function.Injective w ∧ NoShort k.sqrt w)).card
        ≤ (k+1)^C) →
      ∃ D : α → Bool, ∀ w ∈ W, NoShort k.sqrt w → Balanced (D ∘ w) := by
  filter_upwards [CoarseMask.eventual_budgets C] with k hk
  intro α W hg hl
  let G := W.filter Function.Injective
  let L := W.filter (fun w => ¬ Function.Injective w ∧ NoShort k.sqrt w)
  have hG : (G.card : ℝ) * CoarseMask.charge k ≤ 1/8 :=
    (mul_le_mul_of_nonneg_right hg (CoarseMask.charge_nonneg _)).trans hk.2.1
  have hL (v : α) : ((L.filter (fun w => ∃ i, w i = v)).card : ℝ) * k.sqrt *
      CoarseMask.charge k.sqrt ≤ 1/8 := by
    have hdeg : (L.filter (fun w => ∃ i, w i = v)).card ≤ (k+1)^C := by
      refine (Finset.card_le_card ?_).trans (hl v)
      intro w hw
      obtain ⟨hwL, hhit⟩ := Finset.mem_filter.mp hw
      obtain ⟨hwW, hrep, hp⟩ := Finset.mem_filter.mp hwL
      exact Finset.mem_filter.mpr ⟨hwW, hhit, hrep, hp⟩
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdeg)
      (Nat.cast_nonneg _)) (CoarseMask.charge_nonneg _)).trans hk.2.2
  obtain ⟨D, hDG, hDL⟩ := CoarseMask.exists_of_split G L hk.1 (fun _ hw => (Finset.mem_filter.mp hw).2)
    (fun _ hw => (Finset.mem_filter.mp hw).2.2) hG hL
  refine ⟨D, fun w hw hp => ?_⟩
  by_cases hinj : Function.Injective w
  · exact hDG w (Finset.mem_filter.mpr ⟨hw,hinj⟩)
  · exact hDL w (Finset.mem_filter.mpr ⟨hw,hinj,hp⟩)

/-- One absolute `b > 0` works for every fixed polynomial local degree exponent.
Only the injective words of `W` are charged globally; for repeated words the
hypothesis counts those containing the specified label (not necessarily as
the repeated label). All words without a short return are balanced together. -/
theorem eventually_coarseMask :
    ∃ b : ℝ, 0 < b ∧ ∀ C : ℕ, ∀ᶠ k : ℕ in atTop,
      ∀ (α : Type u) (W : Finset (Fin k → α)),
        ((W.filter Function.Injective).card : ℝ) ≤ Real.exp (b * k) →
        (∀ v : α, (W.filter (fun w => (∃ i, w i = v) ∧ ¬ Function.Injective w)).card ≤ (k+1)^C) →
        ∃ D : α → Bool, ∀ w ∈ W, NoShort k.sqrt w → Balanced (D ∘ w) := by
  refine ⟨CoarseMask.rate, CoarseMask.rate_pos, fun C => ?_⟩
  filter_upwards [eventually_coarseMask_protected.{u} C] with k hk
  intro α W hG hL
  refine hk α W hG fun v => (Finset.card_le_card ?_).trans (hL v)
  intro w hw
  obtain ⟨hwW, hhit, hrep, _⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨hwW, hhit, hrep⟩

/-- Convenience form when a global count for the entire realizable family is available. -/
theorem eventually_coarseMask_of_card :
    ∃ b : ℝ, 0 < b ∧ ∀ C : ℕ, ∀ᶠ k : ℕ in atTop,
      ∀ (α : Type u) (W : Finset (Fin k → α)),
        (W.card : ℝ) ≤ Real.exp (b * k) →
        (∀ v : α, (W.filter (fun w => (∃ i, w i = v) ∧ ¬ Function.Injective w)).card ≤ (k+1)^C) →
        ∃ D : α → Bool, ∀ w ∈ W, NoShort k.sqrt w → Balanced (D ∘ w) := by
  obtain ⟨b, hb, h⟩ := eventually_coarseMask.{u}
  refine ⟨b, hb, fun C => ?_⟩
  filter_upwards [h C] with k hk
  intro α W hW
  exact hk α W ((Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hW)

end E138
