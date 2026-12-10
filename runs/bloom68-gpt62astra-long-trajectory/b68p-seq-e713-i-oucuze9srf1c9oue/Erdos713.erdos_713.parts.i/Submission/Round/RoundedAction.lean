import Submission.Round.SwitchMetric
import Mathlib.Logic.Equiv.Fintype

/-!
# Short words act by dense partial matchings

All metric and density errors are counted in hundredths. A matching is a
permutation of the family together with a domain of certified inputs. There
is no metric claim about the extension off that domain. Inverting a matching
preserves both bounds; composing two adds their errors.
-/

namespace Detour713.PermRound

open Finset
open scoped Classical
noncomputable section

variable {m : ℕ} {S : Finset (Perms m)}

/-- Distance at most `l` hundredths of the permutation degree. -/
def Near (l : ℕ) (a b : Perms m) : Prop := 100 * pd a b ≤ l * m

namespace Near

variable {i j : ℕ} {a b c d : Perms m}

theorem symm (h : Near i a b) : Near i b a := by simpa only [Near, pd_comm b a] using h

theorem trans (hab : Near i a b) (hbc : Near j b c) : Near (i+j) a c := by
  unfold Near at *
  calc
    _ ≤ 100 * (pd a b + pd b c) := Nat.mul_le_mul_left _ (pd_triangle ..)
    _ ≤ _ := by rw [Nat.mul_add, Nat.add_mul]; exact Nat.add_le_add hab hbc

theorem mul (hac : Near i a c) (hbd : Near j b d) : Near (i+j) (a*b) (c*d) := by
  unfold Near at *
  calc
    _ ≤ 100 * (pd a c + pd b d) := Nat.mul_le_mul_left _ (pd_mul ..)
    _ ≤ _ := by rw [Nat.mul_add, Nat.add_mul]; exact Nat.add_le_add hac hbd

@[simp] theorem mul_left_iff (c : Perms m) : Near i (c*a) (c*b) ↔ Near i a b := by
  simp only [Near, pd_mul_left]

@[simp] theorem mul_right_iff (c : Perms m) : Near i (a*c) (b*c) ↔ Near i a b := by
  simp only [Near, pd_mul_right]

theorem mulLeft (h : Near i a b) (c : Perms m) : Near i (c*a) (c*b) := (mul_left_iff c).2 h

theorem mulRight (h : Near i a b) (c : Perms m) : Near i (a*c) (b*c) := (mul_right_iff c).2 h

theorem lt_half (h : Near i a b) (hi : i < 50) (hm : 0 < m) : 2 * pd a b < m := by
  have := Nat.mul_lt_mul_of_pos_right hi hm
  unfold Near at h
  omega

end Near

theorem IsFamily.card_pos (h : IsFamily S) (hm : 0 < m) : 0 < S.card := by
  have := h.large
  omega

/-- Metric separation forces sufficiently close outputs to be identical. -/
theorem IsFamily.eq_of_near (h : IsFamily S) (hm : 0 < m) {i : ℕ} {a b : Perms m}
    (ha : a ∈ S) (hb : b ∈ S) (hd : Near i a b) (hi : i < 90) : a = b := by
  by_contra hne
  have := h.sep a ha b hb hne
  have := Nat.mul_lt_mul_of_pos_right hi hm
  unfold Near at hd
  omega

/-- On `domain`, the chart approximates actual left multiplication by `g`.
At most `l` hundredths of the inputs are lost. -/
structure Matching (S : Finset (Perms m)) (l : ℕ) (g : Perms m) where
  chart : Equiv.Perm S
  domain : Finset S
  dense : 100 * S.card ≤ 100 * domain.card + l * S.card
  tracks : ∀ b ∈ domain, Near l (g * b.val) (chart b).val

namespace Matching

variable {l r : ℕ} {g k : Perms m}

/-- Rounding a retained left factor. The outputs on its successful inputs
are distinct by separation, so this partial injection extends to a chart. -/
def ofMem (hm : 0 < m) (h : IsFamily S) (a : S) : Matching S 1 a.val := by
  let D := S.filter fun b ↦ ∃ c ∈ S, 100 * pd (a.val*b) c ≤ m
  let inc : D ↪ S :=
    ⟨fun b ↦ ⟨b.val, (mem_filter.mp b.property).1⟩, fun _ _ he ↦ Subtype.ext (congrArg (fun z : S ↦ z.val) he)⟩
  have hex (b : D) : ∃ c : S, Near 1 (a.val*b.val) c.val := by
    obtain ⟨c,hc,hd⟩ := (mem_filter.mp b.property).2
    exact ⟨⟨c,hc⟩, by simpa only [Near, one_mul] using hd⟩
  let out (b : D) : S := (hex b).choose
  have hout (b : D) : Near 1 (a.val*b.val) (out b).val := (hex b).choose_spec
  have hinj : Function.Injective out := by
    intro x y he
    have hx := hout x
    rw [he] at hx
    have hd := (Near.mul_left_iff _).1 (hx.trans (hout y).symm)
    exact Subtype.ext (h.eq_of_near hm (inc x).property (inc y).property hd (by decide))
  let ext := Equiv.Perm.exists_extending_pair inc out inc.injective hinj
  refine ⟨ext.choose, univ.map inc, ?_, ?_⟩
  · simp only [card_map, card_univ, Fintype.card_coe, one_mul]
    have hmul : 99 * S.card ≤ 100 * D.card := h.mul a.val a.property
    omega
  · intro b hb
    obtain ⟨x,_,rfl⟩ := mem_map.mp hb
    rw [ext.choose_spec]
    exact hout x

/-- Run the same matching backwards. -/
def inverse (M : Matching S l g) : Matching S l g⁻¹ where
  chart := M.chart.symm
  domain := M.domain.map M.chart.toEmbedding
  dense := by simpa only [card_map] using M.dense
  tracks := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hb
    simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply, ← mul_assoc,
      inv_mul_cancel, one_mul] using ((M.tracks x hx).symm.mulLeft g⁻¹)

private theorem inter_count (A B : Finset S) :
    A.card + B.card ≤ S.card + (A ∩ B).card := by
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add_right (by simpa only [Fintype.card_coe] using (A ∪ B).card_le_univ) _

/-- Compose right to left, keeping the successful inputs of `N` whose
outputs are successful inputs of `M`. -/
def comp (M : Matching S l g) (N : Matching S r k) : Matching S (l+r) (g*k) where
  chart := M.chart * N.chart
  domain := N.domain ∩ M.domain.map N.chart.symm.toEmbedding
  dense := by
    have hc := inter_count N.domain (M.domain.map N.chart.symm.toEmbedding)
    rw [card_map] at hc
    have := M.dense
    have := N.dense
    rw [Nat.add_mul]
    omega
  tracks := by
    intro b hb
    obtain ⟨hb,hc⟩ := mem_inter.mp hb
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hc
    have H := (N.tracks _ hb).mulLeft g
    simp only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] at H
    simpa only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply, Equiv.Perm.mul_apply,
      mul_assoc, Nat.add_comm r l] using H.trans (M.tracks y hy)

theorem domain_nonempty (M : Matching S l g) (hS : 0 < S.card) (hl : l < 100) :
    M.domain.Nonempty := by
  have := Nat.mul_lt_mul_of_pos_right hl hS
  have := M.dense
  apply card_pos.mp
  omega

theorem common_input (M : Matching S l g) (N : Matching S r k) (hS : 0 < S.card)
    (hlr : l+r < 100) : ∃ b, b ∈ M.domain ∧ b ∈ N.domain := by
  have hlt := Nat.mul_lt_mul_of_pos_right hlr hS
  rw [Nat.add_mul] at hlt
  have := inter_count M.domain N.domain
  have := M.dense
  have := N.dense
  have hp : 0 < (M.domain ∩ N.domain).card := by omega
  obtain ⟨b,hb⟩ := card_pos.mp hp
  exact ⟨b, mem_inter.mp hb⟩

end Matching

/-- Pairs represent the words in `S S⁻¹`; no uniqueness of this presentation is assumed. -/
abbrev WordPair (S : Finset (Perms m)) := ↥S × ↥S

def word (u : WordPair S) : Perms m := u.1.val * u.2.val⁻¹

/-- Two-letter words move at least 98 percent of the inputs within distance 2/100. -/
def wordMatching (hm : 0 < m) (h : IsFamily S) (u : WordPair S) : Matching S 2 (word u) :=
  (Matching.ofMem hm h u.1).comp (Matching.ofMem hm h u.2).inverse

/-- A single successful test `g b ≈ a` rounds `g` to `a b⁻¹`. -/
theorem Matching.exists_pair {g : Perms m} {l : ℕ} (M : Matching S l g) (hS : 0 < S.card)
    (hl : l < 100) : ∃ u : WordPair S, Near l g (word u) := by
  obtain ⟨b,hb⟩ := M.domain_nonempty hS hl
  refine ⟨(M.chart b, b), ?_⟩
  simpa only [word, mul_assoc, mul_inv_cancel, mul_one] using (M.tracks b hb).mulRight b.val⁻¹

/-- The gap lemma: on two-letter words, distance below 1/2 is already at
most 4/100. Test both charts on the same input and compare the outputs. -/
theorem IsFamily.near_of_lt_half (h : IsFamily S) (hm : 0 < m) {u v : WordPair S}
    (huv : 2 * pd (word u) (word v) < m) : Near 4 (word u) (word v) := by
  let M := wordMatching hm h u
  let N := wordMatching hm h v
  obtain ⟨b, hb, hb'⟩ := M.common_input N (h.card_pos hm) (by decide)
  have h₁ := M.tracks b hb
  have h₂ := N.tracks b hb'
  have h₅₀ : Near 50 (word u) (word v) := by unfold Near; omega
  have hd := h₁.symm.trans ((h₅₀.mulRight b.val).trans h₂)
  have he := h.eq_of_near hm (M.chart b).property (N.chart b).property hd (by decide)
  rw [he] at h₁
  exact (Near.mul_right_iff _).1 (h₁.trans h₂.symm)

end
end Detour713.PermRound
