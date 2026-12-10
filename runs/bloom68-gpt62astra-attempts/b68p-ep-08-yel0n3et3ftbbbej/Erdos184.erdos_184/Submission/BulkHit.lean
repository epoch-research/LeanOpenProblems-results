import Submission.Core

/-! Deterministic multihitting for the routing hub. Only integer arithmetic, greedy choices
and finite double counting. `multi_hit` has a form avoiding even a logarithm function. -/
namespace EG.Bulk
open Finset
variable {V I : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

/-- One point hits at least `F.card / A` constraints when every constraint has at least `t`
choices and `card V ≤ A*t`. -/
private theorem best_hit (F : Finset I) (S : I → Finset V) {A t : ℕ} (ht : 0 < t)
    (hn : Fintype.card V ≤ A*t) (hs : ∀ i ∈ F, t ≤ (S i).card) :
    ∃ v : V, F.card ≤ A * (F.filter fun i => v ∈ S i).card := by
  classical
  let d (v : V) := (F.filter fun i => v ∈ S i).card
  obtain ⟨v, _, hv⟩ := (univ : Finset V).exists_max_image d univ_nonempty
  have hdc : F.card * t ≤ (univ : Finset V).card * d v :=
    card_mul_le_card_mul (fun i x => x ∈ S i) (fun i hi => by
      simpa [bipartiteAbove, filter_mem_eq_inter] using hs i hi) (fun w hw => hv w hw)
  refine ⟨v, Nat.le_of_mul_le_mul_right (c := t) ?_ ht⟩
  calc
    F.card * t ≤ Fintype.card V * d v := by simpa using hdc
    _ ≤ (A*t) * d v := Nat.mul_le_mul_right _ hn
    _ = (A*d v) * t := by ring

/-- A phase of `A` greedy selections hits at least half of the constraints. -/
private theorem half_hit (F : Finset I) (S : I → Finset V) {A t : ℕ} (hA : 0 < A) (ht : 0 < t)
    (hn : Fintype.card V ≤ A*t) (hs : ∀ i ∈ F, t ≤ (S i).card) :
    ∃ W : Finset V, W.card ≤ A ∧ 2 * (F.filter fun i => Disjoint (S i) W).card ≤ F.card := by
  classical
  let miss (W : Finset V) := F.filter fun i => Disjoint (S i) W
  let m := F.card
  have build (j : ℕ) : ∃ W : Finset V, W.card ≤ j ∧ (2 * (miss W).card ≤ m ∨
      2*A*(miss W).card + j*m ≤ 2*A*m) := by
    induction j with
    | zero => exact ⟨∅, by simp, Or.inr (by simp [miss, m])⟩
    | succ j ih =>
      obtain ⟨W, hw, hd⟩ := ih
      by_cases good : 2 * (miss W).card ≤ m
      · exact ⟨W, by omega, Or.inl good⟩
      obtain ⟨v, hv⟩ := best_hit (miss W) S ht hn (fun i hi => hs i (mem_filter.mp hi).1)
      let d := ((miss W).filter fun i => v ∈ S i).card
      change (miss W).card ≤ A*d at hv
      have gain : m ≤ 2*A*d := by
        calc m ≤ 2 * (miss W).card := by omega
             _ ≤ 2 * (A*d) := Nat.mul_le_mul_left _ hv
             _ = _ := by ring
      have hmiss : miss (insert v W) = (miss W).filter fun i => v ∉ S i := by
        ext i
        simp only [miss, mem_filter, disjoint_insert_right]
        tauto
      have part : d + (miss (insert v W)).card = (miss W).card := by
        rw [hmiss]
        exact card_filter_add_card_filter_not _
      refine ⟨insert v W, (card_insert_le ..).trans (Nat.succ_le_succ hw), Or.inr ?_⟩
      have hp := hd.resolve_left good
      have hm := congrArg (fun x => 2*A*x) part
      nlinarith only [hp, hm, gain]
  obtain ⟨W, hw, hd⟩ := build A
  refine ⟨W, hw, hd.elim id fun h => Nat.le_of_mul_le_mul_left (c := A) ?_ hA⟩
  nlinarith only [h]

/-- `b` phases hit all the constraints when their number is strictly less than `2^b`. -/
private theorem single_hit (F : Finset I) (S : I → Finset V) {A t b : ℕ} (hA : 0 < A) (ht : 0 < t)
    (hn : Fintype.card V ≤ A*t) (hf : F.card < 2^b) (hs : ∀ i ∈ F, t ≤ (S i).card) :
    ∃ W : Finset V, W.card ≤ b*A ∧ ∀ i ∈ F, ¬ Disjoint (S i) W := by
  classical
  induction b generalizing F with
  | zero =>
    have he : F = ∅ := card_eq_zero.mp (by simpa using hf)
    subst F
    exact ⟨∅, by simp, by simp⟩
  | succ b ih =>
    obtain ⟨W, hw, hhalf⟩ := half_hit F S hA ht hn hs
    let F' := F.filter fun i => Disjoint (S i) W
    have hf' : F'.card < 2^b := by
      change 2 * F'.card ≤ F.card at hhalf
      rw [pow_succ] at hf
      omega
    obtain ⟨Z, hz, hh⟩ := ih F' hf' (fun i hi => hs i (mem_filter.mp hi).1)
    refine ⟨W ∪ Z, (card_union_le _ _).trans ?_, ?_⟩
    · rw [Nat.succ_mul]; omega
    · intro i hi hd
      have hW := hd.mono_right (subset_union_left (s₂ := Z))
      exact hh i (mem_filter.mpr ⟨hi, hW⟩) (hd.mono_right (subset_union_right (s₁ := W)))

/-- A finite integer version of the `K`-hit hub lemma. Take `t ≃ min |S_i| / 2`,
`A = ceil(|V|/t)` and `b = floor(log₂ |F|)+1`. Repeatedly hit only the still deficient
constraints using vertices *not already counted* for those constraints. -/
theorem multi_hit (F : Finset I) (S : I → Finset V) {A t b K : ℕ} (hA : 0 < A) (ht : 0 < t)
    (hn : Fintype.card V ≤ A*t) (hf : F.card < 2^b) (hs : ∀ i ∈ F, K+t ≤ (S i).card) :
    ∃ U : Finset V, U.card ≤ K*(b*A) ∧ ∀ i ∈ F, K ≤ ((S i) ∩ U).card := by
  classical
  induction K with
  | zero => exact ⟨∅, by simp, fun _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨W, hw, hW⟩ := ih (fun i hi => by have := hs i hi; omega)
    let J := F.filter fun i => ((S i) ∩ W).card < k+1
    have hj : J.card < 2^b := (card_filter_le ..).trans_lt hf
    have hjS (i : I) (hi : i ∈ J) : t ≤ (S i \ W).card := by
      obtain ⟨hi, hsmall⟩ := mem_filter.mp hi
      have hsize := hs i hi
      have hpart := card_sdiff_add_card_inter (S i) W
      omega
    obtain ⟨Z, hz, hZ⟩ := single_hit J (fun i => S i \ W) hA ht hn hj hjS
    refine ⟨W ∪ Z, (card_union_le _ _).trans ?_, ?_⟩
    · rw [Nat.succ_mul]; omega
    · intro i hi
      by_cases enough : k+1 ≤ ((S i) ∩ W).card
      · exact enough.trans (card_le_card (inter_subset_inter_left subset_union_left))
      obtain ⟨v, hv, hvZ⟩ := not_disjoint_iff.mp (hZ i (mem_filter.mpr ⟨hi, Nat.lt_of_not_ge enough⟩))
      obtain ⟨hvS, hnot⟩ := mem_sdiff.mp hv
      have hsub : insert v ((S i) ∩ W) ⊆ (S i) ∩ (W ∪ Z) := by
        apply insert_subset
        · exact mem_inter.mpr ⟨hvS, mem_union_right _ hvZ⟩
        · exact inter_subset_inter_left subset_union_left
      have hle := card_le_card hsub
      rw [card_insert_of_notMem (fun h => hnot (mem_inter.mp h).2)] at hle
      exact (Nat.succ_le_succ (hW i hi)).trans hle


omit [Fintype V] [Nonempty V] in
/-- Ground-finset version, so unused ambient vertices do not contribute to the cost. -/
theorem multi_hit_on (W : Finset V) (hw : W.Nonempty) (F : Finset I) (S : I → Finset V)
    {A t b K : ℕ} (hA : 0 < A) (ht : 0 < t) (hn : W.card ≤ A*t) (hf : F.card < 2^b)
    (hs : ∀ i ∈ F, K+t ≤ (S i).card) (hsub : ∀ i ∈ F, S i ⊆ W) :
    ∃ U ⊆ W, U.card ≤ K*(b*A) ∧ ∀ i ∈ F, K ≤ ((S i) ∩ U).card := by
  classical
  have : Nonempty (↥W) := Finset.Nonempty.to_subtype hw
  let S' (i : I) := (S i).subtype (· ∈ W)
  obtain ⟨Z, hz, hh⟩ := multi_hit (V := ↥W) F S' hA ht (by simpa using hn) hf (by
    intro i hi
    simpa [S', card_subtype, filter_eq_self.mpr (hsub i hi)] using hs i hi)
  refine ⟨Z.image Subtype.val, ?_, (card_image_le.trans hz), ?_⟩
  · rintro v hv
    obtain ⟨w, _, rfl⟩ := mem_image.mp hv
    exact w.2
  · intro i hi
    refine (hh i hi).trans (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn)
    intro v hv
    obtain ⟨h1,h2⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨by simpa [S'] using h1, mem_image_of_mem _ h2⟩

end EG.Bulk
