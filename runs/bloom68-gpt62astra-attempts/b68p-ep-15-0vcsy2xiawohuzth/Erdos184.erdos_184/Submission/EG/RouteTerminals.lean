import Submission.EG.RouteCells

/-! Real endpoints and selected shadow ports, deduplicated within each path and cluster. -/

open SimpleGraph Finset
open scoped Classical
namespace Research184.Route

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {B T : Finset V} {q k t : ℕ}
    {C U : Fin q → Finset V} {F : Fin q → Fin q → Finset (V × V)}
    {P : Fin k → ClientPath (inside G B)}

namespace Macros
variable (M : Macros C P F)

noncomputable def terminals (i : Fin q) (p : Fin k) : Finset V :=
  ({(P p).s, (P p).t} ∩ C i) ∪
    ((univ.filter fun j => Cross C P i j p).image fun j => M.port i j p)

omit [Fintype V] in
theorem mem_terminals {i p v} : v ∈ M.terminals i p ↔
    ((v = (P p).s ∨ v = (P p).t) ∧ v ∈ C i) ∨ ∃ j, Cross C P i j p ∧ M.port i j p = v := by
  simp only [terminals, mem_union, mem_inter, mem_insert, mem_singleton, mem_image,
    mem_filter, mem_univ, true_and]

omit [Fintype V] in
theorem terminals_card (i p) : (M.terminals i p).card ≤ q + 2 := by
  have h₁ : ({(P p).s, (P p).t} ∩ C i).card ≤ 2 :=
    (card_le_card inter_subset_left).trans card_le_two
  have h₂ : (((univ.filter fun j => Cross C P i j p).image fun j => M.port i j p)).card ≤ q :=
    card_image_le.trans ((card_le_univ _).trans_eq (Fintype.card_fin q))
  exact (card_union_le ..).trans ((Nat.add_le_add h₁ h₂).trans_eq (Nat.add_comm 2 q))

theorem terminals_ports (hc : Clusters G T t q C) (hu : ∀ i, U i ⊆ C i)
    (hB : B ⊆ univ.biUnion (fun i => C i \ U i)) (hF : Shadow G C U B F t) (i p) :
    M.terminals i p ⊆ C i \ U i := by
  intro v hv
  rcases M.mem_terminals.mp hv with ⟨he, hi⟩ | ⟨j, h, rfl⟩
  · have hvB : v ∈ B := by
      rcases he with rfl | rfl
      · exact (ends_mem _).1
      · exact (ends_mem _).2
    exact mem_sdiff.mpr ⟨hi, fun h => bank_clean hc hu hB h hvB⟩
  · have hm := mem_sdiff.mp (M.ports hF h).1
    exact mem_sdiff.mpr ⟨hm.1, fun hu => hm.2 (mem_union_left _ hu)⟩

theorem terminals_client (hF : Shadow G C U B F t) {i p v} (hv : v ∈ M.terminals i p)
    (hb : v ∈ B) : v = (P p).s ∨ v = (P p).t := by
  rcases M.mem_terminals.mp hv with ⟨he, _⟩ | ⟨j, h, rfl⟩
  · exact he
  · exact ((mem_sdiff.mp (M.ports hF h).1).2 (mem_union_right _ hb)).elim

/-- Count paths using a terminal, rather than occurrences along their walks. -/
theorem terminals_load (hP : ClientSystem (inside G B) P) (hF : Shadow G C U B F t) (i v) :
    (univ.filter (fun p => v ∈ M.terminals i p)).card ≤ 20 + q*t^250 := by
  classical
  let E := univ.filter (fun p => (P p).s = v ∨ (P p).t = v)
  let S (j : Fin q) := univ.filter (fun p => Cross C P i j p ∧ M.port i j p = v)
  have hs : (univ.filter fun p => v ∈ M.terminals i p) ⊆ E ∪ univ.biUnion S := by
    intro p hp
    rcases M.mem_terminals.mp (mem_filter.mp hp).2 with ⟨h, _⟩ | ⟨j, hj⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h.imp Eq.symm Eq.symm⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨mem_univ _, hj⟩⟩)
  refine (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add (hP.2.1 v) ?_))
  simpa only [card_univ, Fintype.card_fin] using
    card_biUnion_le_card_mul univ S (t^250) (fun j _ => M.port_load hF i j v)

end Macros

set_option exponentiation.threshold 1120 in
theorem scale_bounds {n q t : ℕ} (ht : 20 ≤ t) (hn : n ≤ t^1001) (hq : q ≤ t^51) :
    20*n*(q+2)*(q+2) ≤ t^1120 ∧ (20+q*t^250)*(2*(q+2)) ≤ t^400 := by
  have ht₀ : 0 < t := by omega
  have mono {a b : ℕ} (h : a ≤ b) := Nat.pow_le_pow_right ht₀ h
  have h₂ : 2 ≤ t := by omega
  have h₅₁ : t ≤ t^51 := (pow_one t).symm.le.trans (mono (by decide : 1 ≤ 51))
  have hd : q+2 ≤ t^52 := calc
    _ ≤ 2*t^51 := by omega
    _ ≤ t*t^51 := Nat.mul_le_mul_right _ h₂
    _ = _ := (pow_succ' t 51).symm
  have hn' : 20*n ≤ t^1002 := (Nat.mul_le_mul ht hn).trans_eq (pow_succ' t 1001).symm
  have hq' : q*t^250 ≤ t^301 := (Nat.mul_le_mul_right _ hq).trans_eq (pow_add t 51 250).symm
  have h₃₀₁ : t ≤ t^301 := h₅₁.trans (mono (by decide))
  have hl : 20+q*t^250 ≤ t^302 := calc
    _ ≤ 2*t^301 := by omega
    _ ≤ t*t^301 := Nat.mul_le_mul_right _ h₂
    _ = _ := (pow_succ' t 301).symm
  have hd' : 2*(q+2) ≤ t^53 := (Nat.mul_le_mul h₂ hd).trans_eq (pow_succ' t 52).symm
  constructor
  · calc
      _ ≤ t^1002*t^52*t^52 := Nat.mul_le_mul (Nat.mul_le_mul hn' hd) hd
      _ = t^1106 := by rw [← pow_add, ← pow_add]
      _ ≤ _ := mono (by decide)
  · exact ((Nat.mul_le_mul hl hd').trans_eq (pow_add t 302 53).symm).trans (mono (by decide))

end Research184.Route
