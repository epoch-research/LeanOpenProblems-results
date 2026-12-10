import Submission.PrepCore
import Submission.SemiSchema

/-! # Counting weak edges across the active labels

Forget the order of each edge only after applying the per-pair bounds. For an incidence
at `v`, orient the edge with `v` first, so only the other label has to be summed over.
-/

namespace EG184
open Finset SimpleGraph Erdos184.Semi

variable {V : Type*}

-- Use the same filter decisions as `WeakPair.weak` and `FiberBound`, independently
-- of the caller's equality instance for the final unordered edge set.
open scoped Classical in
private noncomputable def weakCell (G : SimpleGraph V) (B : Finset V) (tag : V → Finset V)
    (a b : Finset V) : Finset (V × V) :=
  across G (B.filter (fun v => tag v = a)) (B.filter (fun v => tag v = b))

open scoped Classical in
private noncomputable def firstAt (E : Finset (V × V)) (v : V) : Finset (V × V) :=
  E.filter (fun e => e.1 = v)

/-- Bounds for any set of weak edges. `decTag` is inferred from `ht`, so this also
accepts `Prepared.tags`, which has already chosen its own equality on labels. -/
theorem weakPair_bounds [DecidableEq V] (G : SimpleGraph V) (B : Finset V) (tag : V → Finset V)
    (r : ℕ) {decTag : DecidableEq (Finset V)} (ht : (@image V (Finset V) decTag tag B).card ≤ r^3)
    (hw : WeakPair G B tag r) (S : Finset (Sym2 V))
    (hS : ∀ u v, s(u,v) ∈ S → u ∈ B ∧ v ∈ B ∧ G.Adj u v ∧ tag u ≠ tag v) :
    S.card ≤ r^1132 ∧ ∀ v : V, (S.filter (fun e => v ∈ e)).card ≤ r^406 := by
  let T := @image V (Finset V) decTag tag B
  let C := weakCell G B tag
  let forget (e : V × V) := s(e.1, e.2)
  have active {u : V} (hu : u ∈ B) : tag u ∈ T := mem_image_of_mem tag hu
  have ordered {u v : V} (hu : u ∈ B) (hv : v ∈ B) (ha : G.Adj u v) :
      (u,v) ∈ C (tag u) (tag v) := by
    simp [C, weakCell, hu, hv, ha]
  constructor
  · let F (i : Finset V × Finset V) := (C i.1 i.2).image forget
    have hsub : S ⊆ T.offDiag.biUnion F := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨hu, hv, ha, hd⟩ := hS u v he
        exact mem_biUnion.mpr ⟨(tag u, tag v), mem_offDiag.mpr ⟨active hu, active hv, hd⟩,
          mem_image.mpr ⟨(u,v), ordered hu hv ha, rfl⟩⟩
    have hsize (i) (hi : i ∈ T.offDiag) : (F i).card ≤ r^1126 :=
      card_image_le.trans (hw.weak (mem_offDiag.mp hi).2.2).1
    have hpairs : T.offDiag.card ≤ r^3 * r^3 := by
      rw [offDiag_card]
      exact (Nat.sub_le ..).trans (Nat.mul_le_mul ht ht)
    calc
      S.card ≤ (T.offDiag.biUnion F).card := card_le_card hsub
      _ ≤ T.offDiag.card * r^1126 := card_biUnion_le_card_mul _ _ _ hsize
      _ ≤ (r^3 * r^3) * r^1126 := Nat.mul_le_mul_right _ hpairs
      _ = r^1132 := by rw [← pow_add, ← pow_add]
  · intro v
    let F (b : Finset V) := (firstAt (C (tag v) b) v).image forget
    have hsub : S.filter (fun e => v ∈ e) ⊆ (T.erase (tag v)).biUnion F := by
      intro e he
      obtain ⟨he, hve⟩ := mem_filter.mp he
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
      obtain ⟨hv, hB, ha, hd⟩ := hS v w he
      refine mem_biUnion.mpr ⟨tag w, mem_erase.mpr ⟨hd.symm, active hB⟩,
        mem_image.mpr ⟨(v,w), ?_, rfl⟩⟩
      simpa only [firstAt, mem_filter, and_true] using ordered hv hB ha
    have hsize (b) (hb : b ∈ T.erase (tag v)) : (F b).card ≤ r^403 :=
      card_image_le.trans ((hw.weak (mem_erase.mp hb).1.symm).2.1 v)
    calc
      _ ≤ ((T.erase (tag v)).biUnion F).card := card_le_card hsub
      _ ≤ (T.erase (tag v)).card * r^403 := card_biUnion_le_card_mul _ _ _ hsize
      _ ≤ r^3 * r^403 := Nat.mul_le_mul_right _ (card_erase_le.trans ht)
      _ = r^406 := by rw [← pow_add]

open scoped Classical in
/-- The nonmonochromatic part of the graph inside `B` fits both preprocessing budgets. -/
theorem weakPair_global [Fintype V] [DecidableEq V] (G : SimpleGraph V) (B : Finset V)
    (tag : V → Finset V) (r : ℕ) (hr : 10000 ≤ r) (ht : (B.image tag).card ≤ r^3)
    (hw : WeakPair G B tag r) :
    let S := insideEdges G.edgeFinset B
    let W := S \ monoEdges S tag
    W.card ≤ r^1140 ∧ ∀ v : V, (W.filter (fun e => v ∈ e)).card ≤ r^410 := by
  intro S W
  have hW (u v : V) (he : s(u,v) ∈ W) : u ∈ B ∧ v ∈ B ∧ G.Adj u v ∧ tag u ≠ tag v := by
    obtain ⟨hin, hnot⟩ := mem_sdiff.mp he
    obtain ⟨ha, hu, hv⟩ := mem_insideEdges.mp hin
    exact ⟨hu, hv, (G.mem_edgeSet).mp (mem_edgeFinset.mp ha),
      fun h => hnot (mem_monoEdges.mpr ⟨hin, h⟩)⟩
  obtain ⟨hcard, hinc⟩ := weakPair_bounds G B tag r ht hw W hW
  have hrpos : 0 < r := by omega
  have mono {i j : ℕ} (h : i ≤ j) : r^i ≤ r^j := Nat.pow_le_pow_right hrpos h
  exact ⟨hcard.trans (mono (by decide)), fun v => (hinc v).trans (mono (by decide))⟩

/-- Read `Prepared.tags` using the caller's equality on vertices, for example when
forming the finite label type or calling `weakPair_global`. -/
theorem prepared_card_tags [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A : Finset V}
    {r : ℕ} (P : Prepared G A r) : (P.B.image P.tag).card ≤ r^3 := by
  convert! P.tags using 2
  ext a
  simp only [mem_image]

end EG184
