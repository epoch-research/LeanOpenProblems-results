import Submission.EG.Rows

/-! Reserve ports witnessing label pairs with a heavy pair of chunks. -/

namespace EG
namespace Ports

/-- Inject `S` into a `k` by `b` array. Intersect each row with each label
class: this covers the class with `k` chunks of size at most `b`. -/
private theorem chunks {S : Finset ℕ} {k b : ℕ} (f : ℕ → ℕ) (hs : S.card ≤ k * b) :
    ∃ C : ℕ → Fin k → Finset ℕ,
      (∀ i t, C i t ⊆ S ∧ (C i t).card ≤ b) ∧
      ∀ x ∈ S, ∃ t, x ∈ C (f x) t := by
  obtain ⟨g⟩ : Nonempty (S ↪ Fin k × Fin b) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hs)
  let B (i : ℕ) (t : Fin k) := S.attach.filter fun x => (g x).1 = t ∧ f x = i
  let C (i : ℕ) (t : Fin k) := (B i t).image Subtype.val
  refine ⟨C, ?_, ?_⟩
  · intro i t
    refine ⟨?_, Finset.card_image_le.trans ?_⟩
    · intro x hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
      exact v.property
    · calc
        (B i t).card ≤ (Finset.univ : Finset (Fin b)).card := by
          refine Finset.card_le_card_of_injOn (fun x : S => (g x).2)
            (fun _ _ => Finset.mem_univ _) ?_
          intro x hx y hy hxy
          exact g.injective (Prod.ext ((Finset.mem_filter.mp hx).2.1.trans
            (Finset.mem_filter.mp hy).2.1.symm) hxy)
        _ = b := by simp
  · intro x hx
    let v : S := ⟨x, hx⟩
    exact ⟨(g v).1, Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨S.mem_attach v, rfl, rfl⟩, rfl⟩⟩

private theorem between_inside_mono {T R : Finset ℕ} (h : T ⊆ R) (f : ℕ → ℕ)
    (p : Edge) (E : Edges) :
    between f p.1 p.2 (inside T E) ⊆ between f p.1 p.2 (inside R E) := by
  intro e he
  obtain ⟨hin, hp⟩ := Finset.mem_filter.mp he
  obtain ⟨he, hx, hy⟩ := Finset.mem_filter.mp hin
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he, h hx, h hy⟩, hp⟩

/-- For each pair of distinct labels with a heavy box, reserve a single such
box. All heavy boxes then have reachable labels, not just the chosen ones. -/
private theorem reserve {ι : Type*} {S : Finset ℕ} (P : Finset Edge) (E : Edges) (f : ℕ → ℕ)
    (box : Edge → ι → Finset ℕ) (M : ℕ) {s : ℕ}
    (hbox : ∀ p t, box p t ⊆ S ∧ (box p t).card ≤ s) :
    ∃ R ⊆ S, R.card ≤ P.card * s ∧ ∀ p ∈ P, ∀ t,
      M ≤ (between f p.1 p.2 (inside (box p t) E)).card → (coarse M f R E).Reachable p.1 p.2 := by
  classical
  let Heavy (p : Edge) := ∃ t, p.1 ≠ p.2 ∧ M ≤ (between f p.1 p.2 (inside (box p t) E)).card
  let pick (p : Edge) := if h : Heavy p then box p h.choose else ∅
  have hpick (p : Edge) : pick p ⊆ S ∧ (pick p).card ≤ s := by
    by_cases h : Heavy p
    · simpa only [pick, dif_pos h] using hbox p h.choose
    · simp [pick, h]
  refine ⟨P.biUnion pick, Finset.biUnion_subset.mpr fun p _ => (hpick p).1,
    Finset.card_biUnion_le_card_mul P pick s (fun p _ => (hpick p).2), ?_⟩
  intro p hp t ht
  by_cases heq : p.1 = p.2
  · rw [heq]
  have h : Heavy p := ⟨t, heq, ht⟩
  have hin : box p h.choose ⊆ P.biUnion pick := by
    simpa only [pick, dif_pos h] using Finset.subset_biUnion_of_mem pick hp
  exact SimpleGraph.Adj.reachable (G := coarse M f (P.biUnion pick) E)
    ⟨heq, h.choose_spec.2.trans (Finset.card_le_card (between_inside_mono hin f p E))⟩

open scoped Classical in
/-- A box is the union of two chunks, one for each end label. Nonreachable
edges are covered by light boxes indexed by two labels and two chunk indices. -/
private theorem bounded {k b L M : ℕ} {S : Finset ℕ} {E : Edges} {f : ℕ → ℕ}
    (hs : S.card ≤ k * b) (hf : ∀ x ∈ S, f x < L) :
    ∃ R ⊆ S, R.card ≤ (L * L) * (b + b) ∧
      ((inside S E).filter (fun e => ¬(coarse M f R E).Reachable (f e.1) (f e.2))).card ≤
        ((L * L) * (k * k)) * M := by
  obtain ⟨C, hC, hcover⟩ := chunks f hs
  let P := Finset.range L ×ˢ Finset.range L
  let box (p : Edge) (t : Fin k × Fin k) := C p.1 t.1 ∪ C p.2 t.2
  have hbox (p : Edge) (t : Fin k × Fin k) : box p t ⊆ S ∧ (box p t).card ≤ b + b :=
    ⟨Finset.union_subset (hC _ _).1 (hC _ _).1,
      (Finset.card_union_le _ _).trans (Nat.add_le_add (hC _ _).2 (hC _ _).2)⟩
  obtain ⟨R, hRS, hcard, hreach⟩ := reserve P E f box M hbox
  let I := P ×ˢ (Finset.univ : Finset (Fin k × Fin k))
  let bad := I.filter fun z => ¬(coarse M f R E).Reachable z.1.1 z.1.2
  let cell (z : Edge × (Fin k × Fin k)) := between f z.1.1 z.1.2 (inside (box z.1 z.2) E)
  have hlight (z) (hz : z ∈ bad) : (cell z).card ≤ M := by
    obtain ⟨hi, hn⟩ := Finset.mem_filter.mp hz
    exact (lt_of_not_ge fun hm => hn (hreach z.1 (Finset.mem_product.mp hi).1 z.2 hm)).le
  have hsub : ((inside S E).filter (fun e => ¬(coarse M f R E).Reachable (f e.1) (f e.2))) ⊆
      bad.biUnion cell := by
    intro e he
    obtain ⟨hin, hn⟩ := Finset.mem_filter.mp he
    obtain ⟨hE, hx, hy⟩ := Finset.mem_filter.mp hin
    obtain ⟨u, hu⟩ := hcover e.1 hx
    obtain ⟨v, hv⟩ := hcover e.2 hy
    let p : Edge := (f e.1, f e.2)
    refine Finset.mem_biUnion.mpr ⟨(p, (u, v)), Finset.mem_filter.mpr ⟨?_, hn⟩, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hf _ hx),
        Finset.mem_range.mpr (hf _ hy)⟩, Finset.mem_univ _⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hE, Finset.mem_union_left _ hu,
        Finset.mem_union_right _ hv⟩, rfl⟩
  refine ⟨R, hRS, by simpa [P] using hcard, ?_⟩
  calc
    _ ≤ (bad.biUnion cell).card := Finset.card_le_card hsub
    _ ≤ bad.card * M := Finset.card_biUnion_le_card_mul bad cell M hlight
    _ ≤ I.card * M := Nat.mul_le_mul_right _ (Finset.card_filter_le ..)
    _ = _ := by simp [I, P]

end Ports

open scoped Classical in
set_option linter.unusedVariables false in -- The edge cover does not need the ambient orientation.
/-- Choose a small set of reserved vertices; few edges of `S` have endpoints
in different connected components of the resulting coarse graph. -/
theorem choose_ports {q : ℕ} (hq : 2 ^ 10000 ≤ q) {W S : Finset ℕ} {E : Edges} {f : ℕ → ℕ}
    (hW : W.card ≤ q ^ 10001) (hS : S ⊆ W) (ho : On W E) (hf : ∀ x ∈ S, f x < q ^ 100) :
    ∃ R : Finset ℕ, R ⊆ S ∧ R.card ≤ q ^ 7800 ∧
      ((inside S E).filter (fun e => ¬(coarse (q ^ 10300) f R E).Reachable (f e.1) (f e.2))).card ≤
        q ^ 15700 := by
  have hq₂ : 2 ≤ q :=
    (le_self_pow₀ (by decide : 1 ≤ (2 : ℕ)) (by decide : (10000 : ℕ) ≠ 0)).trans hq
  have hq₁ : 1 ≤ q := (by decide : 1 ≤ 2).trans hq₂
  have hs : S.card ≤ q ^ 2502 * q ^ 7500 := by
    rw [← pow_add]
    exact (Finset.card_le_card hS).trans (hW.trans (pow_le_pow_right' hq₁ (by decide)))
  obtain ⟨R, hRS, hcard, hfar⟩ := Ports.bounded (E := E) (M := q ^ 10300) hs hf
  refine ⟨R, hRS, hcard.trans ?_, hfar.trans ?_⟩
  · calc
      _ = (q ^ 100 * q ^ 100) * (2 * q ^ 7500) := by rw [two_mul]
      _ ≤ (q ^ 100 * q ^ 100) * (q * q ^ 7500) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq₂)
      _ = q ^ 7701 := by rw [← pow_succ' q 7500, ← pow_add, ← pow_add]
      _ ≤ q ^ 7800 := pow_le_pow_right' hq₁ (by decide)
  · calc
      _ = q ^ 15504 := by simp only [← pow_add]
      _ ≤ q ^ 15700 := pow_le_pow_right' hq₁ (by decide)

end EG
