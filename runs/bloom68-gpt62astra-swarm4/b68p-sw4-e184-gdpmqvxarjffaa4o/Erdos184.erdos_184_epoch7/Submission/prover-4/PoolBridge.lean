import Submission.PoolDefs

/-!
# From oriented pools to unordered edges

For a fixed label pair the first and second coordinates live in disjoint label
classes. Thus forgetting the orientation costs neither edges nor balance, even
when restricted to a sampled subfamily. The raw filter lemmas allow the caller
to use its own decision procedures; no ambient finiteness assumption is needed.
-/

namespace EG.Pools
open Finset

universe u v
variable {V : Type u} {K : Type v}

section Filters

open scoped Classical in
/-- Edges with at least one endpoint in `S`. -/
noncomputable def touch (S : Finset V) (E : Finset (Sym2 V)) : Finset (Sym2 V) :=
  E.filter fun e ↦ ∃ x ∈ S, x ∈ e

open scoped Classical in
/-- Edges whose endpoints both belong to `R`. -/
noncomputable def both (R : Finset V) (E : Finset (Sym2 V)) : Finset (Sym2 V) :=
  E.filter fun e ↦ ∀ x ∈ e, x ∈ R

open scoped Classical in
/-- Ordered version of `touch`, as used by the sampler. -/
noncomputable def ordTouch (S : Finset V) (P : Finset (V × V)) : Finset (V × V) :=
  P.filter fun p ↦ p.1 ∈ S ∨ p.2 ∈ S

open scoped Classical in
/-- Ordered version of `both`, as used by the sampler. -/
noncomputable def ordBoth (R : Finset V) (P : Finset (V × V)) : Finset (V × V) :=
  P.filter fun p ↦ p.1 ∈ R ∧ p.2 ∈ R

@[simp] theorem mem_touch {S : Finset V} {E : Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ touch S E ↔ e ∈ E ∧ ∃ x ∈ S, x ∈ e := by simp only [touch, mem_filter]

@[simp] theorem mem_both {R : Finset V} {E : Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ both R E ↔ e ∈ E ∧ ∀ x ∈ e, x ∈ R := by simp only [both, mem_filter]

@[simp] theorem mem_ordTouch {S : Finset V} {P : Finset (V × V)} {p : V × V} :
    p ∈ ordTouch S P ↔ p ∈ P ∧ (p.1 ∈ S ∨ p.2 ∈ S) := by simp only [ordTouch, mem_filter]

@[simp] theorem mem_ordBoth {R : Finset V} {P : Finset (V × V)} {p : V × V} :
    p ∈ ordBoth R P ↔ p ∈ P ∧ p.1 ∈ R ∧ p.2 ∈ R := by simp only [ordBoth, mem_filter]

theorem touch_subset (S : Finset V) (E : Finset (Sym2 V)) : touch S E ⊆ E :=
  fun _ h ↦ (mem_touch.mp h).1
theorem both_subset (R : Finset V) (E : Finset (Sym2 V)) : both R E ⊆ E :=
  fun _ h ↦ (mem_both.mp h).1
theorem ordTouch_subset (S : Finset V) (P : Finset (V × V)) : ordTouch S P ⊆ P :=
  fun _ h ↦ (mem_ordTouch.mp h).1
theorem ordBoth_subset (R : Finset V) (P : Finset (V × V)) : ordBoth R P ⊆ P :=
  fun _ h ↦ (mem_ordBoth.mp h).1

theorem touch_eq_filter (S : Finset V) (E : Finset (Sym2 V))
    [DecidablePred (fun e : Sym2 V ↦ ∃ x ∈ S, x ∈ e)] :
    touch S E = E.filter (fun e ↦ ∃ x ∈ S, x ∈ e) := by ext; simp

theorem both_eq_filter (R : Finset V) (E : Finset (Sym2 V))
    [DecidablePred (fun e : Sym2 V ↦ ∀ x ∈ e, x ∈ R)] :
    both R E = E.filter (fun e ↦ ∀ x ∈ e, x ∈ R) := by ext; simp

theorem ordTouch_eq_filter (S : Finset V) (P : Finset (V × V))
    [DecidablePred (fun p : V × V ↦ p.1 ∈ S ∨ p.2 ∈ S)] :
    ordTouch S P = P.filter (fun p ↦ p.1 ∈ S ∨ p.2 ∈ S) := by ext; simp

theorem ordBoth_eq_filter (R : Finset V) (P : Finset (V × V))
    [DecidablePred (fun p : V × V ↦ p.1 ∈ R ∧ p.2 ∈ R)] :
    ordBoth R P = P.filter (fun p ↦ p.1 ∈ R ∧ p.2 ∈ R) := by ext; simp

theorem mem_undir {P : Finset (V × V)} {e : Sym2 V} :
    e ∈ undir P ↔ ∃ p ∈ P, s(p.1, p.2) = e := by simp only [undir, mem_image]

@[simp] theorem undir_empty : undir (∅ : Finset (V × V)) = ∅ := by simp [undir]

/-- Pull any predicate on unordered edges back to pairs, even if the image is not injective. -/
theorem filter_undir (P : Finset (V × V)) (q : Sym2 V → Prop) [DecidablePred q] :
    (undir P).filter q = undir (P.filter fun p ↦ q s(p.1, p.2)) := by simp only [undir, filter_image]

theorem undir_ordTouch (S : Finset V) (P : Finset (V × V)) :
    undir (ordTouch S P) = touch S (undir P) := by
  classical
  rw [touch, filter_undir]
  apply congrArg undir
  apply filter_congr
  intro p _
  simp [and_or_left, exists_or]

theorem undir_ordBoth (R : Finset V) (P : Finset (V × V)) :
    undir (ordBoth R P) = both R (undir P) := by
  classical
  rw [both, filter_undir]
  apply congrArg undir
  exact filter_congr fun _ _ ↦ Sym2.forall_mem_pair.symm

end Filters

theorem mem_pairTypes_iff_out {L : Finset K} {t : Sym2 K} :
    t ∈ pairTypes L ↔ (t.out.1 ∈ L ∧ t.out.2 ∈ L) ∧ t.out.1 ≠ t.out.2 := by
  simpa only [show s(t.out.1, t.out.2) = t from t.out_eq] using
    mem_pairTypes_mk t.out.1 t.out.2 L

/-- Count candidate types without any finiteness hypothesis on the label space. -/
theorem card_pairTypes_le (L : Finset K) : (pairTypes L).card ≤ L.card ^ 2 := by
  classical
  calc
    _ ≤ L.sym2.card := card_filter_le _ _
    _ ≤ (L ×ˢ L).card := by rw [sym2_eq_image]; exact card_image_le
    _ = _ := by rw [card_product, pow_two]

namespace Data

variable {G : SimpleGraph V} {lab : V → K} {L : Finset K} {k Z : ℕ} (d : Data G lab L k Z)

theorem ord_eq_empty_of_notMem {t : Sym2 K} (ht : t ∉ pairTypes L) : d.ord t = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun p hp ↦ ht (d.oriented t p hp).1

theorem ord_labels_mem {t : Sym2 K} {p : V × V} (hp : p ∈ d.ord t) :
    lab p.1 ∈ L ∧ lab p.2 ∈ L := by
  obtain ⟨ht, _, h₁, h₂⟩ := d.oriented t p hp
  rw [h₁, h₂]
  exact (mem_pairTypes_iff_out.mp ht).1

/-- The two *whole sides* of a pool are apart, not just the ends of each edge. -/
theorem ord_apart (t : Sym2 K) : ∀ p ∈ d.ord t, ∀ q ∈ d.ord t, p.1 ≠ q.2 := by
  intro p hp q hq heq
  obtain ⟨ht, _, h₁, _⟩ := d.oriented t p hp
  have h₂ := (d.oriented t q hq).2.2.2
  exact (mem_pairTypes_iff_out.mp ht).2 (h₁.symm.trans ((congrArg lab heq).trans h₂))

/-- In particular both ends are usable by the sampler with `hlow := s.mem_low_iff`. -/
theorem ord_not_low {low : Finset V} (hlow : ∀ x, x ∈ low ↔ lab x ∉ L) (t : Sym2 K) :
    ∀ p ∈ d.ord t, p.1 ∉ low ∧ p.2 ∉ low := by
  intro p hp
  obtain ⟨h₁, h₂⟩ := d.ord_labels_mem hp
  exact ⟨fun h ↦ (hlow _).mp h h₁, fun h ↦ (hlow _).mp h h₂⟩

/-- The canonical orientation eliminates the swapped case of equality in `Sym2 V`. -/
theorem ord_injOn (t : Sym2 K) : Set.InjOn (fun p : V × V ↦ s(p.1, p.2)) (d.ord t) := by
  intro p hp q hq he
  rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
  · exact Prod.ext h₁ h₂
  · exact (d.ord_apart t p hp q hq h₁).elim

theorem ord_injOn_of_subset {t : Sym2 K} {P : Finset (V × V)} (hP : P ⊆ d.ord t) :
    Set.InjOn (fun p : V × V ↦ s(p.1, p.2)) P := (d.ord_injOn t).mono hP

theorem card_undir_of_subset {t : Sym2 K} {P : Finset (V × V)} (hP : P ⊆ d.ord t) :
    (undir P).card = P.card := by
  classical exact card_image_of_injOn (d.ord_injOn_of_subset hP)

@[simp] theorem card_undir_ord (t : Sym2 K) : (undir (d.ord t)).card = (d.ord t).card :=
  d.card_undir_of_subset (Subset.refl _)

theorem card_filter_undir_of_subset {t : Sym2 K} {P : Finset (V × V)} (hP : P ⊆ d.ord t)
    (q : Sym2 V → Prop) [DecidablePred q] :
    ((undir P).filter q).card = (P.filter fun p ↦ q s(p.1, p.2)).card := by
  rw [filter_undir]
  exact d.card_undir_of_subset ((filter_subset ..).trans hP)

/-- Rewrite the selected mass directly to the literal sampled filter. -/
theorem card_touch_undir_ord (S : Finset V) (t : Sym2 K)
    [DecidablePred (fun p : V × V ↦ p.1 ∈ S ∨ p.2 ∈ S)] :
    (touch S (undir (d.ord t))).card = ((d.ord t).filter fun p ↦ p.1 ∈ S ∨ p.2 ∈ S).card := by
  rw [← undir_ordTouch, d.card_undir_of_subset (ordTouch_subset ..), ordTouch_eq_filter]

/-- Rewrite the reservoir mass directly to the literal sampled filter. -/
theorem card_both_undir_ord (R : Finset V) (t : Sym2 K)
    [DecidablePred (fun p : V × V ↦ p.1 ∈ R ∧ p.2 ∈ R)] :
    (both R (undir (d.ord t))).card = ((d.ord t).filter fun p ↦ p.1 ∈ R ∧ p.2 ∈ R).card := by
  rw [← undir_ordBoth, d.card_undir_of_subset (ordBoth_subset ..), ordBoth_eq_filter]

/-- Class-independent projections of the oriented balance fields. -/
theorem bal_fst_filter (t : Sym2 K) (x : V) [DecidablePred (fun p : V × V ↦ p.1 = x)] :
    ((d.ord t).filter (fun p ↦ p.1 = x)).card * k ≤ (d.ord t).card := by
  have h := d.bal_fst t x
  rwa [filter_congr_decidable _ _ _] at h

theorem bal_snd_filter (t : Sym2 K) (x : V) [DecidablePred (fun p : V × V ↦ p.2 = x)] :
    ((d.ord t).filter (fun p ↦ p.2 = x)).card * k ≤ (d.ord t).card := by
  have h := d.bal_snd t x
  rwa [filter_congr_decidable _ _ _] at h

/-- No factor of two: all incidences of `x` use the same coordinate. -/
theorem bal_undir (t : Sym2 K) (x : V) [DecidablePred (fun e : Sym2 V ↦ x ∈ e)] :
    ((undir (d.ord t)).filter (fun e ↦ x ∈ e)).card * k ≤ (undir (d.ord t)).card := by
  classical
  rw [d.card_filter_undir_of_subset (Subset.refl _) _, d.card_undir_ord]
  by_cases h : ∃ p ∈ d.ord t, p.1 = x
  · obtain ⟨p, hp, hpx⟩ := h
    refine le_trans (Nat.mul_le_mul_right k (card_le_card ?_)) (d.bal_fst t x)
    intro q hq
    obtain ⟨hq, hx⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hq, ((Sym2.mem_iff.mp hx).resolve_right
      (fun h₂ ↦ d.ord_apart t p hp q hq (hpx.trans h₂))).symm⟩
  · refine le_trans (Nat.mul_le_mul_right k (card_le_card ?_)) (d.bal_snd t x)
    intro q hq
    obtain ⟨hq, hx⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hq, ((Sym2.mem_iff.mp hx).resolve_left
      (fun h₁ ↦ h ⟨q, hq, h₁.symm⟩)).symm⟩

/-- An unordered ordinary edge remembers exactly which pool it came from. -/
theorem type_of_mem_undir {t : Sym2 K} {e : Sym2 V} (he : e ∈ undir (d.ord t)) :
    Sym2.map lab e = t := by
  obtain ⟨p, hp, rfl⟩ := mem_undir.mp he
  obtain ⟨_, _, h₁, h₂⟩ := d.oriented t p hp
  rw [Sym2.map_mk, h₁, h₂]
  exact t.out_eq

theorem pairType_of_mem_undir {t : Sym2 K} {e : Sym2 V} (he : e ∈ undir (d.ord t)) :
    t ∈ pairTypes L := by
  obtain ⟨p, hp, _⟩ := mem_undir.mp he
  exact (d.oriented t p hp).1

theorem label_mem_of_mem_undir {t : Sym2 K} {e : Sym2 V} {x : V} (he : e ∈ undir (d.ord t))
    (hx : x ∈ e) : lab x ∈ L := by
  obtain ⟨p, hp, rfl⟩ := mem_undir.mp he
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact (d.ord_labels_mem hp).1
  · exact (d.ord_labels_mem hp).2

theorem undir_subset_edgeSet (t : Sym2 K) : (undir (d.ord t) : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := mem_undir.mp he
  exact (d.oriented t p hp).2.1

theorem undir_disjoint {t u : Sym2 K} (htu : t ≠ u) : Disjoint (undir (d.ord t)) (undir (d.ord u)) :=
  disjoint_left.mpr fun _ ht hu ↦ htu ((d.type_of_mem_undir ht).symm.trans (d.type_of_mem_undir hu))

theorem touch_low_undir_eq_empty {low : Finset V} (hlow : ∀ x, x ∈ low ↔ lab x ∉ L) (t : Sym2 K) :
    touch low (undir (d.ord t)) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨he, x, hlowx, hx⟩ := mem_touch.mp he
  exact (hlow _).mp hlowx (d.label_mem_of_mem_undir he hx)

/-- An arbitrary unordered cross edge is either ordinary in its canonical pool, or trimmed. -/
theorem cover_of_mem_edgeSet {e : Sym2 V} (he : e ∈ G.edgeSet)
    (ht : Sym2.map lab e ∈ pairTypes L) :
    e ∈ undir (d.ord (Sym2.map lab e)) ∨ ∃ Q ∈ L, e ∈ d.star Q := by
  obtain ⟨x, y⟩ := e
  obtain ⟨⟨hx, hy⟩, hne⟩ := (mem_pairTypes_mk _ _ _).mp ht
  exact d.cover he hx hy hne

/-- The exact fiber description. Type alone is not sufficient: star edges have been removed. -/
theorem mem_undir_ord_iff {t : Sym2 K} {e : Sym2 V} :
    e ∈ undir (d.ord t) ↔ e ∈ G.edgeSet ∧ Sym2.map lab e = t ∧ t ∈ pairTypes L ∧
      ∀ Q ∈ L, e ∉ d.star Q := by
  constructor
  · intro he
    exact ⟨d.undir_subset_edgeSet t he, d.type_of_mem_undir he, d.pairType_of_mem_undir he,
      fun Q _ hs ↦ disjoint_left.mp (d.star_not_ord t Q) hs he⟩
  · rintro ⟨he, rfl, ht, hs⟩
    exact (d.cover_of_mem_edgeSet he ht).resolve_right fun ⟨Q, hQ, h⟩ ↦ hs Q hQ h

theorem star_subset_edgeSet (Q : K) : (d.star Q : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  obtain ⟨_, c, _, y, _, _, _, ha, rfl⟩ := d.star_ends Q e he
  exact ha

end Data
end EG.Pools
