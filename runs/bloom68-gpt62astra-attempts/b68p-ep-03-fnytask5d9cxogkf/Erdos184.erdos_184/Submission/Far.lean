import Submission.FarCapacity
import Submission.FarColour

/-! Far sparse calls (§4). Route the retained arcs using a single global choice of
heads, and pay the primary edges touching the target set as singletons. -/
namespace EG.Bands
open Finset
universe u

namespace Far
variable {V : Type*} [DecidableEq V] [Fintype V] {E : Ed V} {m : ℕ}

/-- Either endpoint can have caused a rejection; both incidence counts in this
call are bounded by `K i`. -/
private theorem rejected_card (b : Setup E m) (i : Fin m) :
    ((b.far i) \ kept b i).card ≤ 2 * K i * (farH b.H i).card := by
  let T := b.far i
  let H := farH b.H i
  let touch := fun v : V => T.filter (fun e => e.1 = v) ∪ T.filter (fun e => e.2 = v)
  have sub : T \ kept b i ⊆ H.biUnion touch := by
    intro e he
    obtain ⟨he, hk⟩ := mem_sdiff.mp he
    by_cases hu : e.1 ∈ H
    · exact mem_biUnion.mpr ⟨e.1, hu, mem_union_left _ (mem_filter.mpr ⟨he, rfl⟩)⟩
    · have hz : e.2 ∈ H := by
        by_contra h
        exact hk (mem_filter.mpr ⟨he, hu, h⟩)
      exact mem_biUnion.mpr ⟨e.2, hz, mem_union_right _ (mem_filter.mpr ⟨he, rfl⟩)⟩
  calc
    _ ≤ (H.biUnion touch).card := card_le_card sub
    _ ≤ H.card * (2 * K i) := by
      apply card_biUnion_le_card_mul
      intro v _
      rw [two_mul]
      exact (card_union_le ..).trans (Nat.add_le_add (b.farOut i v) (b.farIn i v))
    _ = _ := Nat.mul_comm ..

/-- Add only the actual remaining primary edges, preserving the exact `Pay` ledger. -/
private theorem with_singles (b : Setup E m) (i : Fin m) (U : Ed V) {k : ℕ}
    (p : Pay (arcEdges (kept b i) ∪ U) k) :
    Pay (arcEdges (b.far i) ∪ U) (k + 2 * K i * (farH b.H i).card) := by
  have sub : arcEdges (kept b i) ∪ U ⊆ arcEdges (b.far i) ∪ U :=
    union_subset_union (image_subset_image (kept_sub b i)) Subset.rfl
  apply Pay.union_sdiff sub p
  apply (Pay.singles _).mono
  have remaining : (arcEdges (b.far i) ∪ U) \ (arcEdges (kept b i) ∪ U) ⊆
      arcEdges (b.far i \ kept b i) := by
    intro d hd
    obtain ⟨hd, hn⟩ := mem_sdiff.mp hd
    rcases mem_union.mp hd with hd | hd
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hd
      exact mem_image_of_mem _ (mem_sdiff.mpr ⟨he, fun hk => hn (mem_union_left _ (mem_image_of_mem _ hk))⟩)
    · exact (hn (mem_union_right _ hd)).elim
  exact (card_le_card remaining).trans (card_image_le.trans (rejected_card b i))

private theorem location (b : Setup E m) {i : Fin m} {e : V × V} (he : e ∈ kept b i)
    {d : V} (hd : d ∈ b.f e.2) : e.1 ∈ b.W i ∧ e.1 ∉ farH b.H i ∧ e.2 ∉ b.W i ∧
      e.2 ∉ farH b.H i ∧ d ∈ farH b.H i := by
  obtain ⟨hu, j, hij, hj⟩ := b.farEnds i e (kept_sub b i he)
  obtain ⟨hout, hmid⟩ := (mem_filter.mp he).2
  have hne : i ≠ j := by intro eq; subst j; omega
  exact ⟨hu, hout, fun hz => hne (band_unique b hz hj), hmid,
    mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hij⟩, (b.ports j e.2 hj).1 (mem_union_right _ hd)⟩⟩

/-- Equality of physical spokes cannot swap their endpoints, by exclusivity of
the fans. In the unswapped case use freshness at the common receiver. -/
private theorem spoke_inj (b : Setup E m) {h : V × V → V} (pick : ∀ e ∈ demand b, h e ∈ b.f e.2)
    (uniq : ∀ e ∈ demand b, ∀ a ∈ demand b, e.2 = a.2 → h e = h a → e = a) :
    Set.InjOn (fun e : V × V => s(e.2, h e)) (demand b) := by
  have hf : Fans E b.f := b.fans.mono fun _ => subset_union_right
  intro e he a ha eq
  rcases Sym2.eq_iff.mp eq with ⟨hz, hh⟩ | ⟨hz, hh⟩
  · exact uniq e he a ha hz hh
  · have rev : e.2 ∈ b.f (h e) := by rw [hh, hz]; exact pick a ha
    exact (hf.2 e.2 (h e) (pick e he) rev).elim

end Far
open Far

/-- A route bound pays every far call, with two extra units in the coefficient
for the rejected primary edges. Only extensions of retained arcs are spent. -/
theorem farPay_of_routeBound {C : ℕ} (route : RouteBound.{u} C) : FarPay.{u} (C + 2) := by
  intro V _ _ E m b
  obtain ⟨h, pick, uniq⟩ := colour (demand b) b.f (headroom b)
  let U := fun i => extensions (kept b i) h
  refine ⟨U, ?_, ?_, ?_⟩
  · intro i d hd
    obtain ⟨e, he, rfl⟩ := mem_image.mp hd
    exact mem_biUnion.mpr ⟨e.2, mem_univ _, mem_image_of_mem _ (pick e (kept_demand b i he))⟩
  · have hinj := spoke_inj b pick (fun e he a ha hz => uniq e he a ha (.inr hz))
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro d hi hj
    obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    obtain ⟨a, ha, eq⟩ := mem_image.mp hj
    have hae := hinj (kept_demand b j ha) (kept_demand b i he) eq
    subst a
    exact hij (band_unique b (b.farEnds i e (kept_sub b i he)).1 (b.farEnds j e (kept_sub b j ha)).1)
  · intro i
    have paid : Pay (arcEdges (kept b i) ∪ U i) (C * ((b.W i).card + K i ^ 8 * (farH b.H i).card)) := by
      apply route (b.W i) (farH b.H i) (kept b i) h (K i) (two_le_K i)
      · intro e he
        exact location b he (pick e (kept_demand b i he))
      · intro v; exact (card_le_card (filter_subset_filter _ (kept_sub b i))).trans (b.farOut i v)
      · intro v; exact (card_le_card (filter_subset_filter _ (kept_sub b i))).trans (b.farIn i v)
      · intro e he a ha hr; exact uniq e (kept_demand b i he) a (kept_demand b i ha) (.inl hr)
      · intro e he a ha hz; exact uniq e (kept_demand b i he) a (kept_demand b i ha) (.inr hz)
    apply (with_singles b i (U i) paid).mono
    rw [add_mul, Nat.mul_assoc 2]
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    exact (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : (8 : ℕ) ≠ 0) (K i))).trans (Nat.le_add_left _ _)

theorem exists_farPay_of_routeBound : (∃ C, RouteBound.{u} C) → ∃ C, FarPay.{u} C := by
  rintro ⟨C, h⟩
  exact ⟨C + 2, farPay_of_routeBound h⟩

end EG.Bands
