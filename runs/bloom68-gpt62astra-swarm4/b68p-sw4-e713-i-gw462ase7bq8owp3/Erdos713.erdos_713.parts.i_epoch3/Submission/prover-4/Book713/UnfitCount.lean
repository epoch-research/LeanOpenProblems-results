import Submission.Book713.PhysicalPages

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Physical unfit wedges -/
namespace Book713
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

@[simp] lemma mem_wedges {y p q : V} : (y,p,q) ∈ wedges G ↔ G.Adj y p ∧ G.Adj y q ∧ p ≠ q := by
  simp [wedges]

@[simp] lemma mem_unfit {J : ℕ} {y p q : V} : (y,p,q) ∈ unfit G J ↔
    (y,p,q) ∈ wedges G ∧ (¬cn G p q ⊆ group G J y p ∨ ¬cn G p q ⊆ group G J y q) := by
  simp only [unfit, mem_filter]

/-- Unfitness is exactly the existence of a distinct, light alternative center. -/
lemma unfit_iff_exists_light {J : ℕ} {y p q : V} : (y,p,q) ∈ unfit G J ↔
    (y,p,q) ∈ wedges G ∧ ∃ z ∈ cn G p q, z ≠ y ∧ (cn G y z).card ≤ J := by
  rw [mem_unfit]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro (hl | hr)
    · obtain ⟨z,hz,hz'⟩ := not_subset.mp hl
      have hp := ((mem_cn G).mp hz).1
      simp [group, hp] at hz'
      exact ⟨z,hz,hz'.1,hz'.2 hz'.1⟩
    · obtain ⟨z,hz,hz'⟩ := not_subset.mp hr
      have hq := ((mem_cn G).mp hz).2
      simp [group, hq] at hz'
      exact ⟨z,hz,hz'.1,hz'.2 hz'.1⟩
  · rintro ⟨z,hz,hzy,hlight⟩
    exact Or.inl (not_subset.mpr ⟨z,hz,by simp [group,hzy,not_lt.mpr hlight]⟩)

/-- Per dart `yp`, every unfit `q` is in the page cover or is a common
neighbor of `y` and a *light* witness in the cover. No global degree bound. -/
lemma card_unfit_at_le {k J : ℕ} (hG : BookFree G (k+1)) {y p : V} (hyp : G.Adj y p) :
    (univ.filter (fun q : V => (y,p,q) ∈ unfit G J)).card ≤ 2*k*(J+1) := by
  obtain ⟨U,hU,hhit⟩ := pageCover hG hyp
  let L := U.filter fun z => (cn G y z).card ≤ J
  have hsub : univ.filter (fun q : V => (y,p,q) ∈ unfit G J) ⊆ U ∪ L.biUnion (cn G y) := by
    intro q hq
    obtain ⟨hw,z,hz,hzy,hl⟩ := (unfit_iff_exists_light G).mp (mem_filter.mp hq).2
    obtain ⟨_,hyq,hpq⟩ := (mem_wedges G).mp hw
    obtain ⟨hpz,hqz⟩ := (mem_cn G).mp hz
    rcases hhit q z ⟨hyq,hqz,hpz.symm,hpq.symm,hzy⟩ with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨h,hl⟩,(mem_cn G).mpr ⟨hyq,hqz.symm⟩⟩)
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ U.card + (L.biUnion (cn G y)).card := card_union_le ..
    _ ≤ U.card + L.card*J := Nat.add_le_add_left (card_biUnion_le_card_mul _ _ _ fun _ h => (mem_filter.mp h).2) _
    _ ≤ 2*k + (2*k)*J := Nat.add_le_add hU (Nat.mul_le_mul_right _ ((card_le_card (filter_subset ..)).trans hU))
    _ = _ := by ring

/-- Expand the size of a finset of physical triples by its first two vertices. -/
lemma card_triples_by_prefix (w : Finset (V × V × V)) :
    w.card = ∑ y, ∑ p, (univ.filter (fun q : V => (y,p,q) ∈ w)).card := by
  calc
    w.card = ∑ t, if t ∈ w then 1 else 0 := by rw [← card_filter]; simp
    _ = _ := by simp_rw [Fintype.sum_prod_type, card_filter]

/-- Count triples whose first two vertices form an oriented edge. -/
lemma card_triples_by_dart (w : Finset (V × V × V)) (hw : ∀ y p q, (y,p,q) ∈ w → G.Adj y p) :
    w.card = ∑ y, ∑ p ∈ G.neighborFinset y, (univ.filter (fun q : V => (y,p,q) ∈ w)).card := by
  rw [card_triples_by_prefix]
  apply sum_congr rfl
  intro y _
  rw [G.neighborFinset_eq_filter, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hy : G.Adj y p
  · simp [hy]
  · simp [hy, show ∀ q, (y,p,q) ∉ w from fun q h => hy (hw y p q h)]

/-- Total number of physical ordered unfit wedges. Valid for *any* cutoff `J`. -/
theorem card_unfit_le {k J : ℕ} (hG : BookFree G (k+1)) :
    (unfit G J).card ≤ 2*k*(J+1)*dartCount G := by
  rw [card_triples_by_dart G _ (fun y p q h => ((mem_wedges G).mp (((mem_unfit G).mp h).1)).1)]
  calc
    _ ≤ ∑ y, ∑ _p ∈ G.neighborFinset y, 2*k*(J+1) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ hp => card_unfit_at_le G hG ((G.mem_neighborFinset ..).mp hp)
    _ = _ := by simp [dartCount, ← sum_mul, Nat.mul_comm (2*k*(J+1))]

end Book713
