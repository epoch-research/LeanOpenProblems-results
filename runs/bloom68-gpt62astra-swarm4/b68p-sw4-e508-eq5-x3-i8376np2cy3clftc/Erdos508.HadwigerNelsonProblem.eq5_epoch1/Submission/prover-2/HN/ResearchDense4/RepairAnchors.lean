import Submission.HN.ResearchDense4.Angular
import Submission.HN.ResearchDense4.CrossingHigh

/-! Compact frontier tests and local palette estimates for the two surgery passes. -/
namespace HN4.Chart
open Set Filter Metric
open scoped Topology

/-- The local geometric input used only at non-safe fourfolds. -/
abbrev FourfoldInput : Prop := ∀ (C : Chart) (p : Plane), (C.L p).card = 4 → C.AllContact p →
  ∃ a ∈ C.L p, ∃ d ∈ C.L p, a ≠ d ∧ ∀ᶠ x in 𝓝 p, x ∈ C.U a →
    ∀ y, dist x y = 1 → ∃ z ∈ C.F d, dist y z = 1

/-- A single allowable region for each name, shared across *all* local fills.
The concrete implementation uses enveloped sites and small disks at safe sites. -/
structure PaintGuard (C : Chart) where
  sites : Label → Set Plane
  old : ∀ i, C.U i ⊆ sites i
  proper : ∀ {i x y}, x ∈ sites i → y ∈ sites i → dist x y ≠ 1
  solid : ∀ {p i}, i ∈ C.L p → (∀ z ∈ sphere p 1, z ∉ C.F i) →
    ∀ᶠ x in 𝓝 p, x ∈ sites i ∧ ∀ z, dist z x = 1 → z ∉ C.F i
  leaf : ∀ {p a d}, (∀ᶠ x in 𝓝 p, x ∈ C.U a →
      ∀ y, dist x y = 1 → ∃ z ∈ C.F d, dist y z = 1) →
    ∀ᶠ x in 𝓝 p, x ∈ C.U a → x ∈ sites d

def excess (C : Chart) (n : ℕ) : Set Plane := {x | n < (C.L x).card}

theorem isClosed_excess (C : Chart) (n : ℕ) : IsClosed (C.excess n) := by
  apply isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)
  intro x hx
  filter_upwards [C.angular_list_upper x] with y hy
  exact fun h => hx (show n < (C.L x).card from lt_of_lt_of_le h (Finset.card_le_card hy))

theorem td_excess (C : Chart) {n : ℕ} (hn : 2 ≤ n) : IsTotallyDisconnected (C.excess n) := by
  intro S hS
  apply C.totallyDisconnected_highSet S
  intro x hx
  have h : n < (C.L x).card := hS hx
  change 3 ≤ (C.L x).card; omega

/-- An anchor includes the estimate on an interior, where only the image list is
needed, and on the untested part of a frontier, where the old list can survive. -/
structure Anchor (C : Chart) (A : PaintGuard C) (n : ℕ) (p : Plane) where
  R : ℝ
  pos : 0 < R
  M : Set Plane
  compact : IsCompact M
  td : IsTotallyDisconnected M
  contains : C.excess n ∩ closedBall p R ⊆ M
  f : Label → Label
  legal : ∀ x ∈ ball p R, ∀ k, x ∈ C.U k → x ∈ A.sites (f k)
  inner : ∀ x ∈ closedBall p R, ((C.L x).image f).card ≤ n
  edge : ∀ x ∈ closedBall p R, x ∉ M → ((C.L x) ∪ (C.L x).image f).card ≤ n

private lemma union_image_sub (f : Label → Label) (r : Label) (hf : ∀ k, f k = k ∨ f k = r)
    (s : Finset Label) : s ∪ s.image f ⊆ insert r s := by
  intro j hj
  rcases Finset.mem_union.mp hj with hj | hj
  · exact Finset.mem_insert_of_mem hj
  · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    rcases hf k with h | h <;> simp [h,hk]

private lemma const_card (s : Finset Label) (r : Label) : (s.image fun _ => r).card ≤ 1 := by
  have h : s.image (fun _ => r) ⊆ {r} := by
    intro j hj; obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hj; simp
  simpa using Finset.card_le_card h

private theorem anchorFour_aux (C : Chart) (A : PaintGuard C) {p : Plane} (f : Label → Label)
    (r : Label) (hf : ∀ k, f k = k ∨ f k = r) (hc : ((C.L p).image f).card ≤ 3)
    (hlegal : ∀ᶠ x in 𝓝 p, ∀ k, x ∈ C.U k → x ∈ A.sites (f k)) : Nonempty (Anchor C A 3 p) := by
  obtain ⟨R,hR,hgood⟩ := nhds_basis_closedBall.eventually_iff.mp ((C.angular_list_upper p).and hlegal)
  refine ⟨⟨R,hR,closedBall p R ∩ C.highSet,(isCompact_closedBall p R).inter_right C.isClosed_highSet,
    C.totallyDisconnected_inter_highSet (isCompact_closedBall p R),?_,f,?_,?_,?_⟩⟩
  · rintro x ⟨hx,hd⟩
    exact ⟨hd,show 3 ≤ (C.L x).card from Nat.le_of_lt hx⟩
  · intro x hx; exact (hgood (ball_subset_closedBall hx)).2
  · intro x hx; exact (Finset.card_le_card (Finset.image_subset_image (hgood hx).1)).trans hc
  · intro x hx hnot
    have hl : ¬ 3 ≤ (C.L x).card := fun h => hnot ⟨hx,h⟩
    have := (Finset.card_le_card (union_image_sub f r hf (C.L x))).trans (Finset.card_insert_le _ _)
    omega

/-- Safe and leaf fourfolds use the same high-set frontier test. -/
theorem four_anchor (R : FourfoldInput) (C : Chart) (A : PaintGuard C) (p : C.excess 3) :
    Nonempty (Anchor C A 3 p) := by
  classical
  have low : 3 < (C.L p).card := p.property
  have top := C.angular_card_le_four p
  have eq : (C.L p).card = 4 := by omega
  by_cases hc : C.AllContact p
  · obtain ⟨a,ha,d,hd,had,hdom⟩ := R C p eq hc
    let f (k : Label) := if k = a then d else k
    apply anchorFour_aux C A f d (by intro k; by_cases h : k = a <;> simp [f,h])
    · have hsub : (C.L p).image f ⊆ (C.L p).erase a := by
        intro j hj; obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
        by_cases he : k = a <;> simp [f,he,had.symm,hd,hk]
      simpa [Finset.card_erase_of_mem ha,eq] using Finset.card_le_card hsub
    · filter_upwards [A.leaf hdom] with x hx
      intro k hk
      by_cases he : k = a
      · subst k; simpa [f] using hx hk
      · simpa [f,he] using A.old k hk
  · rw [C.allContact_iff_closed_unit_contacts] at hc
    push Not at hc
    obtain ⟨r,hr,hs⟩ := hc
    apply anchorFour_aux C A (fun _ => r) r (fun _ => Or.inr rfl)
      ((const_card _ _).trans (by decide))
    filter_upwards [A.solid hr hs] with x hx
    exact fun _ _ => hx.1

/-- In a safe triple disk the test is the intersection of the two *other*
closed supports, not merely the high stratum. -/
theorem three_anchor (C : Chart) (A : PaintGuard C) (cap : ∀ x, (C.L x).card ≤ 3)
    (p : C.excess 2) : Nonempty (Anchor C A 2 p) := by
  classical
  have low : 2 < (C.L p).card := p.property
  have top := cap p
  have eq : (C.L p).card = 3 := by omega
  obtain ⟨r,hr,hsafe⟩ := C.triple_has_safe_name cap eq
  have he : ((C.L p).erase r).card = 2 := by simp [Finset.card_erase_of_mem hr,eq]
  obtain ⟨s,t,hst,het⟩ := Finset.card_eq_two.mp he
  have hs : s ∈ (C.L p).erase r := by simp [het]
  have ht : t ∈ (C.L p).erase r := by simp [het]
  obtain ⟨hsr,hsp⟩ := Finset.mem_erase.mp hs
  obtain ⟨htr,htp⟩ := Finset.mem_erase.mp ht
  obtain ⟨R,hR,hgood⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((C.angular_list_upper p).and (A.solid hr hsafe))
  refine ⟨⟨R,hR,closedBall p R ∩ (C.F s ∩ C.F t),
    (isCompact_closedBall _ _).inter_right (isClosed_closure.inter isClosed_closure),?_,?_,
    fun _ => r,?_,fun x _ => (const_card _ _).trans (by decide),?_⟩⟩
  · intro S hS hcon
    exact C.double_preconnected_subsingleton_of_safe_shadow hcon hst hsr htr
      (fun _ hx => (hS hx).2.1) (fun _ hx => (hS hx).2.2)
      (fun w hw => (hgood (hS hw).1).2.2)
  · rintro x ⟨hx,hb⟩
    have hxe : C.L x = C.L p := Finset.eq_of_subset_of_card_le (hgood hb).1 (by
      change 2 < (C.L x).card at hx; omega)
    exact ⟨hb,C.mem_L.mp (hxe ▸ hsp),C.mem_L.mp (hxe ▸ htp)⟩
  · intro x hx _ _; exact (hgood (ball_subset_closedBall hx)).2.1
  · intro x hx hnot
    have bound (k : Label) (hk : k ∈ C.L p) (hne : k ≠ r) (hxk : k ∉ C.L x) :
        ((C.L x) ∪ (C.L x).image fun _ => r).card ≤ 2 := by
      have hsub : insert r (C.L x) ⊆ (C.L p).erase k := by
        intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Finset.mem_erase.mpr ⟨hne.symm,hr⟩
        · exact Finset.mem_erase.mpr ⟨fun h => hxk (h ▸ hj), (hgood hx).1 hj⟩
      have hb := Finset.card_le_card ((union_image_sub (fun _ => r) r (fun _ => Or.inr rfl) _).trans hsub)
      simpa [Finset.card_erase_of_mem hk,eq] using hb
    by_cases hxS : s ∈ C.L x
    · exact bound t htp htr (fun hxT => hnot ⟨hx,C.mem_L.mp hxS,C.mem_L.mp hxT⟩)
    · exact bound s hsp hsr hxS

end HN4.Chart
