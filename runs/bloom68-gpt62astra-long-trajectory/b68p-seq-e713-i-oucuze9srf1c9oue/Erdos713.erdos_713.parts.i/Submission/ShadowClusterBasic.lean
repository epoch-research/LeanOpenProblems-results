import Submission.ShadowRepeatPool
import Submission.ShadowPencil

/-! Finite counting tools for selecting the two-sorted chart.  All rates in
this branch are absolute; `tiny` is the input tolerance and `eps` is slack
for the successive counting cutoffs. -/
namespace Shadow713.Trace.Cluster
open Finset Function
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

def eps : ℝ := 1/10^30
def tiny : ℝ := eps^8

theorem eps_pos : 0 < eps := by norm_num [eps]
theorem tiny_pos : 0 < tiny := pow_pos eps_pos _

variable {P B : Type*} [Fintype P] [Fintype B] {T : Trace P B}

theorem scale_mono {k d e : ℝ} (hk : 0 ≤ k) (h : T.AtScale k d) (hde : d ≤ e) : T.AtScale k e where
  points_lo := le_trans (by gcongr) h.points_lo
  points_hi := h.points_hi.trans (by gcongr)
  labels_hi := h.labels_hi.trans (by gcongr)
  block_cap b := (h.block_cap b).trans (by gcongr)
  pair_cap x y hn := (h.pair_cap x y hn).trans (by gcongr)
  mass_lo := le_trans (by gcongr) h.mass_lo
  bad_count := h.bad_count.trans (by gcongr)
  closure p ha hh := le_trans (by gcongr) (h.closure p ha hh)
  blue_count := h.blue_count.trans (by gcongr)

theorem repeated_mono {k d e : ℝ} (hk : 0 ≤ k) (h : T.Repeated k d) (hde : d ≤ e) : T.Repeated k e := by
  apply le_trans _ (h.trans (mul_le_mul_of_nonneg_right hde (pow_nonneg hk 6)))
  apply sum_le_sum; intro b _; apply Nat.cast_le.mpr; apply card_le_card
  intro t ht; obtain ⟨hi,ho,hh⟩ := (mem_filter.mp ht).2
  exact mem_filter.mpr ⟨mem_univ _,hi,ho,hh.trans_le (by gcongr)⟩

variable {X Y : Type*}

theorem sum_neighbors (s : Finset X) (u : Finset Y) (R : X → Y → Prop) :
    ∑ x ∈ s, ((u.filter (R x)).card : ℝ) = ∑ y ∈ u, ((s.filter fun x ↦ R x y).card : ℝ) := by
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; rw [sum_comm]

theorem offDiag_real (s : Finset X) : (s.offDiag.card : ℝ) = (s.card : ℝ)^2 - s.card := by
  have h : s.card ≤ s.card*s.card := Nat.le_mul_self _
  rw [offDiag_card, Nat.cast_sub h, Nat.cast_mul, sq]

theorem card_loss (s t : Finset X) : (s.card : ℝ) ≤ t.card + ((s \ t).card : ℝ) := by
  exact_mod_cast (card_le_card_sdiff_add_card (s := s) (t := t)).trans_eq (Nat.add_comm ..)

theorem card_diff_reverse (s t : Finset X) : ((t \ s).card : ℝ) + s.card = (s \ t).card + (t.card : ℝ) := by
  have hs := card_sdiff_add_card_inter s t
  have ht := card_sdiff_add_card_inter t s
  rw [inter_comm t s] at ht
  exact_mod_cast (show (t \ s).card + s.card = (s \ t).card + t.card by omega)

theorem card_diff_triangle (s t u : Finset X) : ((s \ u).card : ℝ) ≤ (s \ t).card + ((t \ u).card : ℝ) := by
  exact_mod_cast (card_le_card (show s \ u ⊆ (s \ t) ∪ (t \ u) by grind)).trans (card_union_le ..)

theorem inter_real (s t : Finset X) : ((s ∩ t).card : ℝ) = (s.card : ℝ) - (s \ t).card := by
  have h : ((s \ t).card : ℝ) + (s ∩ t).card = s.card := by exact_mod_cast card_sdiff_add_card_inter s t
  linarith

theorem filter_markov (s : Finset X) (f : X → ℝ) (b : ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) :
    ((s.filter fun x ↦ b < f x).card : ℝ)*b ≤ ∑ x ∈ s, f x := by
  let a := s.filter fun x ↦ b < f x
  calc _ = ∑ _x ∈ a, b := by simp [a]
       _ ≤ ∑ x ∈ a, f x := sum_le_sum fun x hx ↦ (mem_filter.mp hx).2.le
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun x hx _ ↦ hf x hx

theorem pack_clouds (g : Finset X) (U : X → Finset Y) (hn : ∀ b ∈ g, (U b).Nonempty) :
    ∃ s ⊆ g, (s : Set X).PairwiseDisjoint U ∧
      ∀ b ∈ g, ∃ i ∈ s, ∃ c ∈ U b, c ∈ U i := by
  let ok (s : Finset X) := s ⊆ g ∧ (s : Set X).PairwiseDisjoint U
  have h0 : ∅ ∈ g.powerset.filter ok := by simp [ok, Set.PairwiseDisjoint]
  obtain ⟨s,hs,hm⟩ := exists_max_image _ card ⟨_,h0⟩
  obtain ⟨hsg,hd⟩ := (mem_filter.mp hs).2
  refine ⟨s,hsg,hd,?_⟩; intro b hb
  by_contra! h
  have hbs : b ∉ s := by obtain ⟨c,hc⟩ := hn b hb; exact fun m ↦ h b m c hc hc
  have hsg' : insert b s ⊆ g := insert_subset hb hsg
  have hd' : ((insert b s : Finset X) : Set X).PairwiseDisjoint U := by
    rw [coe_insert, Set.pairwiseDisjoint_insert]; exact ⟨hd,fun i hi _ ↦ disjoint_left.mpr fun c hc hc' ↦ h i hi c hc hc'⟩
  have hh := hm (insert b s) (mem_filter.mpr ⟨mem_powerset.mpr hsg',hsg',hd'⟩)
  rw [card_insert_of_notMem hbs] at hh; omega

end
end Shadow713.Trace.Cluster
