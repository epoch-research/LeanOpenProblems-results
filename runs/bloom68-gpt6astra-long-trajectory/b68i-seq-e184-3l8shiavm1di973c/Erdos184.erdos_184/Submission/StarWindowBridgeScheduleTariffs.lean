import Submission.StarWindowBridgeScheduleSupport

/-!
# Adaptive physical bridge tariffs

The terminal price is paid only at its unique exposed-endpoint slot.
The bulk price is summed over the actual supported HP chain count.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
open scoped BigOperators Classical
noncomputable section
namespace StarWindowBridgeSchedule
open SimpleGraph StarWindowRouting StarWindowInduced StarWindowBridge
open StarWindowTaboo StarWindowPuncture StarWindowFiniteKernel FiniteLaw StarWindowLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : SimpleGraph V} [DecidableRel H.Adj]
variable {U T : Finset V} {rdeg : V → ℝ} {N d g : ℝ} {cap n : ℕ}
variable (B : BulkData H U T rdeg N d g cap) (S : Slots T n)

def drawLaw {j : ℕ} (h : History (PathAlphabet H) j) (hj : j ≤ cap)
    (hs : Small (N := N) (g := g) (d := d) h) (i : Fin n) : Distribution (PathAlphabet H) :=
  (request B S h hj hs i).alphabetLaw (mixing B h hj hs)

lemma draw_no_terminal {j : ℕ} (h : History (PathAlphabet H) j) (hj : j ≤ cap)
    (hs : Small (N := N) (g := g) (d := d) h) (i : Fin n) {a b : V}
    (ha : a ∈ T) (hx : a ≠ S.left i) (hy : a ≠ S.right i) :
    (drawLaw B S h hj hs i).prob (fun p => s(a,b) ∈ alphabetEdges H p) = 0 := by
  apply Distribution.prob_eq_zero_of_support
  intro p hp he
  rcases (draw_supported B S h hj hs i p hp).1.origin _ he
    with ⟨u, hu, he⟩ | ⟨u, hu, he⟩ | ⟨u, hu, v, hv, _, he⟩
  · rcases Sym2.eq_iff.mp he with hh | hh
    · exact hx hh.1
    · exact Finset.disjoint_left.mp B.disjoint hu (hh.1 ▸ ha)
  · rcases Sym2.eq_iff.mp he with hh | hh
    · exact hy hh.1
    · exact Finset.disjoint_left.mp B.disjoint hu (hh.1 ▸ ha)
  · rcases Sym2.eq_iff.mp he with hh | hh
    · exact Finset.disjoint_left.mp B.disjoint hu (hh.1 ▸ ha)
    · exact Finset.disjoint_left.mp B.disjoint hv (hh.1 ▸ ha)

/-- A deleted physical vertex cannot occur anywhere in the new path. -/
lemma draw_no_vertex {j : ℕ} (h : History (PathAlphabet H) j) (hj : j ≤ cap)
    (hs : Small (N := N) (g := g) (d := d) h) (i : Fin n) {a b : V}
    (hx : b ≠ S.left i) (hy : b ≠ S.right i)
    (hb : ¬ ∃ u : Survivor (taboo (U := U) h), u.val.val = b) :
    (drawLaw B S h hj hs i).prob (fun p => s(a,b) ∈ alphabetEdges H p) = 0 := by
  apply Distribution.prob_eq_zero_of_support
  intro p hp he
  have hd := (request B S h hj hs i).alphabetLaw_support (mixing B h hj hs) p hp
  have hm : b ∈ alphabetInterior H p := by
    simp only [alphabetInterior, pathInterior, Finset.mem_erase, List.mem_toFinset]
    exact ⟨fun he => hy (he.trans hd.2.1), fun he => hx (he.trans hd.1),
      p.2.2.val.snd_mem_support_of_mem_edges he⟩
  obtain ⟨u, hu⟩ := hd.2.2.2.2 b hm
  exact hb ⟨u, hu⟩

lemma draw_spoke {j : ℕ} (h : History (PathAlphabet H) j) (hj : j ≤ cap)
    (hs : Small (N := N) (g := g) (d := d) h) (i : Fin n) {a b : V}
    (ha : a ∈ T) (hb : b ∈ U) :
    (drawLaw B S h hj hs i).prob (fun p => s(a,b) ∈ alphabetEdges H p) ≤
      if a = S.left i ∨ a = S.right i then 32 / rdeg a else 0 := by
  by_cases hi : a = S.left i ∨ a = S.right i
  · rw [if_pos hi]
    by_cases hv : ∃ u : Survivor (taboo (U := U) h), u.val.val = b
    · obtain ⟨u, hu⟩ := hv
      rw [drawLaw, Request.alphabetLaw_edges]
      rcases hi with hi | hi
      · rw [hi, ← hu]
        exact (request B S h hj hs i).left_reference_tariff (mixing B h hj hs)
          (B.reference_pos (S.left_mem i)) (request_left B S h hj hs i) u
      · rw [hi, ← hu]
        exact (request B S h hj hs i).right_reference_tariff (mixing B h hj hs)
          (B.reference_pos (S.right_mem i)) (request_right B S h hj hs i) u
    · rw [draw_no_vertex B S h hj hs i (B.outside ⟨b,hb⟩ (S.left_mem i))
        (B.outside ⟨b,hb⟩ (S.right_mem i)) hv]
      exact div_nonneg (by norm_num) (B.reference_pos ha).le
  · rw [if_neg hi, draw_no_terminal B S h hj hs i ha (fun he => hi (Or.inl he))
      (fun he => hi (Or.inr he))]

lemma draw_bulk {j : ℕ} (h : History (PathAlphabet H) j) (hj : j ≤ cap)
    (hs : Small (N := N) (g := g) (d := d) h) (i : Fin n) {a b : V}
    (ha : a ∈ U) (hb : b ∈ U) :
    (drawLaw B S h hj hs i).prob (fun p => s(a,b) ∈ alphabetEdges H p) ≤
      512 * (ell N g d : ℝ) / d ^ 2 := by
  by_cases hab : H.Adj a b
  · by_cases hva : ∃ u : Survivor (taboo (U := U) h), u.val.val = a
    · by_cases hvb : ∃ v : Survivor (taboo (U := U) h), v.val.val = b
      · obtain ⟨u, hu⟩ := hva
        obtain ⟨v, hv⟩ := hvb
        have hl : d / 16 ≤ ((request B S h hj hs i).leftAccess.card : ℝ) := by
          linarith [request_left B S h hj hs i, B.terminal_minimum _ (S.left_mem i)]
        have hr : d / 16 ≤ ((request B S h hj hs i).rightAccess.card : ℝ) := by
          linarith [request_right B S h hj hs i, B.terminal_minimum _ (S.right_mem i)]
        have huv : (survivorGraph (graph H U) (taboo h)).Adj u v := by
          change H.Adj u.val.val v.val.val
          rwa [hu, hv]
        rw [drawLaw, Request.alphabetLaw_edges, ← hu, ← hv]
        apply ((request B S h hj hs i).bulk_edge_bound (mixing B h hj hs)
          (by linarith [B.d_pos] : 0 < d / 16) hl hr huv).trans_eq
        change 2 * (ell N g d : ℝ) / (d / 16 * (d / 16)) = _
        ring
      · rw [draw_no_vertex B S h hj hs i (B.outside ⟨b,hb⟩ (S.left_mem i))
          (B.outside ⟨b,hb⟩ (S.right_mem i)) hvb]
        positivity
    · have hz := draw_no_vertex B S h hj hs i (a := b)
        (B.outside ⟨a,ha⟩ (S.left_mem i)) (B.outside ⟨a,ha⟩ (S.right_mem i)) hva
      have he : s(a,b) = s(b,a) := Sym2.eq_swap
      rw [he, hz]
      positivity
  · have hz : (drawLaw B S h hj hs i).prob (fun p => s(a,b) ∈ alphabetEdges H p) = 0 := by
      apply Distribution.prob_eq_zero_of_support
      intro p _ he
      exact hab (p.2.2.val.adj_of_mem_edges he)
    rw [hz]
    positivity

namespace Slots
variable {S}
/-- A deterministic slot bill. Endpoint injectivity makes its total at most c. -/
def price (S : Slots T n) (a : V) (c : ℝ) (j : ℕ) : ℝ :=
  if hj : j < n then if a = S.left ⟨j,hj⟩ ∨ a = S.right ⟨j,hj⟩ then c else 0 else 0

lemma sum_price_le (S : Slots T n) (a : V) {c : ℝ} (hc : 0 ≤ c) :
    (∑ j ∈ Finset.range n, S.price a c j) ≤ c := by
  by_cases hex : ∃ i, a = S.left i ∨ a = S.right i
  · obtain ⟨i, hi⟩ := hex
    have he : (∑ j ∈ Finset.range n, S.price a c j) = S.price a c i.val := by
      apply Finset.sum_eq_single i.val
      · intro j hj hji
        have hjn : j < n := Finset.mem_range.mp hj
        have hn : ¬(a = S.left ⟨j,hjn⟩ ∨ a = S.right ⟨j,hjn⟩) := by
          intro hj'
          exact hji (congrArg Fin.val (S.incident_unique hj' hi))
        simp only [price, dif_pos hjn, if_neg hn]
      · intro hn
        exact (hn (Finset.mem_range.mpr i.isLt)).elim
    rw [he]
    simp only [price, dif_pos i.isLt, if_pos hi, le_refl]
  · have he : ∀ j ∈ Finset.range n, S.price a c j = 0 := by
      intro j hj
      have hjn := Finset.mem_range.mp hj
      simp only [price, dif_pos hjn, if_neg (fun h => hex ⟨⟨j,hjn⟩, h⟩)]
    simpa only [Finset.sum_congr rfl he, Finset.sum_const_zero] using hc
end Slots

/-- A terminal pays its 32/reference-degree tariff ONCE over the entire
adaptive bridge process, not once per supported HP chain. -/
theorem spoke_tariff (hn : n ≤ cap) {a b : V} (ha : a ∈ T) (hb : b ∈ U) :
    (historyLaw (kernel B S hn) n).prob (ever (fun p => s(a,b) ∈ alphabetEdges H p)) ≤
      32 / rdeg a := by
  apply (history_union_bound (kernel B S hn) _ n (S.price a (32 / rdeg a)) ?_).trans
    (S.sum_price_le a (div_nonneg (by norm_num) (B.reference_pos ha).le))
  intro j hj h hh
  have hs := (supported B S hn j hj.le h hh).small
  rw [kernel, dif_pos hj, dif_pos hs, Slots.price, dif_pos hj]
  exact draw_spoke B S h (hj.le.trans hn) hs ⟨j,hj⟩ ha hb

/-- Bulk costs use the actual supported number of chains, before averaging HP. -/
theorem bulk_tariff (hn : n ≤ cap) {a b : V} (ha : a ∈ U) (hb : b ∈ U) :
    (historyLaw (kernel B S hn) n).prob (ever (fun p => s(a,b) ∈ alphabetEdges H p)) ≤
      (n : ℝ) * (512 * (ell N g d : ℝ) / d ^ 2) := by
  have hh := history_union_bound (kernel B S hn) (fun p => s(a,b) ∈ alphabetEdges H p) n
    (fun _ => 512 * (ell N g d : ℝ) / d ^ 2) (by
      intro j hj h hh
      have hs := (supported B S hn j hj.le h hh).small
      rw [kernel, dif_pos hj, dif_pos hs]
      exact draw_bulk B S h (hj.le.trans hn) hs ⟨j,hj⟩ ha hb)
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hh

end StarWindowBridgeSchedule
