import Submission.CoreThresholdBasic

/-!
# Greedy cycle removal

A longest path in a minimum-degree core yields the elementary long-cycle bound.
We keep the exact number of edges removed in the greedy estimate, so the same
lemma also applies with a cutoff much longer than the current average degree.
-/

namespace Erdos184

open SimpleGraph CutDense DFS CoreThreshold
universe u
variable {V : Type u}

/-- No simple cycle has at least `L` edges. -/
def NoLongCycle (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length < L

lemma On.mono_graph {G H : SimpleGraph V} {s : Finset V} (hG : On G s) (h : H ≤ G) : On H s :=
  fun _ _ ha ↦ hG (h ha)

lemma edgeCount_le_of_le [Fintype V] {G H : SimpleGraph V} (h : G ≤ H) : edgeCount G ≤ edgeCount H := by
  classical
  simp only [edgeCount_eq_card_edgeFinset]
  exact Finset.card_le_card (fun e he ↦ mem_edgeFinset.mpr
    (edgeSet_subset_edgeSet.mpr h (mem_edgeFinset.mp he)))

lemma edgeCount_sdiff_eq {G H : SimpleGraph V} {s : Finset V} (hG : On G s) (hH : H ≤ G) :
    (edgeCount (G \ H) : ℝ) = (edgeCount G : ℝ) - edgeCount H := by
  have h : (edgeCount (G \ H) : ℝ) + edgeCount H = edgeCount G := by
    exact_mod_cast edgeCount_sdiff_add hG hH
  linarith only [h]

lemma Packed.walkCycle {G : SimpleGraph V} {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    Packed (walkGraph p) 1 := by
  classical
  refine ⟨{walkGraph p}, by simp, ?_, by simpa using walkGraph_good_of_cycle hp, by simp⟩
  simp

/-- Remove long cycles until either the edge count is small or none remain. -/
theorem exists_low_or_short (G : SimpleGraph V) (s : Finset V) (hg : On G s)
    {L : ℕ} (hL : 0 < L) (a : ℝ) :
    ∃ H ≤ G, Packed (G \ H) (((edgeCount G : ℝ) - edgeCount H) / L) ∧
      ((edgeCount H : ℝ) ≤ a ∨ NoLongCycle H L) := by
  classical
  induction hm : edgeCount G using Nat.strong_induction_on generalizing G with
  | h m ih =>
    by_cases hsmall : (edgeCount G : ℝ) ≤ a
    · refine ⟨G, le_rfl, ?_, Or.inl hsmall⟩
      simpa [hm] using Packed.bot (V := V) (b := 0) le_rfl
    by_cases hshort : NoLongCycle G L
    · refine ⟨G, le_rfl, ?_, Or.inr hshort⟩
      simpa [hm] using Packed.bot (V := V) (b := 0) le_rfl
    obtain ⟨v, p, hp, hplen⟩ : ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ L ≤ p.length := by
      simpa only [NoLongCycle, not_forall, not_lt, exists_prop] using hshort
    let F := walkGraph p
    have hf : F ≤ G := walkGraph_le _
    have hfL : L ≤ edgeCount F := by rw [walkGraph_edgeCount hp.isTrail]; exact hplen
    have hFpos : 0 < edgeCount F := hL.trans_le hfL
    have hdrop := edgeCount_sdiff_add hg hf
    have hm' : edgeCount (G \ F) < m := by omega
    obtain ⟨H, hH, hpack, hcond⟩ := ih _ hm' (G \ F) (hg.mono_graph sdiff_le) rfl
    have hsub : H ≤ G := hH.trans sdiff_le
    have heq : ((G \ F) \ H) ⊔ F = G \ H := by
      have hdis : Disjoint F H := disjoint_sdiff_self_right.mono_right hH
      ext x y
      simp only [sup_adj, sdiff_adj]
      have hn : ¬(F.Adj x y ∧ H.Adj x y) := by
        rintro ⟨hf', hh'⟩
        exact (show (⊥ : SimpleGraph V).Adj x y from hdis.le_bot (show (F ⊓ H).Adj x y from ⟨hf', hh'⟩))
      have ha := hf (v := x) (w := y)
      tauto
    refine ⟨H, hsub, ?_, hcond⟩
    have hpieces := hpack.sup (Packed.walkCycle hp) (disjoint_sdiff_self_left.mono_left sdiff_le)
    rw [heq] at hpieces
    apply hpieces.mono
    have heq' : (edgeCount (G \ F) : ℝ) + edgeCount F = edgeCount G := by exact_mod_cast hdrop
    have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have hfL' : (L : ℝ) ≤ edgeCount F := by exact_mod_cast hfL
    rw [← hm]
    calc
      ((edgeCount (G \ F) : ℝ) - edgeCount H) / L + 1 =
          ((edgeCount (G \ F) : ℝ) - edgeCount H + L) / L := by
        rw [add_div, div_self hL'.ne']
      _ ≤ _ := (div_le_div_iff_of_pos_right hL').2 (by linarith only [heq', hfL'])

private lemma path_length_le [Fintype V] {G : SimpleGraph V} {x y : V} {p : G.Walk x y} (hp : p.IsPath) :
    p.length ≤ Fintype.card V := by
  classical
  have hc := Finset.card_le_univ p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support] at hc
  omega

/-- The endpoint of a longest path has all its neighbors on that path. The
farthest neighbor closes a cycle at least as long as its degree plus one. -/
theorem exists_long_cycle_of_density [Fintype V] (G : SimpleGraph V) (s : Finset V) (hg : On G s)
    {d : ℕ} (hd : 2 ≤ d) (he : (d : ℝ) * (s.card : ℝ) < edgeCount G) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ d + 1 ≤ p.length := by
  classical
  obtain ⟨C, hC⟩ := exists_isCore G s d
  have hCne : C.Nonempty := by
    by_contra! hn
    subst C
    have h := hC.peel_le
    have hz : restrict G ∅ = ⊥ := by ext; simp
    rw [restrict_eq_self hg, hz] at h
    simp [edgeCount, edgeSet_bot] at h
    exact (not_le_of_gt he) h
  let F := restrict G C
  let P (k : ℕ) : Prop := ∃ x ∈ C, ∃ (y : V) (p : F.Walk x y), p.IsPath ∧ p.length = k
  have h0 : P 0 := by
    obtain ⟨x, hx⟩ := hCne
    exact ⟨x, hx, x, .nil, by simp, rfl⟩
  let k := Nat.findGreatest P (Fintype.card V)
  obtain ⟨x, hx, y, p, hp, hpLen⟩ : P k := Nat.findGreatest_spec (Nat.zero_le _) h0
  have hmax {a b : V} (ha : a ∈ C) {q : F.Walk a b} (hq : q.IsPath) : q.length ≤ k :=
    Nat.le_findGreatest (path_length_le hq) ⟨a, ha, b, q, hq, rfl⟩
  have hneighbor {z : V} (ha : F.Adj x z) : z ∈ p.support := by
    by_contra hz
    have hpath : (Walk.cons ha.symm p).IsPath := (Walk.cons_isPath_iff _ _).2 ⟨hp, hz⟩
    have h := hmax ha.2.2 hpath
    simp only [Walk.length_cons, hpLen] at h
    omega
  by_contra! hnone
  let nbr := C.filter (G.Adj x)
  have hnbr : d ≤ nbr.card := by
    have h := hC.minDegree x hx
    change (d : ℝ) ≤ (nbr.card : ℝ) at h
    exact_mod_cast h
  have hsub : nbr ⊆ (Finset.range (d - 1)).image (fun i ↦ p.getVert (i + 1)) := by
    intro z hz
    obtain ⟨hz, hAdj⟩ := Finset.mem_filter.mp hz
    have hAdj' : F.Adj x z := ⟨hAdj, hx, hz⟩
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (hneighbor hAdj')
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact hAdj'.ne p.getVert_zero.symm
    have hid : i < d := by
      by_contra! hid
      let q := Walk.cons hAdj'.symm (p.take i)
      have hlen : q.length = i + 1 := by simp [q, Walk.take_length, min_eq_left hi]
      have hcyc : q.IsCycle := by
        rw [Walk.isCycle_iff_isPath_tail_and_le_length]
        exact ⟨by simpa [q] using hp.take i, by omega⟩
      let r := q.mapLe (show F ≤ G from fun _ _ h ↦ h.1)
      have hrc : r.IsCycle := (Walk.isCycle_mapLe _).2 hcyc
      have hrlen : r.length = i + 1 := by simpa [r] using hlen
      have hnc := hnone _ r hrc
      omega
    exact Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), by rw [show i - 1 + 1 = i by omega]⟩
  have h := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range] at h
  omega

end Erdos184
