import Submission.CoreExtraction
import Submission.Enrich

/-! Interfaces between the induced sparse-cut extraction and the core-family solvers. -/

namespace E184.Local

/-- To transfer expansion, it suffices to preserve edges on the indicated vertex set. -/
theorem expand_transfer {c : Nodes} {e f : Edges} {h : ℕ} (H : Expand c e h)
    (keep : ∀ x ∈ c, ∀ y ∈ c, s(x,y) ∈ e → s(x,y) ∈ f) : Expand c f h := by
  intro a ha hside
  apply (H a ha hside).trans (Finset.card_le_card ?_)
  intro z hz
  obtain ⟨he, x, hx, y, hy, rfl⟩ := mem_cut.mp hz
  exact mem_cut.mpr ⟨keep x (ha hx) y (Finset.mem_sdiff.mp hy).1 he, x, hx, y, hy, rfl⟩

theorem mem_internal {e : Edges} {c : Nodes} {x y : ℕ} :
    s(x,y) ∈ cut e c c ↔ s(x,y) ∈ e ∧ x ∈ c ∧ y ∈ c := by
  rw [mem_cut_pair]; tauto

theorem graph_internal {v : Nodes} {e : Edges} (hg : IsGraph v e) (c : Nodes) :
    IsGraph c (cut e c c) := by
  intro x y h
  obtain ⟨he, hx, hy⟩ := mem_internal.mp h
  exact ⟨hx, hy, (hg he).2.2⟩

theorem inner_sub (e : Edges) (cs : List Nodes) : inner e cs ⊆ e := by
  intro z hz
  obtain ⟨_, _, hz⟩ := Enrich.mem_inner.mp hz
  exact (mem_cut.mp hz).1

theorem sub_carrier {c : Nodes} {cs : List Nodes} (hc : c ∈ cs) : c ⊆ carriers cs :=
  fun _ hx => Enrich.mem_carriers.mpr ⟨c, hc, hx⟩

theorem sum_card_carriers {cs : List Nodes} (hd : cs.Pairwise Disjoint) :
    (cs.map Finset.card).sum = (carriers cs).card := by
  induction cs with
  | nil => simp [carriers]
  | cons c cs ih =>
    obtain ⟨hc, hcs⟩ := List.pairwise_cons.mp hd
    have hc' : Disjoint c (carriers cs) := by
      apply Finset.disjoint_left.mpr
      intro x hx hs
      obtain ⟨d, hd, hxd⟩ := Enrich.mem_carriers.mp hs
      exact Finset.disjoint_left.mp (hc d hd) hx hxd
    change c.card + (cs.map Finset.card).sum = (c ∪ carriers cs).card
    rw [ih hcs, Finset.card_union_of_disjoint hc']

/-- A simple graph has at most as many edges as ordered vertex pairs. -/
theorem card_graph {v : Nodes} {e : Edges} (hg : IsGraph v e) : e.card ≤ v.card * v.card := by
  apply le_trans _ (Finset.card_image₂_le (fun x y : ℕ => s(x,y)) v v)
  apply Finset.card_le_card
  intro z
  induction z using Sym2.inductionOn with
  | _ x y => exact fun he => Finset.mem_image₂.mpr ⟨x, (hg he).1, y, (hg he).2.1, rfl⟩

/-- Package the CFS extraction, with the complement taken relative to `inner`.
Each core has more than `N/q` vertices, so there are at most `q` cores. -/
theorem extract {v : Nodes} {e : Edges} {q : ℕ} (hg : IsGraph v e) (hq : 0 < q)
    (hh : 0 < v.card / q) :
    ∃ cs, CoreFamily v e (v.card/q) cs ∧ (∀ c ∈ cs, v.card/q ≤ c.card) ∧
      cs.length ≤ q ∧ (cs.map (fun c => cut e c c)).Pairwise Disjoint ∧
      (e \ inner e cs).card ≤ (v.card/q) * v.card * (v.card.log2 + 1) := by
  let h := v.card / q
  obtain ⟨l, rest, ht, hd, ok, _, hcut⟩ := extractCores_induced v e h hg
  let cs := l.map Prod.fst
  have hmap : cs.map (fun c => cut e c c) = l.map Prod.snd := by
    rw [List.map_map]; exact List.map_congr_left (fun z hz => (ok z hz).2.2.2.2.2.1.symm)
  have hsize (c : Nodes) (hc : c ∈ cs) : h+1 ≤ c.card := by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
    exact (ok z hz).2.2.2.1
  have fam : CoreFamily v e h cs := by
    refine ⟨hd, ?_, fun c hc => (show 2 ≤ h+1 by dsimp [h]; omega).trans (hsize c hc), ?_⟩
    · intro c hc
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
      exact (ok z hz).1
    · intro c hc
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
      apply expand_transfer (ok z hz).2.2.1
      intro x _ y _ hxy
      exact ht.subset_of_mem (List.mem_cons_of_mem rest (List.mem_map_of_mem hz)) hxy
  have hlen : cs.length * (h+1) ≤ v.card := calc
    _ = (cs.map (fun _ => h+1)).sum := by simp
    _ ≤ (cs.map Finset.card).sum := List.sum_le_sum hsize
    _ = (carriers cs).card := sum_card_carriers hd
    _ ≤ v.card := Finset.card_le_card (Enrich.carriers_subset fam)
  have hlen' : cs.length ≤ q := Nat.le_of_mul_le_mul_right
    (hlen.trans (Nat.lt_mul_div_succ v.card hq).le) (by omega : 0 < h+1)
  have ht' : Tiles (rest :: cs.map (fun c => cut e c c)) e := hmap ▸ ht
  have hdis := List.pairwise_cons.mp ht'.1
  refine ⟨cs, fam, fun c hc => (Nat.le_succ h).trans (hsize c hc), hlen', hdis.2, ?_⟩
  have he : rest ∪ inner e cs = e := ht'.2
  nth_rw 1 [← he]
  rw [Finset.union_sdiff_cancel_right (show Disjoint rest (inner e cs) from disjoint_union_iff.mpr hdis.1)]
  exact hcut

/-- Run the dense solver on each induced core separately, without paying for uncovered nodes. -/
theorem solve_inner (dense : DenseSolver) {v : Nodes} {e : Edges} {q : ℕ} {cs : List Nodes}
    (hg : IsGraph v e) (F : CoreFamily v e (v.card/q) cs)
    (hd : (cs.map (fun c => cut e c c)).Pairwise Disjoint)
    (hc : ∀ c ∈ cs, v.card/q ≤ c.card) (hcover : v.card ≤ (v.card/q)*(2*q))
    (hbudget : (2*q)^10000 ≤ v.card/q) : HasParts (inner e cs) (dense.choose * (carriers cs).card) := by
  have parts (c : Nodes) (hm : c ∈ cs) : HasParts (cut e c c) (dense.choose * c.card) := by
    apply dense.choose_spec c (cut e c c) (v.card/q) (2*q) [c] (graph_internal hg c)
    · refine ⟨by simp, by simp, by simpa using F.two c hm, ?_⟩
      simp only [List.mem_singleton, forall_eq]
      exact expand_transfer (F.expansion c hm) (fun _ hx _ hy he => mem_internal.mpr ⟨he, hx, hy⟩)
    · simp [carriers]
    · exact (Finset.card_le_card (F.sub c hm)).trans hcover
    · exact hbudget.trans (hc c hm)
  simpa only [List.sum_map_mul_left, sum_card_carriers F.pairwise_disjoint, inner] using
    hasParts_list_union hd parts

end E184.Local
