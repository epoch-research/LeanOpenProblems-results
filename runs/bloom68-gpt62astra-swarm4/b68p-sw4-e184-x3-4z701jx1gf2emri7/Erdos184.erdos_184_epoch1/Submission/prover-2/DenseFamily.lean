import Submission.Frames
import Submission.CoreExtraction
import Submission.SingleCore

/-! # Counting and spending in a family of dense cores

Restricting to internal edges preserves each core's expansion. Spending edges of
bounded degree then costs at most that degree in expansion. When only internal
edges remain, each core pays for its own vertices in the single-core solver.
-/

namespace E184.Dense

private theorem disjoint_carriers {c : Nodes} {cs : List Nodes}
    (hd : ∀ d ∈ cs, Disjoint c d) : Disjoint c (carriers cs) := by
  induction cs with
  | nil => simp [carriers]
  | cons d cs ih =>
    obtain ⟨hcd, hcs⟩ := List.forall_mem_cons.mp hd
    exact Finset.disjoint_union_right.mpr ⟨hcd, ih hcs⟩

private theorem sum_card_carriers {cs : List Nodes} (hd : cs.Pairwise Disjoint) :
    (cs.map Finset.card).sum = (carriers cs).card := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨hc, hcs⟩ := List.pairwise_cons.mp hd
    change c.card + (cs.map Finset.card).sum = (c ∪ carriers cs).card
    rw [ih hcs, Finset.card_union_of_disjoint (disjoint_carriers hc)]

/-- Every core contains a vertex of degree at least `h`, so it has at least `h`
vertices. Count those vertices disjointly before cancelling the positive `h`. -/
theorem count_cores {v : Nodes} {e : Edges} {h : ℕ} {cs : List Nodes}
    (F : CoreFamily v e h cs) (cover : carriers cs = v) (hp : 0 < h) {q : ℕ}
    (hsize : v.card ≤ h * q) : cs.length ≤ q := by
  have hcard (c : Nodes) (hc : c ∈ cs) : h ≤ c.card := by
    have ht := F.two c hc
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < c.card)
    exact (expand_minDegree (F.expansion c hc) ht hx).trans (Finset.card_le_card (nbrs_subset c e x))
  apply Nat.le_of_mul_le_mul_left (c := h) _ hp
  calc
    h * cs.length = (cs.map (fun _ => h)).sum := by simp [Nat.mul_comm]
    _ ≤ (cs.map Finset.card).sum := List.sum_le_sum hcard
    _ = (carriers cs).card := sum_card_carriers F.pairwise_disjoint
    _ = v.card := by rw [cover]
    _ ≤ h * q := hsize

private theorem mem_inner_cut {q : Edge} {e : Edges} {cs : List Nodes} :
    q ∈ inner e cs ↔ ∃ c ∈ cs, q ∈ cut e c c := by
  constructor
  · intro h
    obtain ⟨_, hm, hq⟩ := mem_union_iff.mp h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    exact ⟨c, hc, hq⟩
  · rintro ⟨c, hc, hq⟩
    exact subset_union_of_mem (List.mem_map_of_mem hc) hq

/-- Internal edges belong to the original graph. -/
theorem inner_subset (e : Edges) (cs : List Nodes) : inner e cs ⊆ e := by
  intro q h
  obtain ⟨c, _, hq⟩ := mem_inner_cut.mp h
  exact cut_subset e c c hq

/-- Internal-edge selection commutes with deletion of an arbitrary edge set. -/
theorem inner_sdiff (e out : Edges) (cs : List Nodes) :
    inner (e \ out) cs = inner e cs \ out := by
  ext q
  simp only [mem_inner_cut, Finset.mem_sdiff, mem_cut]
  constructor
  · rintro ⟨c, hc, ⟨he, hn⟩, hxy⟩
    exact ⟨⟨c, hc, he, hxy⟩, hn⟩
  · rintro ⟨⟨c, hc, he, hxy⟩, hn⟩
    exact ⟨c, hc, ⟨he, hn⟩, hxy⟩

/-- Edges left in the internal bank are still all internal. -/
theorem remaining_inner (e out : Edges) (cs : List Nodes) :
    inner (inner e cs \ out) cs = inner e cs \ out := by
  rw [inner_sdiff]
  have hi : inner (inner e cs) cs = inner e cs := by
    apply Finset.Subset.antisymm (inner_subset ..)
    intro q hq
    obtain ⟨c, hc, hcut⟩ := mem_inner_cut.mp hq
    exact mem_inner_cut.mpr ⟨c, hc, mem_cut.mpr ⟨hq, (mem_cut.mp hcut).2⟩⟩
  rw [hi]

/-- The fixed-point condition for an internal bank survives further spending. -/
theorem bank_sdiff_inner {bank : Edges} {cs : List Nodes} (hbank : bank = inner bank cs)
    (used : Edges) : bank \ used = inner (bank \ used) cs := by
  rw [inner_sdiff, ← hbank]

/-- Remaining cross edges never become internal when other edges are spent. -/
theorem remaining_cross (e out : Edges) (cs : List Nodes) :
    inner ((e \ inner e cs) \ out) cs = ∅ := by
  rw [inner_sdiff, inner_sdiff, Finset.sdiff_self, Finset.empty_sdiff]

/-- All cuts testing expansion on `c` use only edges of `cut e c c`. -/
private theorem expand_of_keep {c : Nodes} {e f : Edges} {h : ℕ} (H : Expand c e h)
    (keep : cut e c c ⊆ f) : Expand c f h := by
  intro a ha hs
  apply (H a ha hs).trans (Finset.card_le_card ?_)
  intro q hq
  exact mem_cut.mpr ⟨keep (cut_mono Finset.Subset.rfl ha Finset.sdiff_subset hq), (mem_cut.mp hq).2⟩

/-- Spending edges of ambient degree at most `loss` costs at most `loss` in
expansion on every core, even if `used` is not a subset of `bank`. -/
theorem bank_after_spend {v : Nodes} {bank used : Edges} {h' h'' loss : ℕ} {cs : List Nodes}
    (F2 : CoreFamily v bank h' cs) (hloss : ∀ z ∈ v, (nbrs v used z).card ≤ loss)
    (hh : h'' ≤ h' - loss) : CoreFamily v (bank \ used) h'' cs := by
  refine ⟨F2.pairwise_disjoint, F2.sub, F2.two, ?_⟩
  intro c hc
  have hdeg (z : ℕ) (hz : z ∈ c) : (nbrs c used z).card ≤ loss :=
    (Finset.card_le_card (nbrs_mono (F2.sub c hc) Finset.Subset.rfl)).trans (hloss z (F2.sub c hc hz))
  have he := expand_sdiff (F2.expansion c hc) hdeg
  intro a ha hs
  exact (Nat.mul_le_mul_right _ hh).trans (he a ha hs)

/-- For the first withdrawal it suffices to bound the degree of the *internal*
part of `out`; none of its cross edges participate in a core's expansion. -/
theorem fresh_bank {v : Nodes} {e out : Edges} {h h' U : ℕ} {cs : List Nodes}
    (F : CoreFamily v e h cs) (hloss : ∀ z ∈ v, (nbrs v (out ∩ inner e cs) z).card ≤ U)
    (hh : h' ≤ h - U) : CoreFamily v (inner e cs \ out) h' cs := by
  have Fbank : CoreFamily v (inner e cs) h cs :=
    ⟨F.pairwise_disjoint, F.sub, F.two, fun c hc =>
      expand_of_keep (F.expansion c hc) (subset_union_of_mem (List.mem_map_of_mem hc))⟩
  simpa only [Finset.sdiff_inter_self_right] using bank_after_spend Fbank hloss hh

private theorem mem_induced {x y : ℕ} {e : Edges} {c : Nodes} :
    s(x,y) ∈ cut e c c ↔ s(x,y) ∈ e ∧ x ∈ c ∧ y ∈ c := by
  rw [mem_cut_pair]
  tauto

private theorem induced_disjoint (e : Edges) {c d : Nodes} (hd : Disjoint c d) :
    Disjoint (cut e c c) (cut e d d) := by
  apply Finset.disjoint_left.mpr
  intro q
  induction q using Sym2.inductionOn with
  | _ x y =>
    exact fun hc hd' => Finset.disjoint_left.mp hd (mem_induced.mp hc).2.1 (mem_induced.mp hd').2.1

/-- Apply the uniform single-core estimate with the common order bound `v.card`,
but sum its cost against the actual, pairwise disjoint core sizes. -/
theorem solve_inside {v : Nodes} {e : Edges} {h b : ℕ} {cs : List Nodes}
    (F : CoreFamily v e h cs) (cover : carriers cs = v) (hin : e = inner e cs)
    (hg : IsGraph v e) (hb : 4096 ≤ b) (hsize : v.card ≤ b ^ 1001) (hh : b ^ 997 ≤ h) :
    HasParts e (single_core.choose * v.card) := by
  have parts (c : Nodes) (hc : c ∈ cs) : HasParts (cut e c c) (single_core.choose * c.card) := by
    have hgc : IsGraph c (cut e c c) := by
      intro x y hxy
      obtain ⟨he, hx, hy⟩ := mem_induced.mp hxy
      exact ⟨hx, hy, (hg he).2.2⟩
    exact single_core.choose_spec c (cut e c c) v.card b h hgc
      (expand_of_keep (F.expansion c hc) Finset.Subset.rfl) (F.two c hc)
      (Finset.card_le_card (F.sub c hc)) hb hsize hh
  have hd : (cs.map (fun c => cut e c c)).Pairwise Disjoint :=
    List.pairwise_map.mpr (F.pairwise_disjoint.imp (induced_disjoint e))
  have hp : HasParts (inner e cs) (cs.map (fun c => single_core.choose * c.card)).sum :=
    hasParts_list_union hd parts
  simpa only [← hin, List.sum_map_mul_left, sum_card_carriers F.pairwise_disjoint, cover] using hp

end E184.Dense
