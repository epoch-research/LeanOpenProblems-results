import Submission.L.Tools
noncomputable section
namespace Erdos104.L
open Erdos104 D A M W T Z H P Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι}

theorem Lab.bound (h : Lab Y ι) : ∃ B : ℝ, 0 < B ∧
    ∀ᶠ i in Y.U, ∀ p ∈ (Y.s i).P, ‖h.vec i p‖ ≤ B := by
  choose b hb he using fun j => (h.ok j).bound
  have hle (j : ι) : b j ≤ ∑ k, b k :=
    Finset.single_le_sum (fun k _ => (hb k).le) (Finset.mem_univ j)
  have hp := (hb h.o).trans_le (hle h.o)
  refine ⟨_, hp, ?_⟩
  filter_upwards [eventually_all.mpr he] with i hi p hmem
  refine (pi_norm_le_iff_of_nonneg hp.le).mpr fun j => ?_
  rw [Real.norm_eq_abs]
  exact (hi j p hmem).trans (hle j)

theorem Lab.region (h : Lab Y ι) (hh : EquippedLab h C) : ∃ B : ℝ, 0 < B ∧
    ∀ l : Line z, ‖h.val l‖ ≤ B := by
  obtain ⟨B, hp, hb⟩ := h.bound
  refine ⟨B, hp, fun l => le_of_tendsto (observe hh l.home_probe).norm ?_⟩
  filter_upwards [Y.t.inherit.eventually hb, l.home_probe.mem] with i hi hm
  exact hi _ (mem_row.mp hm).1

theorem Lab.sees (hh : EquippedLab h C) (z : Lens Y C F) : Observed (fun l : Line z => h.val l) := by
  exact ⟨fun i v => h.vec (parent i) ((z.atI i).home v), fun l => observe hh l.home_probe⟩

theorem Lab.locate (hh : EquippedLab h C) {P : Line z → Prop} (hs : Thick P)
    {r : R} {H : ℝ} (hp : ∀ l, P l → l.Active ∧ l.role = r ∧ |l.b| ≤ H) :
    ∃ x, h.Supp z r x ∧ ∀ ε : ℝ, 0 < ε → Thick fun l => P l ∧ dist (h.val l) x < ε := by
  obtain ⟨B, _, hb⟩ := h.region (z := z) hh
  obtain ⟨x, _, hx⟩ := Erdos104.H.locate (Lab.sees hh z) hs (isCompact_closedBall (0 : Vec ι) B)
    (fun l _ => Metric.mem_closedBall.mpr (by simpa using hb l))
  refine ⟨x, ⟨H, fun ε he => (hx ε he).mono ?_⟩, hx⟩
  rintro l ⟨hl, hd⟩
  obtain ⟨ha, hr, hB⟩ := hp l hl
  exact ⟨ha, hr, hB, hd⟩

theorem Lab.inhabited (hh : EquippedLab h C) (z : Lens Y C F) (r : R) : ∃ x, h.Supp z r x := by
  obtain ⟨_, _, hd⟩ := H.diverse z
  obtain ⟨x, hx, _⟩ := Lab.locate hh (hd r 1 one_pos).1 (r := r) (H := 1) (by
    rintro l ⟨ha, hr, hb⟩
    exact ⟨ha, hr, (show |l.b| < 1 by simpa [closedTo] using hb).le⟩)
  exact ⟨x, hx⟩

-- Closed constraints on active tags of a given role persist on its support.
private lemma supp_closed {r : R} {x : Vec ι} (hx : h.Supp z r x)
    {S : Set (Vec ι)} (hc : IsClosed S)
    (hp : ∀ l : Line z, l.Active → l.role = r → h.val l ∈ S) : x ∈ S := by
  obtain ⟨_, hw⟩ := hx
  apply hc.closure_subset
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  obtain ⟨l, ha, hr, _, hd⟩ := (hw ε he).witness
  exact ⟨h.val l, hp l ha hr, by rwa [dist_comm]⟩

theorem Lab.pole (hh : EquippedLab h C) {r : R} {x : Vec ι} (hx : h.Supp z r x) :
    x h.o = 1 ∧ |x h.m| ≤ a.K := by
  constructor
  · exact supp_closed hx (isClosed_eq (continuous_apply h.o) continuous_const)
      fun _ ha _ => (Erdos104.L.normed hh ha).1
  · refine supp_closed hx (isClosed_le (continuous_apply h.m).abs continuous_const) ?_
    intro l ha _
    change |h.val l h.m| ≤ a.K
    rw [(Erdos104.L.normed hh ha).2]
    exact l.mag

theorem Lab.gap (hh : EquippedLab h C) {i j : R} {x y : Vec ι} (hx : h.Supp z i x)
    (hy : h.Supp z j y) (hij : i ≠ j) : 1 ≤ a.K * |x h.m - y h.m| := by
  refine supp_closed hx (S := {u | 1 ≤ a.K * |u h.m - y h.m|})
    (isClosed_le continuous_const (by fun_prop)) ?_
  intro l ha hi
  refine supp_closed hy (S := {v | 1 ≤ a.K * |h.val l h.m - v h.m|})
    (isClosed_le continuous_const (by fun_prop)) ?_
  intro t hb hj
  change 1 ≤ a.K * |h.val l h.m - h.val t h.m|
  rw [(Erdos104.L.normed hh ha).2, (Erdos104.L.normed hh hb).2]
  exact Line.sep (by rwa [hi, hj])

end Erdos104.L
