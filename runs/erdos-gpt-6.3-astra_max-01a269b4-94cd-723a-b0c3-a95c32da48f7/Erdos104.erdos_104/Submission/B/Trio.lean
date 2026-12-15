import Submission.B.Base
noncomputable section
namespace Erdos104.B
open Erdos104 D A M W T Z H P L Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z}

lemma Trio.role (t : Trio z) (j : R) : (t.lines j).role = j := by
  obtain ⟨i, hi, hj⟩ := ((t.lines j).fixed.and t.matchV).exists
  rw [← hi, ← hj j]

-- The slot from j to j+1 lies at the marked point, on the j-th row.
private lemma slot_pt (t : Trio z) (j : R) :
    ∀ᶠ i in z.U, (z.atI i).x (slot (t.e i) j) = (z.atI i).pt (t.e i) :=
  t.mem.mono fun _ hi => H.TwoAux.vertex_pt hi (L.diff j)

private lemma slot_probe (t : Trio z) (j : R) :
    Probe (t.lines j) (fun i => slot (t.e i) j) := by
  obtain ⟨H,hH⟩ := t.loc
  refine ⟨?_, H, ?_⟩
  · filter_upwards [t.mem,t.matchV] with i hi hj
    exact mem_row.mpr ⟨(z.atI i).page.marks.pair hi (L.diff j), hj j⟩
  · filter_upwards [hH,slot_pt t j] with i hi hj
    rwa [hj]

lemma Trio.active (t : Trio z) (j : R) : (t.lines j).Active := by
  apply (slot_probe t j).active.mp
  filter_upwards [t.mem,Y.t.inherit.eventually Y.live.sub] with i hi hs
  exact hs.1 (Finset.mem_biUnion.mpr ⟨t.e i,hi,in_dots _ _⟩)

lemma Trio.inc (t : Trio z) (j : R) : t.pt.2 = (t.lines j).m * t.pt.1 + (t.lines j).b :=
  (slot_probe t j).inc (t.loc.tend.congr' ((slot_pt t j).mono fun _ hi => hi.symm))

-- The slot's charge is bounded by that of a fixed patch. At each standard k,
-- request enough accuracy in the parent stream to cancel this entire budget.
private lemma err_zero (t : Trio z) {f : Pay} (hf : Paid Y C f) :
    Tendsto (fun i => err Y f (parent i) (t.e i)) z.U (𝓝 0) := by
  obtain ⟨H,hH⟩ := (slot_probe t 0).loc
  obtain ⟨B,hB,hpatch⟩ := z.patch H
  have hBp : 0 < B := zero_lt_one.trans_le hB
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε/2
  have hδ : 0 < δ := half_pos hε
  have fine := Y.t.before (P := fun j n => ∀ e ∈ Y.E n,
      |err Y f n e| ≤ δ / (B * (j:ℝ)^2) * C n (slot e 0)) (by
    intro j hj
    have : 0 < j := by omega
    exact hf.fine _ (by positivity))
  filter_upwards [t.mem,(slot_probe t 0).mem,hH,hpatch,z.charge,fine] with
    i he hm hl hcost hc herr
  have hp : slot (t.e i) 0 ∈ (z.atI i).patch H := View.mem_patch.mpr ⟨(mem_row.mp hm).1,hl⟩
  have hbd : C (parent i) (slot (t.e i) 0) ≤ B * (k i:ℝ)^2 :=
    (Finset.single_le_sum (f := C (parent i))
      (fun p h => zero_le_one.trans (hc p (View.mem_patch.mp h).1)) hp).trans hcost
  have hk : 0 < k i := by unfold k; omega
  have hd : 0 < B * (k i:ℝ)^2 := by positivity
  rw [Real.dist_eq,sub_zero]
  exact ((herr _ he).trans ((mul_le_mul_of_nonneg_left hbd (div_pos hδ hd).le).trans
    (div_mul_cancel₀ δ hd.ne').le)).trans_lt (half_lt_self hε)

private lemma coord_rel (t : Trio z) (hh : EquippedLab h C) (q : ι) :
    L.rel (fun j => (t.lines j).m) (fun j => h.val (t.lines j) q) = 0 := by
  have hm (j : R) : Tendsto (fun i => L.read (L.slope Y) (parent i) (t.e i) j) z.U
      (𝓝 (t.lines j).m) := by
    refine (t.lines j).slope.congr' ?_
    exact t.matchV.mono fun i hi => congrArg (z.atI i).m (hi j).symm
  have hv (j : R) : Tendsto (fun i => L.read (h.h q) (parent i) (t.e i) j) z.U
      (𝓝 (h.val (t.lines j) q)) := tendsto_pi_nhds.mp (observe hh (slot_probe t j)) q
  have ht := ((((hm 1).sub (hm 2)).mul (hv 0)).add (((hm 2).sub (hm 0)).mul (hv 1))).add
    (((hm 0).sub (hm 1)).mul (hv 2))
  exact tendsto_nhds_unique ht (err_zero t (hh.paid q))

lemma Trio.rel (t : Trio z) (hh : EquippedLab h C) (u : Vec ι) :
    L.rel (fun j => (t.lines j).m) (fun j => u ⬝ᵥ h.val (t.lines j)) = 0 := by
  simp only [L.rel,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun q _ => ?_
  have hq := coord_rel t hh q
  unfold L.rel at hq
  linear_combination u q * hq

lemma Along.data {t : Trio z} (ha : Along t l) : (t.lines l.role).m = l.m ∧
    (t.lines l.role).b = l.b ∧ ∀ {ι : Type} [Fintype ι] (h : Lab Y ι),
      h.val (t.lines l.role) = h.val l := by
  have eq (f : Cost) : (t.lines l.role).val f = l.val f := by
    unfold Line.val limU limUnder
    apply congrArg lim
    apply Filter.map_congr
    filter_upwards [t.matchV,ha] with i hi hl
    exact congrArg (f i) ((hi l.role).symm.trans hl)
  refine ⟨eq _,eq _,?_⟩
  intro ι _ h
  funext q
  exact eq (fun i v => h.h q (parent i) ((z.atI i).home v))

end Erdos104.B
