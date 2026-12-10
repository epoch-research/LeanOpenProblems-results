import Submission.Proof.Work.SafeLocal26
import Submission.Proof.Work.SafeSelect26

/-! # Two-ended safe endpoint strata over real semialgebraic supports

The cut holds uniformly on arbitrary eligible masks, even with colliding
coordinates or mass entirely on a cut polynomial. Direct payments, same-parent
walls and strict smaller-radius packets are kept separate.
-/
namespace Erdos1083.Safe26

open MvPolynomial PolarForest32 PolarClaims5 RealRank Finset
noncomputable section

variable {a b nx ny D hmax jmax : ℕ} {A ε η : ℝ} {F : Family a b} {i : F.ι}
  {s : Node F i nx ny D A ε hmax jmax} {O h j : ℕ} {w : Window s O h j}

/-- Dimension tests on positive-dimensional supports are required only on actual
nonempty opposite fibers of the selected mask. -/
def Screen.capX (r : Screen w) (tx : ℕ) := ∀ y,
  (∃ z ∈ r.E, z.2 = y) → dim {u | u ∈ w.U ∧ eval u (s.scene.px y) = 0} ≤ tx

def Screen.capY (r : Screen w) (ty : ℕ) := ∀ x,
  (∃ z ∈ r.E, z.1 = x) → dim {u | u ∈ w.V ∧ eval u (s.scene.py x) = 0} ≤ ty

private theorem relations_no_hit {ν κ β : Type*} {G : Finset ν} {src : ν → κ} {dst : ν → β}
    {p : κ → Pt h} {y : β} (hn : ¬∃ z ∈ G, dst z = y) (t d : ℕ) :
    Relations (probe G src dst p y) t d := by
  classical
  intro f
  refine ⟨1,one_ne_zero,by simp,?_⟩
  intro u hu
  obtain ⟨z,hz,_⟩ := mem_image.mp hu
  exact False.elim (hn ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2⟩)

/-- Full finite-fiber dictionaries from a uniform support format and the two
real-rank caps, no polynomial search involving finitely many endpoint coordinates. -/
theorem uniform_probes (nx ny D O : ℕ) : ∃ DX DY : ℕ,
    ∀ {a b hmax jmax : ℕ} {F : Family a b} {i : F.ι} {A ε : ℝ}
      {s : Node F i nx ny D A ε hmax jmax} {h j : ℕ} {w : Window s O h j}
      (r : Screen w) {tx ty : ℕ}, r.capX tx → r.capY ty →
      (∀ y ∈ F.Y i, Relations (probe r.E Prod.fst Prod.snd w.p y) tx DX) ∧
      (∀ x ∈ F.X i, Relations (probe r.E Prod.snd Prod.fst w.q x) ty DY) := by
  classical
  obtain ⟨DX,HX⟩ := uniform_projected_relations nx (max (O+1) D)
  obtain ⟨DY,HY⟩ := uniform_projected_relations ny (max (O+1) D)
  refine ⟨DX,DY,?_⟩
  intro a b hmax jmax F i A ε s h j w r tx ty capX capY
  constructor
  · intro y _
    by_cases hit : ∃ z ∈ r.E, z.2 = y
    · obtain ⟨z,hz,rfl⟩ := hit
      apply HX _ (w.fmtX.inter_zero (s.scene.degX z (s.sub (r.sub hz)))) _ (capX _ ⟨z,hz,rfl⟩) w.ex
      apply probe_subset_project
      intro v hv eq
      exact ⟨(r.ends v hv).1, eq ▸ s.scene.hitX v (s.sub (r.sub hv))⟩
    · exact relations_no_hit hit _ _
  · intro x _
    by_cases hit : ∃ z ∈ r.E, z.1 = x
    · obtain ⟨z,hz,rfl⟩ := hit
      apply HY _ (w.fmtY.inter_zero (s.scene.degY z (s.sub (r.sub hz)))) _ (capY _ ⟨z,hz,rfl⟩) w.ey
      apply probe_subset_project
      intro v hv eq
      exact ⟨(r.ends v hv).2, eq ▸ s.scene.hitY v (s.sub (r.sub hv))⟩
    · exact relations_no_hit hit _ _

/-- Prepared before all geometry and feasible schedule choices. This same entry
applies to externally screened positive-order masks with codimensions beyond one. -/
theorem uniform_packets (hp : Provider F ε) (hη : 0 < η) (nx ny D O m : ℕ) :
    ∃ N : ℕ, ∀ {i : F.ι} {A : ℝ} {hmax jmax : ℕ} {s : Node F i nx ny D A ε hmax jmax}
      {h j : ℕ} {w : Window s O h j} (r : Screen w), N ≤ F.R i → h ≤ m → j ≤ m →
      ∀ cx ≤ h, ∀ cy ≤ j, Nonempty (Polar24.Schedule a b h j cx cy) →
      r.capX (h-cx) → r.capY (j-cy) → Nonempty (Packet F r.E w.p w.q ε η N) := by
  obtain ⟨DX,DY,probes⟩ := uniform_probes nx ny D O
  obtain ⟨N,run⟩ := uniform_menu hp hη m DX DY
  refine ⟨N,?_⟩
  intro i A hmax jmax s h j w r hR hh hj cx hc cy hd sched capX capY
  obtain ⟨dx,dy⟩ := probes r capX capY
  exact run h hh j hj cx hc cy hd sched i hR r.E ((r.sub.trans s.sub).trans s.scene.sub) w.p w.q dx dy

/-- The global contraction on the safe ordinary endpoint mode. The external
cutter is exactly `Work.SafePackets24`'s proved `provider_of_schedule`. -/
theorem cuts (hA : 0 ≤ A) (hp : Provider F ε) (sched : Schedulable a b hmax jmax) :
    Cuts (strata F nx ny D hmax jmax A ε) ε := by
  intro _ d η hη
  obtain ⟨B,O,hB,select⟩ := uniform_selection nx ny D d
  have hB' : 0 < (B : ℝ) := by exact_mod_cast hB
  obtain ⟨N,run⟩ := uniform_packets hp (div_pos hη hB') nx ny D O (max hmax jmax)
  let Q := limits N O B hB A hA
  refine ⟨Q,?_⟩
  intro i hR s _ hd
  rcases select s hd with empty | t0
  · refine ⟨directCut s Q hη.le ∅ ?_ ?_⟩
    · simp only [card_empty,Nat.cast_zero]
      exact mul_nonneg Q.A_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · simp [empty]
  obtain ⟨t⟩ := t0
  have retained : (3/4:ℝ)/B*s.E.card ≤ t.debit.card + (3/4:ℝ)*t.R.card := by
    calc
      _ = (3/4:ℝ)*(s.E.card/B) := by ring
      _ ≤ (3/4:ℝ)*(t.debit.card + (t.R.card:ℝ)) := mul_le_mul_of_nonneg_left t.retained (by norm_num)
      _ ≤ _ := by have := Nat.cast_nonneg (α := ℝ) t.debit.card; linarith
  by_cases hzero : dim t.U = 0 ∨ dim t.V = 0
  · refine ⟨directCut s Q hη.le t.debit t.debit_bill ?_⟩
    simpa [Q, limits, t.R_empty hzero] using retained
  obtain ⟨hu,hv⟩ := not_or.mp hzero
  have hpos := Nat.pos_of_ne_zero hu
  have jpos := Nat.pos_of_ne_zero hv
  obtain ⟨ex,gx⟩ := exists_native_gate hpos
  obtain ⟨ey,gy⟩ := exists_native_gate jpos
  let w : Window s O (dim t.U) (dim t.V) :=
    ⟨t.U,t.V,t.subU,t.subV,t.fmtU,t.fmtV,ex,ey,gx,gy⟩
  let r : Screen w := ⟨t.R, t.R_sub,fun z hz => (t.ends z (t.mem_R.mp hz).1)⟩
  have hh := (dim_mono26 t.subU).trans s.hx
  have hj := (dim_mono26 t.subV).trans s.hy
  obtain ⟨pkt⟩ := run r hR (hh.trans (le_max_left ..)) (hj.trans (le_max_right ..))
    1 hpos 1 jpos (sched _ hh _ hj hpos jpos) t.capX t.capY
  exact ⟨r.cutOfPacket hB hA pkt t.debit t.debit_bill retained (by ring_nf; rfl)⟩

/-- No support node can exceed this original, ambient and budget dependent score. -/
theorem Node.score_le (s : Node F i nx ny D A ε hmax jmax) : s.score ≤
    (hmax+jmax)*(2^nx+2^ny+1)+2^nx+2^ny := by
  have hx : (active s.Sx).card ≤ 2^nx := by simpa using depth_bound s.Sx
  have hy : (active s.Sy).card ≤ 2^ny := by simpa using depth_bound s.Sy
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add s.hx s.hy)) hx) hy

end
end Erdos1083.Safe26
