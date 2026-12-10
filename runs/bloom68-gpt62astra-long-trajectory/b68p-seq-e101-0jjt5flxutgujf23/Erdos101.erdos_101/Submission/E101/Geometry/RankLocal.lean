import Submission.E101.Geometry.RankLocalIterate

/-!
# A local fatness test: the diameter upper bound and an actual time witness

* `Pass.local_witness` starts with just tile tests and site certificates. The
  two returned **integer addresses** are occupied cells of the central half.
  Their physical points lie on one actual integer middle knot, in strict
  forward time order, with opposite rank gaps `≥ spacing d U * W.r`.
* `Pass.diam_from_seed`: the diameter of the **entire closed real-rank image**
  is at most `factor V s ^ (4*W.q)` times the time separation. The reciprocal
  `timeFraction` is positive and independent of the arity and absolute side.
* `local_fatness_of_bills` is the physical-site interface: pass the source
  sites, their three hits, and the lower bit and upper (possibly larger) flag
  bill tests. Both chosen points belong to that same source finset. It also
  returns the physical area bound via `WireBank.area_rankImage_ge_of_sites`. No flag *construction* is required here.

`W.a` is the southwest corner of `3S` in tile units; `W.q=4*W.b`,
`W.r=W.q*W.h`. Only `Fine` depends on the choice of resolution, and
`exists_dyadic_resolution` chooses it from the two densities alone.
-/
namespace E101.RankLocal
noncomputable section
open Finset RankBill MeasureTheory

/-- Uniform choice of sufficiently fine mesh is possible before looking at
any board, even if the resolution must be dyadic. -/
theorem exists_dyadic_resolution {d U : ℝ} (hd : 0 < d) (hU : 1 ≤ U) :
    ∃ e : ℕ, ∀ W : Window, 2^e ≤ W.q → Fine W d U := by
  let k := spacing d U
  have hk : 0 < k := div_pos hd (mul_pos (by norm_num) (zero_lt_one.trans_le hU))
  let threshold := max (4/k) (2*(10*U+2)/(d*k))
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt threshold (by norm_num : (1:ℝ)<2)
  refine ⟨e, fun W hW => ?_⟩
  have hq : threshold ≤ W.q := he.le.trans (by exact_mod_cast hW)
  have h₁ := (div_le_iff₀ hk).mp ((le_max_left ..).trans hq)
  have h₂ := (div_le_iff₀ (mul_pos hd hk)).mp ((le_max_right ..).trans hq)
  exact ⟨hd,hU,by change 4 ≤ k*W.q; linarith only [h₁],by change _ < d*(k*W.q/2); linarith only [h₂]⟩

def factor (V s : ℝ) := max (2*V) (1+margin V s)
def timeFraction (V s : ℝ) (q : ℕ) := (factor V s ^ (4*q))⁻¹

variable {G : Chart} {W : Window} {F : Finset Addr} {d U V s : ℝ}

theorem Speeds.one_le_factor (v : Speeds G V s) : 1 ≤ factor V s :=
  (le_add_of_nonneg_right v.margin_nonneg).trans (le_max_right ..)

theorem Speeds.fraction_pos (v : Speeds G V s) (q : ℕ) : 0 < timeFraction V s q :=
  inv_pos.mpr (pow_pos (zero_lt_one.trans_le v.one_le_factor) _)

/-- The closed rank rectangle of `S`, with the address offset undone. -/
def Chart.square (G : Chart) (W : Window) : RankRect := G.box (W.S.scale W.h)
  (Nat.mul_le_mul_right W.h (Nat.le_add_right ..)) (Nat.mul_le_mul_right W.h (Nat.le_add_right ..))

theorem rank_mem_square {p : Addr} (hp : p ∈ occupied F (W.central.scale W.h)) :
    G.rank p ∈ (G.square W).carrier := G.mem_box.mpr ((W.central_fits.scale W.h).vertices
      ((W.central.scale W.h).cells_subset_vertices (mem_occupied.mp hp).1))

/-- The nontrivial direction: an upper bound on the diameter of `S`, not just
on the spanned or rounded-in rectangle. -/
theorem Pass.diam_from_seed (H : Pass G W F d U) (f : Fine W d U) (v : Speeds G V s) {p z : Addr}
    (h : Seed G W F d U p z) : Metric.diam (G.A.rankImage G.B G.ab (G.square W)) ≤
    factor V s ^ (4*W.q) * ((G.point z).1 - (G.point p).1) := by
  let R := W.S.scale W.h
  let T := (G.point z).1 - (G.point p).1
  have ht : 0 ≤ T := sub_nonneg.mpr h.forward.le
  have hx : R.xLo ≤ R.xHi := Nat.mul_le_mul_right W.h (Nat.le_add_right ..)
  have hy : R.yLo ≤ R.yHi := Nat.mul_le_mul_right W.h (Nat.le_add_right ..)
  have hc := zero_le_one.trans v.one_le_factor
  have hm := pow_le_pow_left₀ (by linarith [v.margin_nonneg]) (le_max_right (2*V) (1+margin V s)) (2*W.q)
  calc
    _ ≤ 2*(max 1 (max |G.aLo| |G.bHi|)*G.span R) := G.A.diam_rankImage_le G.B G.ab (G.square W)
    _ ≤ (2*V)*((1+margin V s)^(2*W.q)*T) := by
      rw [← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left v.K_le (by norm_num)) (H.span_from_seed f v h)
        (G.span_nonneg (R := R) hx hy) (by have := v.one; positivity)
    _ ≤ factor V s * (factor V s ^ (2*W.q)*T) := mul_le_mul (le_max_left ..)
      (mul_le_mul_of_nonneg_right hm ht) (mul_nonneg (pow_nonneg (by linarith [v.margin_nonneg]) _) ht) hc
    _ = factor V s ^ (2*W.q+1) * T := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ v.one_le_factor (by have := W.qpos; omega)) ht

/-- A single pair of designated integer sites witnesses *all* the conclusions.
`early_mem`, `late_mem` include both central-half and site-finset membership;
`wide`, `tall` use signed differences in the indicated opposite directions. -/
structure Witness (G : Chart) (W : Window) (F : Finset Addr) (d U V s : ℝ) (p z : Addr)
    (u : Fin (G.k+1)) : Prop extends Seed G W F d U p z where
  early_hit : G.C.Y u (G.point p).1 = (G.point p).2
  late_hit : G.C.Y u (G.point z).1 = (G.point z).2
  duration : timeFraction V s W.q * Metric.diam (G.A.rankImage G.B G.ab (G.square W)) ≤
    (G.point z).1 - (G.point p).1

theorem Pass.local_witness (H : Pass G W F d U) (f : Fine W d U) (v : Speeds G V s) :
    ∃ p z u, Witness G W F d U V s p z u := by
  obtain ⟨p,z,h⟩ := H.exists_seed f
  have hp := H.sites p (mem_occupied.mp h.early_mem).2
  have hz := H.sites z (mem_occupied.mp h.late_mem).2
  have eqk := G.same_knot hp hz h.common
  refine ⟨p,z,G.knot p,h, G.C.Y_upperKnot (G.site_spec hp).1, ?_, ?_⟩
  · rw [eqk]; exact G.C.Y_upperKnot (G.site_spec hz).1
  · exact (inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans_le v.one_le_factor) _)).mpr (H.diam_from_seed f v h)

/-- Drop the integer decorations when supplying the witness argument to
`WireBank.sum_diam_sq_le_of_time_witnesses`. -/
theorem Witness.time_bill {p z u} (h : Witness G W F d U V s p z u) :
    ∃ r ∈ (G.square W).carrier, ∃ r' ∈ (G.square W).carrier, ∃ k : ℝ,
      G.C.realY k (G.A.meetPoint G.B G.ab r).1 = (G.A.meetPoint G.B G.ab r).2 ∧
      G.C.realY k (G.A.meetPoint G.B G.ab r').1 = (G.A.meetPoint G.B G.ab r').2 ∧
      timeFraction V s W.q * Metric.diam (G.A.rankImage G.B G.ab (G.square W)) ≤
      (G.A.meetPoint G.B G.ab r').1 - (G.A.meetPoint G.B G.ab r).1 := by
  refine ⟨G.rank p, rank_mem_square h.early_mem, G.rank z, rank_mem_square h.late_mem, u.val, ?_, ?_, h.duration⟩
  · rw [WireBank.realY_natCast]; exact h.early_hit
  · rw [WireBank.realY_natCast]; exact h.late_hit

/-- The same pair pays for area, using the already-checked three-bank tent
estimate in its *containing* square. -/
theorem Witness.fatness {p z u} (h : Witness G W F d U V s p z u) (v : Speeds G V s) :
    (s*(timeFraction V s W.q)^2/4) * (Metric.diam (G.A.rankImage G.B G.ab (G.square W)))^2 ≤
      volume.real (G.A.rankImage G.B G.ab (G.square W)) := by
  have harea := G.A.area_rankImage_ge_of_sites G.B G.ab G.C (G.square W)
    (rank_mem_square h.early_mem) (rank_mem_square h.late_mem) u.val v.pos v.ac v.cb
    (by simpa only [WireBank.realY_natCast, Chart.point] using h.early_hit) (by simpa only [WireBank.realY_natCast, Chart.point] using h.late_hit)
    h.forward.le
  have ht := pow_le_pow_left₀ (mul_nonneg (v.fraction_pos _).le Metric.diam_nonneg) h.duration 2
  calc
    _ = s*(timeFraction V s W.q * Metric.diam (G.A.rankImage G.B G.ab (G.square W)))^2/4 := by ring
    _ ≤ s*((G.point z).1 - (G.point p).1)^2/4 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht v.pos.le) (by norm_num)
    _ ≤ _ := harea

/-- Bit version of the lower test, for boards exposing both tests as masses. -/
def siteBit (F : Finset Addr) (p : Addr) : ℝ := if p ∈ F then 1 else 0

theorem mass_siteBit (F : Finset Addr) (R : Rect) : R.mass (siteBit F) = ((occupied F R).card:ℝ) :=
  sum_boole _ _

/-- Adapter for a real tariff on absolute unit addresses. No per-cell cap on
`w` is required. Only local domination on the tested tiles is needed. -/
theorem Pass.of_bills (hs : ∀ p ∈ F, G.Site p) {w : Addr → ℝ}
    (hb : ∀ a ∈ W.triple.cells, d*(W.h:ℝ)^2 ≤ (Rect.tile W.h a).mass (siteBit F))
    (hw : TileBound W.triple W.h w U)
    (hle : ∀ p ∈ (W.triple.scale W.h).cells, (bill G.count p:ℝ) ≤ w p) : Pass G W F d U :=
  ⟨hs,fun a ha => (hb a ha).trans_eq (mass_siteBit ..),hw.of_le hle⟩

/-- Physical interface for a source finite board. It returns actual members of
`sites`, not arbitrary triple meetings inferred from the two count bills. In
particular a fourth labelled witness stored at each member is preserved. -/
theorem local_fatness_of_bills (G : Chart) (W : Window) (sites : Finset (ℝ × ℝ))
    (hs : ∀ z ∈ sites, G.A.Hits z ∧ G.B.Hits z ∧ G.C.Hits z) (f : Fine W d U) (v : Speeds G V s)
    {w : Addr → ℝ}
    (hb : ∀ a ∈ W.triple.cells, d*(W.h:ℝ)^2 ≤ (Rect.tile W.h a).mass (siteBit (G.A.paddedSites G.B G.o sites)))
    (hw : TileBound W.triple W.h w U)
    (hle : ∀ p ∈ (W.triple.scale W.h).cells, (bill G.count p:ℝ) ≤ w p) :
    let F := G.A.paddedSites G.B G.o sites
    ∃ p z u, Witness G W F d U V s p z u ∧ G.point p ∈ sites ∧ G.point z ∈ sites ∧
      (s*(timeFraction V s W.q)^2/4) * (Metric.diam (G.A.rankImage G.B G.ab (G.square W)))^2 ≤
      volume.real (G.A.rankImage G.B G.ab (G.square W)) := by
  intro F
  have spec (p) (hp : p ∈ F) : G.Site p ∧ G.point p ∈ sites := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    obtain ⟨ha,hb',hc⟩ := hs z hz
    refine ⟨⟨z,ha,hb',hc,rfl⟩,?_⟩; rwa [G.point_address ha hb']
  obtain ⟨p,z,u,h⟩ := (Pass.of_bills (fun p hp => (spec p hp).1) hb hw hle).local_witness f v
  exact ⟨p,z,u,h,(spec _ (mem_occupied.mp h.early_mem).2).2,(spec _ (mem_occupied.mp h.late_mem).2).2,h.fatness v⟩

end
end E101.RankLocal
