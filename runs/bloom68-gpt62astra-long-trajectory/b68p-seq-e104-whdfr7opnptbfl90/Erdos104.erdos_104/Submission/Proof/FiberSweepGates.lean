import Submission.Proof.FiberSweepSurface

/-! Two local building blocks for a strand script. A compact simple sheet
persists as a graph over a whole horizontal interval, not just at one label.
At an exceptional point, nearby vertical gates have at most three entries;
nonvertical sides of the box can be chosen to have no zeros. -/
namespace Research104.FiberSweep.Polar
noncomputable section
open Set Filter MvPolynomial
open scoped Classical Topology
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

theorem uniform_pos {K A : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace A]
    (f : K × A → ℝ) (cf : Continuous f) {a : A} (at0 : ∀ k, 0<f (k,a)) :
    {t | ∀ k, 0<f (k,t)} ∈ 𝓝 a := by
  obtain ⟨U,V,_,op,hU,hV,box⟩ := generalized_tube_lemma (isCompact_univ : IsCompact (Set.univ : Set K))
    (isCompact_singleton (x := a)) (isOpen_lt continuous_const cf)
    (show Set.univ ×ˢ {a} ⊆ {z | 0<f z} by rintro ⟨k,b⟩ ⟨_,rfl⟩; exact at0 _)
  exact mem_of_superset (op.mem_nhds (hV (mem_singleton a))) fun t ht k => box ⟨hU (Set.mem_univ _),ht⟩

theorem radius {A : Set ℝ} {x : ℝ} (h : A ∈ 𝓝 x) : ∃ r>0, Icc (x-r) (x+r) ⊆ A := by
  obtain ⟨a,ha,sub⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨a/2,half_pos ha,fun y hy => sub ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hy.1,hy.2]

/-- Given a compact regular branch at `t₀`, extend it throughout a common
slab. `K` may be a whole closed horizontal interval. For a negative polar
slope apply this to the negative polynomial. There is no singularity test at
unrelated roots of the specialized univariate polynomial. -/
theorem regular_band {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (F : P4) (x : ℝ×K → Point) (cx : Continuous x) (t₀ : ℝ)
    (root : ∀ k, eval (x (t₀,k)) F=0) (der : ∀ k, 0<eval (x (t₀,k)) (pderiv 3 F))
    {ε : ℝ} (he : 0<ε) : ∃ b ∈ Ioo 0 ε, ∃ a>0,
      ∃ r : Icc (t₀-a) (t₀+a) × K → ℝ, Continuous r ∧ ∀ y,
        r y ∈ Ioo (-b) b ∧ eval (shift (x (y.1,y.2)) (r y)) F=0 ∧
        0<eval (shift (x (y.1,y.2)) (r y)) (pderiv 3 F) ∧ ∀ v ∈ Icc (-b) b, eval (shift (x (y.1,y.2)) v) F=0 → v=r y := by
  let Y (z : K×(ℝ×ℝ)) := shift (x (z.2.1,z.1)) z.2.2
  have cy : Continuous Y := by unfold Y shift; fun_prop
  have h := uniform_pos (fun z => eval (Y z) (pderiv 3 F)) ((pderiv 3 F).continuous_eval.comp cy)
    (a := (t₀,0)) (by simpa [Y,shift] using der)
  obtain ⟨U,hU,V,hV,tube⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨b₀,hb₀,inc⟩ := radius hV
  let b := min b₀ (ε/2)
  have hb : 0<b := lt_min hb₀ (half_pos he)
  have sub (v : ℝ) (hv : v ∈ Icc (-b) b) : v ∈ V := inc (by simp only [zero_sub,zero_add]; exact ⟨(neg_le_neg (min_le_left ..)).trans hv.1,hv.2.trans (min_le_left ..)⟩)
  have mono (t : ℝ) (ht : t ∈ U) (k : K) : StrictMonoOn (fun r => eval (shift (x (t,k)) r) F) (Icc (-b) b) := by
    simp_rw [←profile_val]; apply strictMonoOn_of_deriv_pos (convex_Icc ..) (Polynomial.continuous _).continuousOn
    intro r hr; rw [Polynomial.deriv,profile_der]; exact @tube (t,r) ⟨ht,sub r (interior_subset hr)⟩ k
  have sign (k : K) : eval (shift (x (t₀,k)) (-b)) F<0 ∧ 0<eval (shift (x (t₀,k)) b) F := by
    have n := mono t₀ (mem_of_mem_nhds hU) k
    have ab : -b≤b := by linarith
    have at0 : eval (shift (x (t₀,k)) 0) F=0 := by simp [shift,root]
    exact ⟨at0 ▸ n (left_mem_Icc.mpr ab) ⟨by linarith,hb.le⟩ (by linarith),
      at0 ▸ n ⟨by linarith,hb.le⟩ (right_mem_Icc.mpr ab) hb⟩
  let Z (r : ℝ) (y : K×ℝ) := eval (Y (y.1,(y.2,r))) F
  have cz (r) : Continuous (Z r) := F.continuous_eval.comp (cy.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
  have pos := uniform_pos (Z b) (cz b) (fun k => (sign k).2)
  have neg := uniform_pos (fun y => -Z (-b) y) (cz _).neg (fun k => neg_pos.mpr (sign k).1)
  obtain ⟨a,ha,subset⟩ := radius (inter_mem hU (inter_mem pos neg))
  let A := Icc (t₀-a) (t₀+a)
  let g (z : (A×K)×ℝ) := eval (shift (x (z.1.1,z.1.2)) z.2) F
  have cg : Continuous g := F.continuous_eval.comp (by unfold shift; fun_prop)
  have n (z : A×K) := mono _ (subset z.1.property).1 z.2
  obtain ⟨r,cr,ok⟩ := bracket_root g cg (by linarith : -b<b)
    (fun z => neg_pos.mp ((subset z.1.property).2.2 z.2)) (fun z => (subset z.1.property).2.1 z.2) n
  exact ⟨b,⟨hb,(min_le_right ..).trans_lt (half_lt_self he)⟩,a,ha,r,cr,fun z => ⟨(ok z).1,(ok z).2,
    @tube ((z.1:ℝ),r z) ⟨(subset z.1.property).1,sub _ (Ioo_subset_Icc_self (ok z).1)⟩ z.2,fun v hv eq => (n z).injOn hv (Ioo_subset_Icc_self (ok z).1) (eq.trans (ok z).2.symm)⟩⟩

def jet (k : ℕ) (F : P4) := (fun p : P4 => pderiv 3 p)^[k] F
private def diff (k : ℕ) (f : Polynomial ℝ) := Polynomial.derivative^[k] f

private theorem eval_jet (k : ℕ) (F : P4) (x : Point) (r : ℝ) :
    (diff k (profile x F)).eval r=eval (shift x r) (jet k F) := by
  have commute (p : P4) : (profile x p).derivative=profile x (pderiv 3 p) := by
    apply Polynomial.funext; intro v; rw [profile_der,profile_val]
  induction k generalizing F with
  | zero => exact profile_val ..
  | succ k ih => change (diff k _).eval r=eval _ (jet k _); rw [commute,ih]

private theorem diff_zero (k : ℕ) : diff k 0=0 := by induction k with | zero => rfl | succ k ih => simp [diff,Function.iterate_succ_apply] at *

/-- Localized repeated Rolle; the domain is an interval, not the entire
fiber. Other real roots of arbitrarily high multiplicity are harmless. -/
theorem gate_card (k : ℕ) (p : Polynomial ℝ) {a b : ℝ} (hab : a≤b) (nd : ∀ r ∈ Icc a b, (diff k p).eval r ≠ 0)
    (T : Finset ℝ) (roots : ∀ r ∈ T, r ∈ Icc a b ∧ p.eval r=0) : T.card ≤ k := by
  induction k generalizing p T with
  | zero => exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun r hr => nd _ (roots r hr).1 (roots r hr).2) |>.le
  | succ k ih =>
    have nz : p.derivative ≠ 0 := fun e => nd a (left_mem_Icc.mpr hab) (by change (diff k p.derivative).eval a=0; rw [e,diff_zero,Polynomial.eval_zero])
    let S := p.derivative.roots.toFinset.filter (· ∈ Icc a b)
    have inter : T.card ≤ (S\T).card+1 := by
      apply Finset.card_le_sdiff_of_interleaved; intro x hx y hy lt _
      obtain ⟨v,hv,e⟩ := exists_deriv_eq_zero lt p.continuousOn ((roots _ hx).2.trans (roots _ hy).2.symm)
      rw [Polynomial.deriv] at e; exact ⟨v,Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr e),
        (roots _ hx).1.1.trans hv.1.le,hv.2.le.trans (roots _ hy).1.2⟩,hv⟩
    have step := ih p.derivative nd S fun r hr => ⟨(Finset.mem_filter.mp hr).2,(Polynomial.mem_roots nz).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hr).1)⟩
    exact inter.trans (Nat.succ_le_succ ((Finset.card_le_card Finset.sdiff_subset).trans step))

/-- A local rectangle around a possibly singular event. Horizontal faces
are root-free and *each* vertical line in the box has ≤k distinct roots,
including for nearby base values. `shared_surface` ensures `k≤3` is possible
at every point of interest. Centers for the shifted height coordinate may be
kept fixed when applying this neighborhood conclusion. -/
theorem event_gates (F : P4) (x : Point) {k : ℕ} (ne : eval x (jet k F) ≠ 0) {ε : ℝ} (he : 0<ε) :
    ∃ a ∈ Ioo (-ε) 0, ∃ b ∈ Ioo 0 ε, ∀ᶠ y in 𝓝 x,
      eval (shift y a) F ≠ 0 ∧ eval (shift y b) F ≠ 0 ∧
      ∀ T : Finset ℝ, (∀ r ∈ T, r ∈ Icc a b ∧ eval (shift y r) F=0) → T.card ≤ k := by
  let H (z : Point×ℝ) := eval (shift z.1 z.2) (jet k F)
  have c : Continuous H := (jet k F).continuous_eval.comp (by unfold shift; fun_prop)
  have h : H (x,0)≠0 := by simpa [H,shift] using ne
  obtain ⟨U,hU,V,hV,sub⟩ := mem_nhds_prod_iff.mp (c.continuousAt.eventually_ne h)
  obtain ⟨ρ,hρ,box⟩ := radius hV
  let η := min ρ ε
  have pos : 0<η := lt_min hρ he
  have pn : profile x F≠0 := by
    intro e; have eq := eval_jet k F x 0; rw [e,diff_zero,Polynomial.eval_zero] at eq; exact h eq.symm
  obtain ⟨a,ha,hna⟩ := (Ioo_infinite (neg_lt_zero.mpr pos)).exists_notMem_finset (profile x F).roots.toFinset
  obtain ⟨b,hb,hnb⟩ := (Ioo_infinite pos).exists_notMem_finset (profile x F).roots.toFinset
  have cont (r : ℝ) : Continuous (fun y => eval (shift y r) F) := F.continuous_eval.comp (by unfold shift; fun_prop)
  have notzero (r : ℝ) (h : r ∉ (profile x F).roots.toFinset) : eval (shift x r) F≠0 := by
    rw [←profile_val]; exact fun e => h (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots pn).mpr e))
  refine ⟨a,⟨(neg_le_neg (min_le_right ..)).trans_lt ha.1,ha.2⟩,b,⟨hb.1,hb.2.trans_le (min_le_right ..)⟩,?_⟩
  filter_upwards [hU,(cont a).continuousAt.eventually_ne (notzero a hna),(cont b).continuousAt.eventually_ne (notzero b hnb)] with y hy ya yb
  refine ⟨ya,yb,fun T ht => gate_card k (profile y F) (ha.2.le.trans hb.1.le) (fun r hr => ?_) T (by simpa only [profile_val] using ht)⟩
  rw [eval_jet]; exact @sub (y,r) ⟨hy,box (by simp only [zero_sub,zero_add]; exact ⟨(neg_le_neg (min_le_left ..)).trans (ha.1.le.trans hr.1),hr.2.trans (hb.2.le.trans (min_le_left ..))⟩)⟩

end
end Research104.FiberSweep.Polar
