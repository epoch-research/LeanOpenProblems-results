import Submission.Proof.FiberSweepRay

/-! Uniform positive-ray lift on a compact clipping. The root is characterized
as the LEAST positive root of the same level equation, a characterization
which makes sense without a path label. Only the leading nonzero coefficient
has a sign assumption; the input root need not be simple. -/
namespace Research104.FiberSweep
noncomputable section
open Polynomial Set
open scoped Classical Topology
set_option linter.unusedSimpArgs false
variable {S : Type*} [TopologicalSpace S]

/-- Joint continuity for a bounded-degree polynomial with continuous
coefficients (no assumption that its degree is constant). -/
theorem eval_family_cont (P : S → Polynomial ℝ) {D : ℕ} (deg : ∀ s, (P s).natDegree ≤ D)
    (hc : ∀ i, Continuous fun s => (P s).coeff i) : Continuous (fun z : S × ℝ => (P z.1).eval z.2) := by
  have eq (z : S×ℝ) := eval_eq_sum_range' (Nat.lt_succ_of_le (deg z.1)) z.2
  simp_rw [eq]; exact continuous_finsetSum _ fun i _ => ((hc i).comp continuous_fst).mul (continuous_snd.pow _)

private def stripX (k : ℕ) (p : Polynomial ℝ) := divX^[k] p
private theorem strip_coeff (k : ℕ) (p : Polynomial ℝ) (i : ℕ) : (stripX k p).coeff i=p.coeff (i+k) := by
  induction k generalizing p with
  | zero => simp [stripX]
  | succ k ih => simp only [stripX,Function.iterate_succ_apply]; rw [←stripX,ih,coeff_divX]; congr 1
private theorem strip_deg (k : ℕ) (p : Polynomial ℝ) : (stripX k p).natDegree ≤ p.natDegree := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => exact (ih p.divX).trans natDegree_divX_le
private theorem strip_eq {k : ℕ} {p : Polynomial ℝ} (h : ∀ i<k, p.coeff i=0) : p=X^k*stripX k p := by
  ext i; rw [coeff_X_pow_mul']; split_ifs with e
  · rw [strip_coeff,Nat.sub_add_cancel e]
  · exact h _ (lt_of_not_ge e)

/-- Uniform tube of positivity along a compact zero section. -/
private theorem pos_tube [CompactSpace S] (f : S×ℝ → ℝ) (cf : Continuous f) (pos : ∀ s, 0 < f (s,0))
    {ε : ℝ} (he : 0<ε) : ∃ b ∈ Ioo 0 ε, ∀ s u, u ∈ Icc 0 b → 0<f (s,u) := by
  have subset : (Set.univ : Set S) ×ˢ ({0} : Set ℝ) ⊆ {z | 0<f z} := by rintro ⟨s,u⟩ ⟨_,rfl⟩; exact pos s
  obtain ⟨U,V,_,op,hU,hV,tube⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton (isOpen_lt continuous_const cf) subset
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (hV (mem_singleton 0)))
  let b := min r ε / 2
  have h₁ : 0<b := by dsimp [b]; positivity
  have h₂ : b<ε := by dsimp [b]; linarith [min_le_right r ε]
  refine ⟨b,⟨h₁,h₂⟩,fun s u hu => tube ⟨hU (mem_univ _),ball ?_⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hu.1]; dsimp [b] at hu; linarith [min_le_left r ε,hu.2]

private theorem pos_margin [CompactSpace S] [Nonempty S] (f : S → ℝ) (cf : Continuous f) (pos : ∀ s, 0<f s) :
    ∃ η>0, ∀ s, η≤f s := by
  obtain ⟨s,_,lo⟩ := isCompact_univ.exists_isMinOn univ_nonempty cf.continuousOn
  exact ⟨f s,pos s,fun x => lo (mem_univ x)⟩

/-- Continuous simple-root selection from a closed bracket. Uniqueness is
proved fiberwise; continuity uses compactness of the closed graph. -/
theorem bracket_root [CompactSpace S] [T2Space S] (f : S×ℝ → ℝ) (cf : Continuous f) {a b δ : ℝ} (ab : a<b)
    (lo : ∀ s, f (s,a)<δ) (hi : ∀ s, δ<f (s,b)) (mono : ∀ s, StrictMonoOn (fun u => f (s,u)) (Icc a b)) :
    ∃ r : S → ℝ, Continuous r ∧ ∀ s, r s ∈ Ioo a b ∧ f (s,r s)=δ := by
  let Z := {z : S×Icc a b | f (z.1,z.2)=δ}
  have cZ : IsClosed Z := isClosed_eq (cf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) continuous_const
  let _ : CompactSpace Z := isCompact_iff_compactSpace.mp cZ.isCompact
  let proj (z : Z) : S := z.val.1
  have bij : Function.Bijective proj := by
    constructor
    · rintro ⟨⟨s,u⟩,hu⟩ ⟨⟨t,v⟩,hv⟩ (rfl : s=t); congr 2
      exact Subtype.ext ((mono _).injOn u.property v.property (hu.trans hv.symm))
    · intro s
      have cs : Continuous (fun u : ℝ => f (s,u)) := cf.comp (continuous_const.prodMk continuous_id)
      obtain ⟨u,hu,eq⟩ := intermediate_value_Icc ab.le cs.continuousOn (show δ ∈ Icc _ _ from ⟨(lo s).le,(hi s).le⟩)
      exact ⟨⟨(s,⟨u,hu⟩),eq⟩,rfl⟩
  let e := Equiv.ofBijective proj bij
  have cont : Continuous e := continuous_fst.comp continuous_subtype_val
  let r (s : S) : ℝ := (e.symm s).val.2
  refine ⟨r,continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp cont.continuous_symm_of_equiv_compact_to_t2)),?_⟩
  intro s
  have eqs : (e.symm s).val.1 = s := e.apply_symm_apply s
  have eq := (e.symm s).property; change f ((e.symm s).val.1,r s)=δ at eq; rw [eqs] at eq
  have bounds : r s ∈ Icc a b := (e.symm s).val.2.property
  refine ⟨⟨bounds.1.lt_of_ne (fun h => (lo s).ne (by rwa [h])),bounds.2.lt_of_ne (fun h => (hi s).ne (by simpa [h] using eq.symm))⟩,eq⟩

structure Sheet {S : Type*} [TopologicalSpace S] (F : S → Polynomial ℝ) (δ ε : ℝ) where
  r : S → ℝ
  continuous : Continuous r
  small : ∀ s, r s ∈ Ioo 0 ε
  root : ∀ s, (F s).eval (r s)=δ
  simple : ∀ s, 0<(F s).derivative.eval (r s)
  least : ∀ s v, 0<v → (F s).eval v=δ → r s≤v

/-- Openness of the positive simple sheet under a *common* level equation
perturbation: uniform C0 error on `[0,b]`, C1 error only on `[a,b]`. A
perturbation may even change the value at the original site. -/
private theorem robust_bracket [CompactSpace S] [T2Space S] [Nonempty S] (F : S → Polynomial ℝ)
    (cont : Continuous (fun z : S×ℝ => (F z.1).eval z.2))
    (cont' : Continuous (fun z : S×ℝ => (F z.1).derivative.eval z.2))
    {b δ ε : ℝ} (hb : 0<b) (hε : b<ε) (dpos : ∀ s u, u ∈ Ioc 0 b → 0<(F s).derivative.eval u)
    (z0 : ∀ s, (F s).eval 0=0) (hδ : 0<δ) (hi : ∀ s, δ<(F s).eval b) :
    ∃ a ∈ Ioo 0 b, ∃ η>0, ∀ G : S → Polynomial ℝ, Continuous (fun z : S×ℝ => (G z.1).eval z.2) →
      (∀ s u, u ∈ Icc 0 b → |(G s).eval u-(F s).eval u|<η) →
      (∀ s u, u ∈ Icc a b → |(G s).derivative.eval u-(F s).derivative.eval u|<η) → Nonempty (Sheet G δ ε) := by
  obtain ⟨a,ha,low⟩ := pos_tube (fun z : S×ℝ => δ/2-(F z.1).eval z.2) (continuous_const.sub cont)
    (by intro s; rw [z0]; linarith) hb
  have cGap : Continuous fun s => (F s).eval b-δ := (cont.comp (continuous_id.prodMk continuous_const)).sub continuous_const
  obtain ⟨β,hβ,hlo⟩ := pos_margin _ cGap (fun s => sub_pos.mpr (hi s))
  let _ : Nonempty (Icc a b) := ⟨⟨a,left_mem_Icc.mpr ha.2.le⟩⟩
  have cDer : Continuous fun z : S×Icc a b => (F z.1).derivative.eval (z.2:ℝ) :=
    cont'.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨γ,hγ,hder⟩ := pos_margin _ cDer (fun z => dpos _ _ ⟨ha.1.trans_le z.2.property.1,z.2.property.2⟩)
  let η := min (δ/2) (min β γ)
  refine ⟨a,ha,η,by dsimp [η]; positivity,?_⟩
  intro G cg pert der
  have gl (s : S) (u : ℝ) (hu : u ∈ Icc 0 a) : (G s).eval u < δ := by
    have := (abs_lt.mp (pert s u ⟨hu.1,hu.2.trans ha.2.le⟩)).2
    have h := low s u hu; dsimp only at h; linarith [min_le_left (δ/2) (min β γ)]
  have gh (s : S) : δ < (G s).eval b := by
    have := (abs_lt.mp (pert s b ⟨hb.le,le_rfl⟩)).1
    linarith [hlo s,show η ≤ β from (min_le_right ..).trans (min_le_left ..)]
  have gd (s : S) (u : ℝ) (hu : u ∈ Icc a b) : 0<(G s).derivative.eval u := by
    have := (abs_lt.mp (der s u hu)).1
    have lim := hder (s,⟨u,hu⟩); dsimp only at lim
    linarith [show η ≤ γ from (min_le_right ..).trans (min_le_right ..)]
  have gm (s : S) : StrictMonoOn (fun u => (G s).eval u) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (G s).continuous.continuousOn
    intro u hu; rw [Polynomial.deriv]; exact gd s u (interior_subset hu)
  obtain ⟨r,cr,ok⟩ := bracket_root _ cg ha.2 (fun s => gl s a ⟨ha.1.le,le_rfl⟩) gh gm
  refine ⟨⟨r,cr,fun s => ⟨ha.1.trans (ok s).1.1,(ok s).1.2.trans hε⟩,fun s => (ok s).2,
    fun s => gd _ _ (Ioo_subset_Icc_self (ok s).1),?_⟩⟩
  intro s v vp ve; by_contra! lt
  by_cases va : v≤a
  · exact (gl s v ⟨vp.le,va⟩).ne ve
  · exact (gm s ⟨le_of_not_ge va,lt.le.trans (ok s).1.2.le⟩ (Ioo_subset_Icc_self (ok s).1) lt).ne (ve.trans (ok s).2.symm)

/-- Compact ray regularization. Apply separately on the connected clippings
with signed polynomial `F=σ*P(x,f(x)+u e)`. The radius can be arbitrarily
small. For every small common δ there is a positive tolerance for all further
coefficient perturbations measured as evaluation and ray-derivative errors. -/
theorem lift_level [CompactSpace S] [T2Space S] [Nonempty S] (F : S → Polynomial ℝ) {k D : ℕ}
    (hk : 0<k) (deg : ∀ s, (F s).natDegree ≤ D) (cont : ∀ i, Continuous fun s => (F s).coeff i)
    (low : ∀ s i, i<k → (F s).coeff i=0) (lead : ∀ s, 0<(F s).coeff k) {ε : ℝ} (he : 0<ε) :
    ∃ b ∈ Ioo 0 ε, ∃ Δ>0, ∀ δ ∈ Ioo 0 Δ, ∃ a ∈ Ioo 0 b, ∃ η>0,
      ∀ G : S → Polynomial ℝ, Continuous (fun z : S×ℝ => (G z.1).eval z.2) →
      (∀ s u, u ∈ Icc 0 b → |(G s).eval u-(F s).eval u|<η) →
      (∀ s u, u ∈ Icc a b → |(G s).derivative.eval u-(F s).derivative.eval u|<η) → Nonempty (Sheet G δ ε) := by
  let A (s : S) := stripX k (F s)
  have degA (s : S) : (A s).natDegree≤D := (strip_deg ..).trans (deg s)
  have contA (i : ℕ) : Continuous fun s => (A s).coeff i := by simp only [A,strip_coeff]; exact cont _
  have cder (B : S → Polynomial ℝ) (d : ∀ s, (B s).natDegree ≤ D) (c : ∀ i, Continuous fun s => (B s).coeff i) :
      Continuous fun z : S×ℝ => (B z.1).derivative.eval z.2 :=
    eval_family_cont (fun s => (B s).derivative) (fun s => ((B s).natDegree_derivative_le).trans ((Nat.sub_le ..).trans (d s))) (fun i => by simp_rw [coeff_derivative]; exact (c _).mul continuous_const)
  let g (z : S×ℝ) := k*(A z.1).eval z.2+z.2*(A z.1).derivative.eval z.2
  have cg : Continuous g := (continuous_const.mul (eval_family_cont A degA contA)).add (continuous_snd.mul (cder A degA contA))
  have pos (s : S) : 0<g (s,0) := by
    simp only [g,A,zero_mul,add_zero,←coeff_zero_eq_eval_zero,strip_coeff,zero_add]; exact mul_pos (by exact_mod_cast hk) (lead s)
  obtain ⟨b,hb,hg⟩ := pos_tube g cg pos he
  have fac (s : S) : F s=X^k*A s := strip_eq (low s)
  have dp (s : S) (u : ℝ) (hu : u ∈ Ioc 0 b) : 0<(F s).derivative.eval u := by
    have h := mul_pos (pow_pos hu.1 (k-1)) (hg s u ⟨hu.1.le,hu.2⟩)
    dsimp [g] at h; rw [fac,derivative_mul,derivative_X_pow]; simp only [eval_add,eval_mul,eval_pow,eval_X,eval_natCast,eval_C]
    rw [show u^k=u^(k-1)*u by rw [←pow_succ]; congr 1; omega]; nlinarith only [h]
  have zero (s : S) : (F s).eval 0=0 := by rw [fac]; simp [hk.ne']
  have mon (s : S) : StrictMonoOn (fun u => (F s).eval u) (Icc 0 b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (F s).continuous.continuousOn
    intro u hu; rw [interior_Icc] at hu; rw [Polynomial.deriv]; exact dp _ _ ⟨hu.1,hu.2.le⟩
  have cf := eval_family_cont F deg cont
  obtain ⟨Δ,hΔ,margin⟩ := pos_margin (fun s => (F s).eval b) (cf.comp (continuous_id.prodMk continuous_const)) (fun s =>
    (zero s) ▸ mon s (left_mem_Icc.mpr hb.1.le) (right_mem_Icc.mpr hb.1.le) hb.1)
  exact ⟨b,hb,Δ,hΔ,fun δ hd => robust_bracket F cf (cder F deg cont) hb.1 hb.2 dp zero hd.1 (fun s => hd.2.trans_le (margin s))⟩

/-- Equality of the starting ray equations forces equality of displacements.
No independence of the two deformations is being assumed. -/
theorem Sheet.same {V : Type*} [TopologicalSpace V] {F : S → Polynomial ℝ} {G : V → Polynomial ℝ}
    {δ ε η : ℝ} (a : Sheet F δ ε) (b : Sheet G δ η) (s : S) (v : V) (eq : F s=G v) : a.r s=b.r v :=
  le_antisymm (a.least s _ (b.small v).1 (eq ▸ b.root v)) (b.least v _ (a.small s).1 (eq ▸ a.root s))

end
end Research104.FiberSweep
