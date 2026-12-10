import FormalConjecturesUtil

/-! # Interfaces for univariate real sign elimination -/

namespace Erdos1083.RQE

open Polynomial
open scoped Polynomial

/-- Local analytic lifting step for one polynomial. The remaining list and the derivatives are
already sign-aligned by `e`. At the real roots of nonzero remaining polynomials, and at all
stationary points, the value of the inserted polynomial is sign-aligned as well. -/
def ExtendStep : Prop :=
  ∀ (m : ℕ) (L R : Fin m → ℝ[X]) (p q : ℝ[X]),
    0 < p.natDegree → p.natDegree = q.natDegree →
    SignType.sign p.leadingCoeff = SignType.sign q.leadingCoeff →
    ∀ (e : ℝ ≃o ℝ),
    (∀ i x, SignType.sign ((L i).eval x) = SignType.sign ((R i).eval (e x))) →
    (∀ x, SignType.sign (p.derivative.eval x) = SignType.sign (q.derivative.eval (e x))) →
    (∀ x, (p.derivative.eval x = 0 ∨ ∃ i, L i ≠ 0 ∧ (L i).eval x = 0) →
      SignType.sign (p.eval x) = SignType.sign (q.eval (e x))) →
    ∃ e' : ℝ ≃o ℝ,
      (∀ i x, SignType.sign ((L i).eval x) = SignType.sign ((R i).eval (e' x))) ∧
      (∀ x, SignType.sign (p.eval x) = SignType.sign (q.eval (e' x)))

/-- Symbolic coefficient projection: total inverse is an operation in the coefficient dictionary,
not a hypothesis that specializations extend to a fraction field. -/
def CoeffProjection.{u,v} : Prop :=
  ∀ (S : Type u) [CommRing S] (A : Type v) (val : A → S →+* ℝ) (invS : S → S),
    (∀ x c, val x (invS c) = (val x c)⁻¹) →
    ∀ ps : Finset S[X], ∃ ts : Finset S, ∀ x y : A,
      (∀ c ∈ ts, SignType.sign (val x c) = SignType.sign (val y c)) →
      ∃ e : ℝ ≃o ℝ, ∀ p ∈ ps, ∀ z,
        SignType.sign ((p.map (val x)).eval z) =
          SignType.sign ((p.map (val y)).eval (e z))

end Erdos1083.RQE

/- # Gluing increasing reparametrizations of the real line -/

namespace Erdos1083.RQE.Lift

open Set

/-- Two increasing bijections agreeing at a cut can be spliced at that cut. -/
theorem splice (f g : ℝ ≃o ℝ) (c : ℝ) (hc : f c = g c) :
    ∃ h : ℝ ≃o ℝ, (∀ x ≤ c, h x = f x) ∧ (∀ x ≥ c, h x = g x) := by
  let k := fun x : ℝ => if x ≤ c then f x else g x
  have hl (x) (hx : x ≤ c) : k x = f x := if_pos hx
  have hr (x) (hx : c ≤ x) : k x = g x := by
    rcases hx.eq_or_lt with rfl | hx
    · exact (hl _ le_rfl).trans hc
    · exact if_neg hx.not_ge
  have hm : StrictMono k := StrictMonoOn.Iic_union_Ici (a := c)
    ((f.strictMono.strictMonoOn _).congr fun x hx => (hl x hx).symm)
    ((g.strictMono.strictMonoOn _).congr fun x hx => (hr x hx).symm)
  have hs : Function.Surjective k := by
    intro y
    rcases le_total y (f c) with hy | hy
    · refine ⟨f.symm y, (hl _ ?_).trans (f.apply_symm_apply _)⟩
      exact f.symm_apply_le.mpr hy
    · refine ⟨g.symm y, (hr _ ?_).trans (g.apply_symm_apply _)⟩
      exact g.le_symm_apply.mpr (hc ▸ hy)
  exact ⟨hm.orderIsoOfRightInverse k _ hs.hasRightInverse.choose_spec, hl, hr⟩

/-- An affine increasing bijection matching the endpoints of two nondegenerate intervals. -/
private theorem affine_pair {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ∃ f : ℝ ≃o ℝ, f a = c ∧ f b = d := by
  let r := (d - c) / (b - a)
  have hr : 0 < r := div_pos (sub_pos.mpr hcd) (sub_pos.mpr hab)
  let f := ((OrderIso.addRight (-a)).trans (OrderIso.mulLeft₀ r hr)).trans (OrderIso.addRight c)
  refine ⟨f, ?_, ?_⟩
  · change r * (a + -a) + c = c
    simp
  · change (d - c) / (b - a) * (b + -a) + c = d
    rw [← sub_eq_add_neg, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
    ring

/-- On a bounded gap, we can match one interior point while fixing both endpoints. -/
theorem move_one {a b u v : ℝ} (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) :
    ∃ f : ℝ ≃o ℝ, f a = a ∧ f b = b ∧ f u = v := by
  obtain ⟨l, hla, hlu⟩ := affine_pair hu.1 hv.1
  obtain ⟨r, hru, hrb⟩ := affine_pair hu.2 hv.2
  obtain ⟨f, hl, hr⟩ := splice l r u (hlu.trans hru.symm)
  exact ⟨f, (hl _ hu.1.le).trans hla, (hr _ hu.2.le).trans hrb, (hl _ le_rfl).trans hlu⟩

/-- `Realizes P a b` means that an increasing reparametrization fixes the boundary of
`[a,b]` and relates every point of the closed interval to its image by `P`. -/
def Realizes (P : ℝ → ℝ → Prop) (a b : ℝ) : Prop :=
  ∃ f : ℝ ≃o ℝ, f a = a ∧ f b = b ∧ ∀ x ∈ Icc a b, P x (f x)

private theorem realizes_join {P : ℝ → ℝ → Prop} {a c b : ℝ} (hc : c ∈ Icc a b)
    (h₁ : Realizes P a c) (h₂ : Realizes P c b) : Realizes P a b := by
  obtain ⟨l, hla, hlc, hlP⟩ := h₁
  obtain ⟨r, hrc, hrb, hrP⟩ := h₂
  obtain ⟨f, hl, hr⟩ := splice l r c (hlc.trans hrc.symm)
  refine ⟨f, (hl _ hc.1).trans hla, (hr _ hc.2).trans hrb, fun x hx => ?_⟩
  rcases le_total x c with h | h
  · rw [hl _ h]; exact hlP _ ⟨hx.1, h⟩
  · rw [hr _ h]; exact hrP _ ⟨h, hx.2⟩

/-- It suffices to realize a relation on the gaps of a finite set of cuts. -/
theorem realizes_of_gaps {P : ℝ → ℝ → Prop} (s : Finset ℝ) (hs : ∀ x ∈ s, P x x)
    (gap : ∀ a b, a < b → P a a → P b b → (∀ x ∈ Ioo a b, x ∉ s) → Realizes P a b)
    {a b : ℝ} (hab : a < b) (ha : P a a) (hb : P b b) : Realizes P a b := by
  classical
  suffices H : ∀ t : Finset ℝ, ∀ {a b : ℝ}, a < b → P a a → P b b →
      (∀ x ∈ Ioo a b, x ∈ s → x ∈ t) → Realizes P a b from
    H s hab ha hb (fun _ _ => id)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro a b hab ha hb ht
    exact gap a b hab ha hb fun x hx hxs => Finset.notMem_empty x (ht x hx hxs)
  | insert c t _ ih =>
    intro a b hab ha hb ht
    by_cases hc : c ∈ Ioo a b ∧ c ∈ s
    · have hPc := hs c hc.2
      refine realizes_join ⟨hc.1.1.le, hc.1.2.le⟩ (ih hc.1.1 ha hPc ?_) (ih hc.1.2 hPc hb ?_)
      · intro x hx hxs
        exact (Finset.mem_insert.mp (ht x ⟨hx.1, hx.2.trans hc.1.2⟩ hxs)).resolve_left hx.2.ne
      · intro x hx hxs
        exact (Finset.mem_insert.mp (ht x ⟨hc.1.1.trans hx.1, hx.2⟩ hxs)).resolve_left hx.1.ne'
    · apply ih hab ha hb
      intro x hx hxs
      exact (Finset.mem_insert.mp (ht x hx hxs)).resolve_left (fun h => hc (h ▸ ⟨hx, hxs⟩))

/-- Close off an interval construction by using the identity on the two unbounded tails. -/
theorem realizes_global {P : ℝ → ℝ → Prop} {a b : ℝ} (hab : a ≤ b) (h : Realizes P a b)
    (hleft : ∀ x ≤ a, P x x) (hright : ∀ x ≥ b, P x x) : ∃ f : ℝ ≃o ℝ, ∀ x, P x (f x) := by
  obtain ⟨t, hta, htb, ht⟩ := h
  let i := OrderIso.refl ℝ
  obtain ⟨l, hl₁, hl₂⟩ := splice i t a hta.symm
  obtain ⟨f, hf₁, hf₂⟩ := splice l i b ((hl₂ b hab).trans htb)
  refine ⟨f, fun x => ?_⟩
  rcases le_total b x with hx | hx
  · rw [hf₂ x hx]; exact hright x hx
  · rw [hf₁ x hx]
    rcases le_total x a with hxa | hxa
    · rw [hl₁ x hxa]; exact hleft x hxa
    · rw [hl₂ x hxa]; exact ht x ⟨hxa, hx⟩

end Erdos1083.RQE.Lift

/- # Matching signs on a gap between successive cuts -/

namespace Erdos1083.RQE.Lift

open Set Polynomial SignType
open scoped Polynomial

/-- For increasing functions the only new point we may have to match in the open gap
is a zero. It is present on both sides exactly when the endpoint values straddle zero. -/
private theorem realizes_increasing {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc a b))
    (mf : StrictMonoOn f (Icc a b)) (mg : StrictMonoOn g (Icc a b))
    (ha : sign (f a) = sign (g a)) (hb : sign (f b) = sign (g b)) :
    Realizes (fun x y => sign (f x) = sign (g y)) a b := by
  have id_case (h : ∀ x ∈ Ioo a b, sign (f x) = sign (g x)) :
      Realizes (fun x y => sign (f x) = sign (g y)) a b := by
    refine ⟨OrderIso.refl _, rfl, rfl, fun x ⟨hax, hxb⟩ => ?_⟩
    rcases hax.eq_or_lt with rfl | hax
    · exact ha
    rcases hxb.eq_or_lt with rfl | hxb
    · exact hb
    exact h _ ⟨hax, hxb⟩
  have hA := left_mem_Icc.mpr hab.le
  have hB := right_mem_Icc.mpr hab.le
  by_cases hfa : 0 ≤ f a
  · have hga : 0 ≤ g a := sign_nonneg_iff.mp (ha ▸ sign_nonneg_iff.mpr hfa)
    apply id_case
    intro x hx
    have hX := Ioo_subset_Icc_self hx
    rw [sign_pos (hfa.trans_lt (mf hA hX hx.1)), sign_pos (hga.trans_lt (mg hA hX hx.1))]
  by_cases hfb : f b ≤ 0
  · have hgb : g b ≤ 0 := sign_nonpos_iff.mp (hb ▸ sign_nonpos_iff.mpr hfb)
    apply id_case
    intro x hx
    have hX := Ioo_subset_Icc_self hx
    rw [sign_neg ((mf hX hB hx.2).trans_le hfb), sign_neg ((mg hX hB hx.2).trans_le hgb)]
  have hfa' := lt_of_not_ge hfa
  have hfb' := lt_of_not_ge hfb
  have hga := sign_eq_neg_one_iff.mp (ha.symm.trans (sign_neg hfa'))
  have hgb := sign_eq_one_iff.mp (hb.symm.trans (sign_pos hfb'))
  obtain ⟨u, hu, hfu⟩ := intermediate_value_Ioo hab.le cf (show 0 ∈ Ioo (f a) (f b) from ⟨hfa', hfb'⟩)
  obtain ⟨v, hv, hgv⟩ := intermediate_value_Ioo hab.le cg (show 0 ∈ Ioo (g a) (g b) from ⟨hga, hgb⟩)
  obtain ⟨t, hta, htb, htu⟩ := move_one hu hv
  have ht : MapsTo t (Icc a b) (Icc a b) := fun x hx =>
    ⟨hta ▸ t.monotone hx.1, htb ▸ t.monotone hx.2⟩
  have cmp {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
      f x < f y ↔ g (t x) < g (t y) :=
    (mf.lt_iff_lt hx hy).trans (t.lt_iff_lt.symm.trans (mg.lt_iff_lt (ht hx) (ht hy)).symm)
  refine ⟨t, hta, htb, fun x hx => ?_⟩
  have hpos := cmp (Ioo_subset_Icc_self hu) hx
  have hneg := cmp hx (Ioo_subset_Icc_self hu)
  rw [hfu, htu, hgv] at hpos hneg
  simp only [sign_apply, hpos, hneg]

/-- Positivity is required only in the *open* interval, but gives strict monotonicity on
its closure. Apply the derivative test before pulling back along the order isomorphism. -/
private theorem increasing_eval {a b : ℝ} (p : ℝ[X]) (k : ℝ ≃o ℝ)
    (hp : ∀ x ∈ Ioo a b, 0 < p.derivative.eval (k x)) :
    StrictMonoOn (fun x => p.eval (k x)) (Icc a b) := by
  have hm : StrictMonoOn p.eval (Icc (k a) (k b)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) p.continuous.continuousOn
    intro y hy
    obtain ⟨x, rfl⟩ := k.surjective y
    rw [interior_Icc] at hy
    rw [p.deriv]
    exact hp x ⟨k.lt_iff_lt.mp hy.1, k.lt_iff_lt.mp hy.2⟩
  exact hm.comp (k.strictMono.strictMonoOn _) fun x hx => ⟨k.monotone hx.1, k.monotone hx.2⟩

/-- The derivative is nonzero throughout the gap, with sign transported by `e`. -/
theorem polynomial_gap {a b : ℝ} (hab : a < b) {p q : ℝ[X]} (e : ℝ ≃o ℝ)
    (hd : ∀ x, sign (p.derivative.eval x) = sign (q.derivative.eval (e x)))
    (hn : ∀ x ∈ Ioo a b, p.derivative.eval x ≠ 0)
    (ha : sign (p.eval a) = sign (q.eval (e a))) (hb : sign (p.eval b) = sign (q.eval (e b))) :
    Realizes (fun x y => sign (p.eval x) = sign (q.eval (e y))) a b := by
  have inc (P Q : ℝ[X]) (hP : ∀ x ∈ Ioo a b, 0 < P.derivative.eval x)
      (hQ : ∀ x ∈ Ioo a b, 0 < Q.derivative.eval (e x))
      (hA : sign (P.eval a) = sign (Q.eval (e a))) (hB : sign (P.eval b) = sign (Q.eval (e b))) :
      Realizes (fun x y => sign (P.eval x) = sign (Q.eval (e y))) a b :=
    realizes_increasing hab P.continuous.continuousOn (Q.continuous.comp e.continuous).continuousOn
      (increasing_eval P (OrderIso.refl _) hP) (increasing_eval Q e hQ) hA hB
  rcases isPreconnected_Ioo.mapsTo_Ioi_or_Iio p.derivative.continuous.continuousOn hn with hp | hp
  · exact inc p q (fun _ hx => hp hx)
      (fun x hx => sign_eq_one_iff.mp ((hd x).symm.trans (sign_pos (hp hx)))) ha hb
  · have hP (x) (hx : x ∈ Ioo a b) : p.derivative.eval x < 0 := hp hx
    have hQ (x) (hx : x ∈ Ioo a b) : q.derivative.eval (e x) < 0 :=
      sign_eq_neg_one_iff.mp ((hd x).symm.trans (sign_neg (hP x hx)))
    have hn' := inc (-p) (-q) (by simpa only [derivative_neg, eval_neg, neg_pos] using hP)
      (by simpa only [derivative_neg, eval_neg, neg_pos] using hQ)
      (by simpa only [eval_neg, Left.sign_neg, neg_inj] using ha)
      (by simpa only [eval_neg, Left.sign_neg, neg_inj] using hb)
    simpa only [eval_neg, Left.sign_neg, neg_inj] using hn'

/-- Old nonzero polynomials have constant sign on an open gap without their roots. -/
theorem sign_constant {a b : ℝ} (p : ℝ[X]) (hn : ∀ x ∈ Ioo a b, p.eval x ≠ 0)
    {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) : sign (p.eval x) = sign (p.eval y) := by
  rcases isPreconnected_Ioo.mapsTo_Ioi_or_Iio p.continuous.continuousOn hn with hp | hp
  · rw [sign_pos (hp hx), sign_pos (hp hy)]
  · rw [sign_neg (hp hx), sign_neg (hp hy)]

end Erdos1083.RQE.Lift

/- # Signs of real polynomials on the two tails -/

namespace Erdos1083.RQE.Lift

open Polynomial Asymptotics Filter SignType
open scoped Polynomial Asymptotics

private theorem eventually_sign_eq {l : Filter ℝ} {f g : ℝ → ℝ} (h : f ~[l] g) :
    ∀ᶠ x in l, sign (f x) = sign (g x) := by
  obtain ⟨w, hw, he⟩ := h.exists_pos_eq_mul
  filter_upwards [hw, he] with x hx hx'
  rw [hx', Pi.mul_apply, sign_mul, sign_pos hx, one_mul]

/-- Equal leading signs and degrees give aligned signs off a bounded interval, even after
an increasing reparametrization of the argument of the second polynomial. -/
theorem tail_bounds {p q : ℝ[X]} (hd : p.natDegree = q.natDegree)
    (hl : sign p.leadingCoeff = sign q.leadingCoeff) (e : ℝ ≃o ℝ) :
    ∃ a b : ℝ, a < b ∧ (∀ x ≤ a, sign (p.eval x) = sign (q.eval (e x))) ∧
      (∀ x ≥ b, sign (p.eval x) = sign (q.eval (e x))) := by
  have aux (l : Filter ℝ) (t : SignType) (he : Tendsto e l l)
      (hx : ∀ᶠ x in l, sign x = t)
      (hp : p.eval ~[l] (fun x => p.leadingCoeff * x ^ p.natDegree))
      (hq : q.eval ~[l] (fun x => q.leadingCoeff * x ^ q.natDegree)) :
      ∀ᶠ x in l, sign (p.eval x) = sign (q.eval (e x)) := by
    filter_upwards [eventually_sign_eq hp, he.eventually (eventually_sign_eq hq), hx,
      he.eventually hx] with x hpx hqx hxt hext
    rw [hpx, hqx, sign_mul, sign_mul, sign_pow, sign_pow, hl, hd, hxt, hext]
  obtain ⟨a, ha⟩ := eventually_atBot.mp (aux atBot (-1) e.tendsto_atBot
    ((eventually_lt_atBot (0 : ℝ)).mono fun _ hx => sign_neg hx)
    p.isEquivalent_atBot_lead q.isEquivalent_atBot_lead)
  obtain ⟨b, hb⟩ := eventually_atTop.mp (aux atTop 1 e.tendsto_atTop
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx => sign_pos hx)
    p.isEquivalent_atTop_lead q.isEquivalent_atTop_lead)
  exact ⟨a, max b (a + 1), lt_of_lt_of_le (by linarith : a < a + 1) (le_max_right _ _), ha,
    fun x hx => hb x ((le_max_left _ _).trans hx)⟩

end Erdos1083.RQE.Lift

/- # Lifting sign alignment by one real polynomial -/

namespace Erdos1083.RQE

open Set Polynomial SignType Lift
open scoped Polynomial

/-- Extend an alignment of the old polynomials to include `p` and `q`.
We reparametrize on the source line, then compose with the given order isomorphism. -/
theorem extend_step : ExtendStep := by
  classical
  intro m L R p q hp hd hl e hold hder hcut
  let cuts := p.derivative.roots.toFinset ∪
    Finset.univ.biUnion (fun i : Fin m => (L i).roots.toFinset)
  have hdp : p.derivative ≠ 0 := derivative_ne_zero.mpr hp.ne'
  have mem_cuts (x : ℝ) : x ∈ cuts ↔
      p.derivative.eval x = 0 ∨ ∃ i, L i ≠ 0 ∧ (L i).eval x = 0 := by
    simp [cuts, mem_roots', hdp, IsRoot.def]
  let P := fun x y : ℝ => (∀ i, sign ((L i).eval x) = sign ((L i).eval y)) ∧
    sign (p.eval x) = sign (q.eval (e y))
  have at_cut (x) (hx : x ∈ cuts) : P x x := ⟨fun _ => rfl, hcut x ((mem_cuts x).mp hx)⟩
  have gap (a b : ℝ) (hab : a < b) (ha : P a a) (hb : P b b)
      (clear : ∀ x ∈ Ioo a b, x ∉ cuts) : Realizes P a b := by
    obtain ⟨t, hta, htb, ht⟩ := polynomial_gap hab e hder
      (fun x hx hzero => clear x hx ((mem_cuts x).mpr (.inl hzero))) ha.2 hb.2
    refine ⟨t, hta, htb, fun x hx => ⟨fun i => ?_, ht x hx⟩⟩
    rcases hx.1.eq_or_lt with rfl | hax
    · rw [hta]
    rcases hx.2.eq_or_lt with rfl | hxb
    · rw [htb]
    by_cases hi : L i = 0
    · simp [hi]
    · exact sign_constant (L i)
        (fun z hz hzero => clear z hz ((mem_cuts z).mpr (.inr ⟨i, hi, hzero⟩)))
        ⟨hax, hxb⟩ ⟨hta ▸ t.strictMono hax, htb ▸ t.strictMono hxb⟩
  obtain ⟨a, b, hab, h₁, h₂⟩ := tail_bounds hd hl e
  have left (x) (hx : x ≤ a) : P x x := ⟨fun _ => rfl, h₁ x hx⟩
  have right (x) (hx : b ≤ x) : P x x := ⟨fun _ => rfl, h₂ x hx⟩
  obtain ⟨t, ht⟩ := realizes_global hab.le
    (realizes_of_gaps cuts at_cut gap hab (left a le_rfl) (right b le_rfl)) left right
  exact ⟨t.trans e, fun i x => ((ht x).1 i).trans (hold i (t x)), fun x => (ht x).2⟩

end Erdos1083.RQE

/- # Finite coefficient tests and sign alignment under specialization -/

namespace Erdos1083.RQE.Coeff

open Polynomial SignType
open scoped Polynomial

variable {S A : Type*} [CommRing S]

/-- Alignment of a single symbolic polynomial under two specializations. -/
def Aligned (f g : S →+* ℝ) (e : ℝ ≃o ℝ) (p : S[X]) : Prop :=
  ∀ z, sign ((p.map f).eval z) = sign ((p.map g).eval (e z))

/-- The projection claim, localized to one finite family. -/
def Projectable (val : A → S →+* ℝ) (ps : Finset S[X]) : Prop :=
  ∃ ts : Finset S, ∀ x y : A, (∀ c ∈ ts, sign (val x c) = sign (val y c)) →
    ∃ e : ℝ ≃o ℝ, ∀ p ∈ ps, Aligned (val x) (val y) e p

/-- It suffices to store the coefficients indexed by the supports. -/
noncomputable def coeffTests (ps : Finset S[X]) : Finset S := by
  classical exact ps.biUnion fun p => p.support.image p.coeff

/-- Equality of all coefficient signs of two (already specialized) polynomials. -/
def CoeffSigns (P Q : ℝ[X]) : Prop := ∀ n, sign (P.coeff n) = sign (Q.coeff n)

theorem coeffSigns_of_tests {ps : Finset S[X]} {f g : S →+* ℝ}
    (ht : ∀ c ∈ coeffTests ps, sign (f c) = sign (g c)) {p : S[X]} (hp : p ∈ ps) :
    CoeffSigns (p.map f) (p.map g) := by
  classical
  intro n
  simp only [coeff_map]
  by_cases hn : n ∈ p.support
  · exact ht _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ hn⟩)
  · simp [notMem_support_iff.mp hn]

theorem zero_iff_of_sign_eq {a b : ℝ} (h : sign a = sign b) : a = 0 ↔ b = 0 := by
  rw [← sign_eq_zero_iff, h, sign_eq_zero_iff]

theorem CoeffSigns.support_eq {P Q : ℝ[X]} (h : CoeffSigns P Q) : P.support = Q.support := by
  ext n
  exact mem_support_iff.trans ((zero_iff_of_sign_eq (h n)).not.trans mem_support_iff.symm)

theorem CoeffSigns.natDegree_eq {P Q : ℝ[X]} (h : CoeffSigns P Q) : P.natDegree = Q.natDegree := by
  rw [natDegree, natDegree, degree, degree, h.support_eq]

theorem CoeffSigns.leading_sign {P Q : ℝ[X]} (h : CoeffSigns P Q) :
    sign P.leadingCoeff = sign Q.leadingCoeff := by
  simpa only [leadingCoeff, h.natDegree_eq] using h Q.natDegree

private theorem eval_of_natDegree_zero {P : ℝ[X]} (hd : P.natDegree = 0) (z : ℝ) :
    P.eval z = P.coeff 0 :=
  (congrArg (eval z) (eq_C_of_natDegree_eq_zero hd)).trans (eval_C ..)

theorem CoeffSigns.constant_sign {P Q : ℝ[X]} (h : CoeffSigns P Q) (hd : P.natDegree = 0)
    (z w : ℝ) : sign (P.eval z) = sign (Q.eval w) := by
  rw [eval_of_natDegree_zero hd, eval_of_natDegree_zero (h.natDegree_eq.symm.trans hd)]
  exact h 0

/-- The base case includes the empty family and the zero polynomial. -/
theorem projectable_constants (val : A → S →+* ℝ) (ps : Finset S[X])
    (hd : ∀ p ∈ ps, p.natDegree = 0) : Projectable val ps := by
  refine ⟨coeffTests ps, fun x y h => ⟨OrderIso.refl ℝ, fun p hp z => ?_⟩⟩
  apply (coeffSigns_of_tests h hp).constant_sign
  exact Nat.eq_zero_of_le_zero (natDegree_map_le.trans_eq (hd p hp))

end Erdos1083.RQE.Coeff

/- # Monic remainders for all possible specialized degrees

The formal divisor has a literal leading `1`. No coefficient of the symbolic polynomial
is assumed to be a unit, or even to stay nonzero after specialization.
-/

namespace Erdos1083.RQE.Coeff

open Polynomial
open scoped Polynomial

variable {S : Type*} [CommRing S]

/-- Keep precisely the terms of exponent strictly below `j`. -/
private noncomputable def below (q : S[X]) (j : ℕ) : S[X] :=
  ∑ i ∈ Finset.range j, monomial i (q.coeff i)

private theorem below_coeff (q : S[X]) (j i : ℕ) :
    (below q j).coeff i = if i < j then q.coeff i else 0 := by
  simp [below, finsetSum_coeff, coeff_monomial]

/-- Formal normalization at prospective degree `j`, whether or not `q.coeff j` is a unit. -/
private noncomputable def divisor (invS : S → S) (q : S[X]) (j : ℕ) : S[X] :=
  X ^ j + C (invS (q.coeff j)) * below q j

private theorem divisor_monic_degree [Nontrivial S] (invS : S → S) (q : S[X]) (j : ℕ) :
    (divisor invS q j).IsMonicOfDegree j := by
  apply (isMonicOfDegree_iff ..).mpr
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp [divisor, coeff_X_pow, hi.ne', coeff_C_mul, below_coeff, hi.not_gt]
  · simp [divisor, coeff_C_mul, below_coeff]

/-- The remainder test indexed by the divisor `q` and the degree `j`. -/
noncomputable def remainder (invS : S → S) (p q : S[X]) (j : ℕ) : S[X] :=
  p %ₘ divisor invS q j

theorem remainder_natDegree_lt (invS : S → S) (p q : S[X]) {j : ℕ} (hj : 0 < j) :
    (remainder invS p q j).natDegree < j := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · rw [natDegree_of_subsingleton]
    exact hj
  have hm := divisor_monic_degree invS q j
  have hn : divisor invS q j ≠ 1 := by
    intro h
    simpa [h] using hm.natDegree_eq.trans_ne hj.ne'
  exact (natDegree_modByMonic_lt p hm.monic hn).trans_eq hm.natDegree_eq

/-- At its actual positive degree, the formal normalization specializes to the usual
normalization over `ℝ`. The coefficients above that degree vanish only *after* mapping. -/
private theorem map_divisor (f : S →+* ℝ) (invS : S → S) (hinv : ∀ c, f (invS c) = (f c)⁻¹)
    (q : S[X]) {j : ℕ} (hj : 0 < j) (hd : (q.map f).natDegree = j) :
    (divisor invS q j).map f = C ((f (q.coeff j))⁻¹) * q.map f := by
  have hq : q.map f ≠ 0 := by
    intro h
    simpa [h] using hd.trans_ne hj.ne'
  have hc : f (q.coeff j) ≠ 0 := by
    rw [← coeff_map, ← hd, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hq
  ext i
  rcases lt_trichotomy i j with hl | rfl | hr
  · simp [divisor, coeff_X_pow, hl.ne, coeff_C_mul, below_coeff, hl, hinv]
  · simp [divisor, coeff_C_mul, below_coeff, hc]
  · have hi : (q.map f).coeff i = 0 := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hr)
    rw [coeff_C_mul, hi, mul_zero]
    simp [divisor, coeff_X_pow, hr.ne', coeff_C_mul, below_coeff, hr.not_gt]

theorem eval_remainder (f : S →+* ℝ) (invS : S → S) (hinv : ∀ c, f (invS c) = (f c)⁻¹)
    (p q : S[X]) {j : ℕ} (hj : 0 < j) (hd : (q.map f).natDegree = j) {z : ℝ}
    (hz : (q.map f).eval z = 0) : ((remainder invS p q j).map f).eval z = (p.map f).eval z := by
  rw [remainder, ← eval₂_eq_eval_map, ← eval₂_eq_eval_map]
  apply eval₂_modByMonic_eq_self_of_root
  rw [eval₂_eq_eval_map, map_divisor f invS hinv q hj hd, eval_mul, hz, mul_zero]

open scoped Classical

/-- The recursive family: the remaining polynomials, the formal derivative, and one
remainder for every potential positive specialized degree of every one of these divisors. -/
noncomputable def reduced (invS : S → S) (p : S[X]) (rest : Finset S[X]) : Finset S[X] :=
  let ws := insert p.derivative rest
  ws ∪ ws.biUnion fun q => (Finset.Icc 1 q.natDegree).image (remainder invS p q)

theorem mem_reduced {invS : S → S} {p r : S[X]} {rest : Finset S[X]} :
    r ∈ reduced invS p rest ↔ r ∈ insert p.derivative rest ∨
      ∃ q ∈ insert p.derivative rest, ∃ j ∈ Finset.Icc 1 q.natDegree, remainder invS p q j = r := by
  simp only [reduced, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]

/-- Only old polynomials can attain the degree of the polynomial we removed. -/
theorem mem_rest_or_degree_lt {invS : S → S} {p r : S[X]} {rest : Finset S[X]}
    (hp : 0 < p.natDegree) (hm : ∀ q ∈ rest, q.natDegree ≤ p.natDegree)
    (hr : r ∈ reduced invS p rest) : r ∈ rest ∨ r.natDegree < p.natDegree := by
  have split {q : S[X]} (hq : q ∈ insert p.derivative rest) :
      q ∈ rest ∨ q.natDegree < p.natDegree := by
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact .inr (natDegree_derivative_lt hp.ne')
    · exact .inl hq
  rcases mem_reduced.mp hr with h | ⟨q, hq, j, hj, rfl⟩
  · exact split h
  · obtain ⟨hj, hle⟩ := Finset.mem_Icc.mp hj
    exact .inr ((remainder_natDegree_lt invS p q hj).trans_le
      (hle.trans ((split hq).elim (hm q) LT.lt.le)))

end Erdos1083.RQE.Coeff

/- # Using the independent analytic lift for one symbolic polynomial -/

namespace Erdos1083.RQE.Coeff

open Polynomial SignType
open scoped Polynomial Classical

variable {S A : Type*} [CommRing S]

/-- At a cut coming from `q`, choose its *actual* degree. A nonzero constant cannot
supply a cut. The recursive alignment transports the root and compares the remainders. -/
private theorem sign_at_root {f g : S →+* ℝ} (invS : S → S)
    (hf : ∀ c, f (invS c) = (f c)⁻¹) (hg : ∀ c, g (invS c) = (g c)⁻¹)
    {p q : S[X]} {rest : Finset S[X]} {e : ℝ ≃o ℝ}
    (hrec : ∀ r ∈ reduced invS p rest, Aligned f g e r)
    (hq : q ∈ insert p.derivative rest) (hc : CoeffSigns (q.map f) (q.map g))
    (hn : q.map f ≠ 0) {z : ℝ} (hz : (q.map f).eval z = 0) :
    sign ((p.map f).eval z) = sign ((p.map g).eval (e z)) := by
  have hj : 0 < (q.map f).natDegree :=
    natDegree_pos_of_eval₂_root hn (RingHom.id ℝ) hz (fun _ h => h)
  have hz' := (zero_iff_of_sign_eq (hrec q (mem_reduced.mpr (.inl hq)) z)).mp hz
  have ht : remainder invS p q (q.map f).natDegree ∈ reduced invS p rest :=
    mem_reduced.mpr (.inr ⟨q, hq, _, Finset.mem_Icc.mpr ⟨hj, natDegree_map_le⟩, rfl⟩)
  simpa only [eval_remainder f invS hf p q hj rfl hz,
    eval_remainder g invS hg p q hj hc.natDegree_eq.symm hz'] using hrec _ ht z

/-- Reindex only the old family for `ExtendStep`: the auxiliary remainder and derivative
alignments are inputs to the lift and need not be preserved by its output. -/
private theorem extend_aligned (h : ExtendStep) {p : S[X]} {rest : Finset S[X]}
    {f g : S →+* ℝ} {e : ℝ ≃o ℝ} (hp : 0 < (p.map f).natDegree)
    (hc : CoeffSigns (p.map f) (p.map g))
    (hws : ∀ q ∈ insert p.derivative rest, Aligned f g e q)
    (hcut : ∀ q ∈ insert p.derivative rest, q.map f ≠ 0 → ∀ z, (q.map f).eval z = 0 →
      sign ((p.map f).eval z) = sign ((p.map g).eval (e z))) :
    ∃ e' : ℝ ≃o ℝ, ∀ q ∈ insert p rest, Aligned f g e' q := by
  let idx := rest.equivFin.symm
  let L := fun i : Fin rest.card => (idx i).val.map f
  let R := fun i : Fin rest.card => (idx i).val.map g
  have old (i : Fin rest.card) : ∀ z, sign ((L i).eval z) = sign ((R i).eval (e z)) :=
    hws _ (Finset.mem_insert_of_mem (idx i).property)
  have der (z : ℝ) : sign ((p.map f).derivative.eval z) = sign ((p.map g).derivative.eval (e z)) := by
    simpa only [derivative_map] using hws _ (Finset.mem_insert_self ..) z
  have cut (z : ℝ) (hz : (p.map f).derivative.eval z = 0 ∨ ∃ i, L i ≠ 0 ∧ (L i).eval z = 0) :
      sign ((p.map f).eval z) = sign ((p.map g).eval (e z)) := by
    rcases hz with hd | ⟨i, hn, hi⟩
    · apply hcut p.derivative (Finset.mem_insert_self ..) _ z
      · simpa only [derivative_map] using hd
      · simpa only [derivative_map] using (derivative_ne_zero.mpr hp.ne')
    · exact hcut _ (Finset.mem_insert_of_mem (idx i).property) hn z hi
  obtain ⟨e', ho, hn⟩ := h rest.card L R (p.map f) (p.map g) hp hc.natDegree_eq hc.leading_sign
    e old der cut
  refine ⟨e', fun q hq => ?_⟩
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact hn
  · simpa only [Aligned, L, R, idx, Equiv.symm_apply_apply] using ho (rest.equivFin ⟨q, hq⟩)

/-- Reduction step, including specializations where the inserted polynomial loses degree
or vanishes identically. -/
theorem projectable_insert (h : ExtendStep) (val : A → S →+* ℝ) (invS : S → S)
    (hinv : ∀ x c, val x (invS c) = (val x c)⁻¹) (p : S[X]) (rest : Finset S[X])
    (ih : Projectable val (reduced invS p rest)) : Projectable val (insert p rest) := by
  let ws := insert p.derivative rest
  obtain ⟨ts, hts⟩ := ih
  refine ⟨ts ∪ coeffTests (insert p ws), fun x y hxy => ?_⟩
  obtain ⟨e, he⟩ := hts x y fun c hct => hxy c (Finset.mem_union_left _ hct)
  have coeff (q : S[X]) (hq : q ∈ insert p ws) : CoeffSigns (q.map (val x)) (q.map (val y)) :=
    coeffSigns_of_tests (fun c hc => hxy c (Finset.mem_union_right _ hc)) hq
  have aligned (q : S[X]) (hq : q ∈ ws) : Aligned (val x) (val y) e q :=
    he q (mem_reduced.mpr (.inl hq))
  have cp := coeff p (Finset.mem_insert_self ..)
  by_cases h0 : (p.map (val x)).natDegree = 0
  · refine ⟨e, fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact fun z => cp.constant_sign h0 z (e z)
    · exact aligned q (Finset.mem_insert_of_mem hq)
  · apply extend_aligned h (Nat.pos_of_ne_zero h0) cp aligned
    intro q hq hn z hz
    exact sign_at_root invS (hinv x) (hinv y) he hq (coeff q (Finset.mem_insert_of_mem hq)) hn hz

end Erdos1083.RQE.Coeff

/- # Coefficient projection from the univariate analytic lifting step

We induct lexicographically on the maximal nominal degree and the number of members
of that degree. Thus a step may introduce arbitrarily many tests of smaller degree.
-/

namespace Erdos1083.RQE

universe u v

namespace Coeff

open Polynomial
open scoped Polynomial Classical

variable {S A : Type*} [CommRing S]

private noncomputable def maxDeg (ps : Finset S[X]) : ℕ := ps.sup natDegree

private noncomputable def complexity (ps : Finset S[X]) : ℕ × ℕ :=
  (maxDeg ps, (ps.filter fun p => p.natDegree = maxDeg ps).card)

private theorem degree_le_max {p : S[X]} {ps : Finset S[X]} (hp : p ∈ ps) :
    p.natDegree ≤ maxDeg ps := Finset.le_sup (f := natDegree) hp

private theorem complexity_reduced_lt (invS : S → S) {p : S[X]} {ps : Finset S[X]}
    (hp : p ∈ ps) (hd : p.natDegree = maxDeg ps) (hpos : 0 < p.natDegree) :
    Prod.Lex (· < ·) (· < ·) (complexity (reduced invS p (ps.erase p))) (complexity ps) := by
  let rs := reduced invS p (ps.erase p)
  have classify {q : S[X]} (hq : q ∈ rs) : q ∈ ps.erase p ∨ q.natDegree < maxDeg ps := by
    rw [← hd]
    exact mem_rest_or_degree_lt hpos
      (fun _ hr => (degree_le_max (Finset.mem_of_mem_erase hr)).trans_eq hd.symm) hq
  have upper : maxDeg rs ≤ maxDeg ps := Finset.sup_le fun q hq =>
    (classify hq).elim (fun hr => degree_le_max (Finset.mem_of_mem_erase hr)) LT.lt.le
  change Prod.Lex _ _ (maxDeg rs, (rs.filter fun q => q.natDegree = maxDeg rs).card) _
  rcases upper.lt_or_eq with hlt | heq
  · exact Prod.Lex.left _ _ hlt
  rw [heq]
  apply Prod.Lex.right
  let top := ps.filter fun q => q.natDegree = maxDeg ps
  have hpTop : p ∈ top := Finset.mem_filter.mpr ⟨hp, hd⟩
  refine (Finset.card_le_card (t := top.erase p) ?_).trans_lt (Finset.card_erase_lt_of_mem hpTop)
  intro q hq
  obtain ⟨hr, hdeg⟩ := Finset.mem_filter.mp hq
  have hold := (classify hr).resolve_right (not_lt.mpr hdeg.ge)
  exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hold).1,
    Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hold, hdeg⟩⟩

private theorem projectable_of_extend (h : ExtendStep) (val : A → S →+* ℝ) (invS : S → S)
    (hinv : ∀ x c, val x (invS c) = (val x c)⁻¹) (ps : Finset S[X]) : Projectable val ps := by
  refine (InvImage.wf (complexity (S := S)) (Nat.lt_wfRel.wf.prod_lex Nat.lt_wfRel.wf)).induction ps ?_
  intro ps ih
  by_cases h0 : maxDeg ps = 0
  · exact projectable_constants val ps fun _ hp => Nat.eq_zero_of_le_zero ((degree_le_max hp).trans_eq h0)
  have hne : ps.Nonempty := by
    by_contra hn
    exact h0 (by simp [maxDeg, Finset.not_nonempty_iff_eq_empty.mp hn])
  obtain ⟨p, hp, hd⟩ := ps.exists_mem_eq_sup hne natDegree
  have hd' : p.natDegree = maxDeg ps := hd.symm
  have hpos : 0 < p.natDegree := Nat.pos_of_ne_zero (hd'.trans_ne h0)
  have smaller := ih _ (complexity_reduced_lt invS hp hd' hpos)
  simpa only [Finset.insert_erase hp] using projectable_insert h val invS hinv p (ps.erase p) smaller

end Coeff

/-- Reduce finite sign alignment over a coefficient dictionary to the independent analytic
`ExtendStep`. No injectivity or field structure on the coefficient ring is required. -/
theorem coeff_projection_of_extend (h : ExtendStep) : CoeffProjection.{u,v} := by
  intro S _ A val invS hinv ps
  exact Coeff.projectable_of_extend h val invS hinv ps

end Erdos1083.RQE

/- # Piecewise rational functions and finite polynomial sign dictionaries

The coefficient functions used in univariate sign-determination form a genuine ring of
real-valued functions, closed under *total* pointwise inverse, even at poles.  Each of their
signs is itself controlled by a finite list of signs of polynomials in the original parameters.
-/

noncomputable section

namespace Erdos1083.RQE

open MvPolynomial Finset SignType

variable {K σ : Type*} [CommRing K] (h : K →+* ℝ)

/-- The two parameter tuples have the same polynomial signs throughout `T`. -/
def Matches (T : Finset (MvPolynomial σ K)) (a b : σ → ℝ) : Prop :=
  ∀ p ∈ T, sign (eval₂ h a p) = sign (eval₂ h b p)

/-- A predicate is semialgebraic over `h` when membership is a union of some of the finitely many
sign patterns of a fixed finite list of polynomials over `K`. -/
def Semialgebraic (P : (σ → ℝ) → Prop) : Prop :=
  ∃ T : Finset (MvPolynomial σ K), ∀ a b, Matches h T a b → (P a ↔ P b)

private theorem rat_add {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (a b : ℝ) :
    a / u + b / v = (a * v + b * u) / (u * v) := by field_simp

/-- Piecewise rational functions with finitely many possible numerators and denominators.
The denominator is nonvanishing everywhere on its active piece. -/
private def PiecewiseRat (f : (σ → ℝ) → ℝ) : Prop :=
  ∃ (T : Finset (MvPolynomial σ K)) (B : Finset (MvPolynomial σ K × MvPolynomial σ K)),
    ∀ x, ∃ b ∈ B, ∀ y, Matches h T x y →
      eval₂ h y b.2 ≠ 0 ∧ f y = eval₂ h y b.1 / eval₂ h y b.2

private lemma poly_rat (p : MvPolynomial σ K) : PiecewiseRat h (fun y => eval₂ h y p) := by
  classical
  exact ⟨∅, {(p,1)}, fun _ => ⟨(p,1), by simp, fun _ _ => by simp⟩⟩

private lemma neg_rat {f : (σ → ℝ) → ℝ} (hf : PiecewiseRat h f) : PiecewiseRat h (-f) := by
  classical
  obtain ⟨T,B,H⟩ := hf
  let g := fun b : MvPolynomial σ K × MvPolynomial σ K => (-b.1, b.2)
  refine ⟨T, B.image g, ?_⟩
  intro x
  obtain ⟨b,hb,hb'⟩ := H x
  refine ⟨g b, mem_image_of_mem g hb, ?_⟩
  intro y hy
  obtain ⟨hd,he⟩ := hb' y hy
  exact ⟨hd, by simpa [g,neg_div] using congrArg Neg.neg he⟩

private lemma add_rat {f g : (σ → ℝ) → ℝ} (hf : PiecewiseRat h f) (hg : PiecewiseRat h g) :
    PiecewiseRat h (f + g) := by
  classical
  obtain ⟨T,B,H⟩ := hf
  obtain ⟨U,C,J⟩ := hg
  let op := fun (b c : MvPolynomial σ K × MvPolynomial σ K) =>
    (b.1 * c.2 + c.1 * b.2, b.2 * c.2)
  refine ⟨T ∪ U, (B ×ˢ C).image (fun p => op p.1 p.2), ?_⟩
  intro x
  obtain ⟨b,hb,hb'⟩ := H x
  obtain ⟨c,hc,hc'⟩ := J x
  refine ⟨op b c, Finset.mem_image.mpr ⟨(b,c), mk_mem_product hb hc, rfl⟩, ?_⟩
  intro y hy
  obtain ⟨db,eb⟩ := hb' y (fun p hp => hy p (mem_union_left _ hp))
  obtain ⟨dc,ec⟩ := hc' y (fun p hp => hy p (mem_union_right _ hp))
  dsimp only [op, Pi.add_apply]
  rw [eval₂_mul, eval₂_add, eval₂_mul, eval₂_mul, eb, ec]
  exact ⟨mul_ne_zero db dc, rat_add db dc _ _⟩

private lemma mul_rat {f g : (σ → ℝ) → ℝ} (hf : PiecewiseRat h f) (hg : PiecewiseRat h g) :
    PiecewiseRat h (f * g) := by
  classical
  obtain ⟨T,B,H⟩ := hf
  obtain ⟨U,C,J⟩ := hg
  let op := fun (b c : MvPolynomial σ K × MvPolynomial σ K) => (b.1 * c.1, b.2 * c.2)
  refine ⟨T ∪ U, (B ×ˢ C).image (fun p => op p.1 p.2), ?_⟩
  intro x
  obtain ⟨b,hb,hb'⟩ := H x
  obtain ⟨c,hc,hc'⟩ := J x
  refine ⟨op b c, Finset.mem_image.mpr ⟨(b,c), mk_mem_product hb hc, rfl⟩, ?_⟩
  intro y hy
  obtain ⟨db,eb⟩ := hb' y (fun p hp => hy p (mem_union_left _ hp))
  obtain ⟨dc,ec⟩ := hc' y (fun p hp => hy p (mem_union_right _ hp))
  dsimp only [op, Pi.mul_apply]
  rw [eval₂_mul, eval₂_mul, eb, ec]
  exact ⟨mul_ne_zero db dc, div_mul_div_comm ..⟩

private lemma inv_rat {f : (σ → ℝ) → ℝ} (hf : PiecewiseRat h f) :
    PiecewiseRat h (f⁻¹) := by
  classical
  obtain ⟨T,B,H⟩ := hf
  refine ⟨T ∪ B.image Prod.fst, insert (0,1) (B.image Prod.swap), ?_⟩
  intro x
  obtain ⟨b,hb,hb'⟩ := H x
  have heq (y) (hy : Matches h (T ∪ B.image Prod.fst) x y) :
      (eval₂ h x b.1 = 0) ↔ eval₂ h y b.1 = 0 := by
    rw [← sign_eq_zero_iff, hy _ (mem_union_right _ (mem_image_of_mem _ hb)), sign_eq_zero_iff]
  have hp (y) (hy : Matches h (T ∪ B.image Prod.fst) x y) :=
    (hb' y (fun p hp => hy p (mem_union_left _ hp))).2
  by_cases h0 : eval₂ h x b.1 = 0
  · exact ⟨(0,1), mem_insert_self .., fun y hy => by simp [hp y hy,(heq _ hy).mp h0]⟩
  · refine ⟨b.swap, mem_insert_of_mem (mem_image_of_mem _ hb), ?_⟩
    intro y hy
    exact ⟨(heq y hy).not.mp h0, by simp [hp y hy]⟩

/-- Ring dictionary used for symbolic coefficient tests. -/
def ratRing : Subring ((σ → ℝ) → ℝ) where
  carrier := {f | PiecewiseRat h f}
  add_mem' := add_rat h
  neg_mem' := neg_rat h
  mul_mem' := mul_rat h
  zero_mem' := by change PiecewiseRat h (fun _ => (0:ℝ)); simpa using poly_rat (σ := σ) h 0
  one_mem' := by change PiecewiseRat h (fun _ => (1:ℝ)); simpa using poly_rat (σ := σ) h 1

/-- Evaluate a coefficient at a parameter. -/
def paramVal (x : σ → ℝ) : ratRing (σ := σ) h →+* ℝ :=
  (Pi.evalRingHom _ x).comp (ratRing h).subtype

/-- Total inverse in the coefficient dictionary. -/
def invRat (f : ratRing (σ := σ) h) : ratRing (σ := σ) h :=
  ⟨(f.val)⁻¹, inv_rat h f.property⟩

/-- Embed the original polynomial parameters. -/
def asRat : MvPolynomial σ K →+* ratRing (σ := σ) h where
  toFun p := ⟨fun y => eval₂ h y p, poly_rat h p⟩
  map_one' := Subtype.ext <| funext fun x => eval₂_one h x
  map_zero' := Subtype.ext <| funext fun x => eval₂_zero h x
  map_mul' _ _ := Subtype.ext <| funext fun x => eval₂_mul h x
  map_add' _ _ := Subtype.ext <| funext fun x => eval₂_add h x

theorem sign_determined (f : ratRing (σ := σ) h) : ∃ T : Finset (MvPolynomial σ K),
    ∀ ⦃x y⦄, Matches h T x y → sign (paramVal h x f) = sign (paramVal h y f) := by
  classical
  obtain ⟨T,B,H⟩ := f.property
  refine ⟨T ∪ B.image Prod.fst ∪ B.image Prod.snd, ?_⟩
  intro x y hy
  obtain ⟨b,hb,hb'⟩ := H x
  have ex := (hb' x (fun _ _ => rfl)).2
  have ey := (hb' y (fun p hp => hy p (mem_union_left _ (mem_union_left _ hp)))).2
  change sign (f.val x) = sign (f.val y)
  have div_sign (a b : ℝ) : sign (a/b) = sign a / sign b := map_div₀ signHom a b
  rw [ex, ey, div_sign, div_sign,
    hy _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hb))),
    hy _ (mem_union_right _ (mem_image_of_mem _ hb))]

end Erdos1083.RQE

end

/- # Real projection theorem over the original coefficient ring

A *single*, finite polynomial dictionary in the free variables controls the ordered sequence
of all sign patterns on every real one-dimensional fiber of a fixed polynomial family.
This gives Tarski--Seidenberg for every finite existential block and, by complementation,
universal blocks as well.  The tests come from polynomials in the input coefficient ring,
rather than from arbitrary semialgebraic sets with extra real parameters.
-/

noncomputable section

namespace Erdos1083.RQE

open MvPolynomial Finset SignType

universe u v

variable {K σ τ : Type*} [CommRing K] (h : K →+* ℝ)

/-- Checked sign determination by symbolic differentiation and remainders. -/
theorem coeff_projection : CoeffProjection.{u,v} := coeff_projection_of_extend extend_step

private def bindRat : MvPolynomial (Option σ) K →+* Polynomial (ratRing (σ := σ) h) :=
  eval₂Hom (Polynomial.C.comp ((asRat h).comp C))
    (fun i => i.elim Polynomial.X (fun j => Polynomial.C (asRat h (X j))))

private theorem eval_bindRat (p : MvPolynomial (Option σ) K) (x : σ → ℝ) (z : ℝ) :
    (((bindRat h p).map (paramVal h x)).eval z) = eval₂ h (fun i => i.elim z x) p := by
  rw [Polynomial.eval_map]
  have eq : (Polynomial.eval₂RingHom (paramVal h x) z).comp (bindRat h) =
      eval₂Hom h (fun i : Option σ => i.elim z x) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, bindRat, MvPolynomial.eval₂Hom_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change eval₂ h x (C r) = h r
      exact eval₂_C ..
    · intro i
      cases i with
      | none => simp [bindRat]
      | some i =>
        simp only [RingHom.comp_apply, bindRat, MvPolynomial.eval₂Hom_X', Option.elim_some,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        change eval₂ h x (X i) = x i
        exact eval₂_X ..
  exact RingHom.congr_fun eq p

/-- Uniform real sign decomposition in one fiber variable. -/
theorem fiber_alignment (ps : Finset (MvPolynomial (Option σ) K)) :
    ∃ T : Finset (MvPolynomial σ K), ∀ x y : σ → ℝ, Matches h T x y →
      ∃ e : ℝ ≃o ℝ, ∀ z, Matches h ps (fun i => i.elim z x) (fun i => i.elim (e z) y) := by
  classical
  obtain ⟨ts,H⟩ := coeff_projection _ _ (paramVal h) (invRat h) (fun _ _ => rfl)
    (ps.image (bindRat h))
  choose F hF using (sign_determined (σ := σ) h)
  refine ⟨ts.biUnion F, ?_⟩
  intro x y hy
  obtain ⟨e,he⟩ := H x y (fun c hc => hF c (fun p hp => hy p (mem_biUnion.mpr ⟨c,hc,hp⟩)))
  refine ⟨e, ?_⟩
  intro z p hp
  simpa only [eval_bindRat] using he (bindRat h p) (mem_image_of_mem _ hp) z

/-- Tarski--Seidenberg: existentially quantify one real variable. -/
theorem Semialgebraic.ex {P : (Option σ → ℝ) → Prop} (hP : Semialgebraic h P) :
    Semialgebraic h (fun x => ∃ z : ℝ, P (fun i => i.elim z x)) := by
  obtain ⟨S,hS⟩ := hP
  obtain ⟨T,hT⟩ := fiber_alignment h S
  refine ⟨T, ?_⟩
  intro x y hy
  obtain ⟨e,he⟩ := hT x y hy
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨e z, (hS _ _ (he z)).mp hz⟩
  · rintro ⟨z,hz⟩
    exact ⟨e.symm z, (hS _ _ (he (e.symm z))).mpr (by simpa using hz)⟩

theorem Semialgebraic.not {P : (σ → ℝ) → Prop} (hP : Semialgebraic h P) :
    Semialgebraic h (fun x => ¬ P x) := by
  obtain ⟨S,hS⟩ := hP
  exact ⟨S,fun x y hy => (hS x y hy).not⟩

theorem Semialgebraic.congr {P Q : (σ → ℝ) → Prop} (hP : Semialgebraic h P)
    (H : ∀ x, P x ↔ Q x) : Semialgebraic h Q := by
  obtain ⟨S,hS⟩ := hP
  exact ⟨S, fun x y hy => (H x).symm.trans ((hS x y hy).trans (H y))⟩

theorem Semialgebraic.all {P : (Option σ → ℝ) → Prop} (hP : Semialgebraic h P) :
    Semialgebraic h (fun x => ∀ z : ℝ, P (fun i => i.elim z x)) := by
  classical
  apply Semialgebraic.congr h (Semialgebraic.not h ((hP.not h).ex h))
  simp

theorem Semialgebraic.and {P Q : (σ → ℝ) → Prop} (hP : Semialgebraic h P)
    (hQ : Semialgebraic h Q) : Semialgebraic h (fun x => P x ∧ Q x) := by
  classical
  obtain ⟨T,hT⟩ := hP
  obtain ⟨S,hS⟩ := hQ
  exact ⟨T ∪ S, fun x y hy => and_congr (hT x y fun p hp => hy p (mem_union_left _ hp))
    (hS x y fun p hp => hy p (mem_union_right _ hp))⟩

theorem Semialgebraic.or {P Q : (σ → ℝ) → Prop} (hP : Semialgebraic h P)
    (hQ : Semialgebraic h Q) : Semialgebraic h (fun x => P x ∨ Q x) := by
  classical
  apply Semialgebraic.congr h (((hP.not h).and h (hQ.not h)).not h)
  intro x
  tauto

theorem Semialgebraic.atom (p : MvPolynomial σ K) (A : SignType → Prop) :
    Semialgebraic h (fun x => A (sign (eval₂ h x p))) := by
  classical exact ⟨{p},fun x y hy => iff_of_eq (congrArg A (hy p (mem_singleton_self p)))⟩

/-- Preimages by tuples of coordinate-polynomials over the input ring. -/
theorem Semialgebraic.polyMap {P : (σ → ℝ) → Prop} (hP : Semialgebraic h P)
    (v : σ → MvPolynomial τ K) : Semialgebraic h (fun y => P fun i => eval₂ h y (v i)) := by
  classical
  obtain ⟨T,hT⟩ := hP
  refine ⟨T.image (bind₁ v), ?_⟩
  intro x y hy
  apply hT (fun i => eval₂ h x (v i)) (fun i => eval₂ h y (v i))
  intro p hp
  have e := hy _ (mem_image_of_mem (bind₁ v) hp)
  change sign (eval₂Hom h x (bind₁ v p)) = sign (eval₂Hom h y (bind₁ v p)) at e
  rw [eval₂Hom_bind₁, eval₂Hom_bind₁] at e
  exact e

theorem Semialgebraic.reindex {P : (σ → ℝ) → Prop} (hP : Semialgebraic h P)
    (v : σ → τ) : Semialgebraic h (fun y => P (y ∘ v)) := by
  simpa only [eval₂_X, Function.comp_def] using hP.polyMap h (X ∘ v)

end Erdos1083.RQE

end
