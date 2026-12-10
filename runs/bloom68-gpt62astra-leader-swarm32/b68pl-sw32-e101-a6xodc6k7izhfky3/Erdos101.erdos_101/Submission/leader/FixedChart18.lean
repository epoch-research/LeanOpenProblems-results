import FormalConjecturesUtil
import Submission.GoodCenters18

/-! Ordinary tangents in a *single* chart even with arbitrarily varying opposing curves. -/

noncomputable section
namespace Erdos101.FixedChart18

open Polynomial Erdos101.Tangent18 Erdos101.TangentField28 Erdos101.TangentCert18 Erdos101.Specialize18

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- A primitive plane equation has no identically zero vertical fiber. -/
lemma vertical_fiber {g : Bi k} (hg : g.IsPrimitive) (a : k) : g.map (evalRingHom a) ≠ 0 := by
  intro h
  apply (irreducible_X_sub_C a).not_isUnit (hg (X-C a) ((C_dvd_iff_dvd_coeff _ _).mpr ?_))
  intro i; apply dvd_iff_isRoot.mpr; simpa [IsRoot] using congrArg (fun z : k[X] ↦ z.coeff i) h

lemma prim_const [IsAlgClosed k] {g : Bi k} (hg : g.IsPrimitive) {u v : L}
    (ha : IsAlgebraic k u) (hz : point g u v=0) : IsAlgebraic k v := by
  obtain ⟨a,rfl⟩ := exists_const ha
  refine ⟨g.map (evalRingHom a),vertical_fiber hg a,?_⟩
  let p := g.map (evalRingHom a)
  have he : fiber g (algebraMap k L a) = p.map (algebraMap k L) := by
    simp only [fiber,p,map_map]; congr 1; ext <;> simp
  simpa [point,he,Polynomial.eval_map_algebraMap,p] using hz

lemma vertical_irred {p : k[X]} (h : Irreducible (C p)) : Irreducible p := by
  constructor
  · exact fun hp ↦ h.not_isUnit (hp.map C)
  · intro a b hab
    have e : C p = C a*C b := by rw [hab,map_mul]
    exact (h.2 e).imp isUnit_C.mp isUnit_C.mp

/-- The ordinary generic tangent from a monic primary `f` has no tangency at all
to another plane irreducible `g`, whether or not `g` is monic in this chart.
Vertical line equations, for which the generic ordinate form is constant, are included. -/
lemma other_fixed [IsAlgClosed k] [CharZero k] {D : Derivation k L L} {m b q : L}
    (hm : D m ≠ 0) (hb : D b = -q*D m) (hq : D q ≠ 0)
    {f g : Bi k} (hf : f.Monic) (hi : Irreducible f) (hg : Irreducible g) (hnd : ¬ f ∣ g)
    (ht : (slice f m b).eval q=0) (u : L) (hu : (slice g m b).eval u=0) :
    (slice g m b).derivative.eval u ≠ 0 := by
  by_cases hv : g.natDegree=0
  · have e := eq_C_of_natDegree_eq_zero hv
    have h := vertical_irred (e ▸ hg)
    have he : slice g m b=(g.coeff 0).map (algebraMap k L) := by rw [e]; simp [slice]
    rw [he] at hu ⊢
    exact (h.separable.map (f := algebraMap k L)).eval₂_derivative_ne_zero (RingHom.id L) hu
  have hprim := hg.isPrimitive hv
  have hq' := marked_not_concurrent hm hb hq
  have ha : Transcendental k u := by
    intro hal
    obtain ⟨c,hc⟩ := exists_const hal
    have hz := (eval_slice g m b u).symm.trans hu
    obtain ⟨d,hd⟩ := exists_const (prim_const hprim hal hz)
    exact hq' c d (hc ▸ hd.symm)
  have hgi : Irreducible (genericFiber g) := hprim.irreducible_iff_irreducible_map_fraction_map.mp hg
  have hfi : Irreducible (genericFiber f) := hf.irreducible_iff_irreducible_map_fraction_map.mp hi
  have hc : IsCoprime (genericFiber f) (genericFiber g) := hfi.coprime_iff_not_dvd.mpr
    (fun hd ↦ hnd ((hf.isPrimitive.dvd_iff_fraction_map_dvd_fraction_map (FractionRing k[X])).mpr hd))
  have hy : (slice g.derivative m b).eval u≠0 := by
    rw [eval_slice,point,fiber,← derivative_map]; exact (fiber_separable hgi.separable ha).eval₂_derivative_ne_zero
      (RingHom.id _) ((eval_slice _ _ _ _).symm.trans hu)
  intro huz
  have e := tangent_diff D m b u g
  rw [hu,map_zero,huz,zero_mul,add_zero,hb] at e
  have h₁ := (mul_eq_zero.mp e.symm).resolve_right hy
  have h₂ : (u-q)*D m=0 := by linear_combination h₁
  obtain rfl := sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right hm)
  exact common_tangent_is_curve_point hc ha ((eval_slice _ _ _ _).symm.trans ht)
    ((eval_slice _ _ _ _).symm.trans hu)

theorem good_centers (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] (D n s : ℕ) :
    ∃ B : ℕ, ∀ (f g : Bi k), f.Monic → Irreducible f → 3 ≤ f.natDegree →
      f.natDegree ≤ D → (∀ i ≤ f.natDegree, (f.coeff i).natDegree ≤ f.natDegree - i) →
      Format D g → (g=1 ∨ Irreducible g ∧ ¬ f∣g) → ∀ (p : Fin n → k × k) (t : Fin s → k),
      ∃ h : Bi k, Format B h ∧ ¬ f ∣ h ∧ ∀ x y : k, point f x y=0 → point h x y≠0 →
        ∃ m b q : k, FiberGood f g p t x y m b q := by
  let L := AlgebraicClosure (RatFunc k)
  obtain ⟨B,hB⟩ := spread (k := k) (L := L) D n s
  refine ⟨B,fun f g hm hi h3 hd hxy hg ho p t ↦ ?_⟩
  let q := coordX k L
  obtain ⟨δ,y,hδ,curv,hq,htrans,hon,hdeg⟩ := generic_parameters (K := L) f hm hi f.natDegree rfl (by omega) hxy
  let m := δ y
  let b := y-m*q
  have hb : δ b = -q*δ m := by simp [b,q,m,Derivation.leibniz,hδ,smul_eq_mul]; ring
  have hq' : δ q ≠ 0 := hδ ▸ one_ne_zero
  have hir : Irreducible (genericFiber f) := hm.irreducible_iff_irreducible_map_fraction_map.mp hi
  obtain ⟨hQ,hQ',hQ'',huniq⟩ := ordinary_at_generic (x := q) δ hδ curv hm hir.separable hon
  obtain ⟨r,hne,hR⟩ := residual_root (slice f m b) (hdeg ▸ h3) q hQ''
  have hr := trans_of_tangent curv hb hq' hm hR
  have hf : Format D f := ⟨hd,fun i ↦ by
    by_cases h : i ≤ f.natDegree
    · exact (hxy i h).trans ((Nat.sub_le _ _).trans hd)
    · simp [coeff_eq_zero_of_natDegree_lt (not_le.mp h)]⟩
  have hy : (slice f.derivative m b).eval q ≠ 0 := by
    rw [eval_slice,point,fiber,← derivative_map]; exact (fiber_separable hir.separable hq).eval₂_derivative_ne_zero
      (RingHom.id _) ((eval_slice _ _ _ _).symm.trans hQ)
  have hh : FiberGood f g p t r (m*r+b) m b q := by
    refine ⟨rfl,hne.symm,⟨hQ,hQ',hQ'',huniq⟩,hy,?_,fun j ↦ marked_not_concurrent curv hb hq' _ _,fun i hv ↦ ?_⟩
    · rcases ho with rfl | ⟨h1,h2⟩
      · simp [slice]
      · exact other_fixed curv hb hq' hm hi h1 h2 hQ
    · change m = algebraMap k L (t i) at hv
      exact (show Transcendental k m from htrans) (hv ▸ isAlgebraic_algebraMap (x := t i))
  have zf := (eval_slice f m b r).symm.trans hR
  obtain ⟨h,hfmt,hn,hgds⟩ := hB f g hf hg hm hir p t r _ m b q hr zf hh
  refine ⟨h,hfmt,?_,hgds⟩
  rintro ⟨j,rfl⟩; apply hn; rw [← atXY_apply,map_mul,atXY_apply (g := f),zf,zero_mul]

/-- Two distinct visiting trajectories and their common static center already force
Y-degree ≥3 for a monic full-degree curve, regardless of the remaining trajectory. -/
lemma at_least_three (f : Bi k) (hf : f.Monic) (hi : Irreducible f) (m b : L)
    (hm : Transcendental k m) (hxy : ∀ i ≤ f.natDegree, (f.coeff i).natDegree ≤ f.natDegree-i)
    (u : Fin 3 → L) (hu : Function.Injective u) (hz : ∀j, point f (u j) (m*u j + b)=0) :
    3 ≤ f.natDegree := by
  classical
  let H := slice f m b
  have hd : H.natDegree=f.natDegree := slice_degree f _ m b hm hf rfl hxy
  by_contra! hlt
  have he : H=0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hu (fun i ↦ (eval_slice _ _ _ _).trans (hz i))
    (by simpa [hd] using hlt)
  have : f.natDegree=0 := by simpa [he] using hd.symm
  exact hi.not_isUnit ((eq_one_of_monic_natDegree_zero hf this) ▸ isUnit_one)

end Erdos101.FixedChart18
