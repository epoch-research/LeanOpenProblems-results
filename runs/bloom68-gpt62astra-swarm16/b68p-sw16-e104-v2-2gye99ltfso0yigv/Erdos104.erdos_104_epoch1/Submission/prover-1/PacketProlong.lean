import Submission.PacketFold
set_option autoImplicit false
noncomputable section
open Polynomial IntermediateField TrivSqZeroExt
open scoped PowerSeries DualNumber IntermediateField
namespace Erdos104.PacketProlong
variable {k K V W : Type*} [Field k] [Field K] [Field V] [Field W]
theorem lift_simple (P : K⟦X⟧[X]) (hm : P.Monic) (a : K)
    (h0 : (P.map PowerSeries.constantCoeff).IsRoot a)
    (h1 : ¬ ((P.map PowerSeries.constantCoeff).derivative).IsRoot a) :
    ∃ b : K⟦X⟧, P.IsRoot b ∧ PowerSeries.constantCoeff b = a := by
  let I : Ideal K⟦X⟧ := Ideal.span {PowerSeries.X}
  have he (p : K⟦X⟧[X]) : PowerSeries.constantCoeff (p.eval (PowerSeries.C a)) =
      (p.map PowerSeries.constantCoeff).eval a := by
    rw [← eval₂_at_apply, ← eval_map, PowerSeries.constantCoeff_C]
  have hmem : P.eval (PowerSeries.C a) ∈ I := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, he]; exact h0
  have hu : IsUnit (P.derivative.eval (PowerSeries.C a)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, he, ← derivative_map, isUnit_iff_ne_zero]; exact h1
  obtain ⟨b, hb, hab⟩ := HenselianRing.is_henselian (I := I) P hm (PowerSeries.C a) hmem
    (hu.map (Ideal.Quotient.mk I))
  refine ⟨b,hb,?_⟩
  simpa only [I, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub,
    PowerSeries.constantCoeff_C, sub_eq_zero] using hab
theorem preimage_root [IsAlgClosed K] {Ω : Type*} [Field Ω] (i : K⟦X⟧ →+* Ω)
    (P : K⟦X⟧[X]) (hm : P.Monic) (hs : (P.map PowerSeries.constantCoeff).Separable)
    {x : Ω} (hx : P.eval₂ i x = 0) : ∃ a, i a = x := by
  classical
  let Q := P.map PowerSeries.constantCoeff
  have hqm : Q.Monic := hm.map _
  have hcard : Q.roots.toFinset.card = P.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hs), ← (IsAlgClosed.splits Q).natDegree_eq_card_roots]
    exact hm.natDegree_map _
  have hlift (v : Q.roots.toFinset) : ∃ b : K⟦X⟧, b ∈ P.roots.toFinset ∧ PowerSeries.constantCoeff b = v.val := by
    have h0 : Q.IsRoot v.val := (mem_roots hqm.ne_zero).mp (Multiset.mem_toFinset.mp v.property)
    have h1 : ¬ Q.derivative.IsRoot v.val := hs.eval₂_derivative_ne_zero (RingHom.id K) h0
    obtain ⟨b, hb, h'⟩ := lift_simple P hm v.val h0 h1
    exact ⟨b, Multiset.mem_toFinset.mpr ((mem_roots hm.ne_zero).mpr hb), h'⟩
  choose l hl hr using hlift
  let e : Q.roots.toFinset ↪ P.roots.toFinset := ⟨fun v => ⟨l v, hl v⟩, fun u v h =>
    Subtype.ext ((hr u).symm.trans ((congrArg PowerSeries.constantCoeff (congrArg Subtype.val h)).trans (hr v)))⟩
  have hle : Q.roots.toFinset.card ≤ P.roots.toFinset.card := by
    simpa using Fintype.card_le_of_embedding e
  have hcount : P.roots.card = P.natDegree := (Polynomial.card_roots' _).antisymm
    (hcard ▸ hle.trans P.roots.toFinset_card_le)
  have hx' : x ∈ (P.map i).roots := (mem_roots (hm.map i).ne_zero).mpr (by rwa [IsRoot, eval_map])
  rw [← hm.roots_map_of_card_eq_natDegree i hcount, Multiset.mem_map] at hx'
  obtain ⟨v, _, hv⟩ := hx'; exact ⟨v,hv⟩
section Unary
variable [Algebra k K] [Algebra k V]
variable {Ω : Type*} [Field Ω] [Algebra k Ω]
private theorem pull {R L : Type*} [CommRing R] [CommRing L] [Algebra k R] [Algebra k L]
    (i : R →ₐ[k] Ω) (hi : Function.Injective i) (f : L →ₐ[k] Ω)
    (h : ∀ x, ∃ y, i y = f x) : ∃ g : L →ₐ[k] R, ∀ x, i (g x) = f x := by
  choose g hg using h
  let G : L →ₐ[k] R := {
    toFun := g
    map_zero' := hi (by rw [hg, map_zero, map_zero])
    map_one' := hi (by rw [hg, map_one, map_one])
    map_add' := fun x y => hi (by rw [hg, map_add, map_add, hg, hg])
    map_mul' := fun x y => hi (by rw [hg, map_mul, map_mul, hg, hg])
    commutes' := fun x => hi (by rw [hg, f.commutes, i.commutes]) }
  exact ⟨G,hg⟩
theorem unary_lift [IsAlgClosed K] [CharZero k] (i : K⟦X⟧ →ₐ[k] Ω) (hi : Function.Injective i)
    (f : V →ₐ[k] Ω) (x : V) (s : K⟦X⟧) (hxs : i s = f x)
    (ht : Transcendental k (PowerSeries.constantCoeff s))
    (ha : ∀ y : V, IsAlgebraic k⟮x⟯ y) :
    ∃ g : V →ₐ[k] K⟦X⟧, g x = s ∧ ∀ y, i (g y) = f y := by
  let A := k⟮x⟯
  let fA := f.comp A.val
  have fpol (p : k[X]) : i (aeval s p) = f (aeval x p) := by
    rw [← aeval_algHom_apply i, hxs, aeval_algHom_apply f]
  have hA (v : A) : ∃ y, i y = fA v := by
    obtain ⟨p,q,hpq⟩ := (mem_adjoin_simple_iff k _).mp v.property
    change ∃ y, i y = f (v : V)
    rw [hpq, map_div₀]
    by_cases hq : q = 0
    · subst q; exact ⟨0, by simp⟩
    have hq' : IsUnit (aeval s q) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      intro h0; apply hq; apply (transcendental_iff.mp ht) q
      have he : PowerSeries.constantCoeff (aeval s q) = aeval (PowerSeries.constantCoeff s) q := by
        rw [aeval_def, hom_eval₂]; rfl
      rwa [← he]
    obtain ⟨u, hu⟩ := hq'
    refine ⟨(aeval s p) * (u⁻¹ : (K⟦X⟧)ˣ).val, ?_⟩
    rw [map_mul, fpol, div_eq_mul_inv]; congr 1
    rw [← fpol, ← hu]; exact map_units_inv i u
  obtain ⟨gA,hgA⟩ := pull i hi fA hA
  have H (y : V) : ∃ a, i a = f y := by
    let P := minpoly A y
    have hs : P.Separable := (minpoly.irreducible (ha y).isIntegral).separable
    have Hs : ((P.map gA).map (PowerSeries.constantCoeff : K⟦X⟧ →+* K)).Separable := hs.map.map
    have hmon : P.Monic := minpoly.monic (ha y).isIntegral
    have hmon' : (P.map gA.toRingHom).Monic := hmon.map _
    refine preimage_root (K := K) i.toRingHom (P.map gA.toRingHom) hmon' Hs (x := f y) ?_
    rw [eval₂_map]
    have hcomp : i.toRingHom.comp gA.toRingHom = f.toRingHom.comp (algebraMap A V) := RingHom.ext hgA
    rw [hcomp]
    exact (hom_eval₂ P (algebraMap A V) f.toRingHom y).symm.trans
      (show f (aeval y (minpoly A y)) = 0 by rw [minpoly.aeval, map_zero])
  obtain ⟨g,hg⟩ := pull i hi f H
  exact ⟨g,hi ((hg x).trans hxs.symm),hg⟩
end Unary
def seriesJet [Algebra k K] : K⟦X⟧ →ₐ[k] K[ε] where
  toFun s := ⟨PowerSeries.constantCoeff s, PowerSeries.coeff 1 s⟩
  map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero _)
  map_one' := TrivSqZeroExt.ext (map_one _) (by simp [PowerSeries.coeff_one])
  map_add' := fun _ _ => TrivSqZeroExt.ext (map_add ..) (map_add ..)
  map_mul' := fun u v => TrivSqZeroExt.ext (map_mul ..) (by
    change PowerSeries.coeff 1 (u*v) = PowerSeries.constantCoeff u * PowerSeries.coeff 1 v +
      PowerSeries.coeff 1 u * PowerSeries.constantCoeff v
    rw [PowerSeries.coeff_one_mul]; ring)
  commutes' := fun x => TrivSqZeroExt.ext (by
    change PowerSeries.constantCoeff (algebraMap k K⟦X⟧ x) = algebraMap k K x
    simp [PowerSeries.algebraMap_apply]) (by
    change PowerSeries.coeff 1 (algebraMap k K⟦X⟧ x) = 0
    simp [PowerSeries.algebraMap_apply])
section Evaluate
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
def eval3 (u : R →+* S) (a b c : S) (H : R[X][X][X]) : S :=
  H.eval₂ (eval₂RingHom (eval₂RingHom u a) b) c
private theorem comp_e (u : R →+* S) (v : S →+* T) (x : S) :
    v.comp (eval₂RingHom u x) = eval₂RingHom (v.comp u) (v x) :=
  RingHom.ext fun p => hom_eval₂ p u v x
theorem map_eval3 (u : R →+* S) (v : S →+* T) (a b c : S) (H : R[X][X][X]) :
    v (eval3 u a b c H) = eval3 (v.comp u) (v a) (v b) (v c) H := by
  rw [eval3, hom_eval₂, comp_e, comp_e]; rfl
def slice (u : R →+* S) (a : S) (H : R[X][X][X]) : S[X][X] :=
  H.map (mapRingHom (eval₂RingHom u a))
theorem eval_slice (u : R →+* S) (v : S →+* T) (a : S) (b c : T) (H : R[X][X][X]) :
    (slice u a H).eval₂ (eval₂RingHom v b) c = eval3 (v.comp u) (v a) b c H := by
  rw [slice, eval₂_map, eval3]
  congr 1
  apply RingHom.ext; intro p
  change (p.map _).eval₂ v b = _
  rw [eval₂_map, comp_e]; rfl
private theorem res_inj (u : R →+* S) (hu : Function.Injective u) (p : R[X]) :
    (p.map u).resultant ((p.map u).derivative) = u (p.resultant p.derivative) := by
  rw [derivative_map, natDegree_map_eq_of_injective hu, natDegree_map_eq_of_injective hu,
    resultant_map_map]
theorem slice_wall_ne_zero [CharZero k] [Algebra k K] (H : k[X][X][X]) (hH : Irreducible H)
    (hp : H.natDegree ≠ 0) (a : K) (ht : Transcendental k a) :
    PacketFold.wall (slice (algebraMap k K) a H) ≠ 0 := by
  let R' := k[X][X]
  let F := FractionRing R'
  let h := algebraMap R' F
  have hI : Irreducible (H.map h) :=
    ((hH.isPrimitive hp).irreducible_iff_irreducible_map_fraction_map (K := F)).mp hH
  have hbase : H.resultant H.derivative ≠ 0 := by
    intro h0
    have H0 : (H.map h).resultant ((H.map h).derivative) = 0 :=
      (res_inj h (IsFractionRing.injective R' F) H).trans ((congrArg h h0).trans (map_zero h))
    exact (resultant_eq_zero_iff.mp H0).2 hI.separable
  let θ := eval₂RingHom (algebraMap k K) a
  have hinj : Function.Injective θ := transcendental_iff_injective.mp ht
  have h' := res_inj (mapRingHom θ) (Polynomial.map_injective θ hinj) H
  change (H.map (mapRingHom θ)).resultant ((H.map (mapRingHom θ)).derivative) ≠ 0
  rw [h']; exact (Polynomial.map_ne_zero_iff hinj).mpr hbase
end Evaluate
theorem card_le_of_series [CharZero k] [IsAlgClosed K] [Algebra k K] [Algebra k V] [Algebra k W]
    {Ω ι : Type*} [Field Ω] [Algebra k Ω] [Fintype ι]
    (i : K⟦X⟧ →ₐ[k] Ω) (hi : Function.Injective i)
    (f : V →ₐ[k] Ω) (g : W →ₐ[k] Ω) (b : ι → V) (c : ι → W) (j : ι)
    (hb : ∀ y : V, IsAlgebraic k⟮b j⟯ y) (hc : ∀ y : W, IsAlgebraic k⟮c j⟯ y)
    (hbInj : Function.Injective b) (hcrev : ∀ l, IsAlgebraic k⟮c l⟯ (c j))
    (sa sb sc : K⟦X⟧) (hx : i sb = f (b j)) (hy : i sc = g (c j))
    (ha0 : Transcendental k (PowerSeries.constantCoeff sa))
    (hb0 : Transcendental k (PowerSeries.constantCoeff sb))
    (hc0 : Transcendental k (PowerSeries.constantCoeff sc))
    (ha1 : PowerSeries.coeff 1 sa = 0) (hb1 : PowerSeries.coeff 1 sb = 0)
    (hc1 : PowerSeries.coeff 1 sc ≠ 0)
    (H : k[X][X][X]) (hirr : Irreducible H) (hp : H.natDegree ≠ 0)
    (d : ℕ) (hC : H.natDegree ≤ d) (hB : ∀ l, (H.coeff l).natDegree ≤ d)
    (hon : ∀ l, eval3 (algebraMap k Ω) (i sa) (f (b l)) (g (c l)) H = 0) :
    Fintype.card ι ≤ 2*d*d := by
  obtain ⟨F, hF0, hF⟩ := unary_lift i hi f (b j) sb hx hb0 hb
  obtain ⟨G, hG0, hG⟩ := unary_lift i hi g (c j) sc hy hc0 hc
  let J := seriesJet (k := k) (K := K)
  let a := PowerSeries.constantCoeff sa
  let P := slice (algebraMap k K) a H
  have hP : P.natDegree ≠ 0 := by
    change (H.map (mapRingHom (eval₂RingHom (algebraMap k K) a))).natDegree ≠ 0
    have ii : Function.Injective (eval₂RingHom (algebraMap k K) a) := transcendental_iff_injective.mp ha0
    rwa [natDegree_map_eq_of_injective (Polynomial.map_injective _ ii)]
  have Hs (l : ι) : eval3 (algebraMap k K⟦X⟧) sa (F (b l)) (G (c l)) H = 0 := by
    apply hi; change i.toRingHom _ = _
    rw [map_eval3, show i.toRingHom.comp (algebraMap k K⟦X⟧) = algebraMap k Ω from i.comp_algebraMap]
    change eval3 _ (i sa) (i (F (b l))) (i (G (c l))) _ = i 0
    rw [hF, hG, hon, map_zero]
  have hs (l : ι) : P.eval₂ (eval₂RingHom (inlHom K K) (J (F (b l)))) (J (G (c l))) = 0 := by
    have heq := congrArg J.toRingHom (Hs l)
    rw [map_eval3, show J.toRingHom.comp (algebraMap k K⟦X⟧) = algebraMap k K[ε] from J.comp_algebraMap,
      map_zero] at heq
    change eval3 _ (J sa) (J (F (b l))) (J (G (c l))) H = 0 at heq
    have ha : J sa = (inlHom K K) a := TrivSqZeroExt.ext rfl ha1
    rw [ha] at heq
    dsimp only [P]; rw [eval_slice]; exact heq
  have hN := PacketFold.card_le_wall_of_fold (J.comp F) (J.comp G) b c j hbInj
    (fun l => hb (b l)) hcrev (by change (J (F (b j))).snd = 0; rw [hF0]; exact hb1)
    (by change (J (G (c j))).snd ≠ 0; rw [hG0]; exact hc1) P hP
    (slice_wall_ne_zero H hirr hp a ha0) hs
  apply hN.trans (PacketFold.wall_natDegree_le P d (Polynomial.natDegree_map_le.trans hC) ?_)
  intro l; dsimp only [P, slice]; rw [coeff_map]; exact Polynomial.natDegree_map_le.trans (hB l)
end Erdos104.PacketProlong
