import Submission.ExteriorFold
import Submission.SupportMonodromyFold
namespace Erdos104.ExteriorTag
noncomputable section
open Polynomial SplitFoldJet SupportMonodromy
open ExteriorFold (Witness)
open scoped IntermediateField
abbrev Over (K : Type*) [Field K] := AlgebraicClosure (ArcFrac K)
abbrev incl (k K : Type*) [Field k] [Field K] [Algebra k K] : PowerSeries K →ₐ[k] Over K :=
  (IsScalarTower.toAlgHom k (ArcFrac K) (Over K)).comp (IsScalarTower.toAlgHom k _ _)
theorem incl_injective (k K : Type*) [Field k] [Field K] [Algebra k K] :
    Function.Injective (incl k K) :=
  (algebraMap (ArcFrac K) (Over K)).injective.comp (IsFractionRing.injective _ _)
variable {k L : Type*} [Field k] [Field L] [Algebra k L]
variable {F : Fin 3 → k[X][X]}
abbrev plane (F : Fin 3 → k[X][X]) (l : Fin 3) : Plane k := (nest k).symm (F l)
abbrev q (v : Witness F) : v.K := v.z + v.t
abbrev r (v : Witness F) : v.K := v.w + v.t⁻¹
set_option maxHeartbeats 1000000 in
structure Placement (v : Witness F) (U V : L) (xs : Fin 3 → L) (d : L) where
  σ : L →ₐ[k] Over v.K
  centerU : σ U = incl k v.K (PowerSeries.C (q v))
  centerV : σ V = incl k v.K (PowerSeries.C (r v) + PowerSeries.X^2)
  c : v.K
  c_ne : c ≠ 0
  c_sq : c^2 = slopeSq (plane F v.i) v.z v.w v.t
  branches : FoldBranches (deformed (plane F v.i) (q v) (r v)) (-v.t) c
  u : Fin 3 → PowerSeries v.K
  matched : ∀ l, σ (xs l) = incl k v.K (u l)
  plus : u v.i = branches.plus
  spare : σ d = incl k v.K branches.minus
  unit : ∀ l, PowerSeries.constantCoeff (u l) ≠ 0
  root : ∀ l, (deformed (plane F l) (q v) (r v)).IsRoot (u l)
  simple : ∀ l, l ≠ v.i → ∃ a : SimpleBranch (deformed (plane F l) (q v) (r v))
    (PowerSeries.constantCoeff (u l)), a.h = u l
section Canonical
variable [Algebra (CenterField k) L] [IsScalarTower k (CenterField k) L]
  [Algebra.IsAlgebraic (CenterField k) L]
private theorem prolong {K : Type*} [Field K] [Algebra k K] {x d : L}
    (e : (CenterField k)⟮x,d⟯ →ₐ[k] ArcFrac K) :
    ∃ σ : L →ₐ[k] Over K, ∀ a : (CenterField k)⟮x,d⟯,
      σ (a : L) = algebraMap (ArcFrac K) (Over K) (e a) := by
  let E := (CenterField k)⟮x,d⟯
  let g := (IsScalarTower.toAlgHom k (ArcFrac K) (Over K)).comp e
  let : Algebra E (Over K) := g.toRingHom.toAlgebra
  have : IsScalarTower k E (Over K) := .of_algebraMap_eq fun a ↦ (g.commutes a).symm
  have : IsScalarTower k E L :=
    .of_algebraMap_eq fun a ↦ ((E.val.restrictScalars k).commutes a).symm
  let φ : L →ₐ[E] Over K := IsAlgClosed.lift
  exact ⟨φ.restrictScalars k, fun a ↦ φ.commutes a⟩
theorem place_tag [CharZero k] (v : Witness F) (hf : ∀ l, Irreducible (F l))
    [IsDomain (ProductRing (F v.i))] (hn : ¬ IsSquare (discriminant (F v.i)))
    (xs : Fin 3 → L) (hinj : Function.Injective xs)
    (hx : ∀ l, xs l ∈ (ordinary (plane F l)).rootSet L)
    (d : L) (hd : d ∈ (ordinary (plane F v.i)).rootSet L) (hsp : ∀ l, xs l ≠ d) :
    Nonempty (Placement v (algebraMap (CenterField k) L (coord k 0))
      (algebraMap (CenterField k) L (coord k 1)) xs d) := by
  let f := plane F v.i
  have hnest : nest k f = F v.i := (nest k).apply_symm_apply _
  have hfi : Irreducible f := (MulEquiv.irreducible_iff (nest k).symm).2 (hf v.i)
  have hdeg : 0 < (nest k f).natDegree := hnest ▸ (Nat.zero_lt_two.trans_le v.high)
  have : IsDomain (ProductRing (nest k f)) := hnest ▸ inferInstanceAs (IsDomain (ProductRing (F v.i)))
  have hns : ¬ IsSquare (discriminant (nest k f)) := hnest ▸ hn
  let n := v.normal
  obtain ⟨c,hc,hcc,⟨b⟩⟩ := n.branches
  obtain ⟨e,he,hplus,hminus⟩ := folded_pair n b hfi hdeg hns (hx v.i) hd (hsp v.i)
  obtain ⟨σ,hσ⟩ := prolong e
  let η := centerEmbedding (r v) n.generic_residues.1
  let J := algebraMap (ArcFrac v.K) (Over v.K)
  let j := incl k v.K
  have hcen (a : CenterField k) : σ (algebraMap _ L a) = J (η a) :=
    (hσ (algebraMap _ (CenterField k)⟮xs v.i,d⟯ a)).trans (congrArg J (AlgHom.congr_fun he a))
  have hp : σ (xs v.i) = j b.plus :=
    (hσ (IntermediateField.AdjoinPair.gen₁ _ _ _)).trans (congrArg J hplus)
  have hm : σ d = j b.minus :=
    (hσ (IntermediateField.AdjoinPair.gen₂ _ _ _)).trans (congrArg J hminus)
  have hcomp : σ.toRingHom.comp (algebraMap (CenterField k) L) = J.comp η.toRingHom :=
    RingHom.ext hcen
  have hroot (l : Fin 3) : ((deformed (plane F l) (q v) (r v)).map j.toRingHom).IsRoot (σ (xs l)) := by
    have H := congrArg σ.toRingHom (aeval_eq_zero_of_mem_rootSet (hx l))
    rw [aeval_def,hom_eval₂,map_zero] at H
    change (ordinary (plane F l)).eval₂ (σ.toRingHom.comp (algebraMap _ L)) (σ (xs l)) = 0 at H
    rw [hcomp,eval₂_eq_eval_map,← Polynomial.map_map,ordinary_map,Polynomial.map_map] at H
    exact H
  choose u hu hunit hrt hkind using fun l ↦ n.locate (v.clean l) j.toRingHom (incl_injective k v.K) (hroot l)
  refine ⟨⟨σ, ?_, ?_, c, hc, hcc, b, u, fun l ↦ (hu l).symm,
    incl_injective k v.K ((hu v.i).trans hp), hm, hunit, hrt, ?_⟩⟩
  · rw [hcen]; simp [η,coord,SplitFoldJet.val,J,incl]
  · rw [hcen]; simp [η,coord,SplitFoldJet.val,J,incl]
  · intro l hl
    refine (hkind l).resolve_right ?_
    rintro ⟨hs,ha,_⟩
    have hr := hrt l
    rw [hs] at hr
    rcases b.exhaust hr ha with H | H
    · exact hl (hinj (σ.injective ((hu l).symm.trans ((congrArg j H).trans hp.symm))))
    · exact hsp l (σ.injective ((hu l).symm.trans ((congrArg j H).trans hm.symm)))
end Canonical
def read {A : Type*} [CommRing A] [Inv A] [Algebra k A]
    (U V : A) (xs : Fin 3 → A) (α β : Fin 3 → k) (l : Fin 3) : A :=
  algebraMap k A (α l) * (U + xs l) + algebraMap k A (β l) * (V + (xs l)⁻¹)
abbrev series (v : Witness F) (u : Fin 3 → PowerSeries v.K) (α β : Fin 3 → k) :=
  read (PowerSeries.C (q v)) (PowerSeries.C (r v) + PowerSeries.X^2) u α β
def Good (v : Witness F) (α β : Fin 3 → k) : Prop := ∀ l a,
  (contact (plane F l) (q v) (r v)).IsRoot a → Transcendental k
    (algebraMap k v.K (α l) * (q v + a) + algebraMap k v.K (β l) * (r v + a⁻¹))
structure ScalarFold (v : Witness F) (α β : Fin 3 → k) (old : Fin 3 → L)
    (u : Fin 3 → PowerSeries v.K) (c : v.K) : Prop where
  residue : ∀ l, Transcendental k (PowerSeries.constantCoeff (series v u α β l))
  velocity : PowerSeries.coeff 1 (series v u α β v.i) =
    c * (algebraMap k v.K (α v.i) - algebraMap k v.K (β v.i) / v.t^2)
  moving : PowerSeries.coeff 1 (series v u α β v.i) ≠ 0
  still : ∀ l, l ≠ v.i → PowerSeries.coeff 1 (series v u α β l) = 0
  kernel : ∀ H : MvPolynomial (Fin 3) k, MvPolynomial.aeval old H = 0 ↔
    MvPolynomial.aeval (series v u α β) H = 0
namespace Placement
variable {v : Witness F} {U V d : L} {xs : Fin 3 → L} (p : Placement v U V xs d)
theorem matched_inv (l : Fin 3) : p.σ (xs l)⁻¹ = incl k v.K ((p.u l)⁻¹) := by
  rw [map_inv₀,p.matched]
  apply inv_eq_of_mul_eq_one_right
  rw [← map_mul, PowerSeries.mul_inv_cancel _ (p.unit l), map_one]
theorem matched_read (α β : Fin 3 → k) (l : Fin 3) :
    p.σ (read U V xs α β l) = incl k v.K (series v p.u α β l) := by
  simp only [series,read,map_add,map_mul,AlgHom.commutes,p.centerU,p.centerV,p.matched_inv,p.matched]
theorem kernel (α β : Fin 3 → k) (H : MvPolynomial (Fin 3) k) :
    MvPolynomial.aeval (read U V xs α β) H = 0 ↔ MvPolynomial.aeval (series v p.u α β) H = 0 := by
  have h := MvPolynomial.comp_aeval_apply (read U V xs α β) p.σ H
  simp_rw [p.matched_read α β] at h
  rw [← MvPolynomial.comp_aeval_apply] at h
  exact ⟨fun he ↦ incl_injective k v.K (h.symm.trans (by rw [he,map_zero,map_zero])),
    fun he ↦ p.σ.injective (h.trans (by rw [he,map_zero,map_zero]))⟩
theorem residue_root (l : Fin 3) :
    (contact (plane F l) (q v) (r v)).IsRoot (PowerSeries.constantCoeff (p.u l)) := by
  have h := congrArg PowerSeries.constantCoeff (p.root l).eq_zero
  rwa [red_eval,red_deformed,map_zero] at h
theorem residue (α β : Fin 3 → k) (hGood : Good v α β) (l : Fin 3) :
    Transcendental k (PowerSeries.constantCoeff (series v p.u α β l)) := by
  simpa [series,read,PowerSeries.algebraMap_apply,PowerSeries.constantCoeff_inv] using
    hGood l _ (p.residue_root l)
theorem velocity (α β : Fin 3 → k) (l : Fin 3) :
    PowerSeries.coeff 1 (series v p.u α β l) = PowerSeries.coeff 1 (p.u l) *
      (algebraMap k v.K (α l) - algebraMap k v.K (β l) / (PowerSeries.constantCoeff (p.u l))^2) := by
  obtain ⟨hz,hw⟩ := incidence_jets (q v) (r v) (p.unit l)
  simp only [series,read,PowerSeries.algebraMap_apply,PowerSeries.coeff_C_mul,map_add] at *
  rw [hz,hw]; ring
theorem scalar [CharZero k] (α β : Fin 3 → k) (hnz : α v.i ≠ 0 ∨ β v.i ≠ 0)
    (hGood : Good v α β) : ScalarFold v α β (read U V xs α β) p.u p.c := by
  have hvel := p.velocity α β v.i
  rw [p.plus,p.branches.plus_one,p.branches.plus_zero,neg_sq] at hvel
  refine ⟨p.residue α β hGood,hvel,?_,?_,p.kernel α β⟩
  · rw [hvel]; apply mul_ne_zero p.c_ne; intro h
    have hd := (eq_div_iff (pow_ne_zero 2 v.normal.t_ne)).mp (sub_eq_zero.mp h)
    by_cases ha : α v.i = 0
    · rw [ha,map_zero,zero_mul] at hd
      exact hnz.elim (fun h ↦ h ha) (fun h ↦ h ((map_eq_zero _).mp hd.symm))
    · have hal : algebraMap k v.K (α v.i) ≠ 0 := (_root_.map_ne_zero _).mpr ha
      have ht := transcendental_of_derivation v.D (v.normal.dt ▸ one_ne_zero)
      apply ht.pow (n := 2) (by decide)
      have he : v.t^2 = algebraMap k v.K (β v.i / α v.i) := by
        rw [map_div₀]; apply (eq_div_iff hal).mpr; rwa [mul_comm]
      rw [he]; exact isAlgebraic_algebraMap _
  · intro l hl
    obtain ⟨a,ha⟩ := p.simple l hl
    rw [p.velocity,← ha,a.at_one,zero_mul]
end Placement
section Coordinates
abbrev Torus (G : k[X][X]) (U V x : L) : Prop :=
  x ≠ 0 ∧ UnaryCurve.OnCurve G (U+x) (V+x⁻¹)
theorem mem_ordinary_iff_contact [Algebra (CenterField k) L] [IsScalarTower k (CenterField k) L]
    {G : k[X][X]} (hG : G ≠ 0) (x : L) :
    x ∈ (ordinary ((nest k).symm G)).rootSet L ↔ Torus G
      (algebraMap (CenterField k) L (coord k 0)) (algebraMap (CenterField k) L (coord k 1)) x := by
  let g := (nest k).symm G
  have hg : g ≠ 0 := fun h ↦ hG ((nest k).symm.injective (h.trans (map_zero _).symm))
  have eqG : nest k g = G := (nest k).apply_symm_apply G
  constructor
  · intro hx
    have h := ordinary_contact g hg hx
    exact ⟨h.ne_zero,eqG ▸ h.on_curve⟩
  · rintro ⟨h0,hc⟩
    have hedge : (ordinary g).eval 0 ≠ 0 := (boundary_generic hg
      ((genericCenter k).independent.transcendental 0) ((genericCenter k).independent.transcendental 1)).1
    refine mem_rootSet.mpr ⟨fun h ↦ hedge (by rw [show ordinary g = 0 from h, eval_zero]),?_⟩
    change aeval x (ordinary g) = 0
    rw [ordinary,contact_aeval _ _ _ (mul_inv_cancel₀ h0),← eval_nest,eqG,hc,mul_zero]
def rebase {U V : L} (hi : AlgebraicIndependent k ![U,V]) : CenterField k →ₐ[k] L :=
  IsFractionRing.liftAlgHom (g := MvPolynomial.aeval ![U,V]) hi
@[simp] theorem rebase_coord {U V : L} (hi : AlgebraicIndependent k ![U,V]) (i : Fin 2) :
    rebase hi (coord k i) = ![U,V] i := by
  exact (IsFractionRing.lift_algebraMap (K := CenterField k)
    (g := (MvPolynomial.aeval ![U,V] : Plane k →ₐ[k] L).toRingHom) hi (MvPolynomial.X i)).trans
    (MvPolynomial.aeval_X _ _)
structure LocalPlacement (v : Witness F) (U V : L) (xs : Fin 3 → L) (d : L) where
  E : IntermediateField k L
  memU : U ∈ E
  memV : V ∈ E
  memXs : ∀ l, xs l ∈ E
  memD : d ∈ E
  place : Placement v (⟨U,memU⟩ : E) ⟨V,memV⟩ (fun l ↦ ⟨xs l,memXs l⟩) ⟨d,memD⟩
theorem fold_tag_local [CharZero k] (v : Witness F) (hf : ∀ l, Irreducible (F l))
    [IsDomain (ProductRing (F v.i))] (hn : ¬ IsSquare (discriminant (F v.i)))
    (U V : L) (hi : AlgebraicIndependent k ![U,V])
    (xs : Fin 3 → L) (hinj : Function.Injective xs) (hx : ∀ l, Torus (F l) U V (xs l))
    (d : L) (hd : Torus (F v.i) U V d) (hsp : ∀ l, xs l ≠ d)
    (α β : Fin 3 → k) (hnz : α v.i ≠ 0 ∨ β v.i ≠ 0) (hGood : Good v α β) :
    ∃ p : LocalPlacement v U V xs d, ScalarFold v α β (read U V xs α β) p.place.u p.place.c := by
  let T := CenterField k
  let g := rebase hi
  let : Algebra T L := g.toRingHom.toAlgebra
  have : IsScalarTower k T L := .of_algebraMap_eq fun a ↦ (g.commutes a).symm
  let E := algebraicClosure T L
  have hU : algebraMap T L (coord k 0) = U := rebase_coord hi 0
  have hV : algebraMap T L (coord k 1) = V := rebase_coord hi 1
  have toRoot {G : k[X][X]} (hG : G ≠ 0) {x : L} (h : Torus G U V x) :
      x ∈ (ordinary ((nest k).symm G)).rootSet L :=
    (mem_ordinary_iff_contact hG x).2 (hU ▸ hV ▸ h)
  have hxr (l : Fin 3) := toRoot (hf l).ne_zero (hx l)
  have hdr := toRoot (hf v.i).ne_zero hd
  let ys (l : Fin 3) : E := ⟨xs l,mem_algebraicClosure_iff.mpr (isAlgebraic_of_mem_rootSet (hxr l))⟩
  let a : E := ⟨d,mem_algebraicClosure_iff.mpr (isAlgebraic_of_mem_rootSet hdr)⟩
  have liftRoot {P : T[X]} {b : E} (h : (b : L) ∈ P.rootSet L) : b ∈ P.rootSet E := by
    refine mem_rootSet'.mpr ⟨(Polynomial.map_ne_zero_iff (algebraMap T E).injective).2
      (ne_zero_of_mem_rootSet h), E.val.injective ?_⟩
    exact (aeval_algHom_apply E.val b P).symm.trans
      ((aeval_eq_zero_of_mem_rootSet h).trans (map_zero E.val).symm)
  obtain ⟨p⟩ := place_tag v hf hn ys (fun _ _ e ↦ hinj (congrArg Subtype.val e))
    (fun l ↦ liftRoot (b := ys l) (hxr l)) a (liftRoot (b := a) hdr)
    (fun l e ↦ hsp l (congrArg Subtype.val e))
  let E' := E.restrictScalars k
  have memU : U ∈ E' := hU ▸ E.algebraMap_mem _
  have memV : V ∈ E' := hV ▸ E.algebraMap_mem _
  have eqU : algebraMap T E (coord k 0) = ⟨U,memU⟩ := Subtype.ext hU
  have eqV : algebraMap T E (coord k 1) = ⟨V,memV⟩ := Subtype.ext hV
  rw [eqU,eqV] at p
  let loc : LocalPlacement v U V xs d := ⟨E',memU,memV,fun l ↦ (ys l).property,a.property,p⟩
  have C := p.scalar α β hnz hGood
  refine ⟨loc,C.residue,C.velocity,C.moving,C.still,fun H ↦ Iff.trans ?_ (C.kernel H)⟩
  let old := read (⟨U,memU⟩ : E) ⟨V,memV⟩ ys α β
  let j := E.val.restrictScalars k
  have hj (l : Fin 3) : j (old l) = read U V xs α β l := by
    simp only [old,read,map_add,map_mul,map_inv₀,AlgHom.commutes]; rfl
  have he := MvPolynomial.comp_aeval_apply old j H
  simp_rw [hj] at he
  rw [← he]; exact map_eq_zero j
theorem fold_tag_H [CharZero k] (v : Witness F) (hf : ∀ l, Irreducible (F l))
    [IsDomain (ProductRing (F v.i))] (hn : ¬ IsSquare (discriminant (F v.i)))
    (U V : L) (hi : AlgebraicIndependent k ![U,V])
    (xs : Fin 3 → L) (hinj : Function.Injective xs) (hx : ∀ l, Torus (F l) U V (xs l))
    (d : L) (hd : Torus (F v.i) U V d) (hsp : ∀ l, xs l ≠ d)
    (α β : Fin 3 → k) (hnz : α v.i ≠ 0 ∨ β v.i ≠ 0) (hGood : Good v α β)
    (H : MvPolynomial (Fin 3) k) (hH : MvPolynomial.aeval (read U V xs α β) H = 0) :
    ∃ S : Fin 3 → PowerSeries v.K, MvPolynomial.aeval S H = 0 ∧
      (∀ l, Transcendental k (PowerSeries.constantCoeff (S l))) ∧
      PowerSeries.coeff 1 (S v.i) ≠ 0 ∧ ∀ l, l ≠ v.i → PowerSeries.coeff 1 (S l) = 0 := by
  obtain ⟨p,C⟩ := fold_tag_local v hf hn U V hi xs hinj hx d hd hsp α β hnz hGood
  exact ⟨series v p.place.u α β,(C.kernel H).mp hH,C.residue,C.moving,C.still⟩
end Coordinates
section Axes
open Filter
variable {ι K : Type*} [Field K] [Algebra k K]
private theorem eventually_trans (z w : K) (hz : Transcendental k z) (A B : ι → k)
    (sep : ∀ s t, s ≠ t → A s * B t - A t * B s ≠ 0) :
    ∀ᶠ s in cofinite, Transcendental k (algebraMap k K (A s)*z + algebraMap k K (B s)*w) := by
  classical
  let M (s : ι) := algebraMap k K (A s)*z + algebraMap k K (B s)*w
  have h : {s | IsAlgebraic k (M s)}.Subsingleton := by
    intro s hs t ht
    by_contra hst
    have hD : algebraMap k K (A s * B t - A t * B s) ≠ 0 := (_root_.map_ne_zero _).mpr (sep s t hst)
    have he : (M s * algebraMap k K (B t) - M t * algebraMap k K (B s)) /
        algebraMap k K (A s * B t - A t * B s) = z := by
      apply (div_eq_iff hD).mpr; simp only [M,map_sub,map_mul]; ring
    apply hz; rw [← he, div_eq_mul_inv]
    exact (((show IsAlgebraic k (M s) from hs).mul (isAlgebraic_algebraMap _)).sub
      ((show IsAlgebraic k (M t) from ht).mul (isAlgebraic_algebraMap _))).mul (isAlgebraic_algebraMap _).inv
  simpa only [eventually_cofinite, Transcendental, not_not] using h.finite
theorem eventually_good [CharZero k] (v : Witness F) (A B : ι → Fin 3 → k)
    (sep : ∀ l s t, s ≠ t → A s l * B t l - A t l * B s l ≠ 0) :
    ∀ᶠ s in cofinite, Good v (A s) (B s) := by
  apply eventually_all.mpr; intro l
  let P := contact (plane F l) (q v) (r v)
  have hn : P ≠ 0 := fun h ↦ (v.normal.no_escape (v.clean l).nonzero).1
    (show P.eval 0 = 0 by rw [h, eval_zero])
  apply (eventually_all_finite (finite_setOfPred_isRoot hn)).mpr
  intro a ha
  exact eventually_trans _ (r v + a⁻¹) (v.mobile l a ha) _ _ (sep l)
theorem eventually_good_real {G : Fin 3 → ℂ[X][X]} (v : Witness G) :
    ∀ᶠ s : ℝ in cofinite, Good v (fun _ ↦ (1 - Complex.I * (s : ℂ)) / 2)
      (fun _ ↦ (1 + Complex.I * (s : ℂ)) / 2) := by
  apply eventually_good
  intro _ s t hst
  have hn : (t : ℂ) - (s : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hst.symm)
  calc
    _ = Complex.I * ((t : ℂ) - (s : ℂ)) / 2 := by ring
    _ ≠ 0 := div_ne_zero (mul_ne_zero Complex.I_ne_zero hn) (by norm_num)
end Axes
end
end Erdos104.ExteriorTag
