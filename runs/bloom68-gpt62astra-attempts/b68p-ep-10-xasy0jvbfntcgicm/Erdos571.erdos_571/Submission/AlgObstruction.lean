import Submission.AlgDefs

/-!
# Uniform algebraic obstruction

A separating direction allows its pivot coefficients to be recovered from the
other coefficients and the input coordinates. We solve the equations in a
universal localization, so the resulting polynomial relation depends only on
the discrete index data, not on the extension field or coordinate values.
-/

namespace Erdos571
namespace AlgObstruction

open Finset Matrix MvPolynomial

/-- The `H` parameters give different elements even after passing to the extension. -/
private theorem cast_injective {p H : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [Algebra (ZMod p) K] (hp : H ≤ p) : Function.Injective (fun i : Fin H => (i.val : K)) := by
  intro i j heq
  have h : (i.val : ZMod p) = (j.val : ZMod p) :=
    (algebraMap (ZMod p) K).injective (by simpa only [map_natCast] using heq)
  apply Fin.ext
  simpa only [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (i.isLt.trans_le hp),
    Nat.mod_eq_of_lt (j.isLt.trans_le hp)] using h

/-- For a pair of different input vectors, `d` collisions would give a
homogeneous Vandermonde system with nonzero coefficient vector. -/
private theorem separating_direction {p H d t : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [Algebra (ZMod p) K] (hp : H ≤ p) (ht : 0 < t) (hH : (t * t - 1) * d < H)
    (w : Fin t → Fin d → K)
    (hw : Function.Injective w) :
    ∃ h : Fin H, Function.Injective (fun e => linearArg h.val (w e)) := by
  classical
  let pairs := univ.filter (fun q : Fin t × Fin t => q.1 ≠ q.2)
  let bad (q : Fin t × Fin t) := univ.filter fun h : Fin H =>
    linearArg h.val (w q.1) = linearArg h.val (w q.2)
  have hc (q : Fin t × Fin t) (hq : q ∈ pairs) : (bad q).card ≤ d := by
    by_contra! hcard
    have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
    obtain ⟨g, hg⟩ := Function.Embedding.exists_of_card_le_finset
      (α := Fin d) (s := bad q) (by simpa using hcard.le)
    have hd := Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero
      (v := fun j => w q.1 j - w q.2 j) ((cast_injective (K := K) hp).comp g.injective) (by
        intro i
        have hcoll := (Finset.mem_filter.mp (hg (Set.mem_range_self i))).2
        simpa only [Function.comp_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero,
          linearArg] using hcoll)
    exact hne (hw (funext fun j => sub_eq_zero.mp (congrFun hd j)))
  -- A diagonal pair exists, so fewer than t² ordered pairs need comparison.
  let e₀ : Fin t := ⟨0, ht⟩
  have hpc : pairs.card < (univ : Finset (Fin t × Fin t)).card :=
    card_lt_card (filter_ssubset.mpr ⟨(e₀, e₀), mem_univ _, not_not_intro rfl⟩)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hpc
  have hbound : (pairs.biUnion bad).card < H := calc
    _ ≤ pairs.card * d := card_biUnion_le_card_mul _ _ _ hc
    _ ≤ (t * t - 1) * d := Nat.mul_le_mul_right d (by omega)
    _ < H := hH
  obtain ⟨h, _, hh⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (pairs.biUnion bad).card < (univ : Finset (Fin H)).card by simpa using hbound)
  refine ⟨h, fun {i j} hij => ?_⟩
  by_contra hne
  exact hh (Finset.mem_biUnion.mpr
    ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hne⟩, mem_filter.mpr ⟨mem_univ _, hij⟩⟩)

/- Solving one block of edge equations. -/

private def vander {R : Type} [CommRing R] {t d H : ℕ}
    (w : Fin t → Fin d → R) (h : Fin H) : Matrix (Fin t) (Fin t) R :=
  Matrix.vandermonde fun e => linearArg h.val (w e)

private def rhs {R : Type} [CommRing R] {t d H a : ℕ}
    (w : Fin t → Fin d → R) (h : Fin H) (C : CoIdx a H t → R) (i : Fin a) (e : Fin t) : R :=
  -(∑ b ∈ univ.erase h, ∑ j : Fin t, C (i, b, j) * linearArg b.val (w e) ^ j.val)

private theorem rhs_congr {R : Type} [CommRing R] {t d H a : ℕ}
    (w : Fin t → Fin d → R) (h : Fin H) {C C' : CoIdx a H t → R}
    (ha : ∀ i b j, b ≠ h → C (i, b, j) = C' (i, b, j)) (i : Fin a) :
    rhs w h C i = rhs w h C' i := by
  funext e
  unfold rhs
  congr 1
  refine sum_congr rfl fun b hb => sum_congr rfl fun j _ => ?_
  rw [ha i b j (ne_of_mem_erase hb)]

private theorem host_zero_iff {R : Type} [CommRing R] {t d H a : ℕ}
    (w : Fin t → Fin d → R) (h : Fin H) (C : CoIdx a H t → R) (i : Fin a) :
    (∀ e, hostEval C i (w e) = 0) ↔
      (vander w h).mulVec (fun j => C (i, h, j)) = rhs w h C i := by
  rw [funext_iff]
  refine forall_congr' fun e => ?_
  rw [hostEval, ← Finset.add_sum_erase _ _ (Finset.mem_univ h), ← eq_neg_iff_add_eq_zero]
  simp only [vander, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, mul_comm, rhs]

/-- Over any commutative ring where the determinant is a unit we can fill in the pivot block. -/
private theorem solve {R : Type} [CommRing R] {t d H a : ℕ}
    (w : Fin t → Fin d → R) (h : Fin H) (off : CoIdx a H t → R)
    (hv : IsUnit (vander w h).det) :
    ∃ C : CoIdx a H t → R, (∀ i b j, b ≠ h → C (i, b, j) = off (i, b, j)) ∧
      ∀ e i, hostEval C i (w e) = 0 := by
  classical
  have surj := Matrix.mulVec_surjective_iff_isUnit.mpr ((vander w h).isUnit_iff_isUnit_det.mpr hv)
  choose piv hpiv using fun i => surj (rhs w h off i)
  let C (q : CoIdx a H t) := if q.2.1 = h then piv q.1 q.2.2 else off q
  have ha : ∀ i b j, b ≠ h → C (i, b, j) = off (i, b, j) := fun i b j hb => by simp [C, hb]
  refine ⟨C, ha, fun e i => (host_zero_iff w h C i).mpr ?_ e⟩
  rw [rhs_congr w h ha]
  simpa only [C, if_pos rfl] using hpiv i

private theorem solution_unique {K : Type} [Field K] {t d H a : ℕ}
    (w : Fin t → Fin d → K) (h : Fin H) (hv : Function.Injective fun e => linearArg h.val (w e))
    {C C' : CoIdx a H t → K} (ha : ∀ i b j, b ≠ h → C (i, b, j) = C' (i, b, j))
    (hz : ∀ e i, hostEval C i (w e) = 0) (hz' : ∀ e i, hostEval C' i (w e) = 0) :
    C = C' := by
  have hdet : (vander w h).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hv
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((vander w h).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet))
  funext ⟨i, b, j⟩
  by_cases hb : b = h
  · subst b
    refine congrFun (inj (a₁ := fun j => C (i, h, j)) (a₂ := fun j => C' (i, h, j)) ?_) j
    rw [(host_zero_iff w h C i).mp (fun e => hz e i),
      (host_zero_iff w h C' i).mp (fun e => hz' e i), rhs_congr w h ha]
  · exact ha i b j hb

private theorem map_linearArg {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {d : ℕ} (h : ℕ) (v : Fin d → R) : f (linearArg h v) = linearArg h (fun j => f (v j)) := by
  simp [linearArg]

private theorem map_det {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {t d H : ℕ} (w : Fin t → Fin d → R) (h : Fin H) :
    f (vander w h).det = (vander (fun e j => f (w e j)) h).det := by
  rw [f.map_det]
  congr 1
  ext e j
  change f (linearArg h.val (w e) ^ j.val) = linearArg h.val (fun l => f (w e l)) ^ j.val
  rw [map_pow, map_linearArg]

private theorem map_hostEval {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {d a H t : ℕ} (C : CoIdx a H t → R) (i : Fin a) (v : Fin d → R) :
    f (hostEval C i v) = hostEval (fun q => f (C q)) i (fun j => f (v j)) := by
  simp [hostEval, map_linearArg]

private abbrev Params (a H t m : ℕ) (h : Fin H) :=
  Fin m ⊕ (Fin a × {b : Fin H // b ≠ h} × Fin t)

private theorem count_params {a H t m s : ℕ} (h : Fin H) (dim : m < a * t + s) :
    Fintype.card (Params a H t m h) < Fintype.card (CoIdx a H t ⊕ Fin s) := by
  classical
  have hn : Fintype.card {b : Fin H // b ≠ h} = H - 1 := by
    rw [Fintype.card_subtype_compl (fun b => b = h), Fintype.card_subtype_eq, Fintype.card_fin]
  simp only [Params, CoIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hn]
  have hH : H - 1 + 1 = H := by have := h.isLt; omega
  have he : a * (H * t) = a * ((H - 1) * t) + a * t := calc
    _ = a * (((H - 1) + 1) * t) := by rw [hH]
    _ = _ := by ring
  rw [he]
  omega

/-- Every oversized tuple in a principal localization of the parameter ring
satisfies a nonzero polynomial relation over the base field. -/
private theorem localization_relation {k I J : Type} [Field k] [Fintype I] [Fintype J]
    (hc : Fintype.card I < Fintype.card J) (b : MvPolynomial I k) (y : J → Localization.Away b) :
    ∃ f : MvPolynomial J k, f ≠ 0 ∧ aeval y f = 0 := by
  classical
  by_cases hb : b = 0
  · subst b
    refine ⟨1, one_ne_zero, ?_⟩
    rw [map_one]
    symm
    simpa only [map_zero, zero_mul] using
      (IsLocalization.Away.mul_invSelf (S := Localization.Away (0 : MvPolynomial I k))
        (0 : MvPolynomial I k))
  · let B := Localization.Away b
    let : IsDomain B := Localization.Away.isDomain hb
    let : FaithfulSMul (MvPolynomial I k) B := (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors hb))
    let : Algebra.IsAlgebraic (MvPolynomial I k) B :=
      IsLocalization.isAlgebraic B (Submonoid.powers b)
    have hbasis := (IsTranscendenceBasis.mvPolynomial I k).algebraMap_comp (A := B)
    by_contra! hnone
    have hind : AlgebraicIndependent k y := algebraicIndependent_iff.mpr fun f hf => by
      by_contra hn
      exact hnone f hn hf
    have hle := hind.cardinalMk_le_trdeg.trans_eq hbasis.cardinalMk_eq_trdeg.symm
    rw [Cardinal.mk_fintype, Cardinal.mk_fintype] at hle
    exact hc.not_ge (by exact_mod_cast hle)

/-- For fixed discrete data and pivot, the **same** relation works under all
specializations at which the direction separates the inputs. -/
private theorem pattern_relation (k : Type) [Field k] {a d H t m s : ℕ}
    (h : Fin H) (inp : Fin t → Fin d → Fin m) (sel : Fin s → Fin m) (dim : m < a * t + s) :
    ∃ f : MvPolynomial (CoIdx a H t ⊕ Fin s) k, f ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra k K] (C : CoIdx a H t → K) (u : Fin m → K),
        Function.Injective (fun e => linearArg h.val (fun j => u (inp e j))) →
        (∀ e i, hostEval C i (fun j => u (inp e j)) = 0) →
        aeval (Sum.elim C (u ∘ sel)) f = 0 := by
  classical
  -- Build the universal solution with the determinant inverted.
  let I := Params a H t m h
  let R := MvPolynomial I k
  let U (l : Fin m) : R := X (.inl l : I)
  let w (e : Fin t) (j : Fin d) := U (inp e j)
  let b := (vander w h).det
  let B := Localization.Away b
  let g := algebraMap R B
  let w' (e : Fin t) (j : Fin d) := g (w e j)
  let off (q : CoIdx a H t) : B := if hh : q.2.1 = h then 0 else
    g (X (.inr (q.1, ⟨q.2.1, hh⟩, q.2.2) : I))
  have hdet : g b = (vander w' h).det := map_det g w h
  have hu : IsUnit (vander w' h).det := hdet ▸ IsLocalization.Away.algebraMap_isUnit (S := B) b
  obtain ⟨C', ha, hz⟩ := solve w' h off hu
  let y : CoIdx a H t ⊕ Fin s → B := Sum.elim C' (fun i => g (U (sel i)))
  obtain ⟨f, hf, hfy⟩ := localization_relation (count_params h dim) b y
  refine ⟨f, hf, ?_⟩
  -- Specialize the localization, then identify the solution by uniqueness.
  intro K _ _ C u hsep hzero
  let x : I → K := Sum.elim u (fun q => C (q.1, q.2.1.val, q.2.2))
  let ev : R →ₐ[k] K := aeval x
  let v (e : Fin t) (j : Fin d) := u (inp e j)
  have heu (l : Fin m) : ev (U l) = u l := aeval_X x (.inl l : I)
  have hew : (fun e j => ev.toRingHom (w e j)) = v := funext fun e => funext fun j => heu (inp e j)
  have hb : ev b = (vander v h).det :=
    (map_det ev.toRingHom w h).trans (congrArg (fun z => (vander z h).det) hew)
  have hunit : IsUnit (ev b) :=
    hb ▸ isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hsep)
  let φ : B →ₐ[k] K := IsLocalization.Away.liftAlgHom b hunit
  have hφ (r : R) : φ (g r) = ev r := IsLocalization.Away.lift_eq b (g := ev.toRingHom) hunit r
  have hφw (e j) : φ (w' e j) = v e j := (hφ _).trans (heu _)
  have hC : (fun q => φ (C' q)) = C := by
    apply solution_unique v h hsep _ _ hzero
    · intro i b' j hn
      rw [ha i b' j hn]
      simp only [off, dif_neg hn, hφ]
      exact aeval_X x (.inr (i, ⟨b', hn⟩, j) : I)
    · intro e i
      calc
        hostEval (fun q => φ (C' q)) i (v e) =
          hostEval (fun q => φ (C' q)) i (fun j => φ (w' e j)) := by simp only [hφw]
        _ = φ (hostEval C' i (w' e)) := (map_hostEval φ.toRingHom C' i (w' e)).symm
        _ = 0 := by rw [hz, map_zero]
  have hy : (fun l => φ (y l)) = Sum.elim C (u ∘ sel) := by
    funext l
    cases l with
    | inl q => exact congrFun hC q
    | inr r => exact (hφ _).trans (heu _)
  have he := comp_aeval_apply y φ f
  rw [hfy, map_zero, hy] at he
  exact he.symm

end AlgObstruction

open AlgObstruction in
/-- Once the dimension inequality holds, a single finite degree rules out all
algebraic configurations, over *every* extension of the given prime field. -/
theorem alg_obstruction (p a d H t s m : ℕ) [Fact p.Prime] (hp : H ≤ p)
    (hH : d * t * t < H) (ht : 0 < t) (dim : m < a * t + s) :
    ∃ D : ℕ, ∀ (K : Type) [Field K] [Algebra (ZMod p) K],
      IsEmpty (AlgConfig p a d H t s m D K) := by
  classical
  let P := Fin H × (Fin t → Fin d → Fin m) × (Fin s → Fin m)
  have hrel (q : P) := pattern_relation (ZMod p) q.1 q.2.1 q.2.2 dim
  choose f hf hvan using hrel
  let deg (q : P) := (f q).totalDegree
  refine ⟨Finset.univ.sup deg, fun K _ _ => ⟨fun z => ?_⟩⟩
  have hdir : (t * t - 1) * d < H := (Nat.mul_le_mul_right d (Nat.sub_le _ _)).trans_lt
    (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hH)
  obtain ⟨h, hs⟩ := separating_direction hp ht hdir (fun e j => z.u (z.inp e j)) z.distinct
  let q : P := (h, z.inp, z.sel)
  exact z.generic (f q) (hf q) (Finset.le_sup (f := deg) (Finset.mem_univ q))
    (hvan q K z.C z.u hs z.zeros)

end Erdos571
