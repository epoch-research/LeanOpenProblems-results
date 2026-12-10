import Submission.F96ArrayLift
import Submission.F96Terminal

/-! # Universal pin bound from two finite-extension fiber lemmas

The inputs quantify over finite extensions of a rational function field, **not**
over the hypercomplex ambient field. Both are ordinary theorem arguments.
-/

namespace Erdos104.PinTable

open Function Filter
open scoped IntermediateField

noncomputable section

abbrev RationalGraph : Prop := ∀ (F : Type) [Field F] [CharZero F]
    (K : Type) [Field K] [Algebra (RatFunc F) K] [FiniteDimensional (RatFunc F) K]
    (y : K) (a b : ℕ → F), Injective a →
    (∀ n, let D := algebraMap (RatFunc F) K (RatFunc.X - RatFunc.C (a n)) *
                    (y - algebraMap (RatFunc F) K (RatFunc.C (b n)))
          IsSquare (D * (D - 4))) →
    ∃ f : RatFunc F, y = algebraMap (RatFunc F) K f ∧
      ∀ᶠ n in atTop, f.denom.eval (a n) ≠ 0 ∧ RatFunc.eval (RingHom.id F) (a n) f = b n

abbrev FiniteParity : Prop := ∀ (F : Type) [Field F] [CharZero F]
    (K : Type) [Field K] [Algebra (RatFunc F) K] [FiniteDimensional (RatFunc F) K],
    ∃ S : Finset F, Erdos104.FinitePins.ExceptionalParity K S

theorem exists_closed_finite_model {A L : Type*} [Field A] [Field L] [Algebra A L]
    [IsAlgClosed L] {s : Set L} (hs : s.Finite) {z : L} (hzs : z ∈ s)
    (hz : Transcendental A z) :
    ∃ F : IntermediateField A L, IsAlgClosed F ∧ Transcendental F z ∧
      FiniteDimensional F⟮z⟯ (IntermediateField.adjoin F⟮z⟯ s) := by
  classical
  have hI : (AlgebraicIndependent.matroid A L).Indep {z} :=
    (algebraicIndependent_singleton_iff (⟨z, rfl⟩ : ({z} : Set L))).2 hz
  obtain ⟨B, hB, hinc⟩ := hI.subset_isBasis_of_subset (Set.singleton_subset_iff.mpr hzs)
    (by simp)
  have hzB : z ∈ B := hinc (Set.mem_singleton z)
  obtain ⟨hind, _, halg⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  let u := B \ {z}
  let E := IntermediateField.adjoin A u
  have hE : Transcendental E z := by
    have hi : AlgebraicIndepOn A id (insert z u) := by
      simpa only [u, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hzB] using hind
    have ht := ((AlgebraicIndepOn.insert_iff (s := u) (i := z) (by simp [u])).mp hi).2
    apply IntermediateField.transcendental_adjoin_iff.mpr
    rw [Set.image_id] at ht
    exact ht
  let F := (algebraicClosure E L).restrictScalars A
  have hF : IsAlgClosed F := (algebraicClosure.isAlgClosure E L).isAlgClosed
  refine ⟨F, hF, hE.extendScalars (algebraicClosure E L), ?_⟩
  let T := F⟮z⟯
  have hle : Algebra.adjoin A B ≤ (T.restrictScalars A).toSubalgebra := by
    apply Algebra.adjoin_le
    intro x hx
    by_cases e : x = z
    · exact e ▸ IntermediateField.mem_adjoin_simple_self F z
    · have hxE := IntermediateField.subset_adjoin A u (show x ∈ u from ⟨hx, e⟩)
      have hxF : x ∈ F := (algebraicClosure E L).algebraMap_mem (⟨x, hxE⟩ : E)
      exact T.algebraMap_mem (⟨x, hxF⟩ : F)
  let : Finite s := hs.to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x hx =>
    ((halg x hx).tower_top_of_subalgebra_le hle).isIntegral

def splitDisc {k : Type*} [Field k] (z w a b : k) : k :=
  let D := (z - a) * (w - b)
  D * (D - 4)

section Axes

open Erdos104.FinitePins

variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]

private theorem graph_along (rg : RationalGraph) (φ : RatFunc F →ₐ[F] K) (hφ : φ.Finite)
    (y : K) (a b : ℕ → F) (ha : Injective a)
    (hsq : ∀ n, IsSquare (splitDisc (φ RatFunc.X) y (algebraMap F K (a n)) (algebraMap F K (b n)))) :
    ∃ f : RatFunc F, y = φ f ∧ ∀ᶠ n in atTop, GraphPin f (a n) (b n) := by
  let := φ.toRingHom.toAlgebra
  have : FiniteDimensional (RatFunc F) K := hφ
  have hC (c : F) : φ (RatFunc.C c) = algebraMap F K c := φ.commutes c
  obtain ⟨f, hf, he⟩ := rg F K y a b ha (by
    intro n
    dsimp only
    rw [RingHom.algebraMap_toAlgebra, map_sub]
    change IsSquare (splitDisc (φ RatFunc.X) y (φ (RatFunc.C (a n))) (φ (RatFunc.C (b n))))
    rw [hC, hC]
    exact hsq n)
  exact ⟨f, hf, he.mono fun _ h => ⟨h.1, h.2.symm⟩⟩

omit [CharZero F] in
private theorem nonconstant_of_tail {f : RatFunc F} {a b : ℕ → F} (hb : Injective b)
    (he : ∀ᶠ n in atTop, GraphPin f (a n) (b n)) : ¬ ∃ c, f = RatFunc.C c := by
  rintro ⟨c, rfl⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  have hb' (n) (hn : N ≤ n) : b n = c := by
    simpa only [RatFunc.eval_C, RingHom.id_apply] using (hN n hn).2
  exact Nat.succ_ne_self N (hb ((hb' _ (Nat.le_succ N)).trans (hb' _ le_rfl).symm))

private theorem degree_one_of_reverse (rg : RationalGraph) (φ : RatFunc F →ₐ[F] K) (hφ : φ.Finite)
    (f : RatFunc F) (hnc : ¬ ∃ c, f = RatFunc.C c) (a b : ℕ → F) (hb : Injective b)
    (hsq : ∀ n, IsSquare (splitDisc (φ RatFunc.X) (φ f) (algebraMap F K (a n)) (algebraMap F K (b n)))) :
    f.num.natDegree ≤ 1 ∧ f.denom.natDegree ≤ 1 := by
  let T := F⟮f⟯
  have hT : T.val.Finite := by
    change (algebraMap T (RatFunc F)).Finite
    have : FiniteDimensional T T⟮(RatFunc.X : RatFunc F)⟯ :=
      IntermediateField.adjoin.finiteDimensional (f.isAlgebraic_adjoin_simple_X hnc).isIntegral
    exact RingHom.finite_algebraMap.mpr (RatFunc.IntermediateField.adjoinXEquiv T).toLinearEquiv.finiteDimensional
  let ef := RatFunc.algEquivOfTranscendental f (f.transcendental_of_ne_C hnc)
  let ψ := (φ.comp T.val).comp ef.toAlgHom
  have hψ : ψ.Finite := (hφ.comp hT).comp (.of_surjective _ ef.surjective)
  have hψX : ψ RatFunc.X = φ f := congrArg φ (RatFunc.algEquivOfTranscendental_X ..)
  obtain ⟨g, hg, _⟩ := graph_along rg ψ hψ (φ RatFunc.X) b a hb (by
    intro n
    rw [hψX]
    simpa only [splitDisc, mul_comm (φ f - _)] using hsq n)
  have hx : (RatFunc.X : RatFunc F) ∈ T := φ.injective hg ▸ (ef g).property
  have ht : T = ⊤ := by
    apply top_le_iff.mp
    rw [← RatFunc.adjoin_X]
    exact IntermediateField.adjoin_simple_le_iff.mpr hx
  have hmax := f.finrank_eq_max_natDegree.symm.trans (IntermediateField.finrank_eq_one_iff_eq_top.mpr ht)
  exact max_le_iff.mp hmax.le

theorem unit_of_finite_axis [IsAlgClosed F] (rg : RationalGraph) (parity : FiniteParity)
    (φ : RatFunc F →ₐ[F] K) (hφ : φ.Finite) (y : K) (a b : ℕ → F) (ha : Injective a) (hb : Injective b)
    (hsq : ∀ n, IsSquare (splitDisc (φ RatFunc.X) y (algebraMap F K (a n)) (algebraMap F K (b n)))) :
    ∃ Z W : F, (φ RatFunc.X - algebraMap F K Z) * (y - algebraMap F K W) = 1 ∧
      ∀ᶠ n in atTop, (a n - Z) * (b n - W) = 1 := by
  obtain ⟨f, rfl, he⟩ := graph_along rg φ hφ y a b ha hsq
  have hnc := nonconstant_of_tail hb he
  obtain ⟨hn, hd⟩ := degree_one_of_reverse rg φ hφ f hnc a b hb hsq
  let := φ.toRingHom.toAlgebra
  have : FiniteDimensional (RatFunc F) K := hφ
  obtain ⟨S, hS⟩ := parity F K
  have hC (c : F) : φ (RatFunc.C c) = algebraMap F K c := φ.commutes c
  have hs (n : ℕ) : IsSquare (algebraMap (RatFunc F) K (disc f (a n) (b n))) := by
    rw [map_disc]
    change IsSquare (splitDisc (φ RatFunc.X) (φ f) (φ (RatFunc.C (a n))) (φ (RatFunc.C (b n))))
    rw [hC, hC]
    exact hsq n
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let v (n : ℕ) := (a (N + n), b (N + n))
  have hv : Injective v := fun _ _ e => Nat.add_left_cancel (ha (congrArg Prod.fst e))
  have hinf : (squarePins K f).Infinite := by
    apply Set.Infinite.mono _ (Set.infinite_range_of_injective hv)
    rintro _ ⟨n, rfl⟩
    exact ⟨hN _ (Nat.le_add_right N n), hs _⟩
  obtain ⟨Z, W, cert⟩ := terminal_of_infinite hS f hn hd (fun c hc => hnc ⟨c, hc⟩) hinf
  have hrow : (φ RatFunc.X - φ (RatFunc.C Z)) * (φ f - φ (RatFunc.C W)) = 1 := cert.row
  exact ⟨Z, W, by simpa only [hC] using hrow, he.mono fun n h => cert.pins (a n) (b n) h⟩

end Axes

theorem unit_of_row_field {A L : Type} [Field A] [Field L] [Algebra A L] [CharZero L] [IsAlgClosed L]
    (rg : RationalGraph) (parity : FiniteParity) {s : Set L} (hs : s.Finite)
    (r : Pt (IntermediateField.adjoin A s)) (hzs : (r.1 : L) ∈ s) (hz : Transcendental A (r.1 : L))
    (p : ℕ → Pt A) (ha : Injective fun n => (p n).1) (hb : Injective fun n => (p n).2)
    (hsq : ∀ n,
      let ι := algebraMap A (IntermediateField.adjoin A s)
      IsSquare (splitDisc r.1 r.2 (ι (p n).1) (ι (p n).2))) :
    ∃ c : Pt L, OnUnit c (mapPt (algebraMap (IntermediateField.adjoin A s) L) r) ∧
      ∀ᶠ n in atTop, OnUnit c (mapPt (algebraMap A L) (p n)) := by
  let R := IntermediateField.adjoin A s
  let z : L := r.1
  obtain ⟨F, hclosed, hzF, hfin⟩ := exists_closed_finite_model hs hzs hz
  let T := F⟮z⟯
  let K := IntermediateField.adjoin T s
  have : IsScalarTower A T L := .of_algebraMap_eq fun _ => rfl
  have hRK : R ≤ K.restrictScalars A := IntermediateField.adjoin_le_iff.mpr
    (IntermediateField.subset_adjoin T s)
  let ρ : R →+* K := (IntermediateField.inclusion hRK).toRingHom
  let ez := RatFunc.algEquivOfTranscendental z hzF
  let φ := (IsScalarTower.toAlgHom F T K).comp ez.toAlgHom
  have hφ : φ.Finite := AlgHom.Finite.comp (RingHom.finite_algebraMap.mpr hfin)
    (.of_surjective _ ez.surjective)
  have hX : φ RatFunc.X = ρ r.1 := by
    apply Subtype.ext
    exact RatFunc.algEquivOfTranscendental_X z hzF
  let a (n : ℕ) := algebraMap A F (p n).1
  let b (n : ℕ) := algebraMap A F (p n).2
  obtain ⟨Z, W, hrow, htail⟩ := unit_of_finite_axis rg parity φ hφ (ρ r.2) a b
    ((algebraMap A F).injective.comp ha) ((algebraMap A F).injective.comp hb) (by
      intro n
      rw [hX]
      change IsSquare (splitDisc (ρ r.1) (ρ r.2) (ρ (algebraMap A R (p n).1)) (ρ (algebraMap A R (p n).2)))
      simpa only [splitDisc, map_mul, map_sub, map_ofNat] using (hsq n).map ρ)
  rw [hX] at hrow
  refine ⟨((Z : L), (W : L)), OnUnit.symm ?_, htail.mono fun n h => OnUnit.symm ?_⟩
  · exact (onUnit_map_iff (algebraMap K L) (mapPt ρ r) (mapPt (algebraMap F K) (Z, W))).mpr hrow
  · exact (onUnit_map_iff (algebraMap F L) (a n, b n) (Z, W)).mpr h

theorem singleRowExit_of_fibers (rational_graph : RationalGraph) (parity : FiniteParity)
    (t : HyperTable) : SingleRowExit t := by
  intro j e he i hi
  let p n := t.bPt (e n) j
  have ha : Injective fun n => (p n).1 := fun _ _ h => he (congrArg (algebraMap t.base H) h)
  have hb : Injective fun n => (p n).2 := fun _ _ h => he (conjH.injective (congrArg (algebraMap t.base H) h))
  exact unit_of_row_field rational_graph parity ((Set.finite_range _).union (Set.finite_range _))
    (t.rPt i j) (Or.inl ⟨j, rfl⟩) (hi j).1 p ha hb (fun n => t.rowSquares i (e n) j)

theorem pin_bound_of_fibers (rational_graph : RationalGraph) (parity : FiniteParity) : UniformBound :=
  uniformBound_of_singleRowExit (singleRowExit_of_fibers rational_graph parity)

end
end Erdos104.PinTable
