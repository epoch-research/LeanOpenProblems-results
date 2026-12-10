import Submission.UnitRootSpecialize
import Submission.TaggedScalar
open Polynomial
open Erdos104.ContactCount Erdos104.TaggedDegree Erdos104.TaggedScalar
namespace Erdos104.PhysicalTags
noncomputable section
variable {k L K : Type*} [Field k] [Field L] [Algebra k L] [Field K] [Algebra k K]
abbrev Tag (f : Fin 3 → k[X][X]) (Q R : L) := {y : Fin 3 → L // Function.Injective y ∧ ∀ i, Contact (f i) Q R (y i)}
def roots (f : k[X][X]) (q r : L) : Finset L := open Classical in (W f q r).roots.toFinset
open Classical in
def as_roots (f : Fin 3 → k[X][X]) {Q R : L} (hf : ∀ i, f i ≠ 0) (ht : Transcendental k Q) :
    Tag f Q R ↪ (i : Fin 3) → ↥(roots (f i) Q R) where
  toFun y i := ⟨y.1 i,Multiset.mem_toFinset.mpr ((mem_roots (fun hh ↦ coeff_zero_W_ne (hf i) ht R (by rw [hh,coeff_zero]))).mpr
    ((isRoot_W_iff (hf i) ht R _).mpr (y.2.2 i)))⟩
  inj' _ _ h := Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i))
theorem tag_finite (f : Fin 3 → k[X][X]) {Q R : L} (hf : ∀ i, f i ≠ 0) (ht : Transcendental k Q) :
    Finite (Tag f Q R) := Finite.of_injective _ (as_roots f hf ht).injective
lemma tag_count {D : ℕ} (f : Fin 3 → k[X][X]) {Q R : L} (hf : ∀ i, f i ≠ 0) (ht : Transcendental k Q)
    (hd : ∀ i, (Bivariate.equivMvPolynomial k (f i)).totalDegree ≤ D) : Nat.card (Tag f Q R) ≤ (2*D)^3 := by
  classical
  have hcard (i : Fin 3) : Nat.card ↥(roots (f i) Q R) ≤ 2*D := calc
    _ = (W (f i) Q R).roots.toFinset.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]; rfl
    _ ≤ (W (f i) Q R).roots.card := Multiset.toFinset_card_le ..
    _ ≤ _ := (card_roots' _).trans ((natDegree_W_le ..).trans ((bidegrees _).trans (Nat.mul_le_mul_left 2 (hd i))))
  calc
    _ ≤ _ := Nat.card_le_card_of_injective _ (as_roots (Q := Q) (R := R) f hf ht).injective
    _ = _ := Nat.card_pi
    _ ≤ ∏ _ : Fin 3, (2*D) := Finset.prod_le_prod' fun i _ ↦ hcard i
    _ = _ := by simp
lemma generic_injective {Q R : L} (hi : AlgebraicIndependent k ![Q,R]) : Function.Injective (aevalAeval (R := k) Q R) := by
  have he : (MvPolynomial.aeval ![Q,R]).comp (Bivariate.equivMvPolynomial k).toAlgHom = aevalAeval Q R := by
    ext <;> simp
  rw [← he]; exact fun x y H ↦ (Bivariate.equivMvPolynomial k).injective (hi H)
lemma specialize_leading (f : k[X][X]) (hf : f ≠ 0) {Q R : L} (hi : AlgebraicIndependent k ![Q,R])
    (q r : K) : aevalAeval (R := k) q r (universalW f).leadingCoeff = aeval r (Bivariate.swap f).leadingCoeff := by
  have hd : (universalW f).natDegree = xDegree f+f.natDegree := by
    rw [← natDegree_map_eq_of_injective (generic_injective hi) (universalW f),specialize_universalW]
    exact natDegree_W hf _ (hi.transcendental 1)
  change aevalAeval q r ((universalW f).coeff (universalW f).natDegree) = _
  rw [hd]; exact (coeff_map (p := universalW f) (aevalAeval (R := k) q r).toRingHom _).symm.trans ((congrArg (coeff · _) (specialize_universalW f q r)).trans (coeff_top_W ..))
lemma specialize_constant (f : k[X][X]) (q r : K) :
    aevalAeval (R := k) q r ((universalW f).coeff 0) = aeval q f.leadingCoeff := by
  exact (coeff_map (p := universalW f) (aevalAeval (R := k) q r).toRingHom _).symm.trans ((congrArg (coeff · _) (specialize_universalW f q r)).trans (coeff_zero_W ..))
theorem specialize [IsAlgClosed K] (f : Fin 3 → k[X][X]) (hf : ∀ i, f i ≠ 0) (a b : Fin 3 → k)
    {Q R : L} (hi : AlgebraicIndependent k ![Q,R]) (splits : ∀ i, (W (f i) Q R).Splits)
    {q r : K} (h₀ : ∀ i, aeval q (f i).leadingCoeff ≠ 0) (h₁ : ∀ i, aeval r (Bivariate.swap (f i)).leadingCoeff ≠ 0)
    (x : Fin 3 → K) (hxi : Function.Injective x) (hx : ∀ i, Contact (f i) q r (x i)) :
    ∃ y : Tag f Q R, ∀ H : MvPolynomial (Fin 3) k,
      MvPolynomial.aeval (read a b Q R y.val) H = 0 → MvPolynomial.aeval (read a b q r x) H = 0 := by
  let gen := aevalAeval (R := k) Q R
  let sp := aevalAeval (R := k) q r
  let p := fun i ↦ universalW (f i)
  have gg (i : Fin 3) : (p i).map gen.toRingHom = W (f i) Q R := specialize_universalW ..
  have ss (i : Fin 3) : (p i).map sp.toRingHom = W (f i) q r := specialize_universalW ..
  obtain ⟨A,g,j,hjg,hjs,t,ht,hgt⟩ := UnitRootSpecialize.exists_units gen (generic_injective hi) sp p
    (fun i ↦ gg i ▸ splits i) (fun i ↦ specialize_leading _ (hf i) hi q r ▸ h₁ i)
    (fun i ↦ (specialize_constant (f i) q r) ▸ h₀ i) x (fun i ↦ by
      rw [← eval_map,ss,eval_W _ _ _ (hx i).1,(hx i).2,mul_zero])
  let y := fun i ↦ A.val (t i : A)
  have yi : Function.Injective y := fun i l h ↦ hxi <| (hgt i).symm.trans ((congrArg g (Subtype.val_injective h)).trans (hgt l))
  have hc (i : Fin 3) : Contact (f i) Q R (y i) := by
    apply (isRoot_W_iff (hf i) (hi.transcendental 0) R (y i)).mp
    have he := congrArg A.val (ht i)
    rw [map_zero] at he
    change (W (f i) Q R).IsRoot (y i)
    rw [← gg,Polynomial.IsRoot.def,eval_map]
    have e : A.val.toRingHom.comp j.toRingHom = gen.toRingHom := congrArg AlgHom.toRingHom hjg
    exact (Polynomial.hom_eval₂ _ _ _ _).symm.trans he |> fun h' ↦ (e ▸ h')
  let qA := j (C X)
  let rA := j X
  have qold : A.val qA = Q := (DFunLike.congr_fun hjg (C X)).trans (aevalAeval_X ..)
  have rold : A.val rA = R := (DFunLike.congr_fun hjg X).trans (aevalAeval_Y ..)
  have qsp : g qA = q := (DFunLike.congr_fun hjs (C X)).trans (aevalAeval_X ..)
  have rsp : g rA = r := (DFunLike.congr_fun hjs X).trans (aevalAeval_Y ..)
  let s : Fin 3 → A := fun i ↦ algebraMap k A (a i)*(qA+t i) + algebraMap k A (b i)*(rA+(t i)⁻¹)
  have sgen : (fun i ↦ A.val (s i)) = read a b Q R y := by
    funext i; simp only [s,TaggedScalar.read,lin,map_mul,map_add,AlgHom.commutes,qold,rold,y,map_units_inv]
  have ssp : (fun i ↦ g (s i)) = read a b q r x := by
    funext i; simp [s,TaggedScalar.read,lin,qsp,rsp,hgt]
  refine ⟨⟨y,yi,hc⟩,fun H h ↦ ?_⟩
  have hz : MvPolynomial.aeval s H = 0 := Subtype.ext (show A.val (MvPolynomial.aeval s H) = A.val 0 by rw [MvPolynomial.comp_aeval_apply,sgen,map_zero]; exact h)
  simpa only [MvPolynomial.comp_aeval_apply,ssp,map_zero] using congrArg g hz
end
end Erdos104.PhysicalTags
