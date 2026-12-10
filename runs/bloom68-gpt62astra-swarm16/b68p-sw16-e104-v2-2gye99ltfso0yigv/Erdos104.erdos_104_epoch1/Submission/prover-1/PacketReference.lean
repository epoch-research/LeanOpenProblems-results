import Submission.PacketProlong
set_option autoImplicit false
noncomputable section
open Polynomial IntermediateField
open scoped IntermediateField
namespace Erdos104.PacketReference
variable {k L : Type*} [Field k] [Field L] [Algebra k L]
private theorem bi_eval (a b : L) (P : k[X][X]) :
    aevalAeval a b P = P.eval₂ (aeval a).toRingHom b := by
  have h : (aevalAeval a b : k[X][X] →ₐ[k] L).toRingHom = eval₂RingHom (aeval a).toRingHom b :=
    Polynomial.ringHom_ext (fun p => by simp) (by simp)
  exact RingHom.congr_fun h P
theorem alg_of_reference {P : k[X][X]} (hP : P ≠ 0) {x y : L} (hx : Transcendental k x)
    (h : aevalAeval x y P = 0) : IsAlgebraic k⟮x⟯ y := by
  let T := k⟮x⟯
  let u : T := ⟨x,mem_adjoin_simple_self k x⟩
  let θ := (aeval (R := k) u).toRingHom
  have h' (p : k[X]) : T.val (θ p) = aeval x p := (aeval_algHom_apply T.val u p).symm
  have hi : Function.Injective θ := fun a b e => (transcendental_iff_injective.mp hx)
    ((h' a).symm.trans ((congrArg T.val e).trans (h' b)))
  refine ⟨P.map θ, (Polynomial.map_ne_zero_iff hi).mpr hP,?_⟩
  rw [aeval_def, eval₂_map, show (algebraMap T L).comp θ = (aeval x).toRingHom from RingHom.ext h']
  rwa [← bi_eval]
theorem mutual_of_reference {P : k[X][X]} (hP : P ≠ 0) {x y : L} (hx : Transcendental k x)
    (hy : Transcendental k y) (h : aevalAeval x y P = 0) :
    IsAlgebraic k⟮x⟯ y ∧ IsAlgebraic k⟮y⟯ x := by
  refine ⟨alg_of_reference hP hx h, alg_of_reference (P := Bivariate.swap P) ?_ hy ?_⟩
  · exact (map_ne_zero_iff Bivariate.swap Bivariate.swap.injective).mpr hP
  · rwa [Bivariate.aevalAeval_swap]
private theorem dependence_trans {a b c : L} (h₁ : IsAlgebraic k⟮a⟯ b)
    (h₂ : IsAlgebraic k⟮b⟯ c) : IsAlgebraic k⟮a⟯ c := by
  rw [IntermediateField.isAlgebraic_adjoin_iff] at h₁ h₂ ⊢
  refine h₂.adjoin_of_forall_isAlgebraic fun x hx => ?_
  obtain rfl : x = b := Set.mem_singleton_iff.mp hx.1
  exact h₁
theorem packet_unary {ι : Type*} (w : L) (b : ι → L) (P : ι → k[X][X])
    (hw : Transcendental k w) (hb : ∀ i, Transcendental k (b i))
    (hP : ∀ i, P i ≠ 0) (h : ∀ i, aevalAeval w (b i) (P i) = 0)
    (hgen : IntermediateField.adjoin k (insert w (Set.range b)) = ⊤) :
    ∀ i (y : L), IsAlgebraic k⟮b i⟯ y := by
  have H (i : ι) := mutual_of_reference (hP i) hw (hb i) (h i)
  intro i y
  let T := (algebraicClosure k⟮b i⟯ L).restrictScalars k
  have ht : IntermediateField.adjoin k (insert w (Set.range b)) ≤ T := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    change z ∈ algebraicClosure k⟮b i⟯ L
    apply mem_algebraicClosure_iff.mpr
    rcases hz with rfl | ⟨j,rfl⟩
    · exact (H i).2
    · exact dependence_trans (H i).2 (H j).1
  exact mem_algebraicClosure_iff.mp (ht (hgen ▸ IntermediateField.mem_top))
theorem at_ref_ne_zero {H : k[X][X][X]} (hH : Irreducible H)
    (hH' : 1 < H.natDegree ∨ ∃ r : ℕ, 0 < (H.coeff r).natDegree)
    (c : k) : H.eval (C (C c)) ≠ 0 := by
  intro h0
  have hd := (dvd_iff_isRoot).mpr h0
  have hi := (irreducible_X_sub_C (C (C c) : k[X][X]))
  have has := hi.associated_of_dvd hH hd
  obtain ⟨u, hu⟩ := has
  obtain ⟨v, hv, huv⟩ := Polynomial.isUnit_iff.mp u.isUnit
  obtain ⟨u0, _, huv'⟩ := Polynomial.isUnit_iff.mp hv
  have eq : H = (X-C (C (C c))) * C (C u0) := by rw [← hu, ← huv, ← huv']
  rcases hH' with hdeg | ⟨r,hr⟩
  · rw [eq] at hdeg
    have hle := Polynomial.natDegree_mul_le (p := X-C (C (C c))) (q := C (C u0))
    simp at hle; omega
  · rw [eq, coeff_mul_C] at hr
    by_cases h0' : r = 0
    · subst r; simp [coeff_sub] at hr
      have hle := Polynomial.natDegree_mul_le (p := -(C (C c) : k[X][X])) (q := C u0)
      simp only [natDegree_neg, natDegree_C, Nat.zero_add, Nat.le_zero] at hle
      omega
    · by_cases h1' : r = 1
      · subst r; simp [coeff_sub] at hr
      · simp [coeff_sub, coeff_X, coeff_C, h0', Ne.symm h1'] at hr
theorem eval_at_ref (H : k[X][X][X]) (a b : L) (c : k) :
    aevalAeval a b (H.eval (C (C c))) = PacketProlong.eval3 (algebraMap k L) a b (algebraMap k L c) H := by
  rw [bi_eval]
  let e := eval₂RingHom (aeval a : k[X] →ₐ[k] L).toRingHom b
  change e (H.eval (C (C c))) = _
  rw [← eval₂_at_apply]; simp [e,PacketProlong.eval3,aeval_def]; rfl
theorem unary_of_scalar_column {ι : Type*} (H : k[X][X][X]) (hh : Irreducible H)
    (hh' : 1 < H.natDegree ∨ ∃ r : ℕ, 0 < (H.coeff r).natDegree)
    (r : L) (b : ι → L) (c : ι → k)
    (hr : Transcendental k r) (hb : ∀ i, Transcendental k (b i))
    (hg : IntermediateField.adjoin k (insert r (Set.range b)) = ⊤)
    (on : ∀ i, PacketProlong.eval3 (algebraMap k L) r (b i) (algebraMap k L (c i)) H = 0) :
    ∀ i (v : L), IsAlgebraic k⟮b i⟯ v :=
  packet_unary r b _ hr hb (fun i => at_ref_ne_zero hh hh' (c i))
    (fun i => (eval_at_ref H r (b i) (c i)).trans (on i)) hg
end Erdos104.PacketReference
