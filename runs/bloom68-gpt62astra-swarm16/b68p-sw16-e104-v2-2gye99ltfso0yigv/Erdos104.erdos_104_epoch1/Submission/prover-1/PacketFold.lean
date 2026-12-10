import Mathlib
set_option autoImplicit false
noncomputable section
open Polynomial TrivSqZeroExt IntermediateField
open scoped DualNumber IntermediateField
namespace Erdos104.PacketFold
variable {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
theorem jet_eval (P : K[X]) (x : K[ε]) :
    ((aeval x P).fst = P.eval x.fst) ∧
    ((aeval x P).snd = P.derivative.eval x.fst * x.snd) := by
  have h (p : K[X]) : aeval (inl x.fst : K[ε]) p = inl (p.eval x.fst) :=
    Polynomial.eval₂_at_apply (p := p) (inlHom K K) x.fst
  have hy : (inr x.snd : K[ε]) ^ 2 = 0 := by rw [pow_two, inr_mul_inr]
  have hr := aeval_add_of_sq_eq_zero P (inl x.fst : K[ε]) (inr x.snd) hy
  rw [inl_fst_add_inr_snd_eq, h, h] at hr
  constructor <;> rw [hr] <;> simp [mul_comm]
abbrev value (f : L →ₐ[k] K[ε]) : L →ₐ[k] K := (fstHom k K K).comp f
def flatField (f : L →ₐ[k] K[ε]) : IntermediateField k L where
  carrier := {x | (f x).snd = 0}
  algebraMap_mem' x := by change (f _).snd = 0; rw [f.commutes]; rfl
  add_mem' {x y} hx hy := by
    change (f x).snd = 0 at hx; change (f y).snd = 0 at hy
    change (f (x+y)).snd = 0; simp [hx,hy]
  mul_mem' {x y} hx hy := by
    change (f x).snd = 0 at hx; change (f y).snd = 0 at hy
    change (f (x*y)).snd = 0; simp [hx,hy]
  inv_mem' x hx := by
    change (f x).snd = 0 at hx; change (f x⁻¹).snd = 0
    by_cases h : x = 0
    · simp [h]
    have hh : ((f x) * (f x⁻¹)).snd = 0 := by rw [← map_mul, mul_inv_cancel₀ h, map_one]; rfl
    have hv : (f x).fst ≠ 0 := (map_ne_zero_iff (value f) (value f).injective).mpr h
    simpa [hx,hv] using hh
theorem snd_zero_of_alg [CharZero k] (f : L →ₐ[k] K[ε]) {x y : L}
    (hx : (f x).snd = 0) (hy : IsAlgebraic k⟮x⟯ y) : (f y).snd = 0 := by
  let A := k⟮x⟯
  have hsub : A ≤ flatField f := adjoin_simple_le_iff.mpr hx
  let P := minpoly A y
  let θ : A →+* K := (value f).toRingHom.comp (algebraMap A L)
  have ht : f.toRingHom.comp (algebraMap A L) = (inlHom K K).comp θ := by
    apply RingHom.ext; intro a
    apply TrivSqZeroExt.ext
    · rfl
    · exact hsub a.property
  have heq : aeval (f y) (P.map θ) = 0 := by
    rw [aeval_def, eval₂_map]
    change P.eval₂ ((inlHom K K).comp θ) (f y) = 0
    rw [← ht]
    exact (hom_eval₂ P (algebraMap A L) f.toRingHom y).symm.trans
      (show f (aeval y (minpoly A y)) = 0 by rw [minpoly.aeval, map_zero])
  obtain ⟨hval,hder⟩ := jet_eval (P.map θ) (f y)
  rw [heq] at hval hder
  have hz : (P.map θ).eval (f y).fst = 0 := hval.symm
  have hs := (minpoly.irreducible hy.isIntegral).separable
  have hs' : (P.map θ).Separable := hs.map
  have hne := hs'.eval₂_derivative_ne_zero (RingHom.id K) hz
  change (P.map θ).derivative.eval (f y).fst ≠ 0 at hne
  exact (mul_eq_zero.mp hder.symm).resolve_left hne
def wall (P : K[X][X]) : K[X] := P.resultant P.derivative
theorem wall_natDegree_le (P : K[X][X]) (d : ℕ) (hP : P.natDegree ≤ d)
    (hc : ∀ j, (P.coeff j).natDegree ≤ d) : (wall P).natDegree ≤ 2*d*d := by
  classical
  have hd (j : ℕ) : (P.derivative.coeff j).natDegree ≤ d := by
    rw [coeff_derivative]
    have hz : ((j : K[X])+1).natDegree = 0 := by rw [← Nat.cast_succ, natDegree_natCast]
    exact natDegree_mul_le.trans (by rw [hz,Nat.add_zero]; exact hc _)
  let m := P.natDegree
  let n := P.derivative.natDegree
  let M := P.sylvester P.derivative m n
  have he (i j : Fin (m+n)) : (M i j).natDegree ≤ d := by
    induction j using Fin.addCases <;> simp only [M, sylvester, Matrix.of_apply, Fin.addCases_left,
      Fin.addCases_right] <;> split_ifs
    all_goals first | exact hd _ | exact hc _ | simp
  change M.det.natDegree ≤ _
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun g _ => ?_
  apply (natDegree_smul_le _ _).trans
  refine (natDegree_prod_le _ _).trans ?_
  calc _ ≤ ∑ _i : Fin (m+n), d := Finset.sum_le_sum fun i _ => he (g i) i
       _ = (m+n)*d := by simp
       _ ≤ _ := by
         have hn : n ≤ m := (natDegree_derivative_le P).trans (Nat.sub_le _ _)
         exact Nat.mul_le_mul_right _ (by dsimp [m] at *; omega)
theorem wall_eq_zero_of_lift {P : K[X][X]} (hpos : P.natDegree ≠ 0) (b : K) {c : K[ε]}
    (hv : c.snd ≠ 0) (h : aeval c (P.map (evalRingHom b)) = 0) :
    (wall P).eval b = 0 := by
  obtain ⟨p,q,_,_,heq⟩ := exists_mul_add_mul_eq_C_resultant P P.derivative le_rfl le_rfl (Or.inl hpos)
  obtain ⟨hc,hd⟩ := jet_eval (P.map (evalRingHom b)) c
  rw [h] at hc hd
  have h₁ : (P.map (evalRingHom b)).eval c.fst = 0 := hc.symm
  have h₂ : (P.derivative.map (evalRingHom b)).eval c.fst = 0 := by
    rw [← derivative_map]; exact (mul_eq_zero.mp hd.symm).resolve_right hv
  have H := congrArg (fun H : K[X][X] => (H.map (evalRingHom b)).eval c.fst) heq
  simpa [Polynomial.map_mul,Polynomial.map_add, h₁,h₂,wall] using H.symm
theorem card_le_wall_of_fold {V W ι : Type*} [Field V] [Field W] [Algebra k V] [Algebra k W]
    [CharZero k] [Fintype ι]
    (f : V →ₐ[k] K[ε]) (g : W →ₐ[k] K[ε]) (b : ι → V) (c : ι → W) (j : ι)
    (inj : Function.Injective b)
    (hb : ∀ i, IsAlgebraic k⟮b j⟯ (b i)) (hc : ∀ i, IsAlgebraic k⟮c i⟯ (c j))
    (hb' : (f (b j)).snd = 0) (hc' : (g (c j)).snd ≠ 0)
    (P : K[X][X]) (hpos : P.natDegree ≠ 0) (hn : wall P ≠ 0)
    (h : ∀ i, P.eval₂ (Polynomial.eval₂RingHom (inlHom K K) (f (b i))) (g (c i)) = 0) :
    Fintype.card ι ≤ (wall P).natDegree := by
  classical
  let τ (i : ι) : K := (f (b i)).fst
  have hinj : Function.Injective τ := (value f).injective.comp inj
  have hz (i : ι) : (wall P).eval (τ i) = 0 := by
    have hbi := snd_zero_of_alg f hb' (hb i)
    have hci : (g (c i)).snd ≠ 0 := fun h0 => hc' (snd_zero_of_alg g h0 (hc i))
    apply wall_eq_zero_of_lift hpos _ hci
    have he : f (b i) = (inlHom K K) (τ i) := TrivSqZeroExt.ext rfl hbi
    have HH := h i
    rw [he] at HH
    have heval : Polynomial.eval₂RingHom (inlHom K K) ((inlHom K K) (τ i)) =
        (inlHom K K).comp (evalRingHom (τ i)) := RingHom.ext fun p => eval₂_at_apply (p := p) _ _
    rw [heval] at HH
    rw [aeval_def, eval₂_map]; exact HH
  let e : ι ↪ (wall P).roots.toFinset := ⟨fun i => ⟨τ i, by
    simpa [Polynomial.mem_roots hn,Polynomial.IsRoot] using hz i⟩,
    fun _ _ eq => hinj (congrArg Subtype.val eq)⟩
  calc
    _ ≤ Fintype.card (wall P).roots.toFinset := Fintype.card_le_of_embedding e
    _ = _ := Fintype.card_coe _
    _ ≤ _ := (wall P).roots.toFinset_card_le.trans (Polynomial.card_roots' _)
end Erdos104.PacketFold
