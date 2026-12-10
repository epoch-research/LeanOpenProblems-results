import Submission.Lower.Incidence
import Submission.Lower.Random
import Submission.Lower.Asymp

/-!
# A lower bound for single rooted graph powers

For a pattern with `a` unrooted vertices, `b ≥ a` edges and an independent root set,
a sufficiently high clean power has extremal number at least of order `n^(2-a/b)`.
The proof uses generic finite-field polynomial evaluations. The uniform bound on the
multiplicity of a generic evaluation follows from algebraic dependence of rational functions;
no estimate for the number of points of a positive-dimensional variety is required.
-/

namespace Erdos571.Lower

open SimpleGraph MvPolynomial Filter
open scoped Asymptotics Classical

private noncomputable def evalLinear {r a b : ℕ} {K : Type*} [Field K]
    (e : Vec b K × Vec b K) : (CoeffIndex r a b → K) →ₗ[K] (Fin a → K) :=
  (Matrix.of (fun i w => eqRow (edgeLabel e.1 e.2) i w)).mulVecLin

private theorem evalLinear_apply {r a b : ℕ} {K : Type*} [Field K] (e : Vec b K × Vec b K)
    (p : CoeffIndex r a b → K) : evalLinear e p = eqValue p (edgeLabel e.1 e.2) := rfl

private theorem evalLinear_surjective {r a b : ℕ} {K : Type*} [Field K]
    (e : Vec b K × Vec b K) : Function.Surjective (evalLinear (r:=r) (a:=a) e) := by
  intro y
  let v (_ : Unit) := edgeLabel e.1 e.2
  have hv : Function.Injective v := fun i j _ => Subsingleton.elim i j
  obtain ⟨p, hp⟩ := eqValue_surjective (r:=r) (a:=a) v hv (by simp) (fun ti => y ti.2)
  exact ⟨p, funext fun i => congrFun hp ((), i)⟩

private theorem evalLinear_pair_surjective {r a b : ℕ} {K : Type*} [Field K] (hb : 0 < b)
    (e f : Vec b K × Vec b K) (h : e ≠ f) :
    Function.Surjective ((evalLinear (r:=r) (a:=a) e).prod (evalLinear f)) := by
  intro y
  let v : Bool → VarIndex b → K := fun c => if c then edgeLabel f.1 f.2 else edgeLabel e.1 e.2
  have hv : Function.Injective v := by
    intro x y heq
    cases x <;> cases y <;> simp [v] at heq ⊢
    · exact h (edgeLabel_injective heq)
    · exact h (edgeLabel_injective heq.symm)
  have hm : 0 < b * sampleCount r b := Nat.mul_pos hb (Nat.zero_lt_succ _)
  obtain ⟨p, hp⟩ := eqValue_surjective (r:=r) (a:=a) v hv (by simp; omega)
    (fun ti => if ti.1 then y.2 ti.2 else y.1 ti.2)
  exact ⟨p, Prod.ext (funext fun i => congrFun hp (false, i)) (funext fun i => congrFun hp (true, i))⟩

private theorem power_bound_field {r a b t : ℕ} {K : Type} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (P : Pattern r a b) (hb : 0 < b) (hab : a ≤ b) (B : MvPolynomial (CoeffIndex r a b) (ZMod 2))
    (hB : B ≠ 0) (hgen : ∀ p : CoeffIndex r a b → K, aeval p B ≠ 0 →
      (P.power t).Free (bipGraph (incidencePred p)))
    (hK : 2 * B.totalDegree ≤ Fintype.card K) (hbig : 8 < Fintype.card K) :
    (Fintype.card K) ^ (2*b-a) ≤ 2 * extremalNumber (2*(Fintype.card K)^b) (P.power t) := by
  classical
  let q := Fintype.card K
  have hq : 8 < q := hbig
  have qpos : 0 < q := by omega
  have hs : 8 * Fintype.card (Fin a → K) < Fintype.card (Vec b K × Vec b K) := by
    simp [Vec, ← pow_add, ← (show a + (2 * b - a) = b+b by omega)]
    change 8 * q ^ a < q ^ (a + (2*b-a))
    rw [pow_add, Nat.mul_comm 8]
    apply (Nat.mul_lt_mul_left (pow_pos qpos a)).2
    exact hq.trans_le (le_self_pow₀ (by omega) (by omega))
  obtain ⟨p, hp, hed⟩ := exists_good_many B hB hK evalLinear evalLinear_surjective
    (evalLinear_pair_surjective hb) hs
  have hc := card_edgeFinset_le_extremalNumber (hgen p hp)
  rw [bipGraph_card_edgeFinset] at hc
  have hc' : ((Finset.univ : Finset (Vec b K × Vec b K)).filter
      (fun e => incidencePred p e.1 e.2)).card ≤ extremalNumber (2 * q^b) (P.power t) := by
    simpa [Vec, q] using hc
  have e : q^(2*b) ≤ 2 * q^a * extremalNumber (2*q^b) (P.power t) := by
    apply le_trans _ (Nat.mul_le_mul_left (2 * q^a) hc')
    have ht : (2*b) = b+b := by omega
    simp [Vec, q, evalLinear_apply, incidencePred, ht, pow_add] at hed ⊢
    convert! hed
  apply Nat.le_of_mul_le_mul_left (c:=q^a) _ (pow_pos qpos a)
  calc
    q^a * q^(2*b-a) = q^(2*b) := by rw [← pow_add]; congr 1; omega
    _ ≤ 2 * q^a * _ := e
    _ = _ := by ring

/-- `Ω(n^(2-a/b))` lower bound for a sufficiently high single rooted power.
There is no need to assume the pattern is balanced. -/
theorem Pattern.exists_power_lower {r a b : ℕ} (P : Pattern r a b) (ha : 0 < a) (hab : a ≤ b) :
    ∃ t : ℕ, 0 < t ∧
      (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ) / b)) =O[atTop]
        fun n : ℕ => (extremalNumber n (P.power t) : ℝ) := by
  obtain ⟨t, B, ht, hB, hgen⟩ := exists_generic_exclusion P ha
  refine ⟨t, ht, asymp_power_lower (ha.trans_le hab) hab _ ?_⟩
  filter_upwards [eventually_ge_atTop (9 + 2*B.totalDegree)] with s hs
  let K := GaloisField 2 s
  let : Fintype K := Fintype.ofFinite _
  have hcard : Fintype.card K = 2^s :=
    (Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 s (by omega : s ≠ 0)))
  have hq := Nat.lt_two_pow_self (n:=s)
  have h := power_bound_field (K:=K) P (ha.trans_le hab) hab B hB hgen (by omega) (by omega)
  rwa [hcard, ← pow_mul] at h

end Erdos571.Lower
