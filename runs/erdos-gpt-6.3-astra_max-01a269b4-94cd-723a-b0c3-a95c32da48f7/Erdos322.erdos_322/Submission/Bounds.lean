import Submission.Spec

/-!
# Lower bounds towards Erdős Problem 322

These results use `representationCount` from `Submission.Spec`, not either admitted theorem.

* `Erdos322.cubic_case` proves the asserted growth for `k = 3` by Mahler's identity.
* `Erdos322.Local.lower_interval` gives a quantitative lower bound for all `k ≥ 3`.
  It first counts primitive solutions modulo large primes by additive characters, then
  lifts through prime powers. Including solutions divisible by the prime gives a factor
  of at least four over the mean at each prime. Chinese remaindering and pigeonholing
  convert this into a lower bound for some positive integer level.
* `Erdos322.Local.lower` gives infinitely many levels with more than `n ^ (c / log (log n))`
  representations. This exponent tends to zero, in contrast to the fixed exponent in 322.
* `Erdos322.Quartic.quartic_lower` gives an explicit sequence of levels at `k = 4`,
  using a multiplicative binary norm and with the last summand fixed at `1`.
-/

/- A constructive proof of the cubic case of Erdős problem 322. -/
namespace Erdos322

private theorem mahler {u v : ℕ} (h : 3*u < v) :
    (9*u^4)^3 + (3*u*(v^3-3*u^3))^3 + (v*(v^3-9*u^3))^3 = v^12 ∧ 9*u^3 < v^3 := by
  have hv : 9*u^3 < v^3 := by
    have h' : (3*u)^3 < v^3 := Nat.pow_lt_pow_left h (by decide)
    rw [mul_pow] at h'
    norm_num at h'
    omega
  refine ⟨?_, hv⟩
  apply (Nat.cast_injective (R := ℤ))
  push_cast [Nat.cast_sub (by omega : 3*u^3 ≤ v^3), Nat.cast_sub hv.le]
  ring

private def cubicTuple (m : ℕ) (i : Fin (2*m)) : Fin 3 → ℕ :=
  let u := i.val+1
  let v := m^2
  ![9*u^4,3*u*(v^3-3*u^3),v*(v^3-9*u^3)]

theorem cubic_lower (m : ℕ) (hm : 7 ≤ m) : 2*m ≤ representationCount 3 (m^24) := by
  have ha (i : Fin (2*m)) : (∀ j, 0 < cubicTuple m i j) ∧
      ∑ j, (cubicTuple m i j)^3 = m^24 := by
    have h : 3*(i.val+1) < m^2 := by nlinarith [i.isLt]
    obtain ⟨he, hv⟩ := mahler h
    have h' : 3*(i.val+1)^3 < (m^2)^3 := by omega
    constructor
    · intro j
      fin_cases j <;> simp only [cubicTuple, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk]
      · positivity
      · exact Nat.mul_pos (by positivity) (Nat.sub_pos_of_lt h')
      · exact Nat.mul_pos (by positivity) (Nat.sub_pos_of_lt hv)
    · rw [Fin.sum_univ_three]
      change (9*(i.val+1)^4)^3 + (3*(i.val+1)*((m^2)^3-3*(i.val+1)^3))^3 +
        ((m^2)*((m^2)^3-9*(i.val+1)^3))^3 = m^24
      rw [he, ← pow_mul]
  have hb (i : Fin (2*m)) (j : Fin 3) : cubicTuple m i j < m^24 + 1 := by
    apply Nat.lt_succ_of_le
    calc
      _ ≤ (cubicTuple m i j)^3 := Nat.le_self_pow (by decide) _
      _ ≤ ∑ l, (cubicTuple m i l)^3 := Finset.single_le_sum (f := fun l => (cubicTuple m i l)^3)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ = _ := (ha i).2
  let e : Fin (2*m) → Fin 3 → Fin (m^24+1) := fun i j => ⟨cubicTuple m i j,hb i j⟩
  unfold representationCount
  have hc : (Finset.univ : Finset (Fin (2*m))).card = 2*m := by simp
  refine hc ▸ ?_
  apply Finset.card_le_card_of_injOn e
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha i⟩
  · intro i _ j _ h
    have hh : 9*(i.val+1)^4 = 9*(j.val+1)^4 := congrArg Fin.val (congrFun h 0)
    rcases lt_trichotomy i.val j.val with hij|hij|hij
    · have := Nat.pow_lt_pow_left (Nat.add_lt_add_right hij 1) (by decide : 4 ≠ 0)
      omega
    · exact Fin.ext hij
    · have := Nat.pow_lt_pow_left (Nat.add_lt_add_right hij 1) (by decide : 4 ≠ 0)
      omega

theorem cubic_case : ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < representationCount 3 n}.Infinite := by
  refine ⟨((24 : ℕ) : ℝ)⁻¹, by norm_num, Set.infinite_of_forall_exists_gt ?_⟩
  intro a
  let m := a+7
  have hm : 7 ≤ m := by unfold m; omega
  refine ⟨m^24, ?_, lt_of_lt_of_le (by unfold m; omega : a < m)
    (Nat.le_self_pow (by decide) _)⟩
  rw [Set.mem_ofPred_eq, Nat.cast_pow, Real.pow_rpow_inv_natCast (Nat.cast_nonneg m) (by decide)]
  exact Nat.cast_lt.mpr (lt_of_lt_of_le (by omega : m < 2*m) (cubic_lower m hm))

end Erdos322

/- Prime-modulus estimates for the representation function -/
namespace Erdos322.Local
open Finset

variable {k p : ℕ} [Fact p.Prime]

private noncomputable def S (k : ℕ) (a : ZMod p) : ℂ :=
  ∑ x : ZMod p, ZMod.stdAddChar (a*x^k)

private theorem ortho (b : ZMod p) :
    ∑ a, ZMod.stdAddChar (a*b) = if b = 0 then (p:ℂ) else 0 := by
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  split <;> simp

private theorem fibers (hk : 0 < k) (b : ZMod p) :
    #{x : ZMod p | x^k = b} ≤ k := by
  have hc : (univ.filter (fun x : ZMod p => x^k = b)) =
      Polynomial.nthRootsFinset k b := by
    ext; simp [Polynomial.mem_nthRootsFinset hk]
  rw [hc, Polynomial.nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots k b)

private theorem parseval (hk : 0 < k) :
    ∑ a : ZMod p, ‖S k a‖^2 ≤ (p:ℝ)^2*k := by
  have h (a : ZMod p) : ((‖S k a‖^2:ℝ):ℂ) =
      ∑ x : ZMod p, ∑ y : ZMod p, ZMod.stdAddChar (a*(x^k-y^k)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, S, map_sum,
      Finset.sum_mul]
    simp_rw [Finset.mul_sum,mul_sub, sub_eq_add_neg,
      AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  have heq : (∑ a : ZMod p, ‖S k a‖^2) =
      ∑ x : ZMod p, (p:ℝ)*(#{y : ZMod p | y^k=x^k} : ℝ) := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [← Complex.ofReal_pow, h]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    simp_rw [ortho,sub_eq_zero,eq_comm (a := x^k)]
    rw [← sum_boole, mul_sum]
    simp
  rw [heq]
  calc
    _ ≤ ∑ _ : ZMod p, (p:ℝ)*k :=
      sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (fibers hk _)) (Nat.cast_nonneg _)
    _ = _ := by simp [ZMod.card]; ring

private theorem pointwise (hk : 0 < k) {a : ZMod p} (ha : a ≠ 0) :
    ‖S k a‖^2 ≤ 2*(p:ℝ)*k^2 := by
  let f (b : ZMod p) := ‖S k (a*b)‖^2
  have hinv (t : ZMod p) (ht : t ≠ 0) : f (t^k) = ‖S k a‖^2 := by
    have hS : S k a = S k (a*t^k) := by
      exact Fintype.sum_equiv (Equiv.mulLeft₀ t ht).symm _ _ (by
        intro x
        change ZMod.stdAddChar (a*x^k) =
          ZMod.stdAddChar (a*t^k*(t⁻¹*x)^k)
        rw [mul_pow,inv_pow,← mul_assoc, mul_assoc a, mul_inv_cancel₀ (pow_ne_zero _ ht),mul_one])
    exact congrArg (fun z : ℂ => ‖z‖^2) hS.symm
  have hle : ((p:ℝ)-1)*‖S k a‖^2 ≤ (k:ℝ)*((p:ℝ)^2*k) := by
    calc
      _ = ∑ t ∈ univ.erase (0:ZMod p), f (t^k) := by
        rw [sum_congr rfl (fun t ht => hinv t (mem_erase.mp ht).1)]
        have hp := (Fact.out : p.Prime).pos
        simp [card_erase_of_mem, ZMod.card, Nat.cast_sub hp]
      _ ≤ ∑ t : ZMod p, f (t^k) :=
        sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun _ _ _ => sq_nonneg _)
      _ = ∑ b : ZMod p, (#{t : ZMod p | t^k=b}:ℝ)*f b := by
        rw [← sum_fiberwise univ (fun t : ZMod p => t^k) (fun t => f (t^k))]
        refine sum_congr rfl fun b _ => ?_
        rw [sum_congr rfl (fun t ht => congrArg f (mem_filter.mp ht).2)]
        simp
      _ ≤ ∑ b : ZMod p, (k:ℝ)*f b :=
        sum_le_sum fun b _ => mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (fibers hk b)) (sq_nonneg _)
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have h : ∑ b : ZMod p, f b = ∑ b : ZMod p, ‖S k b‖^2 :=
          Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ (fun _ => rfl)
        exact h.le.trans (parseval hk)
  have hp : 2 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  apply le_of_mul_le_mul_left _ (by linarith : 0 < (p:ℝ))
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg ‖S k a‖)]

private theorem small_S (hk : 0 < k) (hp : 32*k^4 ≤ p) {a : ZMod p} (ha : a ≠ 0) :
    4*(k:ℝ)*‖S k a‖ ≤ (p:ℝ) := by
  have h : 32*(k:ℝ)^4 ≤ p := by exact_mod_cast hp
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  calc
    _ = (4*(k:ℝ))^2*‖S k a‖^2 := mul_pow ..
    _ ≤ (4*(k:ℝ))^2 * (2*p*k^2) :=
      mul_le_mul_of_nonneg_left (pointwise hk ha) (sq_nonneg _)
    _ = 32*(k:ℝ)^4*p := by ring
    _ ≤ _ := by rw [sq (p:ℝ)]; exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

private theorem power_error (hk : 3 ≤ k) (hp : 32*k^4 ≤ p) :
    4 * ‖∑ a ∈ univ.erase (0:ZMod p), (S k a)^k‖ ≤ (p:ℝ)^k := by
  have hk' : 0 < k := by omega
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk'
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<k)
  calc
    _ ≤ ∑ a ∈ univ.erase (0:ZMod p), (k:ℝ)*4 * ‖S k a^k‖ := by
      rw [← mul_sum, mul_assoc]
      gcongr; exact norm_sum_le ..
    _ ≤ ∑ a ∈ univ.erase (0:ZMod p), (p:ℝ)^(k-2)*‖S k a‖^2 := by
      refine sum_le_sum fun a ha => ?_
      have hs := small_S hk' hp (mem_erase.mp ha).1
      have hsp : ‖S k a‖ ≤ (p:ℝ) := by nlinarith [norm_nonneg (S k a)]
      rw [norm_pow]
      calc
        _ = (4*(k:ℝ)*‖S k a‖) * ‖S k a‖^(k-3) * ‖S k a‖^2 := by
          conv => lhs; arg 2; arg 2; rw [show k = 1+(k-3)+2 by omega]
          rw [pow_add,pow_add,pow_one]; ring
        _ ≤ (p:ℝ) * (p:ℝ)^(k-3) * ‖S k a‖^2 := by gcongr
        _ = _ := by rw [← pow_succ',show k-3+1=k-2 by omega]
    _ ≤ ∑ a : ZMod p, (p:ℝ)^(k-2)*‖S k a‖^2 :=
      sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun _ _ _ => by positivity)
    _ ≤ (p:ℝ)^(k-2) * ((p:ℝ)^2*k) := by
      rw [← mul_sum]; gcongr; exact parseval hk'
    _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ k),mul_comm]

private theorem chi_sum (x : Fin k → ZMod p) (u : Finset (Fin k)) :
    ∏ i ∈ u, ZMod.stdAddChar (x i) = ZMod.stdAddChar (∑ i ∈ u, x i) := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [prod_insert ha, sum_insert ha, AddChar.map_add_eq_mul, ih]

private def zRoots (k p : ℕ) [Fact p.Prime] :=
  (univ : Finset (Fin k → ZMod p)).filter (fun a => ∑ i, a i^k = 0)

private theorem count_eq (k : ℕ) :
    (p:ℂ)*(zRoots k p).card = ∑ a : ZMod p, S k a^k := by
  unfold S zRoots
  simp_rw [Fintype.sum_pow]
  rw [sum_comm, ← Finset.sum_boole, Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have h (a : ZMod p) : ∏ i, ZMod.stdAddChar (a*v i^k) =
      ZMod.stdAddChar (a*∑ i, v i^k) := by
    rw [chi_sum (fun i => a*v i^k), Finset.mul_sum]
  simp_rw [h, ortho]
  simp

private theorem count_large (hk : 3 ≤ k) (hp : 32*k^4 ≤ p) :
    3 * p^(k-1) ≤ 4 * (zRoots k p).card := by
  have he : (p:ℂ)*(zRoots k p).card = (p:ℂ)^k +
      ∑ a ∈ univ.erase (0:ZMod p), (S k a)^k := by
    rw [count_eq, ← add_sum_erase _ _ (mem_univ (0:ZMod p))]
    simp [S,ZMod.card]
  have hl := norm_add_le ((p:ℂ)*(zRoots k p).card)
    (-(∑ a ∈ univ.erase (0:ZMod p), (S k a)^k))
  rw [show ((p:ℂ)*(zRoots k p).card) + (-(∑ a ∈ univ.erase (0:ZMod p), (S k a)^k))
    = (p:ℂ)^k by rw [he]; ring] at hl
  rw [norm_mul,norm_pow,norm_neg,Complex.norm_natCast,Complex.norm_natCast] at hl
  have hh : (3:ℝ) * (p:ℝ)^k ≤ 4*((p:ℝ)*(zRoots k p).card) := by
    linarith [power_error hk hp]
  have ht : 3 * p^k ≤ 4*(p*(zRoots k p).card) := by exact_mod_cast hh
  apply le_of_mul_le_mul_left _ (Fact.out : p.Prime).pos
  rwa [mul_left_comm p 3, ←pow_succ', Nat.sub_add_cancel (by omega : 1≤k), mul_left_comm p 4]

end Erdos322.Local

/- Counting integral solution classes under lifting -/
namespace Erdos322.Local
open Finset

def roots (k q : ℕ) := (univ : Finset (Fin k → Fin q)).filter
  (fun x => q ∣ ∑ i, (x i).val^k)

def primitive (k p q : ℕ) := (roots k q).filter
  (fun x => ∃ i, ¬ p ∣ (x i).val)

variable {k p q : ℕ}

private theorem linearize (x t : ℕ) (h : p ∣ q) (k : ℕ) :
    (x+q*t)^k ≡ x^k + q * (k*x^(k-1)*t) [MOD q*p] := by
  induction k with
  | zero => simp; rfl
  | succ k ih =>
    rcases k with _|k
    · simp; rfl
    rw [pow_succ (x+q*t)]
    apply (ih.mul_right (x+q*t)).trans
    simp only [Nat.add_sub_cancel]
    have hd : q*p ∣ q^2*((k+1)*x^k*t^2) := by
      rw [sq]
      exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left _ h) _
    apply Nat.ModEq.trans _ ((Nat.ModEq.refl (x^(k+1+1) + q*((k+1+1)*x^(k+1)*t))).add
      (Nat.modEq_zero_iff_dvd.mpr hd) |>.trans (by simp; rfl))
    change _ % _ = _ % _; congr 1
    ring

private theorem expand (x : Fin k → Fin q) (t : Fin k → Fin p) (h : p ∣ q) :
    (∑ i, ((x i).val + q*(t i).val)^k) ≡
    (∑ i, (x i).val^k) + q * ∑ i, k*(x i).val^(k-1)*(t i).val [MOD q*p] := by
  rw [Finset.mul_sum,← sum_add_distrib]
  exact Nat.ModEq.sum fun i _ => linearize _ _ h _

private def make {q p : ℕ} (x : Fin q) (t : Fin p) : Fin (q*p) :=
  ⟨x.val+q*t.val, by
    calc
      _ < q*(t.val+1) := by rw [mul_add, mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul_left q t.isLt⟩

private theorem mod_make {x : Fin q} {t : Fin p} :
    (make x t).val ≡ x.val [MOD q] := by
  exact (Nat.ModEq.refl _).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))

private theorem make_inj {x y : Fin q} {s t : Fin p} (h : make x s = make y t) :
    x = y ∧ s = t := by
  have he : x.val ≡ y.val [MOD q] :=
    (@mod_make p q x s).symm.trans (by rw [h]; exact mod_make)
  have hxy := Fin.ext (he.eq_of_lt_of_lt x.isLt y.isLt)
  subst y
  exact ⟨rfl, Fin.ext (Nat.eq_of_mul_eq_mul_left (by have := x.isLt; omega : 0 < q)
    (Nat.add_left_cancel (congrArg Fin.val h)))⟩

private theorem fill_digit [Fact p.Prime] (a : ℕ) (A : Fin k → ℕ) (i : Fin k)
    (ha : ¬p ∣ A i) (t : Fin k → Fin p) :
    ∃ u : Fin k → Fin p, (∀ j, j ≠ i → u j = t j) ∧
      p ∣ a + ∑ j, A j * (u j).val := by
  let z := fun j => (A j : ZMod p) * ((t j).val : ZMod p)
  let c : ZMod p := -((a:ZMod p)+∑ j ∈ univ.erase i, z j)
  let r : ZMod p := c / (A i : ZMod p)
  let u : Fin k → Fin p := Function.update t i ⟨r.val,r.val_lt⟩
  refine ⟨u, fun j hj => Function.update_of_ne hj .., ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [← Finset.add_sum_erase _ _ (mem_univ i)]
  have hs : (∑ j ∈ univ.erase i, (A j : ZMod p)*((u j).val : ZMod p)) =
      ∑ j ∈ univ.erase i, z j := by
    refine sum_congr rfl fun j hj => ?_
    simp only [u,Function.update_of_ne (mem_erase.mp hj).1,z]
  rw [hs]
  have hn : (A i : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff ..).mp ha
  simp only [u,Function.update_self,ZMod.natCast_zmod_val,r, mul_div_cancel₀ _ hn]
  unfold c; ring

private theorem lift [Fact p.Prime] (hk : 0 < k) (hk' : k < p) (h : p ∣ q) :
    (primitive k p q).card * p^(k-1) ≤ (primitive k p (q*p)).card := by
  have hex (x : ↥(primitive k p q)) (t : Fin k → Fin p) :
      ∃ z : ↥(primitive k p (q*p)) × Fin p,
        ∀ j, ∃ v, z.1.val j = make (x.val j) v ∧
          t j = (if j = (mem_filter.mp x.property).2.choose then z.2 else v) := by
    let i := (mem_filter.mp x.property).2.choose
    have hi : ¬ p ∣ (x.val i).val := (mem_filter.mp x.property).2.choose_spec
    obtain ⟨a,ha⟩ := (mem_filter.mp (mem_filter.mp x.property).1).2
    let A := fun j => k*(x.val j).val^(k-1)
    have hA : ¬ p ∣ A i := by
      intro hd
      have hp := (Fact.out : p.Prime)
      rcases hp.dvd_mul.mp hd with h1|h2
      · exact hk'.not_ge (Nat.le_of_dvd hk h1)
      · exact hi (hp.dvd_of_dvd_pow h2)
    obtain ⟨u,hu,hd⟩ := fill_digit a A i hA t
    have hz : (fun j => make (x.val j) (u j)) ∈ primitive k p (q*p) := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩, i, ?_⟩
      · apply Nat.modEq_zero_iff_dvd.mp
        apply (expand x.val u h).trans
        rw [ha,← mul_add]
        exact Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul_left q hd)
      · exact mt ((@mod_make p q (x.val i) (u i)).dvd_iff h).mp hi
    refine ⟨(⟨_,hz⟩,t i),fun j => ⟨u j,rfl,?_⟩⟩
    change t j = if j = i then t i else u j
    split <;> rename_i hj
    · rw [hj]
    · exact (hu j hj).symm
  choose z hz using hex
  let f : ↥(primitive k p q) × (Fin k → Fin p) → ↥(primitive k p (q*p)) × Fin p :=
    fun w => z w.1 w.2
  have hf : Function.Injective f := by
    rintro ⟨x,t⟩ ⟨y,s⟩ (he : z x t = z y s)
    have hxy : x = y := by
      apply Subtype.ext; funext j
      obtain ⟨v,hv,_⟩ := hz x t j
      obtain ⟨w,hw,_⟩ := hz y s j
      rw [he,hw] at hv
      exact (make_inj hv.symm).1
    subst y
    congr 1
    funext j
    obtain ⟨v,hv,h1⟩ := hz x t j
    obtain ⟨w,hw,h2⟩ := hz x s j
    rw [he,hw] at hv
    rw [h1,h2,he,(make_inj hv).2]
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at hc
  apply le_of_mul_le_mul_right _ (Fact.out : p.Prime).pos
  rwa [mul_assoc,←pow_succ,Nat.sub_add_cancel hk]

private theorem prim_power [Fact p.Prime] (hk : 0 < k) (hk' : k < p)
    (h : p^(k-1) ≤ 2*(primitive k p p).card) (e : ℕ) :
    (p^(e+1))^(k-1) ≤ 2*(primitive k p (p^(e+1))).card := by
  induction e with
  | zero => rw [zero_add, pow_one]; exact h
  | succ e ih =>
    have hx := lift hk hk' (dvd_pow_self p (Nat.succ_ne_zero e))
    rw [pow_succ p (e+1), mul_pow]
    exact (Nat.mul_le_mul_right _ ih).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hx)

private theorem singular (hk : 0 < k) (hp : 0 < p) :
    (primitive k p (q*p^k)).card + (roots k q).card * (p^k)^(k-1) ≤
      (roots k (q*p^k)).card := by
  let T := (roots k (q*p^k)).filter (fun x => ¬∃ i, ¬p ∣ (x i).val)
  let V := (Fin k → Fin (p^(k-1)))
  let r := p^(k-1)
  have hr : p*r = p^k := by unfold r; rw [←pow_succ', Nat.sub_add_cancel hk]
  let w (x : Fin k → Fin q) (t : V) (i : Fin k) : Fin (q*p^k) :=
    ⟨p*(make (x i) (t i)).val,by
      calc
        _ < p*(q*r) := Nat.mul_lt_mul_of_pos_left (make (x i) (t i)).isLt hp
        _ = q*p^k := by rw [mul_left_comm,hr]⟩
  have hm (x : ↥(roots k q)) (t : V) : w x.val t ∈ T := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · change q*p^k ∣ ∑ i, (p*(make (x.val i) (t i)).val)^k
      simp only [mul_pow,← Finset.mul_sum]
      rw [mul_comm q]
      apply Nat.mul_dvd_mul_left
      have he : (∑ i, (make (x.val i) (t i)).val^k) ≡ ∑ i, (x.val i).val^k [MOD q] :=
        Nat.ModEq.sum fun _ _ => Nat.ModEq.pow k mod_make
      exact (he.dvd_iff (dvd_refl _)).mpr (mem_filter.mp x.property).2
    · exact fun ⟨i, hi⟩ => hi (dvd_mul_right p _)
  let g : ↥(roots k q) × V → ↥T := fun z => ⟨_, hm z.1 z.2⟩
  have hg : Function.Injective g := by
    rintro ⟨x,t⟩ ⟨y,s⟩ he
    have hh (i : Fin k) : x.val i = y.val i ∧ t i = s i := by
      have : p*(make (x.val i) (t i)).val = p*(make (y.val i) (s i)).val :=
        congrArg (fun z : ↥T => (z.val i).val) he
      exact make_inj (Fin.ext (Nat.eq_of_mul_eq_mul_left hp this))
    exact Prod.ext (Subtype.ext (funext fun i => (hh i).1)) (funext fun i => (hh i).2)
  have hc := Fintype.card_le_of_injective g hg
  dsimp only [V] at hc
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_fin,Fintype.card_fin, ←pow_mul, mul_comm (k-1), pow_mul] at hc
  exact (Nat.add_le_add_left hc _).trans_eq (card_filter_add_card_filter_not _)

private theorem local_power [Fact p.Prime] (hk : 0 < k) (hk' : k < p)
    (h : p^(k-1) ≤ 2*(primitive k p p).card) (m : ℕ) :
    (m+1) * (p^(k*m+1))^(k-1) ≤ 2*(roots k (p^(k*m+1))).card := by
  induction m with
  | zero =>
    rw [mul_zero,zero_add,pow_one,one_mul]
    exact h.trans (Nat.mul_le_mul_left _ (card_filter_le ..))
  | succ m ih =>
    have hp := prim_power hk hk' h (k*(m+1))
    rw [show k*(m+1)+1 = k*m+1+k by ring, pow_add _ (k*m+1) k] at hp ⊢
    rw [add_mul, one_mul, add_comm, mul_pow _ _ (k-1), ←mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_left _ (singular hk (Fact.out : p.Prime).pos))
    rw [mul_add, ←mul_assoc 2 _ ((p^k)^(k-1))]
    apply Nat.add_le_add
    · rwa [mul_pow] at hp
    · exact Nat.mul_le_mul_right _ ih

private theorem crt {r : ℕ} (hq : q ≠ 0) (hr : r ≠ 0) (hc : q.Coprime r) :
    (roots k q).card * (roots k r).card ≤ (roots k (q*r)).card := by
  let z (x : Fin k → Fin q) (y : Fin k → Fin r) (i : Fin k) : Fin (q*r) :=
    ⟨(Nat.chineseRemainder hc (x i) (y i)).val, Nat.chineseRemainder_lt_mul hc _ _ hq hr⟩
  have hl (x : Fin k → Fin q) (y : Fin k → Fin r) (i : Fin k) :
      (z x y i).val ≡ (x i).val [MOD q] := (Nat.chineseRemainder hc _ _).property.1
  have hu (x : Fin k → Fin q) (y : Fin k → Fin r) (i : Fin k) :
      (z x y i).val ≡ (y i).val [MOD r] := (Nat.chineseRemainder hc _ _).property.2
  have hz (x : ↥(roots k q)) (y : ↥(roots k r)) : z x.val y.val ∈ roots k (q*r) := by
    refine mem_filter.mpr ⟨mem_univ _, hc.mul_dvd_of_dvd_of_dvd ?_ ?_⟩
    · have h := Nat.ModEq.sum (s := univ) (fun i _ => (hl x.val y.val i).pow k)
      exact (h.dvd_iff (dvd_refl _)).mpr (mem_filter.mp x.property).2
    · have h := Nat.ModEq.sum (s := univ) (fun i _ => (hu x.val y.val i).pow k)
      exact (h.dvd_iff (dvd_refl _)).mpr (mem_filter.mp y.property).2
  let f : ↥(roots k q) × ↥(roots k r) → ↥(roots k (q*r)) := fun w => ⟨_,hz w.1 w.2⟩
  have hf : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨u,v⟩ he
    have h : z x.val y.val = z u.val v.val := congrArg Subtype.val he
    apply Prod.ext <;> apply Subtype.ext <;> funext i <;> apply Fin.ext
    · have h' := hl x.val y.val i
      rw [h] at h'
      exact (h'.symm.trans (hl _ _ _)).eq_of_lt_of_lt (x.val i).isLt (u.val i).isLt
    · have h' := hu x.val y.val i
      rw [h] at h'
      exact (h'.symm.trans (hu _ _ _)).eq_of_lt_of_lt (y.val i).isLt (v.val i).isLt
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f hf

private theorem crt_many (e : ℕ) {t : Finset ℕ}
    (ht : ∀ p ∈ t, p.Prime ∧ 4*(p^e)^(k-1) ≤ (roots k (p^e)).card) :
    let q := ∏ p ∈ t, p^e
    q ≠ 0 ∧ 4^t.card * q^(k-1) ≤ (roots k q).card := by
  induction t using Finset.induction_on with
  | empty =>
    rw [card_empty]
    simp only [prod_empty]
    refine ⟨one_ne_zero, ?_⟩
    rw [pow_zero, one_pow, one_mul]
    exact card_pos.mpr ⟨fun _ => 0,mem_filter.mpr ⟨mem_univ _,one_dvd _⟩⟩
  | @insert p t hp ih =>
    have h := ht p (mem_insert_self ..)
    have ht' := fun a ha => ht a (mem_insert_of_mem ha)
    obtain ⟨hne,hc⟩ := ih ht'
    have hne' : p^e ≠ 0 := pow_ne_zero _ h.1.ne_zero
    have hcop : (p^e).Coprime (∏ a ∈ t, a^e) := by
      rw [Nat.coprime_prod_right_iff]
      intro a ha
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes h.1 (ht' _ ha).1).mpr (by
        rintro rfl; exact hp ha))
    dsimp only
    rw [prod_insert hp,card_insert_of_notMem hp,pow_succ',mul_pow,mul_mul_mul_comm]
    exact ⟨mul_ne_zero hne' hne,(Nat.mul_le_mul h.2 hc).trans (crt hne' hne hcop)⟩

private theorem prime_supply [Fact p.Prime] (hk : 3 ≤ k) (hp : 32*k^4 ≤ p) :
    4 * (p^(k*7+1))^(k-1) ≤ (roots k (p^(k*7+1))).card := by
  have he := count_large hk hp
  let v (a : Fin k → ZMod p) (j : Fin k) : Fin p := ⟨(a j).val,(a j).val_lt⟩
  have hle : ((zRoots k p).erase 0).card ≤ (primitive k p p).card := by
    apply card_le_card_of_injOn v
    · intro x hx
      obtain ⟨hn,hx⟩ := mem_erase.mp hx
      have hz := (mem_filter.mp hx).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · rw [← ZMod.natCast_eq_zero_iff]
        simpa only [v,Nat.cast_sum,Nat.cast_pow,ZMod.natCast_zmod_val] using hz
      · by_contra! h
        apply hn; funext i
        have hi := (ZMod.natCast_eq_zero_iff (v x i).val p).mpr (h i)
        change x i = 0
        simpa only [v,ZMod.natCast_zmod_val] using hi
    · intro x _ y _ h
      funext i
      exact ZMod.val_injective p (congrArg Fin.val (congrFun h i))
  have h0 : 0 ∈ zRoots k p := mem_filter.mpr ⟨mem_univ _,by
    simp [zero_pow (by omega : k ≠ 0)]⟩
  rw [card_erase_of_mem h0] at hle
  have hlt : k < p := by nlinarith [Nat.le_self_pow (by decide : 4 ≠ 0) k]
  have hpow : 4 ≤ p^(k-1) := le_trans (by omega) (Nat.le_self_pow (by omega) _)
  have hp' : p^(k-1) ≤ 2*(primitive k p p).card := by omega
  have hx := local_power (by omega) hlt hp' 7
  omega

private def integerSum (k : ℕ) {q : ℕ} (x : Fin k → Fin q) :=
  ∑ i, (if (x i).val = 0 then q else (x i).val)^k

private theorem pigeon {m : ℕ} (hm : k < 2^m) (hk : 0 < k) (hq : q ≠ 0)
    (hcnt : 4^m * q^(k-1) ≤ (roots k q).card) :
    ∃ n : ℕ, q ≤ n ∧ n ≤ k*q^k ∧ 2^m < representationCount k n := by
  let r (a : Fin q) := if a.val = 0 then q else a.val
  have hr (a : Fin q) : 0 < r a ∧ r a ≤ q ∧ r a ≡ a.val [MOD q] := by
    dsimp only [r]
    split
    · rename_i h
      refine ⟨by omega,le_rfl,?_⟩
      rw [h]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)
    · exact ⟨by omega, by omega, Nat.ModEq.refl _⟩
  have hc (x : Fin k → Fin q) (hx : x ∈ roots k q) : q ∣ integerSum k x := by
    have h := Nat.ModEq.sum (s := univ) fun i _ => (hr (x i)).2.2.pow k
    exact (h.dvd_iff (dvd_refl _)).mpr (mem_filter.mp hx).2
  have hn (x : Fin k → Fin q) (hx : x ∈ roots k q) :
      q ≤ integerSum k x ∧ integerSum k x ≤ k*q^k := by
    constructor
    · apply Nat.le_of_dvd _ (hc x hx)
      have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
      exact Finset.sum_pos (fun i _ => pow_pos (hr (x i)).1 _) univ_nonempty
    · calc
        _ ≤ ∑ _ : Fin k, q^k := Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (hr (x i)).2.1 _
        _ = k*q^k := by simp
  let t := Icc 1 (k*q^(k-1))
  let f (x : Fin k → Fin q) := integerSum k x / q
  have hf (x : Fin k → Fin q) (hx : x ∈ roots k q) : f x ∈ t := by
    rw [show t = Icc 1 (k*q^(k-1)) by rfl, mem_Icc]
    have he : f x * q = integerSum k x := Nat.div_mul_cancel (hc x hx)
    constructor <;> apply le_of_mul_le_mul_right _ (by omega : 0 < q)
    · rw [one_mul, he]; exact (hn x hx).1
    · rw [he,mul_assoc,←pow_succ,Nat.sub_add_cancel hk]; exact (hn x hx).2
  have hlt : t.card * 2^m < (roots k q).card := by
    have ht : t.card = k*q^(k-1) := by simp [t,Nat.card_Icc]
    rw [ht,mul_right_comm]
    apply lt_of_lt_of_le _ hcnt
    apply Nat.mul_lt_mul_of_pos_right _ (pow_pos (by omega) _)
    rw [show 4 = 2*2 by decide, mul_pow]
    exact Nat.mul_lt_mul_of_pos_right hm (by positivity)
  obtain ⟨z,hz,hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf hlt
  obtain ⟨hz1,hz2⟩ := mem_Icc.mp hz
  have hzq : q ≤ z*q := by simpa only [one_mul] using Nat.mul_le_mul_right q hz1
  refine ⟨z*q,hzq,?_,lt_of_lt_of_le hb ?_⟩
  · simpa only [mul_assoc,←pow_succ,Nat.sub_add_cancel hk] using Nat.mul_le_mul_right q hz2
  · let g : (Fin k → Fin q) → Fin k → Fin (z*q+1) := fun x i =>
      ⟨r (x i),Nat.lt_succ_of_le ((hr _).2.1.trans hzq)⟩
    unfold representationCount
    apply card_le_card_of_injOn g
    · intro x hx
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_univ _, fun i => (hr (x i)).1,
        show integerSum k x = z*q from (Nat.div_mul_cancel (hc x hx)).symm.trans
          (congrArg (· * q) h)⟩
    · intro x _ y _ he
      funext i
      have hh : r (x i) = r (y i) := congrArg Fin.val (congrFun he i)
      have h := (hr (x i)).2.2
      rw [hh] at h
      exact Fin.ext ((h.symm.trans (hr _).2.2).eq_of_lt_of_lt (x i).isLt (y i).isLt)

end Erdos322.Local
namespace Erdos322.Local
open Finset Real

private theorem prime_set {m u : ℕ} (hm : 100 ≤ m) (hu : u ≤ m) :
    ∃ t : Finset ℕ, t.card = m ∧ ∀ p ∈ t, p.Prime ∧ u < p ∧ p ≤ m^4 := by
  have hlog : (1/2:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm' : (100:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 3*m ≤ (m^4).primeCounting := by
    have hx := Chebyshev.pi_ge (m^4)
    rw [Nat.cast_pow,Real.log_pow] at hx
    norm_num at hx
    have ht : (3:ℝ)*m ≤ ((m^4:ℝ)*Real.log 2 - Real.log ((m:ℝ)^4+1))/(4*Real.log m) := by
      have h1 : Real.log ((m:ℝ)^4+1) ≤ Real.log (2*(m:ℝ)^4) := by
        apply Real.log_le_log (by positivity)
        linarith [one_le_pow₀ (by linarith : 1 ≤ (m:ℝ)) (n:=4)]
      rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h1
      norm_num at h1
      have h2 := Real.log_le_self (by positivity : (0:ℝ) ≤ m)
      have h3 := Real.log_le_self (by norm_num : (0:ℝ) ≤ 2)
      have h4 : (100:ℝ)^2 ≤ (m:ℝ)^2 := by gcongr
      apply (le_div_iff₀ (by exact mul_pos (by norm_num) (Real.log_pos (by linarith)))).mpr
      nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m),
        mul_le_mul_of_nonneg_right hlog.le (by positivity : 0≤(m:ℝ)^4),
        mul_le_mul_of_nonneg_right h4 (sq_nonneg (m:ℝ))]
    exact_mod_cast ht.trans hx
  have h : m ≤ ((m^4).primesLE \ range (u+1)).card := by
    have h1 : (m^4).primesLE.card ≤ ((m^4).primesLE \ range (u+1)).card + (range (u+1)).card := card_le_card_sdiff_add_card
    rw [Nat.primesLE_card_eq_primeCounting,card_range] at h1
    omega
  obtain ⟨t,ht,hc⟩ := exists_subset_card_eq h
  refine ⟨t,hc,?_⟩
  intro p hpt
  obtain ⟨h1,h2⟩ := mem_sdiff.mp (ht hpt)
  obtain ⟨h3,h4⟩ := Nat.mem_primesLE.mp h1
  exact ⟨h4,not_lt.mp (mt mem_range.mpr h2),h3⟩

private theorem compare {m n C : ℕ} (hm : 100 ≤ m) (hC : 0 < C)
    (hn : 2^m ≤ n) (hn' : n ≤ m^(C*m)) :
    (n:ℝ)^((1/(8*(C:ℝ)))/Real.log (Real.log (n:ℝ))) < ((2^m:ℕ):ℝ) := by
  have hlog : (1/2:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm' : (100:ℝ) ≤ m := by exact_mod_cast hm
  have hne : (0:ℝ) < n := by exact_mod_cast (by exact lt_of_lt_of_le (by positivity) hn : (0:ℕ)<n)
  have hmp : (0:ℝ) < m := by linarith
  have hml : 0 < Real.log (m:ℝ) := Real.log_pos (by linarith)
  have hl : ((m:ℝ) * Real.log 2) ≤ Real.log (n:ℝ) := by
    have h := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ) |>.mpr hn)
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] using h
  have hu : Real.log (n:ℝ) ≤ (C:ℝ)*m * Real.log (m:ℝ) := by
    have h := Real.log_le_log hne (Nat.cast_le (α := ℝ) |>.mpr hn')
    simpa only [Nat.cast_pow,Real.log_pow,Nat.cast_mul] using h
  have h2 : (m:ℝ) ≤ (Real.log (n:ℝ))^2 := by
    have hp : (m:ℝ)/2 ≤ Real.log (n:ℝ) := by nlinarith
    nlinarith [sq_le_sq₀ (by positivity : 0 ≤ (m:ℝ)/2) (by linarith : 0 ≤ Real.log (n:ℝ)) |>.mpr hp]
  have hl2 := Real.log_le_log hmp h2
  rw [Real.log_pow] at hl2
  norm_num at hl2
  have hp : 0 < Real.log (Real.log (n:ℝ)) := by linarith
  rw [Nat.cast_pow,Nat.cast_ofNat]
  apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hne _) (by positivity)).mp
  rw [Real.log_rpow hne, Real.log_pow]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_div]
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hl2 (show 0 ≤ (C:ℝ)*m by positivity),
    mul_lt_mul_of_pos_right hlog (by positivity : 0 < (C:ℝ)*m*Real.log (Real.log (n:ℝ)))]

/-- For a fixed k, the kth-power representation function exceeds an exponential
    in m at some n whose size has log bounded by O_k(m log m). -/
theorem lower_interval {k m : ℕ} (hk : 3 ≤ k) (hm : 100 ≤ m) (hu : 32*k^4 ≤ m) :
    ∃ n, 2^m ≤ n ∧ n ≤ m^((4*(k*7+1)*k+1)*m) ∧ 2^m < representationCount k n := by
  obtain ⟨t,ht,hp⟩ := prime_set hm hu
  let e := k*7+1
  let Q := ∏ p ∈ t, p^e
  have h1 (p) (h : p ∈ t) : p.Prime ∧ 4*(p^e)^(k-1) ≤ (roots k (p^e)).card := by
    have h' := hp p h
    have : Fact p.Prime := ⟨h'.1⟩
    exact ⟨h'.1, prime_supply hk h'.2.1.le⟩
  have hlo : 2^m ≤ Q := by
    calc
      _ = ∏ _ ∈ t, 2 := by rw [prod_const,ht]
      _ ≤ _ := prod_le_prod' (fun p h => (hp p h).1.two_le.trans (Nat.le_self_pow (by
        unfold e; omega) p))
  have hhi : Q ≤ m^(4*e*m) := by
    calc
      _ ≤ ∏ _ ∈ t, (m^4)^e := prod_le_prod' (fun p h => Nat.pow_le_pow_left (hp p h).2.2 _)
      _ = _ := by rw [prod_const,ht,← pow_mul,←pow_mul,mul_assoc]
  have hkm : k ≤ m := by nlinarith [Nat.le_self_pow (by decide : 4 ≠ 0) k]
  obtain ⟨hq,hc⟩ := crt_many e h1
  rw [ht] at hc
  obtain ⟨n,hn,hn',hr⟩ := pigeon (hkm.trans_lt Nat.lt_two_pow_self) (by omega) hq hc
  refine ⟨n,hlo.trans hn,hn'.trans ?_,hr⟩
  calc
    _ ≤ m^m * (m^(4*e*m))^k := Nat.mul_le_mul
      (hkm.trans (Nat.le_self_pow (by omega) _)) (Nat.pow_le_pow_left hhi _)
    _ = _ := by rw [← pow_mul,← pow_add]; congr 1; unfold e; ring

/-- Lower bound with a decreasing exponent for every k ≥ 3. -/
theorem lower {k : ℕ} (hk : 3 ≤ k) :
    ∃ c > (0:ℝ), {n : ℕ | (n:ℝ)^(c/Real.log (Real.log (n:ℝ))) <
      representationCount k n}.Infinite := by
  let C := 4*(k*7+1)*k+1
  have hC : 0 < C := by unfold C; omega
  refine ⟨1/(8*(C:ℝ)),by positivity,Set.infinite_of_forall_exists_gt ?_⟩
  intro a
  let m := a+100+32*k^4
  have hm : 100 ≤ m := by unfold m; omega
  obtain ⟨n,hn,hn',hr⟩ := lower_interval hk hm (by unfold m; omega)
  exact ⟨n, (compare hm hC hn hn').trans (Nat.cast_lt.mpr hr),
    (show a ≤ m by unfold m; omega).trans_lt (Nat.lt_two_pow_self.trans_le hn)⟩

end Erdos322.Local

/- A family of lower bounds for the fourth-power representation count,
    using the binary norm a² + a*b + b². -/

namespace Erdos322.Quartic

private def qnorm (z : ℤ × ℤ) : ℤ := z.1^2 + z.1*z.2 + z.2^2

private def good (z : ℤ × ℤ) := z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ z.1 + z.2 ≠ 0

private def factor (a : ℤ) := a^2 + a + 1

private def step (a : ℤ) (z : ℤ × ℤ) := (a*z.1-z.2, z.1+(a+1)*z.2)

private theorem step_inj (a : ℤ) : Function.Injective (step a) := by
  intro u v h
  have h₁ : a*u.1-u.2 = a*v.1-v.2 := congrArg Prod.fst h
  have h₂ : u.1+(a+1)*u.2 = v.1+(a+1)*v.2 := congrArg Prod.snd h
  have hne : a^2+a+1 ≠ 0 := by nlinarith [sq_nonneg (2*a+1)]
  apply Prod.ext <;> apply Int.eq_of_mul_eq_mul_left hne
  · linear_combination (a+1)*h₁ + h₂
  · linear_combination -h₁ + a*h₂

private theorem iter_norm (a : ℤ) (n : ℕ) (z : ℤ × ℤ) :
    qnorm ((step a)^[n] z) = factor a ^ n * qnorm z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h (t : ℤ × ℤ) : qnorm (step a t) = factor a * qnorm t := by
      simp only [qnorm, step, factor]; ring
    rw [Function.iterate_succ_apply', h, ih, pow_succ]; ring

private theorem iter_dvd (a : ℤ) (n : ℕ) (z : ℤ × ℤ) :
    let w := (step a)^[n+1] z
    factor a ∣ w.1 - a*w.2 := by
  dsimp only
  rw [Function.iterate_succ_apply']
  refine ⟨-((step a)^[n] z).2, ?_⟩
  simp only [step, factor]; ring

private theorem iter_not_dvd (a : ℤ) (n : ℕ) (z : ℤ × ℤ)
    (hc : IsCoprime (factor a) (2*a+1)) (hz : ¬ factor a ∣ qnorm z) :
    ¬ factor a ∣ ((step a)^[n+1] z).2 := by
  induction n with
  | zero =>
    intro h
    change factor a ∣ z.1+(a+1)*z.2 at h
    apply hz
    convert dvd_add (dvd_mul_of_dvd_left h (z.1 - a*z.2))
      (dvd_mul_right (factor a) (z.2^2)) using 1
    · rfl
    simp only [factor, qnorm]; ring
  | succ n ih =>
    intro h
    rw [Function.iterate_succ_apply'] at h
    let w := (step a)^[n+1] z
    change factor a ∣ w.1+(a+1)*w.2 at h
    apply ih
    apply hc.dvd_of_dvd_mul_left
    change factor a ∣ (2*a+1)*w.2
    have h' : factor a ∣ w.1 - a*w.2 := iter_dvd a n z
    convert dvd_sub h h' using 1
    · rfl
    ring

private theorem iter_good (a : ℤ) (n : ℕ) (z : ℤ × ℤ)
    (hn : ¬ factor a ∣ ((step a)^[n+1] z).2) : good ((step a)^[n+1] z) := by
  let w := (step a)^[n+1] z
  have h₁ : IsCoprime (factor a) a := ⟨1,-(a+1),by unfold factor; ring⟩
  have h₂ : IsCoprime (factor a) (a+1) := ⟨1,-a,by unfold factor; ring⟩
  have h : factor a ∣ w.1 - a*w.2 := iter_dvd a n z
  change ¬ factor a ∣ w.2 at hn
  change w.1 ≠ 0 ∧ w.2 ≠ 0 ∧ w.1 + w.2 ≠ 0
  refine ⟨fun hp => hn (h₁.dvd_of_dvd_mul_left ?_),
    fun hp => hn (hp ▸ dvd_zero _), fun hp => hn (h₂.dvd_of_dvd_mul_left ?_)⟩
  · rwa [hp, zero_sub, dvd_neg] at h
  · convert dvd_neg.mpr h using 1
    linear_combination hp

private def scale (c : ℤ) (z : ℤ × ℤ) := (c*z.1,c*z.2)

private theorem scale_good {c : ℤ} (hc : c ≠ 0) {z : ℤ × ℤ} (hz : good z) :
    good (scale c z) := by
  simp only [good, scale, ← mul_add]
  exact ⟨mul_ne_zero hc hz.1, mul_ne_zero hc hz.2.1, mul_ne_zero hc hz.2.2⟩

private def grow (a : ℤ) {m : ℕ} (i : Fin (m+1)) (z : ℤ × ℤ) :=
  scale (factor a ^ i.val) ((step a)^[2*(m-i.val)+1] z)

private theorem grow_norm (a : ℤ) {m : ℕ} (i : Fin (m+1)) (z : ℤ × ℤ) :
    qnorm (grow a i z) = factor a ^ (2*m+1) * qnorm z := by
  have h (c : ℤ) (t : ℤ × ℤ) : qnorm (scale c t) = c ^ 2 * qnorm t := by
    simp only [qnorm, scale]; ring
  rw [grow, h, iter_norm, ← mul_assoc, ← pow_mul, ← pow_add]
  rw [show i.val*2 + (2*(m-i.val)+1) = 2*m+1 by omega]

private theorem grow_inj {a : ℤ} (ha : factor a ≠ 0) (hc : IsCoprime (factor a) (2*a+1))
    {m : ℕ} {i j : Fin (m+1)} {z w : ℤ × ℤ}
    (hz : ¬ factor a ∣ qnorm z) (hw : ¬ factor a ∣ qnorm w)
    (he : grow a i z = grow a j w) : i = j ∧ z = w := by
  have hl {u v : Fin (m+1)} {x y : ℤ × ℤ} (hx : ¬ factor a ∣ qnorm x)
      (h : grow a u x = grow a v y) : v.val ≤ u.val := by
    by_contra! hlt
    apply iter_not_dvd a (2*(m-u.val)) x hc hx
    have h₁ := congrArg Prod.snd h
    simp only [grow, scale] at h₁
    have hd := pow_dvd_pow (factor a) hlt
    rw [pow_succ] at hd
    have heq := dvd_mul_of_dvd_left hd ((step a)^[2*(m-v.val)+1] y).2
    rw [← h₁] at heq
    exact (mul_dvd_mul_iff_left (pow_ne_zero u.val ha)).mp heq
  have h : i = j := Fin.ext (le_antisymm (hl hw he.symm) (hl hz he))
  subst j
  refine ⟨rfl,(step_inj a).iterate (2*(m-i.val)+1) ?_⟩
  have he₁ := congrArg Prod.fst he
  have he₂ := congrArg Prod.snd he
  exact Prod.ext (Int.eq_of_mul_eq_mul_left (pow_ne_zero _ ha) he₁)
    (Int.eq_of_mul_eq_mul_left (pow_ne_zero _ ha) he₂)

private theorem many_norms (d : ℕ) :
    ∃ Q : ℤ, 0 < Q ∧ (0 < d → 1 < Q) ∧ ∀ m : ℕ,
      ∃ f : (Fin d → Fin (m+1)) → ℤ × ℤ, Function.Injective f ∧
        (∀ i, qnorm (f i) = Q^(2*m+1)) ∧ (0 < d → ∀ i, good (f i)) := by
  induction d with
  | zero =>
    refine ⟨1, by decide, by simp, fun m => ⟨fun _ => (1,0), ?_, ?_, by simp⟩⟩
    · exact fun _ _ _ => Subsingleton.elim ..
    · simp [qnorm]
  | succ d ih =>
    obtain ⟨Q,hQ,_,ih⟩ := ih
    let a := 3*Q
    have ha : 0 < a := mul_pos (by decide) hQ
    have hn : 1 < factor a := by unfold factor; nlinarith
    have hn' : factor a ≠ 0 := by omega
    have hc : IsCoprime (factor a) (2*a+1) := by
      exact ⟨-8*Q,1+2*Q*(6*Q+1),by unfold factor a; ring⟩
    have hcop : IsCoprime (factor a) Q := by
      exact ⟨1,-(9*Q+3),by unfold factor a; ring⟩
    refine ⟨factor a * Q, mul_pos (by omega) hQ, fun _ => by nlinarith, ?_⟩
    intro m
    obtain ⟨f,hf,hfn,_⟩ := ih m
    have hnd (i : Fin d → Fin (m+1)) : ¬ factor a ∣ qnorm (f i) := by
      rw [hfn]
      intro hd
      have hu := Int.isUnit_iff.mp (hcop.pow_right.isUnit_of_dvd hd)
      omega
    let g (i : Fin (d+1) → Fin (m+1)) := grow a (i 0) (f (Fin.tail i))
    refine ⟨g, ?_, ?_, ?_⟩
    · intro i j he
      obtain ⟨h₀,h₁⟩ := grow_inj hn' hc (hnd _) (hnd _) he
      have ht := hf h₁
      funext k
      exact Fin.cases h₀ (fun t => congrFun ht t) k
    · intro i
      dsimp only [g]
      rw [grow_norm, hfn, mul_pow]
    · intro _ i
      exact scale_good (pow_ne_zero _ hn')
        (iter_good a _ _ (iter_not_dvd a _ _ hc (hnd (Fin.tail i))))

private def bases (z : ℤ × ℤ) : Fin 4 → ℕ :=
  ![z.1.natAbs,z.2.natAbs,(z.1+z.2).natAbs,1]

private theorem quartic_identity (z : ℤ × ℤ) (Q : ℕ) (h : qnorm z = Q) :
    ∑ i, (bases z i)^4 = 2*Q^2+1 := by
  rw [Fin.sum_univ_four]
  change z.1.natAbs^4+z.2.natAbs^4+(z.1+z.2).natAbs^4+1^4 = _
  apply (Nat.cast_injective (R := ℤ))
  push_cast
  rw [← h]
  have hfour : Even (4 : ℕ) := by decide
  simp only [qnorm, hfour.pow_abs]
  ring

private theorem reconstruct {x y : ℤ} (h : x.natAbs = y.natAbs)
    (hs : decide (0 ≤ x) = decide (0 ≤ y)) : x = y := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> simp [hx,hy] at hs <;> omega

private theorem count {I : Type} [Fintype I] (Q : ℕ) (f : I → ℤ × ℤ)
    (hi : Function.Injective f) (hn : ∀ i, qnorm (f i) = Q) (hg : ∀ i, good (f i)) :
    Fintype.card I ≤ 4 * representationCount 4 (2*Q^2+1) := by
  let n := 2*Q^2+1
  have hp (i : I) (j : Fin 4) : 0 < bases (f i) j := by
    fin_cases j
    · exact Int.natAbs_pos.mpr (hg i).1
    · exact Int.natAbs_pos.mpr (hg i).2.1
    · exact Int.natAbs_pos.mpr (hg i).2.2
    · exact Nat.zero_lt_one
  have hb (i : I) (j : Fin 4) : bases (f i) j < n+1 := by
    apply Nat.lt_succ_of_le
    calc
      _ ≤ (bases (f i) j)^4 := Nat.le_self_pow (by decide) _
      _ ≤ ∑ l, (bases (f i) l)^4 :=
        Finset.single_le_sum (f := fun l => (bases (f i) l)^4)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ = n := quartic_identity _ _ (hn i)
  let A := ((Finset.univ : Finset (Fin 4 → Fin (n + 1))).filter
    (fun a ↦ (∀ j, 0 < (a j : ℕ)) ∧ ∑ j, (a j : ℕ) ^ 4 = n))
  let e (i : I) : A := ⟨fun j => ⟨bases (f i) j,hb i j⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp i, quartic_identity _ _ (hn i)⟩⟩
  let g (i : I) : A × Bool × Bool :=
    (e i, decide (0 ≤ (f i).1), decide (0 ≤ (f i).2))
  have hginj : Function.Injective g := by
    intro x y hxy
    apply hi
    have he : (e x).val = (e y).val := congrArg (fun p => p.1.val) hxy
    apply Prod.ext
    · exact reconstruct (congrArg Fin.val (congrFun he 0))
        (congrArg (fun p => p.2.1) hxy)
    · exact reconstruct (congrArg Fin.val (congrFun he 1))
        (congrArg (fun p => p.2.2) hxy)
  have h := Fintype.card_le_of_injective g hginj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe,
    show 2*2=4 by decide, mul_comm] at h
  exact h

/-- A fixed base with a polynomial number of representations in the exponent. -/
theorem quartic_lower (d : ℕ) (hd : 0 < d) :
    ∃ Q : ℕ, 1 < Q ∧ ∀ m : ℕ,
      (m+1)^d ≤ 4 * representationCount 4 (2 * Q^(4*m+2) + 1) := by
  obtain ⟨q,hq,hq',hm⟩ := many_norms d
  have h1 := hq' hd
  refine ⟨q.toNat,by omega,?_⟩
  intro m
  obtain ⟨f,hi,hn,hg⟩ := hm m
  have h := count (q.toNat^(2*m+1)) f hi (by
    intro i
    rw [hn, Nat.cast_pow, Int.toNat_of_nonneg hq.le]) (hg hd)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ← pow_mul, show (2*m+1)*2=4*m+2 by omega] at h
  exact h

private theorem log_bound (Q m : ℕ) (hQ : 1 < Q) :
    Real.log ((2 * Q^(4*m+2) + 1 : ℕ) : ℝ) ≤ (3 + 4*(Q:ℝ))*(m+1) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hpow : 0 < Q^(4*m+2) := by positivity
  have hlt : 2 * Q^(4*m+2)+1 ≤ 3 * Q^(4*m+2) := by omega
  refine (Real.log_le_log (by positivity) (Nat.cast_le.mpr hlt)).trans ?_
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast
  have hlog : Real.log 3 ≤ 3 := Real.log_le_self (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left (Real.log_le_self hQ'.le)
    (by positivity : (0:ℝ) ≤ 4*m+2)
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Every fixed power of the logarithm is exceeded infinitely often. -/
theorem quartic_polylog (d : ℕ) :
    {n : ℕ | Real.log (n : ℝ) ^ d < representationCount 4 n}.Infinite := by
  obtain ⟨Q,hQ,h⟩ := quartic_lower (d+1) (Nat.succ_pos _)
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨b,hb⟩ := exists_nat_gt (4 * (3 + 4*(Q:ℝ))^d)
  let m : ℕ := a+b
  let n := 2 * Q^(4*m+2) + 1
  have ha : a < n := by
    have hm : 4*m+2 < Q^(4*m+2) := Nat.lt_pow_self hQ
    unfold n m at *
    omega
  refine ⟨n, ?_, ha⟩
  rw [Set.mem_ofPred_eq]
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hl : Real.log (n:ℝ) ^ d ≤ ((3+4*(Q:ℝ)) * (m+1))^d :=
    pow_le_pow_left₀ (Real.log_nonneg h1) (log_bound Q m hQ) d
  have ht : 4 * (3 + 4*(Q:ℝ))^d < m+1 :=
    lt_of_lt_of_le hb (by exact_mod_cast (by unfold m; omega : b ≤ m+1))
  have hc : ((m:ℝ)+1)^(d+1) ≤ 4 * representationCount 4 n := by
    exact_mod_cast h m
  rw [mul_pow] at hl
  rw [pow_succ] at hc
  have hx := mul_lt_mul_of_pos_right ht (by positivity : (0:ℝ) < ((m:ℝ)+1)^d)
  linarith only [hl,hx,hc]

end Erdos322.Quartic
