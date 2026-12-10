import Submission.PrimeColorAPI

/-!
# Bounded digit tapes and their pair sums

Shift each integral coordinate by the same height bound, then record its base-`M`
expansion. Equal buckets give pairs with even digit sums. Their integral midpoints
can therefore be compared using the midpoint property of the section.
-/

namespace PrimeColor

private theorem radix_expansion {M : ℕ} (hM : 0 < M) (e n : ℕ) (hn : n < M ^ e) :
    PrimeColorDigits.digitSum M (fun l : Fin e ↦ n / M ^ l.val % M) = n := by
  induction e generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [PrimeColorDigits.digitSum, this]
  | succ e ih =>
    have hdiv : n / M < M ^ e := (Nat.div_lt_iff_lt_mul hM).mpr (by
      simpa only [pow_succ] using hn)
    rw [PrimeColorDigits.digitSum_succ]
    simpa only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ',
      ← Nat.div_div_eq_div_mul, ih (n / M) hdiv] using Nat.mod_add_div n M

private theorem close_of_bucket_quotient {x y T : ℕ} (hT : 0 < T) (h : x / T = y / T) :
    ((x : ℤ) - y).natAbs < T := by
  have hx := Nat.mod_add_div x T
  have hy := Nat.mod_add_div y T
  rw [h] at hx
  have hx' := Nat.mod_lt x hT
  have hy' := Nat.mod_lt y hT
  rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, abs_lt]
  omega

/-- Shift all coordinates by `R`, write them with `e` ordinary base-`M` digits,
and retain the quotient by `T` and the parity of each digit in the bucket. -/
theorem exists_tape {O V : Type*} [CommRing O] {d : ℕ}
    (b : Module.Basis (Fin d) ℤ O) (r : V → O) {e M T R : ℕ}
    (hM : 1 < M) (hT : 0 < T) (hR : ∀ v, coordHeight b (r v) ≤ R)
    (hfit : 2 * R < M ^ e) : Nonempty (Tape b r e M T) := by
  classical
  have hcoord (v : V) (i : Fin d) :
      -(R : ℤ) ≤ b.equivFun (r v) i ∧ b.equivFun (r v) i ≤ R := by
    apply abs_le.mp
    rw [← Int.natCast_natAbs]
    have hi : (b.repr (r v) i).natAbs ≤ coordHeight b (r v) :=
      Finset.single_le_sum (f := fun j ↦ (b.repr (r v) j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact_mod_cast hi.trans (hR v)
  let code (v : V) (i : Fin d) := (b.equivFun (r v) i + R).toNat
  have hcode (v : V) (i : Fin d) : (code v i : ℤ) = b.equivFun (r v) i + R :=
    Int.toNat_of_nonneg (by have := (hcoord v i).1; omega)
  have hlt (v : V) (i : Fin d) : code v i < M ^ e := by
    have := hcode v i
    have := (hcoord v i).2
    omega
  let a (v : V) (l : Fin e) (i : Fin d) := code v i / M ^ l.val % M
  have ha (v : V) (l : Fin e) (i : Fin d) : a v l i < M :=
    Nat.mod_lt _ (by omega)
  let dig (v : V) (l : Fin e) := b.equivFun.symm (fun i ↦ (a v l i : ℤ))
  have hdig (v : V) (l : Fin e) (i : Fin d) : b.equivFun (dig v l) i = (a v l i : ℤ) :=
    congrFun (b.equivFun.apply_symm_apply _) i
  let off := b.equivFun.symm (fun _ ↦ (R : ℤ))
  let obs (v : V) : Bucket d e M T := fun l i ↦
    (⟨a v l i / T, Nat.lt_succ_of_le (Nat.div_le_div_right (ha v l i).le)⟩,
     ⟨a v l i % 2, Nat.mod_lt _ (by decide)⟩)
  refine ⟨⟨dig, obs, off, ?_, ?_, ?_, ?_⟩⟩
  · intro v
    apply b.equivFun.injective
    funext i
    simp only [map_add, Pi.add_apply, off, LinearEquiv.apply_symm_apply, map_sum,
      Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, hdig, ← hcode]
    have hs : code v i = ∑ l : Fin e, M ^ l.val * a v l i :=
      (radix_expansion (by omega : 0 < M) e (code v i) (hlt v i)).symm
    exact_mod_cast hs
  · intro v l i
    change 0 ≤ b.equivFun (dig v l) i ∧ b.equivFun (dig v l) i < (M : ℤ)
    rw [hdig]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast ha v l i⟩
  · intro v w h l i
    have hq : a v l i / T = a w l i / T :=
      congrArg (fun f : Bucket d e M T ↦ (f l i).1.val) h
    change (b.equivFun (dig v l) i - b.equivFun (dig w l) i).natAbs < T
    rw [hdig, hdig]
    exact close_of_bucket_quotient hT hq
  · intro v w h l i
    have hp : a v l i % 2 = a w l i % 2 :=
      congrArg (fun f : Bucket d e M T ↦ (f l i).2.val) h
    change Even (b.equivFun (dig v l) i + b.equivFun (dig w l) i)
    rw [hdig, hdig, Int.even_iff]
    omega

section PairSums

variable {O V : Type*} [CommRing O] {d e M T : ℕ} {b : Module.Basis (Fin d) ℤ O}

/-- The value of a column-sum string in one coordinate, including both offsets. -/
private theorem pair_digitSum {r : V → O} (t : Tape b r e M T) (x y : V) (k : Fin d) :
    PrimeColorDigits.digitSum (M : ℤ) (fun l : Fin e ↦
        b.equivFun (t.digit x l) k + b.equivFun (t.digit y l) k) =
      b.equivFun (r x + r y) k + (b.equivFun t.offset k + b.equivFun t.offset k) := by
  have h (v : V) : b.equivFun (r v) k + b.equivFun t.offset k =
      ∑ l : Fin e, (M : ℤ) ^ l.val * b.equivFun (t.digit v l) k := by
    simpa only [map_add, Pi.add_apply, map_sum, Finset.sum_apply, map_smul,
      Pi.smul_apply, smul_eq_mul] using congrArg (fun z ↦ b.equivFun z k) (t.recover v)
  simp only [PrimeColorDigits.digitSum, mul_add, Finset.sum_add_distrib, ← h,
    map_add, Pi.add_apply]
  abel

/-- Even digit sums and the doubled offset give an integral midpoint in the basis. -/
private theorem tape_pair_midpoint {r : V → O} (t : Tape b r e M T) {x y : V}
    (h : t.bucket x = t.bucket y) : ∃ m : O, r x + r y = 2 • m := by
  have he (k : Fin d) : Even (b.equivFun (r x + r y) k) := by
    have hsum : Even (PrimeColorDigits.digitSum (M : ℤ) (fun l : Fin e ↦
        b.equivFun (t.digit x l) k + b.equivFun (t.digit y l) k)) :=
      Finset.even_sum _ fun l _ ↦ (t.parity h l k).mul_left _
    rw [pair_digitSum] at hsum
    simpa only [add_sub_cancel_right] using hsum.sub (Even.add_self (b.equivFun t.offset k))
  choose z hz using he
  refine ⟨b.equivFun.symm z, b.equivFun.injective ?_⟩
  funext k
  simpa only [two_nsmul, map_add, Pi.add_apply, LinearEquiv.apply_symm_apply] using hz k

/-- Once the lifted pair sums agree, half the difference of the digit sums is
strictly smaller than the radix in absolute value; hence no carry is possible. -/
private theorem tape_pair_digits_eq {r : V → O} (t : Tape b r e M T) {x y z w : V}
    (hxy : t.bucket x = t.bucket y) (hzw : t.bucket z = t.bucket w)
    (hs : r x + r y = r z + r w) (l : Fin e) :
    t.digit x l + t.digit y l = t.digit z l + t.digit w l := by
  apply b.equivFun.injective
  funext k
  let D (a c : V) (s : Fin e) : ℤ := b.equivFun (t.digit a s) k + b.equivFun (t.digit c s) k
  have hbound (a c : V) (s : Fin e) : 0 ≤ D a c s ∧ D a c s < (M : ℤ) + M :=
    ⟨add_nonneg (t.bounded a s k).1 (t.bounded c s k).1,
      add_lt_add (t.bounded a s k).2 (t.bounded c s k).2⟩
  have hv : PrimeColorDigits.digitSum (M : ℤ) (D x y) =
      PrimeColorDigits.digitSum (M : ℤ) (D z w) := by
    dsimp only [D]
    rw [pair_digitSum, pair_digitSum, hs]
  have hh : D x y = D z w := PrimeColorDigits.eq_of_digitSum_eq_of_small_even_sub
    (fun s ↦ (t.parity hxy s k).sub (t.parity hzw s k)) (fun s ↦ by
      have := hbound x y s
      have := hbound z w s
      rw [abs_lt]
      omega) hv
  simpa only [map_add, Pi.add_apply, D] using congrFun hh l

/-- Coarse collisions over a common sum in `ZMod p` have identical digit sums
in every column. Only oddness of `p` is needed, not primality or an odd radix. -/
theorem tape_sums {p : ℕ} (hpOdd : Odd p) (π : O →+* ZMod p) {r : ZMod p → O}
    (hr : ∀ a, π (r a) = a) (hmid : ∀ a c m, r a + r c = 2 • m → m = r (π m))
    (t : Tape b r e M T) (U : Finset O) (v w : O → ZMod p)
    (hs : ∀ i ∈ U, ∀ j ∈ U, v i + w i = v j + w j)
    (hb : ∀ i ∈ U, t.bucket (v i) = t.bucket (w i)) :
    ∀ i ∈ U, ∀ j ∈ U, ∀ l, t.digit (v i) l + t.digit (w i) l =
      t.digit (v j) l + t.digit (w j) l := by
  have lift (a : O) (ha : a ∈ U) : ∃ c : ZMod p,
      r (v a) + r (w a) = 2 • r c ∧ c + c = v a + w a := by
    obtain ⟨m, hm⟩ := tape_pair_midpoint t (hb a ha)
    refine ⟨π m, ?_, ?_⟩
    · rw [← hmid _ _ _ hm]
      exact hm
    · simpa only [two_nsmul, map_add, hr] using (congrArg π hm).symm
  intro i hi j hj l
  obtain ⟨c, hci, hvi⟩ := lift i hi
  obtain ⟨c', hcj, hvj⟩ := lift j hj
  have hcc : c = c' := by
    apply sub_eq_zero.mp
    apply (ZMod.add_self_eq_zero_iff_eq_zero hpOdd).mp
    rw [sub_add_sub_comm, hvi, hvj, hs i hi j hj, sub_self]
  exact tape_pair_digits_eq t (hb i hi) (hb j hj) (by rw [hci, hcj, hcc]) l

end PairSums

end PrimeColor

#print axioms PrimeColor.exists_tape
#print axioms PrimeColor.tape_sums
