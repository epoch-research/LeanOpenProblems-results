import Mathlib

/-!
# Finite CRT density bound for Pythagorean frames

`goodResid` tests only the residues, not the primitivity of canonical lifts.
At an odd prime power, `F=2mn(m⁴−n⁴)` gives two axes and at most four
slopes by cyclicity of the unit group. At 2 use additive 2-torsion instead.
Induction with the Chinese remainder theorem gives `card_goodResid_le`.
-/

namespace Erdos773.FrameCongruence

/-- The signed frame determinant product, over the integers or any residue ring. -/
def F {R : Type*} [CommRing R] (m n : R) : R :=
  (m ^ 2 - n ^ 2) * (2 * m * n) * (m ^ 2 + n ^ 2)

theorem F_eq {R : Type*} [CommRing R] (m n : R) :
    F m n = 2 * m * n * (m ^ 4 - n ^ 4) := by unfold F; ring

theorem F_swap {R : Type*} [CommRing R] (m n : R) : F n m = -F m n := by unfold F; ring

@[simp] theorem map_F {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n : R) :
    f (F m n) = F (f m) (f n) := by simp [F, map_ofNat]

/-- Unit fourth roots, regarded as residues; these slopes depend only on the modulus. -/
noncomputable def slopes (q : ℕ) [NeZero q] : Finset (ZMod q) := by
  classical
  exact ((Finset.univ : Finset (ZMod q)ˣ).filter (fun u => u ^ 4 = 1)).image (↑)

theorem card_slopes_le {q : ℕ} [NeZero q] [IsCyclic (ZMod q)ˣ] : (slopes q).card ≤ 4 := by
  classical
  exact Finset.card_image_le.trans (IsCyclic.card_pow_eq_one_le (α := (ZMod q)ˣ) (by decide : 0 < 4))

/-- A non-axis line is specified by its slope and its free second coordinate. -/
def OnSix {q : ℕ} [NeZero q] (x y : ZMod q) : Prop :=
  x = 0 ∨ y = 0 ∨ ∃ s ∈ slopes q, x = s * y

private def red {p e : ℕ} (he : 0 < e) : ZMod (p ^ e) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p he.ne') _

private theorem unit_of_red_ne_zero {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    {x : ZMod (p ^ e)} (hx : red he x ≠ 0) : IsUnit x := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective x
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp he).2
  intro h
  exact hx ((map_natCast (red he) a).trans ((ZMod.natCast_eq_zero_iff a p).2 h))

private theorem red_snd_ne_zero {p e : ℕ} (hp : p.Prime) (he : 0 < e) {x y : ZMod (p ^ e)}
    (hc : IsCoprime x y) (hx : red he x = 0) : red he y ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro hy
  simpa [hx, hy] using hc.map (red he)

private theorem double_zero_of_red_zero {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    {x y : ZMod (p ^ e)} (hc : IsCoprime x y) (hf : F x y = 0) (hx : red he x = 0) :
    2 * x = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hy := red_snd_ne_zero hp he hc hx
  have hu : IsUnit (y * (x ^ 4 - y ^ 4)) := unit_of_red_ne_zero hp he (by simp [hx, hy])
  exact hu.mul_left_eq_zero.mp (by simpa only [F_eq, mul_assoc] using hf)

private theorem slope_of_units {q : ℕ} [NeZero q] {x y : ZMod q}
    (hx : IsUnit x) (hy : IsUnit y) (hxy : x ^ 4 = y ^ 4) : ∃ s ∈ slopes q, x = s * y := by
  classical
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  refine ⟨↑(u / v), Finset.mem_image.mpr ⟨u / v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
    rfl⟩, ?_⟩
  · rw [div_pow, div_eq_one]
    exact Units.ext hxy
  · exact congrArg Units.val (div_mul_cancel (a := u) (b := v)).symm

/-- Classification in the full odd prime-power residue ring (no parity assumption). -/
theorem onSix_prime_pow {p e : ℕ} [NeZero (p ^ e)] (hp : p.Prime) (hodd : p ≠ 2) (he : 0 < e)
    {x y : ZMod (p ^ e)} (hc : IsCoprime x y) (hf : F x y = 0) : OnSix x y := by
  have h2 : IsUnit (2 : ZMod (p ^ e)) := by
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow (a := 2) hp he).2
    exact fun h => hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  by_cases hx : red he x = 0
  · exact Or.inl (h2.mul_right_eq_zero.mp (double_zero_of_red_zero hp he hc hf hx))
  by_cases hy : red he y = 0
  · have hf' : F y x = 0 := by rw [F_swap, hf, neg_zero]
    exact Or.inr (Or.inl (h2.mul_right_eq_zero.mp (double_zero_of_red_zero hp he hc.symm hf' hy)))
  have ux := unit_of_red_ne_zero hp he hx
  have uy := unit_of_red_ne_zero hp he hy
  exact Or.inr (Or.inr (slope_of_units ux uy (sub_eq_zero.mp
    (((h2.mul ux).mul uy).mul_right_eq_zero.mp ((F_eq x y).symm.trans hf)))))

/-- The 2-primary substitute for the six lines. -/
theorem two_axis {e : ℕ} (he : 0 < e) {x y : ZMod (2 ^ e)} (hc : IsCoprime x y) (hf : F x y = 0)
    (hpar : ZMod.castHom (dvd_pow_self 2 he.ne') (ZMod 2) x ≠
            ZMod.castHom (dvd_pow_self 2 he.ne') (ZMod 2) y) : 2 * x = 0 ∨ 2 * y = 0 := by
  have H : ∀ a b : ZMod 2, a ≠ b → a = 0 ∨ b = 0 := by decide
  rcases H (red he x) (red he y) hpar with hx | hy
  · exact Or.inl (double_zero_of_red_zero Nat.prime_two he hc hf hx)
  · exact Or.inr (double_zero_of_red_zero Nat.prime_two he hc.symm (by rw [F_swap, hf, neg_zero]) hy)

/-- Explicit line family for a single odd prime, in fact without primitivity or parity. -/
theorem odd_prime_lines {p : ℕ} [NeZero p] (hp : p.Prime) (hodd : p ≠ 2) :
    (slopes p).card ≤ 4 ∧ ∀ (m n : ℤ), (p : ℤ) ∣ F m n →
      (m : ZMod p) = 0 ∨ (n : ZMod p) = 0 ∨ ∃ s ∈ slopes p, (m : ZMod p) = s * n := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  refine ⟨card_slopes_le, ?_⟩
  intro m n hd
  have hf : F (m : ZMod p) n = 0 := by
    simpa [F] using (ZMod.intCast_zmod_eq_zero_iff_dvd (F m n) p).2 hd
  by_cases hx : (m : ZMod p) = 0
  · exact Or.inl hx
  by_cases hy : (n : ZMod p) = 0
  · exact Or.inr (Or.inl hy)
  have h2 : (2 : ZMod p) ≠ 0 :=
    fun hz => hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp hz))
  exact Or.inr (Or.inr (slope_of_units (isUnit_iff_ne_zero.mpr hx) (isUnit_iff_ne_zero.mpr hy)
    (sub_eq_zero.mp ((mul_eq_zero.mp ((F_eq _ _).symm.trans hf)).resolve_left
      (mul_ne_zero (mul_ne_zero h2 hx) hy)))))

/-- At `p = 2` the two axes and slope `1` already cover the whole plane.
Thus the singleton-prime API may even omit the exception at `2`. -/
theorem prime_lines {p : ℕ} [NeZero p] (hp : p.Prime) : (slopes p).card ≤ 4 ∧
    ∀ (m n : ℤ), (p : ℤ) ∣ F m n → OnSix (m : ZMod p) (n : ZMod p) := by
  by_cases h : p = 2
  · subst p
    have : IsCyclic (ZMod 2)ˣ := ZMod.isCyclic_units_two
    refine ⟨card_slopes_le, fun m n _ => ?_⟩
    have H : ∀ a b : ZMod 2, a = 0 ∨ b = 0 ∨ a = b := by decide
    rcases H m n with hm | hn | he
    · exact Or.inl hm
    · exact Or.inr (Or.inl hn)
    · exact Or.inr (Or.inr ⟨1, Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_pow 4⟩, rfl⟩, by simpa using he⟩)
  · exact odd_prime_lines hp h

/-- Count any local mask contained in two axes and `S.card` slope lines. -/
theorem card_le_of_lines {q : ℕ} [NeZero q] (U : Finset (ZMod q × ZMod q)) (S : Finset (ZMod q))
    (hU : ∀ z ∈ U, z.1 = 0 ∨ z.2 = 0 ∨ ∃ s ∈ S, z.1 = s * z.2) : U.card ≤ (2 + S.card) * q := by
  classical
  let Q : Finset (ZMod q) := Finset.univ
  let A := ({0} : Finset (ZMod q)) ×ˢ Q
  let B := Q ×ˢ ({0} : Finset (ZMod q))
  let L := (S ×ˢ Q).image (fun z => (z.1 * z.2, z.2))
  have hcov : U ⊆ (A ∪ B) ∪ L := by
    intro z hz
    rcases hU z hz with hx | hy | ⟨s, hs, he⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hx, Finset.mem_univ _⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.mpr hy⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(s, z.2), by simp [Q, hs], Prod.ext he.symm rfl⟩)
  have hL : L.card ≤ S.card * q := Finset.card_image_le.trans_eq (by simp [Q, ZMod.card])
  calc U.card ≤ ((A ∪ B) ∪ L).card := Finset.card_le_card hcov
       _ ≤ (A ∪ B).card + L.card := Finset.card_union_le ..
       _ ≤ (A.card + B.card) + (S.card * q) := Nat.add_le_add (Finset.card_union_le ..) hL
       _ = (2 + S.card) * q := by simp [A, B, Q, ZMod.card]; ring

/-- Count a mask covered by the two thick axes at 2; the additive 2-torsion has size at most 2. -/
theorem card_le_of_two_axis {q : ℕ} [NeZero q] (U : Finset (ZMod q × ZMod q))
    (hU : ∀ z ∈ U, 2 * z.1 = 0 ∨ 2 * z.2 = 0) : U.card ≤ 4 * q := by
  classical
  let Q : Finset (ZMod q) := Finset.univ
  let T := Q.filter fun x => 2 • x = 0
  have ht : T.card ≤ 2 := IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod q) (by decide : 0 < 2)
  have hcov : U ⊆ (T ×ˢ Q) ∪ (Q ×ˢ T) := by
    intro z hz
    rcases hU z hz with hx | hy
    · exact Finset.mem_union_left _ (by simp [T, Q, hx])
    · exact Finset.mem_union_right _ (by simp [T, Q, hy])
  calc U.card ≤ ((T ×ˢ Q) ∪ (Q ×ˢ T)).card := Finset.card_le_card hcov
       _ ≤ (T ×ˢ Q).card + (Q ×ˢ T).card := Finset.card_union_le ..
       _ = T.card * q + q * T.card := by simp [Q, ZMod.card]
       _ ≤ 2 * q + q * 2 := Nat.add_le_add (Nat.mul_le_mul_right q ht) (Nat.mul_le_mul_left q ht)
       _ = 4 * q := by ring


/-- Local residue mask; `NeZero r` is exactly the positive-modulus restriction. -/
noncomputable def goodResid (r : ℕ) [NeZero r] : Finset (ZMod r × ZMod r) := by
  classical
  exact Finset.univ.filter fun z => IsCoprime z.1 z.2 ∧ F z.1 z.2 = 0 ∧
    ∀ h : 2 ∣ r, ZMod.castHom h (ZMod 2) z.1 ≠ ZMod.castHom h (ZMod 2) z.2

theorem mem_goodResid_iff {r : ℕ} [NeZero r] {z : ZMod r × ZMod r} : z ∈ goodResid r ↔
    IsCoprime z.1 z.2 ∧ F z.1 z.2 = 0 ∧
      ∀ h : 2 ∣ r, ZMod.castHom h (ZMod 2) z.1 ≠ ZMod.castHom h (ZMod 2) z.2 := by
  classical
  simp only [goodResid, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Signed integer input, with no size or nondegeneracy conditions. -/
theorem mem_goodResid_of_dvd {r : ℕ} [NeZero r] {m n : ℤ} (hc : IsCoprime m n)
    (hpar : m % 2 ≠ n % 2) (hd : (r : ℤ) ∣ F m n) : ((m : ZMod r), (n : ZMod r)) ∈ goodResid r := by
  refine mem_goodResid_iff.mpr ⟨hc.map (Int.castRingHom (ZMod r)), ?_, ?_⟩
  · simpa [F] using (ZMod.intCast_zmod_eq_zero_iff_dvd (F m n) r).2 hd
  · intro h heq
    exact hpar ((ZMod.intCast_eq_intCast_iff m n 2).mp (by simpa only [map_intCast] using heq))

/-- Componentwise reduction to a divisor. -/
def reducePair {s r : ℕ} (h : s ∣ r) (z : ZMod r × ZMod r) : ZMod s × ZMod s :=
  (ZMod.castHom h (ZMod s) z.1, ZMod.castHom h (ZMod s) z.2)

theorem reduce_mem {s r : ℕ} [NeZero r] [NeZero s] (h : s ∣ r) {z : ZMod r × ZMod r}
    (hz : z ∈ goodResid r) : reducePair h z ∈ goodResid s := by
  obtain ⟨hc, hf, hpar⟩ := mem_goodResid_iff.mp hz
  let f := ZMod.castHom h (ZMod s)
  refine mem_goodResid_iff.mpr ⟨hc.map f, (map_F f _ _).symm.trans (by rw [hf, map_zero]), ?_⟩
  intro hs heq
  have eq (x : ZMod r) : (ZMod.castHom hs (ZMod 2)) (f x) = ZMod.castHom (hs.trans h) (ZMod 2) x :=
    DFunLike.congr_fun (ZMod.castHom_comp hs h) x
  exact hpar (hs.trans h) ((eq z.1).symm.trans (heq.trans (eq z.2)))

/-- CRT injection (no independence or uniformity assumption on any sampled row). -/
theorem card_goodResid_mul_le {a b : ℕ} [NeZero a] [NeZero b] (hab : a.Coprime b) :
    (goodResid (a * b)).card ≤ (goodResid a).card * (goodResid b).card := by
  let ha := dvd_mul_right a b
  let hb := dvd_mul_left b a
  have hj {x y : ZMod (a * b)} (hx : ZMod.castHom ha (ZMod a) x = ZMod.castHom ha (ZMod a) y)
      (hy : ZMod.castHom hb (ZMod b) x = ZMod.castHom hb (ZMod b) y) : x = y := by
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective y
    apply (ZMod.chineseRemainder hab).injective
    simp only [map_intCast] at *
    exact Prod.ext hx hy
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun z => (reducePair ha z, reducePair hb z))
  · exact fun _ hz => Finset.mem_product.mpr ⟨reduce_mem ha hz, reduce_mem hb hz⟩
  · intro z _ w _ heq
    obtain ⟨hx, hy⟩ := Prod.mk.inj heq
    exact Prod.ext (hj (congrArg Prod.fst hx) (congrArg Prod.fst hy))
      (hj (congrArg Prod.snd hx) (congrArg Prod.snd hy))

theorem card_goodResid_two_pow_le {e : ℕ} (he : 0 < e) :
    (goodResid (2 ^ e)).card ≤ 4 * 2 ^ e := by
  apply card_le_of_two_axis
  intro z hz
  obtain ⟨hc, hf, hpar⟩ := mem_goodResid_iff.mp hz
  exact two_axis he hc hf (hpar _)

theorem card_goodResid_prime_pow_le {p e : ℕ} [NeZero (p ^ e)] (hp : p.Prime) (he : 0 < e) :
    (goodResid (p ^ e)).card ≤ 6 * p ^ e := by
  by_cases hodd : p = 2
  · subst p
    exact (card_goodResid_two_pow_le he).trans (Nat.mul_le_mul_right _ (by decide : 4 ≤ 6))
  have : IsCyclic (ZMod (p ^ e))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hodd e
  have hs := card_slopes_le (q := p ^ e)
  refine (card_le_of_lines _ (slopes (p ^ e)) ?_).trans (Nat.mul_le_mul_right _ (by omega))
  intro z hz
  obtain ⟨hc, hf, _⟩ := mem_goodResid_iff.mp hz
  exact onSix_prime_pow hp hodd he hc hf

/-- Finite density bound for every positive modulus, including `r = 1`. -/
theorem card_goodResid_le : ∀ (r : ℕ) [NeZero r], (goodResid r).card ≤ 6 ^ r.primeFactors.card * r := by
  apply Nat.recOnPosPrimePosCoprime
  · intro p e hp he _
    simpa [Nat.primeFactors_prime_pow he.ne' hp] using card_goodResid_prime_pow_le hp he
  · intro h
    exact False.elim (h.out rfl)
  · intro _
    simpa [Fintype.card_prod, ZMod.card] using (goodResid 1).card_le_univ
  · intro a b ha hb hab ia ib _
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    calc (goodResid (a * b)).card ≤ (goodResid a).card * (goodResid b).card := card_goodResid_mul_le hab
         _ ≤ (6 ^ a.primeFactors.card * a) * (6 ^ b.primeFactors.card * b) := Nat.mul_le_mul ia ib
         _ = 6 ^ (a * b).primeFactors.card * (a * b) := by
           rw [hab.primeFactors_mul, Finset.card_union_of_disjoint hab.disjoint_primeFactors, pow_add]; ring

/-- Conversion to an ordinary divisor envelope. -/
theorem six_pow_omega_le_divisors_cube {r : ℕ} (hr : r ≠ 0) :
    6 ^ r.primeFactors.card ≤ r.divisors.card ^ 3 := by
  rw [Nat.card_divisors hr, ← Finset.prod_pow, ← Finset.prod_const (b := 6)]
  apply Finset.prod_le_prod (by simp)
  intro p hp
  have h := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hr (Nat.dvd_of_mem_primeFactors hp)
  exact (by decide : 6 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left (by omega) 3)

theorem card_goodResid_le_divisors (r : ℕ) [NeZero r] : (goodResid r).card ≤ r.divisors.card ^ 3 * r :=
  (card_goodResid_le r).trans (Nat.mul_le_mul_right _ (six_pow_omega_le_divisors_cube (NeZero.ne r)))

#print axioms mem_goodResid_of_dvd
#print axioms reduce_mem
#print axioms onSix_prime_pow
#print axioms two_axis
#print axioms odd_prime_lines
#print axioms prime_lines
#print axioms card_goodResid_le
#print axioms card_goodResid_le_divisors

end Erdos773.FrameCongruence
