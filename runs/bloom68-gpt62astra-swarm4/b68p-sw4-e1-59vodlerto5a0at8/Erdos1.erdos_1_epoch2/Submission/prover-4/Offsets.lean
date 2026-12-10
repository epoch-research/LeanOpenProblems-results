import FormalConjecturesUtil

/-!
# Coprime offsets for affine forms

Choose distinct prime offsets above all the input data. A common prime divisor
of two forms must divide their cross determinant, independent of the parameter.
A factorial makes the parameter a multiple of every nonzero such determinant.
-/

namespace E1Counter

private theorem offset_cross_ne_zero {u x v y : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hxy : x ≠ y) (hu : 0 < u) (hux : u < x) : (u : ℤ) * y - (v : ℤ) * x ≠ 0 := by
  intro h
  have heq : u * y = v * x := by exact_mod_cast sub_eq_zero.mp h
  have hdiv : x ∣ u * y := heq ▸ Nat.dvd_mul_left x v
  rcases hx.dvd_mul.mp hdiv with hxu | hxy'
  · exact Nat.not_dvd_of_pos_of_lt hu hux hxu
  · exact hxy ((Nat.prime_dvd_prime_iff_eq hx hy).mp hxy')

private theorem dvd_offset_cross {p t u x v y : ℕ}
    (hx : p ∣ t * u + x) (hy : p ∣ t * v + y) :
    p ∣ ((u : ℤ) * y - (v : ℤ) * x).natAbs := by
  apply Int.natCast_dvd.mp
  have heq : (u : ℤ) * y - (v : ℤ) * x =
      (u : ℤ) * ((t * v + y : ℕ) : ℤ) - (v : ℤ) * ((t * u + x : ℕ) : ℤ) := by
    push_cast
    ring
  rw [heq]
  exact dvd_sub ((Int.natCast_dvd_natCast.mpr hy).mul_left _)
    ((Int.natCast_dvd_natCast.mpr hx).mul_left _)

/-- One positive period works for every multiple `t`, simultaneously giving
coprimality with `Q`, with the individual `k i`, and between distinct forms. -/
theorem exists_coprime_offsets (L Q : ℕ) (hQ : 0 < Q)
    (d : Fin L → ℕ) (hd : ∀ i, 0 < d i) (k : Fin L → ℤ) (hk : ∀ i, k i ≠ 0) :
    ∃ b : Fin L → ℕ, ∃ W : ℕ, 0 < W ∧ (∀ i, 0 < b i) ∧ ∀ t : ℕ, W ∣ t →
      let q := fun i => t * d i + b i
      (∀ i, Nat.Coprime (q i) Q) ∧ (∀ i, Nat.Coprime (q i) (k i).natAbs) ∧
        Pairwise (fun i j => Nat.Coprime (q i) (q j)) := by
  classical
  let B := max Q (Finset.univ.sup fun i => max (d i) (k i).natAbs)
  have hbound (i : Fin L) : max (d i) (k i).natAbs ≤ B :=
    (Finset.le_sup (f := fun j => max (d j) (k j).natAbs) (Finset.mem_univ i)).trans
      (le_max_right ..)
  let b (i : Fin L) := Nat.nth Nat.Prime (B + i.val)
  have hb (i : Fin L) : (b i).Prime := Nat.prime_nth_prime _
  have hlarge (i : Fin L) : B < b i :=
    lt_of_lt_of_le (by omega : B < B + i.val + 2) (Nat.add_two_le_nth_prime _)
  have hinj : Function.Injective b := fun i j h =>
    Fin.ext (Nat.add_left_cancel (Nat.nth_injective Nat.infinite_setOfPred_prime h))
  let D (a : Fin L × Fin L) := ((d a.1 : ℤ) * b a.2 - (d a.2 : ℤ) * b a.1).natAbs
  let M := max B (Finset.univ.sup D)
  refine ⟨b, M.factorial, Nat.factorial_pos _, fun i => (hb i).pos, ?_⟩
  intro t ht
  have dvd_t (n : ℕ) (hn : 0 < n) (hnM : n ≤ M) : n ∣ t :=
    (Nat.dvd_factorial hn hnM).trans ht
  have hsmall (i : Fin L) (n : ℕ) (hn : 0 < n) (hnB : n ≤ B) :
      Nat.Coprime (t * d i + b i) n := by
    apply (Nat.add_coprime_iff_right ((dvd_t n hn (hnB.trans (le_max_left ..))).mul_right _)).mpr
    exact (hb i).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn (hnB.trans_lt (hlarge i)))
  refine ⟨fun i => hsmall i Q hQ (le_max_left ..),
    fun i => hsmall i _ (Int.natAbs_pos.mpr (hk i)) ((le_max_right ..).trans (hbound i)), ?_⟩
  intro i j hij
  apply Nat.coprime_of_dvd
  intro p hp hpi hpj
  have hDpos : 0 < D (i, j) := Int.natAbs_pos.mpr <|
    offset_cross_ne_zero (hb i) (hb j) (hinj.ne hij) (hd i)
      (((le_max_left ..).trans (hbound i)).trans_lt (hlarge i))
  have hD : p ∣ D (i, j) := dvd_offset_cross hpi hpj
  have hpt : p ∣ t := hD.trans <| dvd_t _ hDpos
    ((Finset.le_sup (f := D) (Finset.mem_univ (i, j))).trans (le_max_right ..))
  have heq (a : Fin L) (ha : p ∣ t * d a + b a) : p = b a :=
    (Nat.prime_dvd_prime_iff_eq hp (hb a)).mp ((Nat.dvd_add_iff_right (hpt.mul_right _)).mpr ha)
  exact hij (hinj ((heq i hpi).symm.trans (heq j hpj)))

end E1Counter
