import Submission.FlowDefs

/-! Decoding a block by routing nonnegative integral mass along its site updates. -/
namespace Erdos1Flow

/-- A cloud lists the sites of its units of mass, including multiplicities. -/
private def tally (xs : List ℤ) (f : ℤ → ℤ) : ℤ := (xs.map f).sum

private theorem tally_cons (x : ℤ) (xs : List ℤ) (f : ℤ → ℤ) :
    tally (x :: xs) f = f x + tally xs f := rfl

private theorem tally_append (xs ys : List ℤ) (f : ℤ → ℤ) :
    tally (xs ++ ys) f = tally xs f + tally ys f := by
  simp [tally]

private theorem tally_replicate (n : ℕ) (x : ℤ) (f : ℤ → ℤ) :
    tally (List.replicate n x) f = (n : ℤ) * f x := by
  simp [tally]

private theorem tally_one (xs : List ℤ) : tally xs (fun _ => 1) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [tally_cons, ih]; simp [add_comm]

private theorem tally_id (xs : List ℤ) : tally xs id = xs.sum := by
  simp [tally]

/-- Group together the mass at the pivot, keeping the other units unchanged. -/
private theorem group_pivot (xs : List ℤ) (v : ℤ) :
    ∃ (n : ℕ) (r : List ℤ), v ∉ r ∧
      ∀ f : ℤ → ℤ, tally xs f = (n : ℤ) * f v + tally r f := by
  induction xs with
  | nil => exact ⟨0, [], by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨n, r, hr, h⟩ := ih
    by_cases hx : x = v
    · subst x
      refine ⟨n + 1, r, hr, fun f => ?_⟩
      rw [tally_cons, h]
      push_cast
      ring
    · refine ⟨n, x :: r, by simp [Ne.symm hx, hr], fun f => ?_⟩
      rw [tally_cons, h, tally_cons]
      ring

private theorem pot_off_pivot (d v : ℤ) (vs r : List ℤ) (hr : v ∉ r) :
    tally r (pot d (v :: vs)) = 2 * tally r (pot d vs) := by
  induction r with
  | nil => simp [tally]
  | cons x r ih =>
    have hx : x ≠ v := fun he => hr (by simp [he])
    have hr' : v ∉ r := fun he => hr (List.mem_cons_of_mem _ he)
    rw [tally_cons, tally_cons, ih hr', pot, if_neg hx]
    ring

private def tailDot (d : ℤ) (vs : List ℤ) (a : Fin vs.length → ℤ) : ℤ :=
  ∑ i, weights d vs i * a i

private theorem sum_sites_cons {v : ℤ} {vs : List ℤ} (a : Fin (v :: vs).length → ℤ) :
    (∑ i, a i) = a 0 + ∑ i : Fin vs.length, a i.succ :=
  Fin.sum_univ_succ (n := vs.length) a

private theorem tailDot_cons (d v : ℤ) (vs : List ℤ) (a : Fin (v :: vs).length → ℤ) :
    tailDot d (v :: vs) a = bias d vs v * a 0 + 2 * tailDot d vs (fun i => a i.succ) := by
  unfold tailDot
  rw [sum_sites_cons, Finset.mul_sum]
  simp [weights, mul_assoc]

/-- In the undivided equation the nonpivot cloud and the future dot product
are doubled. Odd bias therefore forces the pivot mass and digit to have the
same parity. The two integral children are nonnegative since the digit is
ternary and the parent is nonnegative. -/
private theorem split_pivot {n a p m r t q : ℤ} (hn : 0 ≤ n) (ha : |a| ≤ 1)
    (ho : Odd (p - m))
    (he : n * (p + m) + 2 * r + ((p - m) * a + 2 * t) = q * 2) :
    ∃ u w : ℕ, (u : ℤ) + w = n ∧ (u : ℤ) - w = a := by
  obtain ⟨b, hb⟩ := ho
  let u := q - r - t - n * (b + m) - b * a
  have hu : n + a = 2 * u := by
    dsimp [u]
    linear_combination he - (n + a) * hb
  have ha' := abs_le.mp ha
  exact ⟨u.toNat, (n - u).toNat, by omega, by omega⟩

/-- Route all the digits. At the terminal time we know the number of units,
the sum of their positions, and the mass on bad sites. The digit bound by
cloud size also records that an empty cloud cannot emit a nonzero digit. -/
private theorem route {d : ℤ} {vs : List ℤ} (hv : Valid d vs) (xs : List ℤ)
    (a : Fin vs.length → ℤ) (ha : ∀ i, |a i| ≤ 1) {k : ℤ}
    (h : tally xs (pot d vs) + tailDot d vs a = k * (2 : ℤ) ^ vs.length) :
    ∃ ys : List ℤ, ys.length = xs.length ∧ ys.sum = xs.sum + ∑ i, a i ∧
      tally ys (pot d []) = k ∧ ∀ i, |a i| ≤ (xs.length : ℤ) := by
  induction vs generalizing xs with
  | nil =>
    exact ⟨xs, rfl, by simp, by simpa [tailDot] using h, fun i => Fin.elim0 i⟩
  | cons v vs ih =>
    let b : Fin vs.length → ℤ := fun i => a i.succ
    obtain ⟨n, rest, hoff, hold⟩ := group_pivot xs v
    have he : (n : ℤ) * (pot d vs (v+1) + pot d vs (v-1)) + 2 * tally rest (pot d vs) +
        ((pot d vs (v+1) - pot d vs (v-1)) * a 0 + 2 * tailDot d vs b) =
        k * (2 : ℤ) ^ vs.length * 2 := by
      rw [hold, pot_off_pivot d v vs rest hoff, tailDot_cons] at h
      simpa only [pot, if_true, bias, List.length_cons, pow_succ, ← mul_assoc] using h
    obtain ⟨u, w, hsum, hdiff⟩ := split_pivot (by positivity) (ha 0) hv.1 he
    let next := List.replicate u (v+1) ++ List.replicate w (v-1) ++ rest
    have hnew (f : ℤ → ℤ) : tally next f =
        (u : ℤ) * f (v+1) + (w : ℤ) * f (v-1) + tally rest f := by
      simp only [next, tally_append, tally_replicate, add_assoc]
    have hrec : tally next (pot d vs) + tailDot d vs b = k * (2 : ℤ) ^ vs.length := by
      rw [hnew]
      rw [← hsum, ← hdiff] at he
      have ht : 2 * ((u : ℤ) * pot d vs (v+1) + (w : ℤ) * pot d vs (v-1) +
          tally rest (pot d vs) + tailDot d vs b) = 2 * (k * (2 : ℤ) ^ vs.length) := by
        linear_combination he
      omega
    have holdlen : (xs.length : ℤ) = (n : ℤ) + rest.length := by
      simpa only [tally_one, mul_one] using hold (fun _ => 1)
    have hnextlen : (next.length : ℤ) = (u : ℤ) + w + rest.length := by
      simpa only [tally_one, mul_one] using hnew (fun _ => 1)
    have hlen' : next.length = xs.length := by omega
    have hpos' : next.sum = xs.sum + a 0 := by
      have ho := hold id
      have hn := hnew id
      simp only [tally_id, id_eq] at ho hn
      rw [← hsum] at ho
      rw [hn, ho, ← hdiff]
      ring
    obtain ⟨ys, hlen, hpos, hbad, hbound⟩ := ih hv.2 next b (fun i => ha i.succ) hrec
    refine ⟨ys, hlen.trans hlen', ?_, hbad, ?_⟩
    · rw [hpos, hpos', sum_sites_cons a]
      simp only [b, add_assoc]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · apply abs_le.mpr
        omega
      · simpa only [hlen'] using hbound j

private theorem bad_nonneg (d : ℤ) (xs : List ℤ) : 0 ≤ tally xs (pot d []) := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [tally_cons, pot]
    split <;> omega

/-- Orient the initial mass to be nonnegative. The final bad mass is `k`, so
`z 0` is a sum of two nonnegative integers. A nonempty cloud must thus be a
single unit with zero bad mass, and its final position records the digit sum. -/
private theorem decode_nonneg {d : ℤ} {vs : List ℤ} (hv : Valid d vs)
    (z : Fin (vs.length + 1) → ℤ) (hz : ∀ i, |z i| ≤ 1) {k : ℤ}
    (hk : (∑ i, blockWeights d vs i * z i) = radix d vs * k) (hF : 0 ≤ z 0 - k) :
    k = 0 ∧ ((∀ i, z i = 0) ∨ |∑ i, z i| = d) := by
  let xs := List.replicate (z 0 - k).toNat (1 : ℤ)
  let a : Fin vs.length → ℤ := fun i => z i.succ
  have he : tally xs (pot d vs) + tailDot d vs a = k * (2 : ℤ) ^ vs.length := by
    rw [Fin.sum_univ_succ] at hk
    simp only [blockWeights, Fin.cons_zero, Fin.cons_succ, radix] at hk
    simp only [xs, tally_replicate, Int.toNat_of_nonneg hF, tailDot, a]
    linear_combination hk
  obtain ⟨ys, hlen, hpos, hbad, hbound⟩ := route hv xs a (fun i => hz i.succ) he
  have hk' : 0 ≤ k := hbad ▸ bad_nonneg d ys
  have hlen' : (ys.length : ℤ) = z 0 - k := by
    rw [hlen]
    simp only [xs, List.length_replicate, Int.toNat_of_nonneg hF]
  simp only [xs, List.length_replicate, Int.toNat_of_nonneg hF] at hbound
  simp only [xs, List.sum_replicate, nsmul_eq_mul, mul_one, Int.toNat_of_nonneg hF] at hpos
  have hz0 := (abs_le.mp (hz 0)).2
  by_cases hzero : z 0 - k = 0
  · have hnil : ys = [] := List.length_eq_zero_iff.mp (by omega)
    have hk0 : k = 0 := by simpa [hnil, tally] using hbad.symm
    refine ⟨hk0, Or.inl (Fin.cases (by omega) (fun i => ?_))⟩
    simpa only [a, hzero, abs_nonpos_iff] using hbound i
  · have hk0 : k = 0 := by omega
    have hl : ys.length = 1 := by omega
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hl
    have hx : |x| = d := by
      by_contra hn
      simp [tally, pot, hn, hk0] at hbad
    have hpos' : x = z 0 + ∑ i, a i := by simpa [hk0] using hpos
    refine ⟨hk0, Or.inr ?_⟩
    rw [Fin.sum_univ_succ]
    exact (congrArg abs hpos'.symm).trans hx

theorem block_kernel (d : ℤ) (vs : List ℤ) (hv : Valid d vs)
    (z : Fin (vs.length + 1) → ℤ) (hz : ∀ i, |z i| ≤ 1)
    (hq : radix d vs ∣ (∑ i, blockWeights d vs i * z i)) :
    (∑ i, blockWeights d vs i * z i) = 0 ∧ ((∀ i, z i = 0) ∨ |∑ i, z i| = d) := by
  obtain ⟨k, hk⟩ := hq
  suffices h : k = 0 ∧ ((∀ i, z i = 0) ∨ |∑ i, z i| = d) by
    exact ⟨by rw [hk, h.1, mul_zero], h.2⟩
  by_cases hF : 0 ≤ z 0 - k
  · exact decode_nonneg hv z hz hk hF
  · have hminus : (∑ i, blockWeights d vs i * (-z i)) = radix d vs * (-k) := by
      simp only [mul_neg, Finset.sum_neg_distrib, hk]
    obtain ⟨hk0, hrest⟩ := decode_nonneg hv (fun i => -z i) (fun i => by simpa using hz i)
      hminus (by omega)
    exact ⟨by omega, by simpa only [neg_eq_zero, Finset.sum_neg_distrib, abs_neg] using hrest⟩

end Erdos1Flow
