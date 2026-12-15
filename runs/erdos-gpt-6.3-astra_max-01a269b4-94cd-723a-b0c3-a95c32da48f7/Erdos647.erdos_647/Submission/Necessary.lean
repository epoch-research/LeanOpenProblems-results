import FormalConjecturesUtil

/-! # Divisor constraints on a possible witness for Erdős problem 647 -/

namespace Erdos647

open ArithmeticFunction.sigma

/-- The bound in the problem, expressed in terms of the distance `k` back from `n`. -/
def Fits (n : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k < n → (n - k).divisors.card ≤ k + 2

theorem fits_iff {n : ℕ} (hn : 0 < n) :
    Fits n ↔ (⨆ m : Fin n, m + σ 0 m) ≤ n + 2 := by
  have : NeZero n := ⟨hn.ne'⟩
  constructor
  · intro h
    refine ciSup_le fun m ↦ ?_
    change m.val + σ 0 m.val ≤ n + 2
    rw [ArithmeticFunction.sigma_zero_apply]
    by_cases hm : m.val = 0
    · simp [hm]
    have ht := m.isLt
    have he := h (n - m.val) (by omega) (by omega)
    rw [Nat.sub_sub_self ht.le] at he
    omega
  · intro h k hk hkn
    let f : Fin n → ℕ := fun m ↦ m.val + σ 0 m.val
    have ht := (le_ciSup (Set.finite_range f).bddAbove (⟨n - k, by omega⟩ : Fin n)).trans h
    change n - k + σ 0 (n - k) ≤ n + 2 at ht
    rw [ArithmeticFunction.sigma_zero_apply] at ht
    omega

/-- The divisors of `d` and their complementary divisors in `m` are disjoint. -/
theorem twice_card_divisors {d m : ℕ} (hd : d ∣ m) (hlt : d * d < m) :
    2 * d.divisors.card ≤ m.divisors.card := by
  have hm : m ≠ 0 := by omega
  let f : ℕ → ℕ := (m / ·)
  have hi : Set.InjOn f d.divisors := by
    intro a ha b hb he
    have ha' := (Nat.dvd_of_mem_divisors ha).trans hd
    have hb' := (Nat.dvd_of_mem_divisors hb).trans hd
    change m / a = m / b at he
    calc
      a = m / (m / a) := (Nat.div_div_self ha' hm).symm
      _ = m / (m / b) := by rw [he]
      _ = b := Nat.div_div_self hb' hm
  have hdis : Disjoint d.divisors (d.divisors.image f) := by
    rw [Finset.disjoint_left]
    intro a ha hi'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hi'
    have hl := Nat.mul_le_mul (Nat.divisor_le hb) (Nat.divisor_le ha)
    have he : b * f b = m := Nat.mul_div_cancel' ((Nat.dvd_of_mem_divisors hb).trans hd)
    omega
  have hu : d.divisors ∪ d.divisors.image f ⊆ m.divisors := by
    refine Finset.union_subset (Nat.divisors_subset_of_dvd hm hd) ?_
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd ((Nat.dvd_of_mem_divisors hb).trans hd), hm⟩
  have he := Finset.card_le_card hu
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_iff.mpr hi, ← two_mul] at he
  exact he

namespace Fits
variable {n : ℕ}

theorem limit (h : Fits n) (hn : 24 < n) (k d : ℕ)
    (hc : 0 < k ∧ k ≤ 24 ∧ k + 2 < 2 * d.divisors.card) (hd : d ∣ n - k) :
    n ≤ d * d + k := by
  by_contra! ht
  have hl := twice_card_divisors hd (by omega)
  have hu := h k hc.1 (lt_of_le_of_lt hc.2.1 hn)
  omega

/- The small numbers that arise before the bounds `d²+k` in `limit` are
passed.  Each triple records `n`, a shift `k`, and a divisor of `n-k`. -/
private def exceptions : List (ℕ × ℕ × ℕ) :=
  [(32, 2, 30), (36, 1, 5), (60, 4, 56), (48, 3, 45), (96, 1, 5),
   (168, 3, 165), (240, 2, 14), (312, 2, 10), (72, 2, 70), (144, 1, 11),
   (360, 3, 357), (720, 5, 715), (17640, 1, 31)]

private theorem not_exception (h : Fits n) : n ∉ exceptions.map Prod.fst := by
  have tab : exceptions.all (fun (x, k, d) ↦
      decide (0 < k ∧ k < x ∧ d ∣ x - k ∧
        (k + 2 < d.divisors.card ∨ (d * d < x - k ∧ k + 2 < 2 * d.divisors.card)))) := by
    decide +kernel
  intro hm
  obtain ⟨⟨x, k, d⟩, hmem, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hk, hlt, hd, hbad⟩ := of_decide_eq_true (List.all_eq_true.mp tab _ hmem)
  have hu := h k hk hlt
  rcases hbad with hbad | ⟨hdlt, hbad⟩
  · exact hbad.not_ge ((Finset.card_le_card
      (Nat.divisors_subset_of_dvd (Nat.sub_pos_of_lt hlt).ne' hd)).trans hu)
  · exact hbad.not_ge ((twice_card_divisors hd hdlt).trans hu)

private def test (t p : ℕ) (ks : List ℕ) : Bool :=
  (List.range p).all fun r ↦
    let k := ks[r]?.getD 0
    let d := k * p
    (r == 0) || (decide (0 < k ∧ k ≤ 24 ∧ k + 2 < 2 * d.divisors.card ∧
      d ∣ t * p ∧ (t * r) % d = k % d) &&
      (List.range ((d*d+k)/t+1)).all fun i ↦
        decide (i % p ≠ r ∨ t * i ≤ 24 ∨ t * i ∈ exceptions.map Prod.fst))

private theorem step (h : Fits n) (hn : 24 < n) {t : ℕ} (ht : t ∣ n) (p : ℕ)
    (ks : List ℕ) (htp : 0 < t ∧ 0 < p ∧ test t p ks = true) : t * p ∣ n := by
  obtain ⟨u, rfl⟩ := ht
  obtain ⟨ht, hp, htest⟩ := htp
  by_cases hr : u % p = 0
  · exact Nat.mul_dvd_mul_left t (Nat.dvd_of_mod_eq_zero hr)
  have htab := List.all_eq_true.mp htest (u % p) (List.mem_range.mpr (Nat.mod_lt u hp))
  let k := ks[u % p]?.getD 0
  let d := k * p
  simp only [hr, beq_iff_eq, Bool.or_eq_true, false_or, Bool.and_eq_true, decide_eq_true_eq] at htab
  obtain ⟨⟨hk, hk', hb, hd, he⟩, hcheck⟩ := htab
  have he' : t * (u % p) ≡ k [MOD d] := he
  have hu : u % p ≡ u [MOD p] := by simp [Nat.ModEq]
  have hmod : k ≡ t * u [MOD d] := he'.symm.trans ((hu.mul_left' t).of_dvd hd)
  have hle := h.limit hn k d ⟨hk, hk', hb⟩
    ((Nat.modEq_iff_dvd' (by omega : k ≤ t * u)).mp hmod)
  have hul : u < (d*d+k)/t + 1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ht).mpr (by rw [Nat.mul_comm]; exact hle))
  have hu' := of_decide_eq_true (List.all_eq_true.mp hcheck u (List.mem_range.mpr hul))
  exact False.elim (h.not_exception ((hu'.resolve_left (by simp)).resolve_left hn.not_ge))

/-- Successively rule out nonzero residues at powers of 2 and 3 and
at the primes 5, 7, 11, 13. Each list is indexed by the residue of the cofactor. -/
theorem dvd (h : Fits n) (hn : 24 < n) : 360360 ∣ n := by
  have a := h.step hn (one_dvd n) 2 [0,1] (by decide +kernel)
  have b := h.step hn a 2 [0,2] (by decide +kernel)
  have c := h.step hn b 3 [0,1,2] (by decide +kernel)
  have d := h.step hn c 2 [0,4] (by decide +kernel)
  have e := h.step hn d 3 [0,6,3] (by decide +kernel)
  have f := h.step hn e 5 [0,2,4,1,3] (by decide +kernel)
  have g := h.step hn f 7 [0,3,6,2,5,1,4] (by decide +kernel)
  have i := h.step hn g 11 [0,1,2,3,4,5,6,18,8,9,10] (by decide +kernel)
  exact h.step hn i 13 [0,4,8,12,3,20,24,2,6,10,1,5,9] (by decide +kernel)

/-- These shifts `k` all divide a witness, and satisfy `4 τ(k) > k+2`. -/
def shifts : List ℕ := [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 18, 20, 24]

theorem shift_spec (k : ℕ) (hk : k ∈ shifts) :
    0 < k ∧ k ≤ 24 ∧ k ∣ 360360 ∧ k + 2 < 4 * k.divisors.card := by
  have tab : shifts.all (fun s ↦ decide
      (0 < s ∧ s ≤ 24 ∧ s ∣ 360360 ∧ s + 2 < 4 * s.divisors.card)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp tab k hk)

theorem cut (h : Fits n) (hn : 24 < n) {k p : ℕ} (hk : k ∈ shifts)
    (hp : 1 < p) (hc : k.Coprime p) (hr : n % p = k % p) : n ≤ (k*p)*(k*p)+k := by
  obtain ⟨hk₀, hk₁, hdk, hk₂⟩ := shift_spec _ hk
  have hpc : 2 ≤ p.divisors.card := by
    have hs : ({1,p} : Finset ℕ) ⊆ p.divisors := by
      simp [Finset.insert_subset_iff, show p ≠ 0 by omega]
    have hl := Finset.card_le_card hs
    rw [Finset.card_pair hp.ne] at hl
    exact hl
  have hd : p ∣ n - k := (Nat.modEq_iff_dvd' (by omega : k ≤ n)).mp hr.symm
  apply h.limit hn k (k*p) _ (hc.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_sub (hdk.trans (h.dvd hn)) (dvd_refl k)) hd)
  rw [hc.card_divisors_mul]
  exact ⟨hk₀, hk₁, by nlinarith⟩

end Fits
end Erdos647
