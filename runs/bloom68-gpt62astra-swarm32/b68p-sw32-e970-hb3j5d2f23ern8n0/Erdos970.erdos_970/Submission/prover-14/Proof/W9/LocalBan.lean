import FormalConjecturesUtil

/-!
# Local bans on an affine sieve row

On the row `n = n0 + m*s*j`, `t = t0 + sig*v*s*j`, the equality
`v*n - u = sig*m*t` prevents a zero of `t` from also hitting an off-center label.
`ban` records the forbidden `j` as natural representatives strictly below `p`.
The definition and membership tests do not require prime moduli or invertible slopes.
-/

namespace W9

/-- Natural representatives of the solutions of `c + k*r = b` modulo `p`. -/
def affineFiber (p : ℕ) (c k b : ZMod p) : Finset ℕ :=
  (Finset.range p).filter fun r => c + k * (r : ZMod p) = b

theorem mem_affineFiber {p r : ℕ} {c k b : ZMod p} :
    r ∈ affineFiber p c k b ↔ r < p ∧ c + k * (r : ZMod p) = b := by
  simp [affineFiber]

/-- An affine fiber with nonzero slope over the prime field consists of the indicated root. -/
theorem affineFiber_eq_singleton {p : ℕ} [Fact p.Prime] (c k b : ZMod p) (hk : k ≠ 0) :
    affineFiber p c k b = {((b - c) / k).val} := by
  ext r
  rw [mem_affineFiber, Finset.mem_singleton]
  constructor
  · rintro ⟨hr, h⟩
    have he : (r : ZMod p) = (b - c) / k := (eq_div_iff hk).mpr (by linear_combination h)
    rw [← he, ZMod.val_natCast_of_lt hr]
  · rintro rfl
    refine ⟨ZMod.val_lt _, ?_⟩
    rw [ZMod.natCast_zmod_val, mul_comm k, div_mul_cancel₀ _ hk, add_sub_cancel]

/-- The union of the active `t=0` and `n=a p` fibers. The center parameter `u` is
retained in the API for matching the row identity; computing either fiber needs only the row. -/
def ban (v m s : ℕ) : (u sig n0 t0 : ℤ) → (a : ℕ → ℤ) → (T : Finset ℕ) → (p : ℕ) → Finset ℕ :=
  fun _ sig n0 t0 a T p =>
    (if p ∣ v then ∅ else affineFiber p t0 ((sig : ZMod p) * v * s) 0) ∪
    (if p ∈ T then affineFiber p n0 ((m : ZMod p) * s) (a p) else ∅)

variable {v m s p : ℕ} {u sig n0 t0 : ℤ} {a : ℕ → ℤ} {T : Finset ℕ}

/-- A residue is forbidden exactly when it is in range and passes one of the two active tests. -/
theorem mem_ban {r : ℕ} :
    r ∈ ban v m s u sig n0 t0 a T p ↔ r < p ∧
      ((¬ p ∣ v ∧ (t0 : ZMod p) + (sig : ZMod p) * v * s * r = 0) ∨
       (p ∈ T ∧ (n0 : ZMod p) + (m : ZMod p) * s * r = a p)) := by
  by_cases hv : p ∣ v <;> by_cases hT : p ∈ T <;>
    simp [ban, hv, hT, mem_affineFiber, and_or_left]

theorem ban_subset_range : ban v m s u sig n0 t0 a T p ⊆ Finset.range p :=
  fun _ hr => Finset.mem_range.mpr (mem_ban.mp hr).1

/-- Membership for a field/ring element, in particular `x = (j : ZMod p)` for any integer `j`. -/
theorem val_mem_ban_iff (hp : p ≠ 0) (x : ZMod p) :
    x.val ∈ ban v m s u sig n0 t0 a T p ↔
      (¬ p ∣ v ∧ (t0 : ZMod p) + (sig : ZMod p) * v * s * x = 0) ∨
      (p ∈ T ∧ (n0 : ZMod p) + (m : ZMod p) * s * x = a p) := by
  let : NeZero p := ⟨hp⟩
  simp only [mem_ban, ZMod.val_lt, true_and, ZMod.natCast_zmod_val]

/-- Membership for the cast of an arbitrary (possibly negative) integer, without field notation
on the right. -/
theorem intCast_mem_ban_iff (hp : p ≠ 0) (j : ℤ) :
    (j : ZMod p).val ∈ ban v m s u sig n0 t0 a T p ↔
      (¬ p ∣ v ∧ (p : ℤ) ∣ t0 + sig * v * s * j) ∨
      (p ∈ T ∧ (p : ℤ) ∣ n0 + (m : ℤ) * s * j - a p) := by
  rw [val_mem_ban_iff hp]
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Int.cast_sub, sub_eq_zero]

/-- The same criterion for the natural representative obtained from integer remainder. -/
theorem emod_mem_ban_iff (hp : p ≠ 0) (j : ℤ) :
    (j % (p : ℤ)).toNat ∈ ban v m s u sig n0 t0 a T p ↔
      (¬ p ∣ v ∧ (p : ℤ) ∣ t0 + sig * v * s * j) ∨
      (p ∈ T ∧ (p : ℤ) ∣ n0 + (m : ℤ) * s * j - a p) := by
  let : NeZero p := ⟨hp⟩
  rw [← ZMod.val_intCast j, Int.toNat_natCast, intCast_mem_ban_iff hp]

/-- The hypotheses that are uniform in the step `s` and the tested prime `p`. There is no need
for an assumption about primes outside `T`, or about the size of the primes. -/
structure BanHyp (v m : ℕ) (u sig n0 t0 : ℤ) (a : ℕ → ℤ) (T : Finset ℕ) : Prop where
  sign : sig = 1 ∨ sig = -1
  row : (v : ℤ) * n0 - u = sig * m * t0
  off : ∀ p ∈ T, ¬ (p : ℤ) ∣ (v : ℤ) * a p - u
  not_dvd_m : ∀ p ∈ T, ¬ p ∣ m

/-- The compatibility at `j = 0` propagates along the entire row because `sig` is a sign. -/
theorem affine_row_identity (hsig : sig = 1 ∨ sig = -1)
    (hrow : (v : ℤ) * n0 - u = sig * m * t0) (j : ℤ) :
    (v : ℤ) * (n0 + (m : ℤ) * s * j) - u = sig * m * (t0 + sig * v * s * j) := by
  rcases hsig with rfl | rfl <;> linear_combination hrow

/-- An off-center fiber cannot meet the `t=0` fiber, even without invertibility assumptions. -/
theorem affineFibers_disjoint_of_off {b : ℤ} (hsig : sig = 1 ∨ sig = -1)
    (hrow : (v : ℤ) * n0 - u = sig * m * t0) (hoff : ¬ (p : ℤ) ∣ (v : ℤ) * b - u) :
    Disjoint (affineFiber p t0 ((sig : ZMod p) * v * s) 0)
      (affineFiber p n0 ((m : ZMod p) * s) b) := by
  apply Finset.disjoint_left.mpr
  intro r ht hn
  have h := congrArg (fun z : ℤ => (z : ZMod p)) (affine_row_identity (s := s) hsig hrow (r : ℤ))
  push_cast at h
  rw [(mem_affineFiber.mp hn).2, (mem_affineFiber.mp ht).2, mul_zero] at h
  apply hoff ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_)
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using h

/-- Each active affine test excludes one residue; when both are active the residues are distinct. -/
theorem ban_card (h : BanHyp v m u sig n0 t0 a T) (hp : p.Prime) (hs : ¬ p ∣ s) :
    (ban v m s u sig n0 t0 a T p).card = (if p ∣ v then 0 else 1) + (if p ∈ T then 1 else 0) := by
  let : Fact p.Prime := ⟨hp⟩
  have hs' : (s : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff s p).not.mpr hs
  have hsig : (sig : ZMod p) ≠ 0 := by rcases h.sign with e | e <;> simp [e]
  have ht (hv : ¬ p ∣ v) : (affineFiber p t0 ((sig : ZMod p) * v * s) 0).card = 1 := by
    have hv' := (ZMod.natCast_eq_zero_iff v p).not.mpr hv
    rw [affineFiber_eq_singleton _ _ _ (mul_ne_zero (mul_ne_zero hsig hv') hs'), Finset.card_singleton]
  have hn (hT : p ∈ T) : (affineFiber p n0 ((m : ZMod p) * s) (a p)).card = 1 := by
    have hm' := (ZMod.natCast_eq_zero_iff m p).not.mpr (h.not_dvd_m p hT)
    rw [affineFiber_eq_singleton _ _ _ (mul_ne_zero hm' hs'), Finset.card_singleton]
  by_cases hv : p ∣ v
  · by_cases hT : p ∈ T
    · simp [ban, hv, hT, hn hT]
    · simp [ban, hv, hT]
  · by_cases hT : p ∈ T
    · simp only [ban, if_neg hv, if_pos hT]
      rw [Finset.card_union_of_disjoint (affineFibers_disjoint_of_off h.sign h.row (h.off p hT)),
        ht hv, hn hT]
    · simp [ban, hv, hT, ht hv]

/-- The conditional density of the off-center test after imposing the `t` test at `p`.
The subtraction in the second denominator takes place in `ℝ`. -/
noncomputable def g (v p : ℕ) : ℝ :=
  if p ∣ v then 1 / (p : ℝ) else 1 / ((p : ℝ) - 1)

/-- The exact fraction of residues still allowed at one prime. -/
theorem ban_allowed_fraction (h : BanHyp v m u sig n0 t0 a T) (hp : p.Prime) (hs : ¬ p ∣ s) :
    1 - ((ban v m s u sig n0 t0 a T p).card : ℝ) / p =
      (if p ∣ v then 1 else 1 - 1 / (p : ℝ)) * (if p ∈ T then 1 - g v p else 1) := by
  rw [ban_card h hp hs]
  have hp_gt : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1 : (p : ℝ) - 1 ≠ 0 := (sub_pos.mpr hp_gt).ne'
  by_cases hv : p ∣ v <;> by_cases hT : p ∈ T <;> simp [g, hv, hT]
  field_simp
  ring

/-- Finite-product form for coupling: `P` can be any set of tested primes avoiding `s`;
only the off labels in `P ∩ T` contribute. -/
theorem prod_ban_allowed_fraction (h : BanHyp v m u sig n0 t0 a T) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hs : ∀ p ∈ P, ¬ p ∣ s) :
    (∏ p ∈ P, (1 - ((ban v m s u sig n0 t0 a T p).card : ℝ) / p)) =
      (∏ p ∈ P with ¬ p ∣ v, (1 - 1 / (p : ℝ))) * ∏ p ∈ P ∩ T, (1 - g v p) := by
  calc
    _ = ∏ p ∈ P, ((if p ∣ v then 1 else 1 - 1 / (p : ℝ)) *
        (if p ∈ T then 1 - g v p else 1)) :=
      Finset.prod_congr rfl fun p hp => ban_allowed_fraction h (hP p hp) (hs p hp)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_filter]; simp

theorem ban_card_le_two (h : BanHyp v m u sig n0 t0 a T) (hp : p.Prime) (hs : ¬ p ∣ s) :
    (ban v m s u sig n0 t0 a T p).card ≤ 2 := by
  rw [ban_card h hp hs]
  split <;> split <;> decide

/-- At `p = 2` the parity condition prevents a double ban; all larger primes exceed two. -/
theorem ban_card_lt (h : BanHyp v m u sig n0 t0 a T) (hp : p.Prime) (hs : ¬ p ∣ s)
    (hpar : (¬ 2 ∣ v) → 2 ∉ T) : (ban v m s u sig n0 t0 a T p).card < p := by
  by_cases h2 : p = 2
  · subst p
    rw [ban_card h hp hs]
    by_cases hv : 2 ∣ v
    · by_cases hT : 2 ∈ T <;> simp [hv, hT]
    · simp [hv, hpar hv]
  · exact (ban_card_le_two h hp hs).trans_lt (lt_of_le_of_ne hp.two_le (Ne.symm h2))

/-- In particular the choice `m = 2` automatically enforces the parity condition. -/
theorem ban_card_lt_of_two_dvd_m (h : BanHyp v m u sig n0 t0 a T) (hp : p.Prime)
    (hs : ¬ p ∣ s) (hm : 2 ∣ m) : (ban v m s u sig n0 t0 a T p).card < p :=
  ban_card_lt h hp hs fun _ hT => h.not_dvd_m 2 hT hm

end W9
