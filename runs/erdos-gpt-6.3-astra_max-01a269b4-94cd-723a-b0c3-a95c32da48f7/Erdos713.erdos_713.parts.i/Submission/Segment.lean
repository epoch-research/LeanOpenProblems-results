import Submission.MixDef

/-!
# Products and proper segments of the six-letter word

A step at position `d*k + t` reads letter `d % 3` at index `t` for even `d`,
and at index `k-1-t` for odd `d`. For even `k` the latter reversal also
switches the parity of the projection relative to its index in the letter.
-/

namespace EP713
variable {k : ℕ} [NeZero k] {X C : Type}

/-- Full superletter P at the start of a block of length 6k. -/
def SuperMap (F : C → Equiv.Perm X) (a : Fin k → C) : Equiv.Perm X :=
  run (k := k) F k (fun _ => a)

namespace Segment

def row (d : ℕ) : Fin 3 := ⟨d % 3, Nat.mod_lt _ (by decide)⟩

/-- The coordinate of `Codes k C` read at position `p`. -/
def key (k : ℕ) [NeZero k] (p : ℕ) : Fin 3 × Fin k :=
  (row (p / k), if p / k % 2 = 0 then ⟨p % k, Nat.mod_lt _ (NeZero.pos k)⟩ else
    ⟨k-1-p%k, by have := NeZero.pos k; omega⟩)

lemma read_key (a : Codes k C) (p : ℕ) :
    readCenter a p = a (key k p).1 (key k p).2 := rfl

lemma key_block (d : ℕ) {t : ℕ} (ht : t < k) :
    key k (d*k + t) = (row d, if d % 2 = 0 then ⟨t, ht⟩ else ⟨k-1-t, by omega⟩) := by
  simp only [key, Nat.mul_comm d k, Nat.mul_add_div (NeZero.pos k),
    Nat.div_eq_of_lt ht, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

lemma read_block (a : Codes k C) (d : ℕ) {t : ℕ} (ht : t < k) :
    readCenter a (d*k + t) =
      a (row d) (if d % 2 = 0 then ⟨t, ht⟩ else ⟨k-1-t, by omega⟩) := by
  rw [read_key, key_block d ht]

lemma read_start (a : Codes k C) {t : ℕ} (ht : t < k) :
    readCenter a t = a 0 ⟨t, ht⟩ := by
  simpa only [zero_mul, zero_add, show row 0 = 0 by rfl, if_true] using read_block a 0 ht

lemma forward (F : C → Equiv.Perm X) (a : Codes k C) (d : ℕ) (hd : d % 2 = 0)
    (m : ℕ) (hm : m ≤ k) :
    run F (d*k + m) a = run (k := k) F m (fun _ => a (row d)) * run F (d*k) a := by
  induction m with
  | zero => simp [run]
  | succ m ih =>
    have hmk : m < k := hm
    have hp (c : C) : project F (d*k+m) c = project F m c := by
      have h : (d*k+m) % 2 = m % 2 := by
        rw [Nat.add_mod, Nat.mul_mod d k, hd]
        simp
      simp only [project, h]
    rw [Nat.add_succ, run, run, ih hmk.le,
      read_block a d hmk, if_pos hd, read_start _ hmk, hp, mul_assoc]

/-- In a reversed block the product of the first `m` steps removes the
last `m` factors from the full forward letter. -/
lemma backward (F : C → Equiv.Perm X) (he : k % 2 = 0) (a : Codes k C)
    (d : ℕ) (hd : d % 2 ≠ 0) (m : ℕ) (hm : m ≤ k) :
    run F (d*k + m) a = run (k := k) F (k-m) (fun _ => a (row d)) *
      (SuperMap F (a (row d)))⁻¹ * run F (d*k) a := by
  induction m with
  | zero => simp [SuperMap]
  | succ m ih =>
    have hmk : m < k := hm
    have hr : k-1-m < k := by omega
    have hp : project F (d*k+m) (readCenter a (d*k+m)) =
        (project F (k-1-m) (readCenter (k := k) (fun _ => a (row d)) (k-1-m)))⁻¹ := by
      rw [read_block a d hmk, if_neg hd, read_start _ hr]
      have h : (d*k+m) % 2 = 0 ↔ (k-1-m) % 2 ≠ 0 := by
        rw [Nat.add_mod, Nat.mul_mod d k, he, mul_zero]
        omega
      by_cases hz : (k-1-m) % 2 = 0 <;> simp [project, h, hz]
    rw [Nat.add_succ, run, hp, ih hmk.le,
      show k-m = k-1-m+1 by omega, run, show k-m.succ = k-1-m by omega]
    simp only [mul_assoc, inv_mul_cancel_left]

lemma block (F : C → Equiv.Perm X) (he : k % 2 = 0) (a : Codes k C) (d : ℕ) :
    run F ((d+1)*k) a = (if d % 2 = 0 then SuperMap F (a (row d)) else
      (SuperMap F (a (row d)))⁻¹) * run F (d*k) a := by
  rw [Nat.succ_mul]
  split
  · exact forward F a d ‹_› k le_rfl
  · simpa [run] using backward F he a d ‹_› k le_rfl

end Segment

/-- Six-letter factorization. -/
theorem run_full (F : C → Equiv.Perm X) (he : k % 2 = 0) (a : Codes k C) :
    run F (6*k) a =
      (SuperMap F (a 2))⁻¹ * SuperMap F (a 1) * (SuperMap F (a 0))⁻¹ *
         SuperMap F (a 2) * (SuperMap F (a 1))⁻¹ * SuperMap F (a 0) := by
  have h := Segment.block F he a
  rw [h 5, h 4, h 3, h 2, h 1, h 0]
  simp only [Nat.zero_mul, run, mul_one, mul_assoc]
  rfl

theorem run_first (F : C → Equiv.Perm X) (a : Codes k C) :
    run F k a = SuperMap F (a 0) := by
  simpa only [Nat.zero_mul, zero_add, run, mul_one, SuperMap, show Segment.row 0 = 0 by rfl] using
    Segment.forward F a 0 (by decide) k le_rfl

namespace Segment

/-- Distinct occurrences of one key lie three blocks apart, at complementary
local offsets. Thus each of P, Q, R has its own reflection formula. -/
lemma pair_positions {p q : ℕ} (hpq : p < q) (hq : q < 6*k) (h : key k p = key k q) :
    (p < k ∧ p + q + 1 = 4*k) ∨
    (k ≤ p ∧ p < 2*k ∧ p + q + 1 = 6*k) ∨
    (2*k ≤ p ∧ p < 3*k ∧ p + q + 1 = 8*k) := by
  have hpk := Nat.mod_lt p (NeZero.pos k)
  have hqk := Nat.mod_lt q (NeZero.pos k)
  have hp' : p = p/k*k + p%k := by rw [Nat.mul_comm, Nat.div_add_mod]
  have hq' : q = q/k*k + q%k := by rw [Nat.mul_comm, Nat.div_add_mod]
  have hle : p/k ≤ q/k := Nat.div_le_div_right hpq.le
  have hnonneg := Nat.zero_le (p/k)
  have hlt : q/k < 6 := (Nat.div_lt_iff_lt_mul (NeZero.pos k)).mpr hq
  simp only [key, row, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨hr, hc⟩ := h
  have hn : p/k ≠ q/k := by
    intro he
    rw [he] at hp' hc
    split at hc <;> simp only [Fin.mk.injEq] at hc <;> omega
  have hd : q/k = p/k + 3 := by omega
  have hs : p%k + q%k + 1 = k := by
    split_ifs at hc <;> simp only [Fin.mk.injEq] at hc <;> omega
  rw [hd, Nat.add_mul] at hq'
  have hdiv : p/k = 0 ∨ p/k = 1 ∨ p/k = 2 := by omega
  rcases hdiv with he | he | he <;> rw [he] at hp' hq' <;> omega

/-- In one half every position is unique. For an interval crossing the
midpoint, use the first position of the second P if its mate is too early,
the first position of R if its mate is too late, or the last position of
the second P if the interval reaches the end. -/
lemma single_position (i j : ℕ) (hlt : i < j) (hle : j ≤ 6*k) (hp : j-i < 6*k) :
    ∃ p, i ≤ p ∧ p < j ∧ ∀ q, i ≤ q → q < j → key k q = key k p → q = p := by
  have hk := NeZero.pos k
  obtain ⟨p, hip, hpj, hu⟩ : ∃ p : ℕ, i ≤ p ∧ p < j ∧
      (j ≤ 3*k ∨ 3*k ≤ i ∨ p = 3*k ∧ k ≤ i ∨
        p = 2*k ∧ j < 6*k ∨ p+1 = 4*k ∧ 0 < i) := by
    by_cases hs : j ≤ 3*k ∨ 3*k ≤ i
    · exact ⟨i, by omega⟩
    by_cases hd : k ≤ i
    · exact ⟨3*k, by omega⟩
    by_cases hend : j < 6*k
    · exact ⟨2*k, by omega⟩
    · exact ⟨4*k-1, by omega⟩
  refine ⟨p, hip, hpj, ?_⟩
  intro q hiq hqj hkey
  rcases lt_trichotomy q p with h | h | h
  · have := pair_positions h (hpj.trans_le hle) hkey
    omega
  · exact h
  · have := pair_positions h (hqj.trans_le hle) hkey.symm
    omega

lemma read_update (a : Codes k C) (p q : ℕ) (c : C) :
    readCenter (Function.update a (key k p).1
      (Function.update (a (key k p).1) (key k p).2 c)) q =
        if key k q = key k p then c else readCenter a q := by
  simp only [read_key, Prod.ext_iff]
  by_cases hu : (key k q).1 = (key k p).1 <;> simp [hu, Function.update_apply]

/-- Reading the same centers on `[i,j)` suffices for equality of the
relative products, even if earlier centers differ. -/
lemma relative_congr (F : C → Equiv.Perm X) {a b : Codes k C} {i j : ℕ} (hij : i ≤ j)
    (hread : ∀ q, i ≤ q → q < j → readCenter a q = readCenter b q) :
    run F j a * (run F i a)⁻¹ = run F j b * (run F i b)⁻¹ := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    rw [run, run, mul_assoc, mul_assoc, hread j hij (Nat.lt_succ_self j),
      ih (fun q hq hqj => hread q hq (Nat.lt_succ_of_lt hqj))]

lemma isolate (F : C → Equiv.Perm X) (b : Codes k C) (i p j : ℕ) :
    run F j b * (run F i b)⁻¹ =
      (run F j b * (run F (p+1) b)⁻¹) * project F p (readCenter b p) *
        (run F p b * (run F i b)⁻¹) := by
  rw [run, mul_inv_rev]
  simp only [mul_assoc, inv_mul_cancel_left]

end Segment

/-- Every proper interval has a single occurrence of some underlying center key. -/
theorem run_single (F : C → Equiv.Perm X) (he : k % 2 = 0) (i j : ℕ)
    (hlt : i < j) (hle : j ≤ 6*k) (hp : j-i < 6*k) :
    ∃ (u : Fin 3) (v : Fin k) (p : ℕ), ∀ a : Codes k C,
      ∃ x y : Equiv.Perm X, ∀ c,
        let b := Function.update a u (Function.update (a u) v c)
        run F j b * (run F i b)⁻¹ = x * project F p c * y := by
  have _ := he -- Key multiplicities do not depend on the parity of k.
  obtain ⟨p, hip, hpj, huniq⟩ := Segment.single_position i j hlt hle hp
  refine ⟨(Segment.key k p).1, (Segment.key k p).2, p, ?_⟩
  intro a
  refine ⟨run F j a * (run F (p+1) a)⁻¹, run F p a * (run F i a)⁻¹, ?_⟩
  intro c b
  have hread (q : ℕ) (hiq : i ≤ q) (hqj : q < j) (hne : q ≠ p) :
      readCenter b q = readCenter a q :=
    (Segment.read_update a p q c).trans (if_neg (fun h => hne (huniq q hiq hqj h)))
  have hcenter : readCenter b p = c := (Segment.read_update a p p c).trans (if_pos rfl)
  have hr := Segment.relative_congr F (a := b) (b := a) (Nat.succ_le_of_lt hpj)
    (fun q hpq hqj => hread q (by omega) hqj (by omega))
  have hl := Segment.relative_congr F (a := b) (b := a) hip
    (fun q hiq hqp => hread q hiq (hqp.trans hpj) hqp.ne)
  rw [Segment.isolate F b i p j, hr, hl, hcenter]

end EP713
