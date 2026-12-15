import Submission.Masks
import Mathlib.Tactic.Ring

/-!
The 2-adic information in one progression determines three columns, including
parity of the 2-adic valuation and the two character bits of the odd part.
-/

namespace Erdos672.Masks

variable {k i j n d x y : ℕ}

/-- Encode a nonzero square class using the three bits:
parity of valuation, the exponents of 3 and 5 in the odd unit modulo 8. -/
def code (v a b : Bool) : ℕ := 8 * v.toNat + 1 + 2 * a.toNat + 4 * b.toNat

theorem code_bits (v a b : Bool) : (code v a b).testBit 3 = v ∧
    (code v a b).testBit 1 = a ∧ (code v a b).testBit 2 = b := by
  cases v <;> cases a <;> cases b <;> decide

/-- Read the code from a residue modulo 128. Zero means insufficient precision. -/
def core (x : ℕ) : ℕ :=
  let r := x % 128
  if r % 2 == 1 then r % 8 else
  if r % 4 == 2 then 8 + r / 2 % 8 else
  if r % 8 == 4 then r / 4 % 8 else
  if r % 16 == 8 then 8 + r / 8 % 8 else
  if r % 32 == 16 then r / 16 % 8 else 0

private theorem core_congr (h : x ≡ y [MOD 128]) : core x = core y := by
  change x % 128 = y % 128 at h
  unfold core
  rw [h]

private theorem core_zero (h : core x = 0) : 32 ∣ x := by
  have hc : (List.range 128).all (fun r => core r != 0 || r % 32 == 0) := by decide +kernel
  have ha := List.all_eq_true.mp hc _ (List.mem_range.mpr (Nat.mod_lt x (by decide : 0 < 128)))
  rw [core_congr (Nat.mod_modEq _ _), h, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 128)] at ha
  simpa [Nat.dvd_iff_mod_eq_zero] using ha

private theorem core_odd (h : x % 2 = 1) : core x = x % 8 := by
  unfold core
  simp [Nat.mod_mod_of_dvd x (by decide : 2 ∣ 128), h, Nat.mod_mod_of_dvd x (by decide : 8 ∣ 128)]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem sqTable : (List.range 128).all fun a =>
    (List.range 128).all fun b => core (a * (b ^ 2)) == 0 || core (a * (b ^ 2)) == core a := by
  decide +kernel

private theorem core_sq (h : core (x * y ^ 2) ≠ 0) : core (x * y ^ 2) = core x := by
  have ha := List.all_eq_true.mp (List.all_eq_true.mp sqTable _
    (List.mem_range.mpr (Nat.mod_lt x (by decide : 0 < 128)))) _
    (List.mem_range.mpr (Nat.mod_lt y (by decide : 0 < 128)))
  rw [core_congr ((Nat.mod_modEq x 128).mul ((Nat.mod_modEq y 128).pow 2)),
    core_congr (Nat.mod_modEq x 128)] at ha
  simpa [h] using ha

private def oddList := (List.range 4).map fun i => 2*i+1
private def evenList := (List.range 4).map fun i => 2*i

/-- Normalize an odd common difference by scaling by an odd square.
For even difference all terms are odd, and residues mod 8 are enough. -/
private def pairs :=
  (oddList.flatMap fun D => (List.range 128).map fun N => (N,D)) ++
  (oddList.flatMap fun N => evenList.map fun D => (N,D))

private theorem normalize (hd : d % 2 = 1) : ∃ D ∈ oddList, ∃ t, D ≡ d * t ^ 2 [MOD 128] := by
  have chk : (List.range 128).all fun r => r % 2 != 1 ||
      oddList.any fun D => (List.range 64).any fun t => D == r * t ^ 2 % 128 := by
    decide +kernel
  have hr := List.all_eq_true.mp chk _ (List.mem_range.mpr (Nat.mod_lt d (by decide : 0 < 128)))
  simp only [Nat.mod_mod_of_dvd d (by decide : 2 ∣ 128), hd, bne_self_eq_false, Bool.false_or,
    List.any_eq_true, beq_iff_eq] at hr
  obtain ⟨D, hD, t, _, ht⟩ := hr
  refine ⟨D, hD, t, ?_⟩
  rw [ht]
  exact (Nat.mod_modEq _ _).trans ((Nat.mod_modEq d 128).mul_right _)

private def reads (k n d N D : ℕ) : Prop :=
  ∀ i < k, core (N + i * D) ≠ 0 → core (N + i * D) = core (label 2 (n + i * d))

private theorem read_pair (k : ℕ) (hn : 0 < n) (hc : n.Coprime d) :
    ∃ N D, (N,D) ∈ pairs ∧ (N % 2 = 1 ∨ D % 2 = 1) ∧ reads k n d N D := by
  rcases Nat.mod_two_eq_zero_or_one d with hd | hd
  · have hn' : n % 2 = 1 := by
      have hco := hc.of_dvd_right (Nat.dvd_iff_mod_eq_zero.mpr hd)
      exact Nat.odd_iff.mp (Nat.coprime_two_right.mp hco)
    have hN : n % 8 ∈ oddList := by
      have : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> decide
    have hD : d % 8 ∈ evenList := by
      have : d % 8 = 0 ∨ d % 8 = 2 ∨ d % 8 = 4 ∨ d % 8 = 6 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> decide
    refine ⟨n%8, d%8, List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨n%8, hN, List.mem_map.mpr ⟨_, hD, rfl⟩⟩), .inl (by omega), ?_⟩
    intro i _ hi
    have h1 : (n + i*d) % 2 = 1 := by rw [Nat.add_mod, Nat.mul_mod, hd, hn']; simp
    have h2 : (n%8 + i*(d%8)) % 2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod_of_dvd n (by decide : 2 ∣ 8),
        Nat.mod_mod_of_dvd d (by decide : 2 ∣ 8), hd, hn']; simp
    have he : core (n%8 + i*(d%8)) = core (n + i*d) := by
      rw [core_odd h1, core_odd h2]
      exact (Nat.mod_modEq n 8).add ((Nat.mod_modEq d 8).mul_left _)
    obtain ⟨y, hy⟩ := label_spec 2 (Nat.add_pos_left hn (i*d))
    rw [he] at hi ⊢
    rw [hy] at hi
    exact (congrArg core hy).trans (core_sq hi)
  · obtain ⟨D, hD, t, ht⟩ := normalize hd
    let N := n * t^2 % 128
    have hN : N < 128 := Nat.mod_lt _ (by decide)
    refine ⟨N, D, List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨D, hD, List.mem_map.mpr ⟨_, List.mem_range.mpr hN, rfl⟩⟩), .inr ?_, ?_⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hD; omega
    intro i _ hi
    obtain ⟨y, hy⟩ := label_spec 2 (Nat.add_pos_left hn (i*d))
    have hm : N + i * D ≡ label 2 (n + i*d) * (y*t)^2 [MOD 128] := by
      have hx : n*t^2 + i*(d*t^2) = label 2 (n + i*d) * (y*t)^2 := by
        calc _ = (n+i*d)*t^2 := by ring
             _ = _ := by rw [mul_pow, ← mul_assoc, ← hy]
      rw [← hx]
      exact (Nat.mod_modEq _ _).add (ht.mul_left i)
    rw [core_congr hm] at hi ⊢
    exact core_sq hi

private theorem unique (h : n % 2 = 1 ∨ d % 2 = 1) (hi : i < 32) (hj : j < 32)
    (hx : core (n + i*d) = 0) (hy : core (n + j*d) = 0) : i = j := by
  have hx' := core_zero hx
  have hy' := core_zero hy
  have hd : d % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one d with he | he
    · have ht : (n + i*d) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_trans (by decide : 2 ∣ 32) hx')
      rw [Nat.add_mod, Nat.mul_mod, he] at ht
      omega
    · exact he
  have hc : d.Coprime 32 := (Nat.coprime_pow_right_iff (by decide : 0 < 5) d 2).mpr
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hd))
  have hf (a b : ℕ) (ha : 32 ∣ n + a*d) (hb : 32 ∣ n + b*d) (hab : a ≤ b) : 32 ∣ b-a := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [add_mul, ← add_assoc] at hb
    rw [Nat.add_sub_cancel_left]
    exact hc.symm.dvd_of_dvd_mul_right ((Nat.dvd_add_iff_right ha).mpr hb)
  rcases le_total i j with hl | hl
  · have := hf i j hx' hy' hl; omega
  · have := hf j i hy' hx' hl; omega

structure State where
  two : ℕ
  alpha : ℕ
  beta : ℕ
  deriving Repr

private def gaps (k N D : ℕ) := bits k fun i => core (N + i*D) == 0

private def readBit (k N D t : ℕ) :=
  fill k (gaps k N D) (bits k fun i => (core (N + i*D)).testBit t)

private def state (k : ℕ) (z : ℕ × ℕ) : State :=
  ⟨readBit k z.1 z.2 3, readBit k z.1 z.2 1, readBit k z.1 z.2 2⟩

def states (k : ℕ) : List State := (pairs.map (state k)).filter fun s =>
  !(par k s.two || par k s.alpha || par k s.beta)

private theorem recover {N D t v : ℕ} (hk : k ≤ 32) (h : N % 2 = 1 ∨ D % 2 = 1)
    (hr : reads k n d N D) (hs : Short k v) (hp : par k v = false)
    (he : ∀ i < k, (core (label 2 (n + i*d))).testBit t = v.testBit i) :
    readBit k N D t = v := by
  have hz (i j : ℕ) (hi : (gaps k N D).testBit i) (hj : (gaps k N D).testBit j) : i = j := by
    simp only [gaps, bit_bits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi hj
    exact unique h (hi.1.trans_le hk) (hj.1.trans_le hk) hi.2 hj.2
  unfold readBit
  refine (fill_ok hs (short_bits _ _) hz hp ?_).1
  intro i hi hm
  have h0 : core (N + i*D) ≠ 0 := by simpa [gaps, bit_bits, hi] using hm
  simp only [bit_bits, hi, decide_true, Bool.true_and, hr i hi h0, he i hi]

/-- Match a progression to a state in the dyadic list. -/
theorem mem_states {a b v : ℕ} (hk : k ≤ 32) (hn : 0 < n) (hc : n.Coprime d)
    (sv : Short k v) (sa : Short k a) (sb : Short k b)
    (pv : par k v = false) (pa : par k a = false) (pb : par k b = false)
    (he : ∀ i < k, core (label 2 (n + i*d)) = code (v.testBit i) (a.testBit i) (b.testBit i)) :
    State.mk v a b ∈ states k := by
  obtain ⟨N, D, hz, h, hr⟩ := read_pair k hn hc
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(N,D), hz, ?_⟩, by simp [pv, pa, pb]⟩
  have hv := recover (t := 3) hk h hr sv pv (by intros i hi; rw [he i hi]; exact (code_bits ..).1)
  have ha := recover (t := 1) hk h hr sa pa (by intros i hi; rw [he i hi]; exact (code_bits ..).2.1)
  have hb := recover (t := 2) hk h hr sb pb (by intros i hi; rw [he i hi]; exact (code_bits ..).2.2)
  simp [state, hv, ha, hb]

end Erdos672.Masks
