import Submission.Labels
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A two-way descent test for three squares with specified spacings. -/

namespace Erdos672.Triples

variable {A B m s q y : ℕ}

def Sq (n : ℕ) := ∃ z : ℕ, n = z ^ 2

def System (A B a b c w : ℕ) := 0 < a ∧ 0 < w ∧ b ^ 2 = a ^ 2 + A * w ^ 2 ∧
    c ^ 2 = a ^ 2 + B * w ^ 2

private def Quartic (A B m s : ℕ) := m * s * (m + A * s) * (m + B * s)

private def RationalSquares (A B m s : ℕ) := Sq (m * s) ∧ Sq ((m + A * s) * s) ∧
    Sq ((m + B * s) * s)

private theorem of_cp (hc : Nat.Coprime m s) (hs : Sq (m * s)) : Sq m := by
  obtain ⟨z, hz⟩ := hs
  exact exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.gcd_eq_one) hz

private theorem clear_one {x y g : ℕ} (hg : 0 < g) (h : Sq (x * g * (y * g))) : Sq (x * y) := by
  obtain ⟨z, hz⟩ := h
  exact cancel_power (by decide : 0 < 2) hg (show x * y * g ^ 2 = z ^ 2 by rw [← hz]; ring)

/-- Replacing `m/s` by its reduced form makes the rational squares integral. -/
private theorem clear_rat (hm : 0 < m) (hs : 0 < s) (h : RationalSquares A B m s) :
    ∃ a b c w, System A B a b c w ∧ c ^ 2 ≤ m + B * s := by
  obtain ⟨g, u, v, hg, hc, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left s hm)
  have hu := (Nat.mul_pos_iff_of_pos_right hg).mp hm
  have hv := (Nat.mul_pos_iff_of_pos_right hg).mp hs
  obtain ⟨hm, hA, hB⟩ := h
  have H := clear_one hg hm
  rw [← mul_assoc A v g, ← add_mul] at hA
  rw [← mul_assoc B v g, ← add_mul] at hB
  obtain ⟨a, ha⟩ := of_cp hc H
  rw [mul_comm] at H
  obtain ⟨w, hw⟩ := of_cp hc.symm H
  obtain ⟨b, hb⟩ := of_cp ((Nat.coprime_add_mul_right_left _ _ A).mpr hc) (clear_one hg hA)
  obtain ⟨c, he⟩ := of_cp ((Nat.coprime_add_mul_right_left _ _ B).mpr hc) (clear_one hg hB)
  refine ⟨a, b, c, w, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact Nat.pos_of_ne_zero (by rintro rfl; simp at ha; omega)
  · exact Nat.pos_of_ne_zero (by rintro rfl; simp at hw; omega)
  · rw [← ha, ← hw, hb]
  · rw [← ha, ← hw, he]
  · rw [← he, ← mul_assoc, ← add_mul]
    exact Nat.le_mul_of_pos_right _ hg

private theorem kernel_bound {x a b : ℕ} (hx : 0 < x) (hs : 0 < s) (hc : x.Coprime s)
    (hy : Nat.gcd x a ∣ A) (hz : Nat.gcd x b ∣ B) (ha : 0 < a) (hb : 0 < b)
    (h : x * ((a * b) * s) = q ^ 2) : label 2 x ∣ A * B := by
  have hd := label_two_dvd_other hx (Nat.mul_pos (Nat.mul_pos ha hb) hs) h
  have hx' := label_dvd 2 hx
  have hd' := (hc.of_dvd_left hx').dvd_of_dvd_mul_right hd
  exact (Nat.dvd_gcd hx' hd').trans ((Nat.gcd_mul_right_dvd_mul_gcd x a b).trans (mul_dvd_mul hy hz))

private theorem gcd_step (hc : m.Coprime s) : m.gcd (m + A * s) ∣ A := by
  have h := (Nat.dvd_add_iff_right (Nat.gcd_dvd_left m (m + A * s))).mpr
    (Nat.gcd_dvd_right _ _)
  exact (hc.of_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_right h

private theorem quartic_split (hm : 0 < m) (hs : 0 < s) (hc : m.Coprime s) (hAB : A < B)
    (h : Quartic A B m s = q ^ 2) :
    ∃ d e f i j k v : ℕ, m = d * i ^ 2 ∧ m + A * s = e * j ^ 2 ∧
      m + B * s = f * k ^ 2 ∧ s = v ^ 2 ∧ d ∣ A * B ∧ e ∣ A * (B - A) ∧ f ∣ B * (B - A) ∧
      Squarefree d ∧ Squarefree e ∧ Squarefree f ∧ Sq (d * e * f) := by
  have huv : 0 < m + A * s := by omega
  have hvw : 0 < m + B * s := by omega
  have ha := (Nat.coprime_add_mul_right_left m s A).mpr hc
  have hb := (Nat.coprime_add_mul_right_left m s B).mpr hc
  have hsv : Sq s := of_cp (hc.symm.mul_right (ha.symm.mul_right hb.symm))
    ⟨q, by rw [← h, Quartic]; ring⟩
  have hA := gcd_step (A := A) hc
  have hB := gcd_step (A := B) hc
  have hab := gcd_step (A := B - A) ha
  rw [add_assoc, ← add_mul, Nat.add_sub_of_le hAB.le] at hab
  have hd := kernel_bound hm hs hc hA hB huv hvw (by rw [← h, Quartic]; ring : _ = q ^ 2)
  rw [Nat.gcd_comm] at hA hB
  have he := kernel_bound huv hs ha hA hab hm hvw (by rw [← h, Quartic]; ring : _ = q ^ 2)
  rw [Nat.gcd_comm] at hab
  have hf := kernel_bound hvw hs hb hB hab hm huv (by rw [← h, Quartic]; ring : _ = q ^ 2)
  obtain ⟨i, hi⟩ := label_spec 2 hm
  obtain ⟨j, hj⟩ := label_spec 2 huv
  obtain ⟨k, hk⟩ := label_spec 2 hvw
  obtain ⟨v, hv⟩ := hsv
  refine ⟨_, _, _, i, j, k, v, hi, hj, hk, hv, hd, he, hf, label_sqfree _, label_sqfree _,
    label_sqfree _, ?_⟩
  have hi' : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; simp at hi; omega)
  have hj' : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at hj; omega)
  have hk' : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk; omega)
  have hv' : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; simp at hv; omega)
  refine cancel_power (q := q) (by decide : 0 < 2)
    (Nat.mul_pos (Nat.mul_pos hi' hv') (Nat.mul_pos hj' hk')) ?_
  conv_rhs => rw [← h, Quartic, hj, hk]
  conv_rhs => lhs; lhs; rw [hi, hv]
  ring

private def Correct (A B d e f : ℕ) :=
  (d = 1 ∧ e = 1 ∧ f = 1) ∨ (Sq (A * B * d) ∧ Sq (A * d * f) ∧ Sq (B * d * e))

private def Test (A B : ℕ) := ∀ (m s d e f i j k v : ℕ),
  m.Coprime s → m = d * i ^ 2 → m + A * s = e * j ^ 2 →
  m + B * s = f * k ^ 2 → s = v ^ 2 → d ∣ A * B → e ∣ A * (B - A) → f ∣ B * (B - A) →
  Squarefree d → Squarefree e → Squarefree f → Sq (d * e * f) → Correct A B d e f

private theorem transfer_one {u v C d f i j : ℕ} (hm : 0 < m) (hi : m = d * i ^ 2)
    (hj : m * u = C * (f * j ^ 2) * v) (h : Sq (C * d * f)) : Sq (u * v) := by
  obtain ⟨z, hz⟩ := h
  refine cancel_power (q := z * i * j * v) (by decide : 0 < 2) hm ?_
  calc
    _ = m * u * m * v := by ring
    _ = C * d * f * (i * j * v) ^ 2 := by rw [hj, hi]; ring
    _ = _ := by rw [hz]; ring

private theorem transfer {u v : ℕ} (hAB : A < B) (ht : Test A B)
    (hm : 0 < m) (hs : 0 < s) (hc : m.Coprime s)
    (h : Quartic A B m s = q ^ 2) (hu : m * u = A * B * s * v) :
    RationalSquares A B m s ∨ RationalSquares A B u v := by
  obtain ⟨d, e, f, i, j, k, t, hi, hj, hk, hv, hd, he, hf, h1, h2, h3, h4⟩ := quartic_split hm hs hc hAB h
  rcases ht m s d e f i j k t hc hi hj hk hv hd he hf h1 h2 h3 h4 with
    ⟨rfl, rfl, rfl⟩ | ⟨h5, h6, h7⟩
  · left
    exact ⟨⟨i*t, by rw [hi, hv, one_mul, mul_pow]⟩,
      ⟨j*t, by rw [hj, hv, one_mul, mul_pow]⟩, ⟨k*t, by rw [hk, hv, one_mul, mul_pow]⟩⟩
  · right
    refine ⟨transfer_one (j := t) hm hi ?_ (by rw [mul_one]; exact h5 : Sq (A * B * d * 1)),
      transfer_one (j := k) hm hi ?_ h6, transfer_one (j := j) hm hi ?_ h7⟩
    · rw [one_mul, ← hv, hu]
    · rw [← hk, mul_add, hu]; ring
    · rw [← hj, mul_add, hu]; ring

private theorem next {a b c w : ℕ} (hA : 0 < A) (hAB : A < B) (ht : Test A B)
    (h : System A B a b c w) : ∃ a' b' c' w', System A B a' b' c' w' ∧ c' ^ 2 < 2 * B * c := by
  obtain ⟨ha, hw, hb, hc⟩ := h
  have hB := hA.trans hAB
  have hab : a < b := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    (by rw [hb]; exact Nat.lt_add_of_pos_right (Nat.mul_pos hA (Nat.pow_pos hw)))
  have hbc : b < c := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    (by rw [hb, hc]; exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hAB (Nat.pow_pos hw)) _)
  obtain ⟨s₀, rfl⟩ := Nat.exists_eq_add_of_le hab.le
  have hs₀ : 0 < s₀ := by omega
  have hm₀ := Nat.mul_pos hA (by omega : 0 < a + c)
  have he : Quartic A B (A * (a + c)) s₀ * (a + (a + s₀)) ^ 2 =
      (A ^ 2 * w * (a + c) * (a + s₀ + c)) ^ 2 := by
    have h1 : s₀ * (a + (a + s₀)) = A * w ^ 2 := by nlinarith
    have h2 : (A * (a + c) + B * s₀) * (a + (a + s₀)) = A * (a + c) * (a + s₀ + c) := by
      calc
        _ = A * (a + c) * (a + (a + s₀)) + B * (s₀ * (a + (a + s₀))) := by ring
        _ = _ := by rw [h1]; nlinarith [congrArg (A * ·) hc]
    calc
      _ = A ^ 2 * (a + c) * (a + s₀ + c) * (s₀ * (a + (a + s₀))) *
          ((A * (a + c) + B * s₀) * (a + (a + s₀))) := by unfold Quartic; ring
      _ = _ := by rw [h1, h2]; ring
  obtain ⟨z, hz⟩ := cancel_power (by decide : 0 < 2) (by omega : 0 < a + (a + s₀)) he
  obtain ⟨g, m, s, hg, hco, hm, hs⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left s₀ hm₀)
  have hm' := (Nat.mul_pos_iff_of_pos_right hg).mp (hm ▸ hm₀)
  have hs' := (Nat.mul_pos_iff_of_pos_right hg).mp (hs ▸ hs₀)
  have hp : Quartic A B m s * (g ^ 2) ^ 2 = z ^ 2 := by rw [← hz, hm, hs, Quartic, Quartic]; ring
  obtain ⟨y, hy⟩ := cancel_power (by decide : 0 < 2) (Nat.pow_pos hg) hp
  have hu : m * (B * s₀) = A * B * s * (a + c) := by
    apply Nat.mul_right_cancel hg
    calc
      _ = (m * g) * B * s₀ := by ring
      _ = _ := by rw [← hm, hs]; ring
  rcases transfer hAB ht hm' hs' hco hy hu with h | h
  · obtain ⟨a', b', c', w', ht', hlt⟩ := clear_rat hm' hs' h
    refine ⟨a', b', c', w', ht', hlt.trans_lt ?_⟩
    have hh : m + B * s ≤ A * (a + c) + B * s₀ := by
      rw [hm, hs, ← mul_assoc B s g, ← add_mul]
      exact Nat.le_mul_of_pos_right _ hg
    exact hh.trans_lt (by nlinarith [Nat.mul_lt_mul_of_pos_right hAB (by omega : 0 < a + c)])
  · obtain ⟨a', b', c', w', ht', hlt⟩ := clear_rat (Nat.mul_pos hB hs₀) (by omega : 0 < a + c) h
    exact ⟨a', b', c', w', ht', hlt.trans_lt (by nlinarith)⟩

private def isSq (x : ℕ) := x == x.sqrt * x.sqrt

private theorem isSq_iff {x : ℕ} : isSq x = true ↔ Sq x := by
  unfold isSq
  rw [beq_iff_eq]
  constructor
  · exact fun h => ⟨x.sqrt, by rw [sq]; exact h⟩
  · rintro ⟨y, rfl⟩
    rw [Nat.sqrt_eq', sq]

private def smallTest (A B : ℕ) : Bool :=
  (List.range (2 * B)).all fun a =>
    (List.range ((4 * B).sqrt + 1)).all fun w =>
      a == 0 || w == 0 || !isSq (a*a + A*w*w) || !isSq (a*a + B*w*w)

private theorem descent {a b c w : ℕ} (hA : 0 < A) (hAB : A < B) (ht : Test A B)
    (ht' : smallTest A B) (h : System A B a b c w) : False := by
  induction c using Nat.strong_induction_on generalizing a b w with
  | h c ih =>
    by_cases hle : 2 * B ≤ c
    · obtain ⟨a', b', c', w', he, hl⟩ := next hA hAB ht h
      have hlt : c' < c := by
        apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
        exact hl.trans_le (by rw [sq]; exact Nat.mul_le_mul_right c hle)
      exact ih c' hlt he
    · obtain ⟨ha, hw, hb, hc⟩ := h
      have hB := hA.trans hAB
      have hlt : a < c := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
        (by rw [hc]; exact Nat.lt_add_of_pos_right (Nat.mul_pos hB (Nat.pow_pos hw)))
      have hl : w ≤ (4 * B).sqrt := by
        apply Nat.le_sqrt'.mpr
        apply Nat.le_of_mul_le_mul_left _ hB
        nlinarith [Nat.pow_le_pow_left (le_of_not_ge hle) 2]
      unfold smallTest at ht'
      have htest := List.all_eq_true.mp (List.all_eq_true.mp ht' a
        (List.mem_range.mpr (by omega))) w (List.mem_range.mpr (by omega))
      have h₁ : isSq (a*a + A*w*w) := isSq_iff.mpr ⟨b, by rw [hb]; ring⟩
      have h₂ : isSq (a*a + B*w*w) := isSq_iff.mpr ⟨c, by rw [hc]; ring⟩
      simp [ha.ne', hw.ne', h₁, h₂] at htest

private def sfDivs (N : ℕ) : List ℕ :=
  ((List.range (N+1)).filter fun d => N % d == 0).filter fun d =>
    (List.range (d.sqrt+1)).all fun k => k ≤ 1 || !(d % (k*k) == 0)

private theorem mem_sfDivs {N d : ℕ} (hN : 0 < N) (hd : d ∣ N) (hsq : Squarefree d) :
    d ∈ sfDivs N := by
  simp only [sfDivs, List.mem_filter, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨Nat.lt_succ_of_le (Nat.le_of_dvd hN hd), Nat.mod_eq_zero_of_dvd hd⟩, ?_⟩
  intro k _
  by_cases h : k ≤ 1
  · exact .inl h
  · right
    simp only [beq_eq_false_iff_ne]
    exact fun he => h (Nat.isUnit_iff.mp (hsq k (Nat.dvd_of_mod_eq_zero he))).le

private def residues (M d : ℕ) := (List.range M).map fun i => d*i*i % M

private theorem mem_res {M d x i : ℕ} (hM : 0 < M) (h : x = d * i ^ 2) :
    x % M ∈ residues M d := by
  apply List.mem_map.mpr
  refine ⟨i % M, List.mem_range.mpr (Nat.mod_lt _ hM), ?_⟩
  rw [h, sq, ← mul_assoc, Nat.mul_mod, Nat.mul_mod d, Nat.mul_mod (d * i) i,
    Nat.mul_mod d i]
  simp only [Nat.mod_mod]

private def checkMod (A B d e f p M : ℕ) : Bool :=
  (residues M d).any fun x => (residues M 1).any fun t =>
    (!(x % p == 0) || !(t % p == 0)) &&
    ((residues M e).contains ((x + A*t) % M) && (residues M f).contains ((x + B*t) % M))

private theorem checkMod_ok {d e f i j k v p M : ℕ} (hM : 0 < M) (hp : 1 < p)
    (h : p ∣ M) (hc : m.Coprime s) (hi : m = d * i ^ 2) (hj : m + A * s = e * j ^ 2)
    (hk : m + B * s = f * k ^ 2) (hv : s = v ^ 2) : checkMod A B d e f p M := by
  refine List.any_eq_true.mpr ⟨m % M, mem_res hM hi, List.any_eq_true.mpr
    ⟨s % M, mem_res hM (by rw [one_mul, hv] : s = 1 * v ^ 2), ?_⟩⟩
  simp only [Nat.mod_mod_of_dvd _ h, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, List.contains_iff_mem]
  have he (x : ℕ) : (m % M + x * (s % M)) % M = (m + x * s) % M := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod m, Nat.mul_mod x s]; simp only [Nat.mod_mod]
  refine ⟨?_, ?_⟩
  · by_contra! hh
    have hg := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hh.1) (Nat.dvd_of_mod_eq_zero hh.2)
    rw [hc.gcd_eq_one] at hg
    exact hp.ne' (Nat.eq_one_of_dvd_one hg)
  · rw [he, he]; exact ⟨mem_res hM hj, mem_res hM hk⟩

private def check (A B : ℕ) := (sfDivs (A * B)).all fun d =>
  (sfDivs (A * (B-A))).all fun e => (sfDivs (B * (B-A))).all fun f =>
    !(isSq (d*e*f) && checkMod A B d e f 2 16 && checkMod A B d e f 3 9 &&
      checkMod A B d e f 5 5 && checkMod A B d e f 7 7) ||
    ((d == 1 && e == 1 && f == 1) ||
     (isSq (A*B*d) && isSq (A*d*f) && isSq (B*d*e)))

private theorem check_ok (hA : 0 < A) (hAB : A < B) (h : check A B) : Test A B := by
  intro m s d e f i j k v hc hi hj hk hv hd he hf hd' he' hf' hsq
  have hu1 := List.all_eq_true.mp h d (mem_sfDivs (Nat.mul_pos hA (hA.trans hAB)) hd hd')
  have hu2 := List.all_eq_true.mp hu1 e (mem_sfDivs (Nat.mul_pos hA (by omega)) he he')
  have hu3 := List.all_eq_true.mp hu2 f (mem_sfDivs (Nat.mul_pos (hA.trans hAB) (by omega)) hf hf')
  have hp (p M : ℕ) (h1 : 0 < M) (h2 : 1 < p) (h3 : p ∣ M) :=
    checkMod_ok h1 h2 h3 hc hi hj hk hv
  simp only [hp 2 16 (by decide) (by decide) (by decide), hp 3 9 (by decide) (by decide) (by decide),
    hp 5 5 (by decide) (by decide) (by decide), hp 7 7 (by decide) (by decide) (by decide),
    isSq_iff.mpr hsq, Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, isSq_iff, and_assoc] at hu3
  exact hu3

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem no_1_6 {a b c w : ℕ} (h : System 1 6 a b c w) : False :=
  descent (by decide) (by decide) (check_ok (by decide) (by decide) (by decide +kernel))
    (by decide +kernel) h

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem no_8_50 {a b c w : ℕ} (h : System 8 50 a b c w) : False :=
  descent (by decide) (by decide) (check_ok (by decide) (by decide) (by decide +kernel))
    (by decide +kernel) h

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem no_1_15 {a b c w : ℕ} (h : System 1 15 a b c w) : False :=
  descent (by decide) (by decide) (check_ok (by decide) (by decide) (by decide +kernel))
    (by decide +kernel) h

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem no_3_10 {a b c w : ℕ} (h : System 3 10 a b c w) : False :=
  descent (by decide) (by decide) (check_ok (by decide) (by decide) (by decide +kernel))
    (by decide +kernel) h

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem no_9_42 {a b c w : ℕ} (h : System 9 42 a b c w) : False :=
  descent (by decide) (by decide) (check_ok (by decide) (by decide) (by decide +kernel))
    (by decide +kernel) h

end Erdos672.Triples
