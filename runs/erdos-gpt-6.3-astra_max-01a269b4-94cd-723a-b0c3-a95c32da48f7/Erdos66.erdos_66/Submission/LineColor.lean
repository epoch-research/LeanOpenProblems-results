import Submission.Target
import Submission.DigitLift
import Submission.DigitReduce

/-! # Low-complexity line colors

We label each residue by a detector on its canonical digit lift, together with the
parity and a coarse bucket of every integral coordinate. For equal labels the
half-difference of the lifts is integral and very small. The kernel bound then
forces the half-differences at all matching offsets to lie on a single line.
-/

namespace Erdos66
open Filter Finset NumberField
open scoped NumberField

noncomputable section

namespace LineColor

variable {K : Type} [Field K] [NumberField K] {m b N p : ℕ}

/-! ### Finite labels for the coordinates -/

private def entry (z : ℤ) (hz : z.natAbs ≤ N) : Fin (2 * N + 1) :=
  ⟨(z + N).toNat, by omega⟩

private lemma entry_inj {x y : ℤ} (hx : x.natAbs ≤ N) (hy : y.natAbs ≤ N)
    (h : entry x hx = entry y hy) : x = y := by
  have he : (x + N).toNat = (y + N).toNat := congrArg Fin.val h
  omega

private lemma quot_bound (hb : 0 < b) {x : ℤ} (hx : x.natAbs ≤ N * b) :
    (x / (b : ℤ)).natAbs ≤ N := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have hl : -(N : ℤ) ≤ x / b := (Int.le_ediv_iff_mul_le hb').mpr (by
    rw [neg_mul, ← Nat.cast_mul]; omega)
  have hu : x / (b : ℤ) ≤ N := Int.ediv_le_of_le_mul hb' (by rw [← Nat.cast_mul]; omega)
  omega

private def bucket (hb : 0 < b) (x : ℤ) (hx : x.natAbs ≤ N * b) :
    Fin (2 * N + 1) × Fin 2 :=
  (entry _ (quot_bound hb hx), ⟨(x % 2).toNat, by omega⟩)

private lemma half_diff (hb : 0 < b) {x y : ℤ} (hx : x.natAbs ≤ N * b)
    (hy : y.natAbs ≤ N * b) (h : bucket hb x hx = bucket hb y hy) :
    ∃ u : ℤ, x - y = u + u ∧ u.natAbs ≤ b := by
  have he : x / (b : ℤ) = y / b :=
    entry_inj (quot_bound hb hx) (quot_bound hb hy) (congrArg Prod.fst h)
  have hp : (x % 2).toNat = (y % 2).toNat := congrArg (fun s => s.2.val) h
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have bounds (z : ℤ) : z / b * b ≤ z ∧ z < z / b * b + b := by
    rw [← add_one_mul]
    exact ⟨Int.ediv_mul_le z hb'.ne', Int.lt_ediv_add_one_mul_self z hb'⟩
  have h₁ := bounds x
  have h₂ := bounds y
  rw [he] at h₁
  exact ⟨(x - y) / 2, by omega, by omega⟩

/-- Record the detector `G` exactly, and the bucket and parity of each lift
coordinate. The latter cost a bounded number of labels independent of `b`. -/
private lemma exists_color {α : Type} [Fintype α] {T : ℕ}
    (X : α → Fin m → 𝓞 K) (G : α → 𝓞 K) (hb : 0 < b)
    (hX : ∀ x i, Small (N * b) (X x i)) (hG : ∀ x, Small T (G x)) :
    ∃ c : α → ℕ,
      #(univ.image c) ≤ ((2 * N + 1) * 2) ^ (m * Fintype.card (Idx K)) *
        (2 * T + 1) ^ Fintype.card (Idx K) ∧
      ∀ x y, c x = c y → G x = G y ∧
        ∃ v : Fin m → 𝓞 K, X x - X y = v + v ∧ ∀ i, Small b (v i) := by
  classical
  let Label := (Fin m × Idx K → Fin (2 * N + 1) × Fin 2) × (Idx K → Fin (2 * T + 1))
  let tag (x : α) : Label := (fun ij => bucket hb _ (hX x ij.1 ij.2), fun j => entry _ (hG x j))
  let code (z : Label) := (Fintype.equivFin Label z).val
  refine ⟨code ∘ tag, ?_, ?_⟩
  · rw [← image_image]
    apply card_image_le.trans
    simpa only [Label, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
      card_le_univ (univ.image tag)
  · intro x y h
    have he : tag x = tag y := (Fintype.equivFin Label).injective (Fin.ext h)
    refine ⟨(RingOfIntegers.basis K).ext_elem fun j =>
      entry_inj (hG x j) (hG y j) (congrFun (congrArg Prod.snd he) j), ?_⟩
    choose u hu hub using fun i j =>
      half_diff hb (hX x i j) (hX y i j) (congrFun (congrArg Prod.fst he) (i, j))
    let v (i : Fin m) := (RingOfIntegers.basis K).equivFun.symm (u i)
    have hv (i j) : zcoord (v i) j = u i j :=
      congrFun ((RingOfIntegers.basis K).equivFun.apply_symm_apply (u i)) j
    refine ⟨v, ?_, fun i j => by rw [hv]; exact hub i j⟩
    funext i
    refine (RingOfIntegers.basis K).ext_elem fun j => ?_
    rw [Pi.sub_apply, Pi.add_apply, map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply]
    change zcoord (X x i) j - zcoord (X y i) j = zcoord (v i) j + zcoord (v i) j
    rw [hv]
    exact hu i j

private lemma count_bound {A D B e d : ℕ} (hB : 0 < B) :
    A * (2 * (D * B ^ e) + 1) ^ d ≤ A * (2 * D + 1) ^ d * B ^ (e * d) := by
  rw [mul_assoc, pow_mul, ← mul_pow]
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
  rw [add_mul, one_mul, ← mul_assoc]
  exact Nat.add_le_add_left (Nat.pow_pos hB) _

/-! ### Matching offsets lift to one line -/

/-- Clear all possible nonzero denominators at once. -/
private lemma common_multiple (R : Finset (𝓞 K)) :
    ∃ (P : 𝓞 K) (T : ℕ), Small T P ∧ (∀ r ∈ R, Small T r) ∧
      ∀ r ∈ R, r ≠ 0 → ∃ q, P = r * q ∧ q ≠ 0 := by
  classical
  let P := ∏ r ∈ R.erase 0, r
  have hP : P ≠ 0 := prod_ne_zero_iff.mpr fun _ hr => (mem_erase.mp hr).1
  let T := (insert P R).sup fun r => univ.sup fun i => (zcoord r i).natAbs
  have hT (r : 𝓞 K) (hr : r ∈ insert P R) : Small T r :=
    fun i => le_sup_of_le hr (le_sup (f := fun j => (zcoord r j).natAbs) (mem_univ i))
  refine ⟨P, T, hT P (mem_insert_self _ _), fun r hr => hT r (mem_insert_of_mem hr), ?_⟩
  intro r hr hr0
  obtain ⟨q, hq⟩ := dvd_prod_of_mem (fun x => x) (mem_erase.mpr ⟨hr0, hr⟩)
  exact ⟨q, hq, right_ne_zero_of_mul (a := r) (fun he => hP (hq.trans he))⟩

omit [NumberField K] in
/-- An integral midpoint of opposite lifts is the canonical lift of the center. -/
private lemma lift_match [Fact p.Prime] (hp : 2 < p)
    {f : (Fin m → 𝓞 K) →+ ZMod p} {X : ZMod p → Fin m → 𝓞 K}
    (hX : ∀ x, f (X x) = x)
    (hmid : ∀ x y W, X x + X y = W + W → X (f W) = W)
    {a t : ZMod p} {v : Fin m → 𝓞 K} (h : X (a + t) - X (a - t) = v + v) :
    X (a + t) = X a + v ∧ X (a - t) = X a - v ∧ f v = t := by
  let W := X (a + t) - v
  have hx : X (a + t) = W + v := (sub_add_cancel _ _).symm
  have hy : X (a - t) = W - v := by
    dsimp only [W]
    rw [sub_sub, ← h, sub_sub_cancel]
  have hs : X (a + t) + X (a - t) = W + W := by rw [hx, hy]; abel
  have h₂ : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat, ← ZMod.val_pos, ZMod.val_cast_of_lt hp]
    decide
  have hw : f W = a := by
    apply mul_left_cancel₀ h₂
    rw [two_mul, two_mul, ← map_add, ← hs, map_add, hX, hX]
    abel
  have ha := hmid _ _ _ hs
  rw [hw] at ha
  rw [ha]
  refine ⟨hx, hy, ?_⟩
  have he := congrArg f hx
  rw [hX, map_add, hw] at he
  exact (add_left_cancel he).symm

/-- The cross difference of two short offsets is both small and in the kernel. -/
private lemma proportional {T B : ℕ} {φ : 𝓞 K →+* ZMod p}
    {f : (Fin m → 𝓞 K) →+ ZMod p}
    (hf : ∀ (r : 𝓞 K) v, f (fun i => r * v i) = φ r * f v)
    (hker : ∀ v, (∀ i, Small (B - 1) (v i)) → f v = 0 → v = 0)
    (hB : 2 * (mulC K * T * b) ≤ B - 1)
    {r s : 𝓞 K} {u v : Fin m → 𝓞 K} {d : ZMod p}
    (hr : Small T r) (hs : Small T s) (hu : ∀ i, Small b (u i)) (hv : ∀ i, Small b (v i))
    (hfu : f u = φ r * d) (hfv : f v = φ s * d) : ∀ i, s * u i = r * v i := by
  have h0 : (fun i => s * u i) - (fun i => r * v i) = 0 := by
    apply hker
    · intro i j
      rw [Pi.sub_apply, zcoord, map_sub, Finsupp.sub_apply]
      rw [two_mul] at hB
      exact (Int.natAbs_sub_le _ _).trans
        ((Nat.add_le_add (hs.mul (hu i) j) (hr.mul (hv i) j)).trans hB)
    · rw [map_sub, hf, hf, hfu, hfv, mul_left_comm, sub_self]
  exact fun i => congrFun (sub_eq_zero.mp h0) i

/-- Too many matches would make the detector symmetric at too many parameters
on a line whose direction is nonzero. -/
private lemma match_bound [Fact p.Prime] {T B h : ℕ} {R : Finset (𝓞 K)} {P : 𝓞 K}
    (hp : 2 < p) (hB : 2 * (mulC K * T * b) ≤ B - 1)
    (hR : ∀ r ∈ R, Small T r) (hP : ∀ r ∈ R, r ≠ 0 → ∃ q, P = r * q ∧ q ≠ 0)
    {φ : 𝓞 K →+* ZMod p} {f : (Fin m → 𝓞 K) →+ ZMod p}
    (hf : ∀ (r : 𝓞 K) v, f (fun i => r * v i) = φ r * f v)
    (hker : ∀ v, (∀ i, Small (B - 1) (v i)) → f v = 0 → v = 0)
    {X : ZMod p → Fin m → 𝓞 K} (hX : ∀ x, f (X x) = x)
    (hmid : ∀ x y W, X x + X y = W + W → X (f W) = W)
    {F : (Fin m → 𝓞 K) → 𝓞 K}
    (hF : ∀ (A V : Fin m → 𝓞 K) (S : Finset (𝓞 K)), 4 * h ≤ S.card →
      (∀ r ∈ S, F (fun i => A i + r * V i) = F (fun i => A i - r * V i)) →
      ∀ i, V i = 0)
    {c : ZMod p → ℕ} (hc : ∀ x y, c x = c y →
      F (fun i => P * X x i) = F (fun i => P * X y i) ∧
      ∃ v : Fin m → 𝓞 K, X x - X y = v + v ∧ ∀ i, Small b (v i)) :
    ∀ a d : ZMod p, d ≠ 0 →
      #(R.filter fun r => φ r ≠ 0 ∧ c (a + φ r * d) = c (a - φ r * d)) ≤ 4 * h := by
  intro a d hd
  let S := R.filter fun r => φ r ≠ 0 ∧ c (a + φ r * d) = c (a - φ r * d)
  change #S ≤ 4 * h
  by_contra! hcard
  have mem (s) (hs : s ∈ S) := mem_filter.mp hs
  have heq (s) (hs : s ∈ S) := hc _ _ (mem s hs).2.2
  choose! v hdiff hsmall using fun s hs => (heq s hs).2
  have hlift (s) (hs : s ∈ S) := lift_match hp hX hmid (hdiff s hs)
  obtain ⟨r, hr⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard)
  have hr0 : r ≠ 0 := fun he => (mem r hr).2.1 (by rw [he, map_zero])
  obtain ⟨q, he, hq⟩ := hP r (mem r hr).1 hr0
  let V (i : Fin m) := q * v r i
  have hV : ∀ i, V i = 0 := by
    refine hF (fun i => P * X a i) V S hcard.le ?_
    intro s hs
    have hprop := proportional hf hker hB (hR r (mem r hr).1) (hR s (mem s hs).1)
      (hsmall r hr) (hsmall s hs) (hlift r hr).2.2 (hlift s hs).2.2
    have hv (i) : P * v s i = s * V i := by
      rw [he, mul_comm r q, mul_assoc, ← hprop i, mul_left_comm]
    have hsym := (heq s hs).1
    rw [(hlift s hs).1, (hlift s hs).2.1] at hsym
    simpa only [Pi.add_apply, Pi.sub_apply, mul_add, mul_sub, hv] using hsym
  have hz : v r = 0 := funext fun i => (mul_eq_zero.mp (hV i)).resolve_left hq
  have hfr := (hlift r hr).2.2
  rw [hz, map_zero] at hfr
  exact mul_ne_zero (mem r hr).2.1 hd hfr.symm

/-! ### Choice of scale and number of colors -/

/-- Choose the largest admissible scale among multiples `B = M * b`, so that
we can use buckets of width exactly `b`. The next scale is at most `2 * B`. -/
private lemma choose_scale {C M e : ℕ} (hC : 0 < C) (hM : 0 < M) (he : 0 < e)
    (hp : C * M ^ e < p) :
    ∃ b : ℕ, 0 < b ∧ C * (M * b) ^ e < p ∧ p ≤ C * 2 ^ e * (M * b) ^ e := by
  have hex : ∃ n : ℕ, p ≤ C * (M * n) ^ e :=
    ⟨p, (Nat.le_mul_of_pos_left p hM).trans ((Nat.le_self_pow he.ne' _).trans
      (Nat.le_mul_of_pos_left _ hC))⟩
  let n := Nat.find hex
  have hn : p ≤ C * (M * n) ^ e := Nat.find_spec hex
  have hn1 : 1 < n := by
    by_contra! h
    have hm : M * n ≤ M := (Nat.mul_le_mul_left M h).trans_eq (Nat.mul_one M)
    exact hp.not_ge (hn.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hm _)))
  refine ⟨n - 1, by omega, lt_of_not_ge (Nat.find_min hex (show n - 1 < n by omega)),
    hn.trans ?_⟩
  rw [mul_assoc, ← mul_pow, mul_left_comm 2]
  exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.mul_le_mul_left M (by omega)) _)

/-- After raising to the power `h²`, the variable cost is at most `p⁴` and
the fixed cost is eventually at most `p`. -/
private lemma log_bound {A B d h Z : ℕ} (hh : 0 < h) (hA : A ^ (h ^ 2) ≤ p)
    (hB : B ^ (h ^ 3 * d) ≤ p) (hz : 0 < Z) (hZ : Z ≤ A * B ^ (4 * h * d)) :
    Real.log Z ≤ 5 / (h : ℝ) ^ 2 * Real.log p := by
  have hpow : Z ^ (h ^ 2) ≤ p ^ 5 := by
    calc
      _ ≤ (A * B ^ (4 * h * d)) ^ (h ^ 2) := Nat.pow_le_pow_left hZ _
      _ = A ^ (h ^ 2) * (B ^ (h ^ 3 * d)) ^ 4 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, show 4 * h * d * h ^ 2 = (h ^ 3 * d) * 4 by ring]
      _ ≤ p * p ^ 4 := Nat.mul_le_mul hA (Nat.pow_le_pow_left hB _)
      _ = _ := (pow_succ' p 4).symm
  have hlog := Real.log_le_log (show 0 < (Z : ℝ) ^ (h ^ 2) by positivity)
    (show (Z : ℝ) ^ (h ^ 2) ≤ (p : ℝ) ^ 5 by exact_mod_cast hpow)
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hlog

end LineColor

open LineColor in
/-- Color a prime field with few labels and few matching opposite points
along every nonconstant line, uniformly in the reduction map. -/
theorem line_supply : LineSupply := by
  intro K _ _ h hh R
  let m := h ^ 3
  let d := Fintype.card (Idx K)
  have hm : 0 < m := Nat.pow_pos hh
  have hd : 0 < d := Fintype.card_pos
  obtain ⟨C, hC, hreduce⟩ := digit_reduce K m hm
  obtain ⟨L, hlift⟩ := digit_lift K m (C * 2 ^ (m * d)) hm
  obtain ⟨D, F, hF, detect⟩ := exists_detector K h hh
  obtain ⟨P, T, hP, hR, hdiv⟩ := common_multiple R
  let M := 2 * (mulC K * T) + 2
  let U := mulC K * T * L + 1
  let D' := D * U ^ (4 * h)
  let A := ((2 * (L * M) + 1) * 2) ^ (m * d) * (2 * D' + 1) ^ d
  have hM : 2 ≤ M := Nat.le_add_left _ _
  filter_upwards [eventually_gt_atTop 2, eventually_gt_atTop (C * M ^ (m * d)),
    eventually_ge_atTop (A ^ (h ^ 2))] with p hp hpM hpA
  intro _ φ
  obtain ⟨b, hb, hlo, hhi⟩ := choose_scale hC (by omega : 0 < M) (Nat.mul_pos hm hd) hpM
  let B := M * b
  have hB : 2 ≤ B := hM.trans (Nat.le_mul_of_pos_right M hb)
  have hB0 : 0 < B := by omega
  have hsize : 2 * (mulC K * T * b) ≤ B - 1 := by
    dsimp only [B, M]
    rw [add_mul, mul_assoc 2]
    omega
  obtain ⟨f, hf, hker⟩ := hreduce φ hB hlo
  obtain ⟨X, hX, hsmall, hmid⟩ := hlift f hB hhi hker
  let G (x : ZMod p) := F (fun i => P * X x i)
  have hG (x) : Small (D' * B ^ (4 * h)) (G x) := by
    dsimp only [D']
    rw [mul_assoc, ← mul_pow]
    refine hF (U * B) _ (Nat.mul_pos (Nat.succ_pos _) hB0) ?_
    intro i j
    refine (hP.mul (hsmall x i) j).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right B (Nat.le_succ _)
  have hsmall' (x i) : Small (L * M * b) (X x i) := by rw [mul_assoc]; exact hsmall x i
  obtain ⟨c, hcard, hc⟩ := exists_color X G hb hsmall' hG
  refine ⟨c, ?_, match_bound hp hsize hR hdiv hf hker hX hmid detect hc⟩
  have hcount : #(univ.image c) ≤ A * B ^ (4 * h * d) := hcard.trans (count_bound hB0)
  have hpower : B ^ (m * d) ≤ p := (Nat.le_mul_of_pos_left _ hC).trans hlo.le
  exact log_bound hh hpA hpower (card_pos.mpr (image_nonempty.mpr univ_nonempty)) hcount

end
end Erdos66
