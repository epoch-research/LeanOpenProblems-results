import Submission.RadixBasic
import Submission.RadixSlope

/-!
# Compressing arithmetic progressions into quadratic signature words

Choose a weight `Q` small compared to the digit base `b`, yet larger than every
possible cross-multiplied difference of carries. A signature trajectory is
encoded by its initial signatures and the bounded-complexity carry words.
Moreover, a pair of equal primary values prescribes the slopes in *all* digit
coordinates, independent of which pair was chosen.
-/

namespace Erdos138.Radix
open Finset

private theorem small_coeffs_zero (Q : ℕ) (hQ : 0 < Q) (m : ℕ) (x : ℕ → ℤ)
    (hsmall : ∀ j < m, |x j| < (Q : ℤ))
    (h0 : (∑ j ∈ range m, (Q : ℤ)^j * x j) = 0) : ∀ j < m, x j = 0 := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hsplit : (Q : ℤ) * (∑ j ∈ range m, (Q : ℤ)^j * x (j+1)) + x 0 = 0 := by
      simpa only [sum_range_succ', pow_succ', pow_zero, one_mul, mul_assoc, ← mul_sum] using h0
    have hdvd : (Q : ℤ) ∣ x 0 := ⟨-∑ j ∈ range m, (Q : ℤ)^j * x (j+1), by linarith⟩
    have hx : x 0 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by
      have hh := hsmall 0 (Nat.zero_lt_succ m)
      simpa only [Int.natAbs_natCast, ← Int.ofNat_lt, Int.natCast_natAbs] using hh)
    have htail := ih (fun j ↦ x (j+1)) (fun j hj ↦ hsmall _ (Nat.succ_lt_succ hj)) (by
      rw [hx, add_zero] at hsplit
      exact (mul_eq_zero.mp hsplit).resolve_left (by exact_mod_cast ne_of_gt hQ))
    intro j hj
    cases j with
    | zero => exact hx
    | succ j => exact htail j (Nat.lt_of_succ_lt_succ hj)

/-- The radix must separate all signed cross-products of index and carry differences. -/
def weight (k : ℕ) : ℕ := 10 * (k+1)^2 + 1

private theorem common_slopes {k m b a d : ℕ} (hk : 2 ≤ k) (hb : weight k < b)
    (hsize : ∀ t : Fin k, a + t.val * d < b^m)
    (t u v w : Fin k)
    (htu : signature b (weight k) m (a+t.val*d) = signature b (weight k) m (a+u.val*d))
    (hvw : signature b (weight k) m (a+v.val*d) = signature b (weight k) m (a+w.val*d))
    (i : Fin m) :
    ((v.val : ℤ) - w.val) * ((digit b i (a+t.val*d):ℤ) - digit b i (a+u.val*d)) =
      ((t.val : ℤ) - u.val) * ((digit b i (a+v.val*d):ℤ) - digit b i (a+w.val*d)) := by
  let Q := weight k
  have hQ : 0 < Q := by dsimp [Q, weight]; omega
  have hbp : 0 < b := hQ.trans hb
  let V (j : ℕ) (r : Fin k) : ℤ := carry b a d j r.val
  let L (r r' : Fin k) : ℤ := (r.val : ℤ) - r'.val
  let e (j : ℕ) := L v w * (V j t - V j u) - L t u * (V j v - V j w)
  let R (r : Fin k) : ℤ := ∑ j ∈ range m, (Q:ℤ)^j * V (j+1) r
  have rhs (r : Fin k) : (signature b Q m (a+r.val*d):ℤ) =
      (signature b Q m a:ℤ) + (r.val:ℤ)*(signature b Q m d:ℤ) + ((Q:ℤ) - b) * R r :=
    signature_add_step hbp (hsize r)
  have sub (r r' : Fin k) (h : signature b Q m (a+r.val*d) = signature b Q m (a+r'.val*d)) :
      L r r' * (signature b Q m d : ℤ) + ((Q:ℤ) - b) * (R r-R r') = 0 := by
    have heq := congrArg Int.ofNat h
    change (signature b Q m (a+r.val*d):ℤ) = (signature b Q m (a+r'.val*d):ℤ) at heq
    rw [rhs r, rhs r'] at heq
    dsimp only [L]; linarith
  have hprod : ((Q:ℤ)-b) * (L v w * (R t - R u) - L t u * (R v - R w)) = 0 := by
    linear_combination L v w * sub t u htu - L t u * sub v w hvw
  have hdiff := (mul_eq_zero.mp hprod).resolve_left <| sub_ne_zero.mpr (by exact_mod_cast ne_of_lt hb)
  have hsum : (∑ j ∈ range m, (Q:ℤ)^j * e (j+1)) = 0 := by
    calc
      _ = L v w * (R t - R u) - L t u * (R v - R w) := by
        dsimp only [R, e]
        simp only [← sum_sub_distrib, mul_sum]
        apply sum_congr rfl
        intro j _; ring
      _ = 0 := hdiff
  have hL (r r' : Fin k) : |L r r'| ≤ (k:ℤ) :=
    abs_le.mpr ⟨by dsimp [L]; omega, by dsimp [L]; omega⟩
  have hV (r r' : Fin k) (j : ℕ) : |V j r - V j r'| ≤ (k:ℤ) := by
    have h1 := carry_le (a:=a) (d:=d) (j:=j) (t:=r.val) hbp
    have h2 := carry_le (a:=a) (d:=d) (j:=j) (t:=r'.val) hbp
    dsimp [V]; exact abs_le.mpr ⟨by omega, by omega⟩
  have hesmall (j : ℕ) : |e j| < (Q:ℤ) := by
    calc
      _ ≤ |L v w| * |V j t - V j u| + |L t u| * |V j v - V j w| := by
        simpa only [e, abs_mul] using abs_sub (L v w * (V j t - V j u)) (L t u * (V j v - V j w))
      _ ≤ (k:ℤ)*k + k*k := add_le_add (mul_le_mul (hL _ _) (hV _ _ _) (abs_nonneg _) (by positivity))
        (mul_le_mul (hL _ _) (hV _ _ _) (abs_nonneg _) (by positivity))
      _ < _ := by dsimp [Q, weight]; nlinarith [sq_nonneg (k:ℤ)]
  have htail := small_coeffs_zero Q hQ m (fun j ↦ e (j+1)) (fun j _ ↦ hesmall _) hsum
  have he (j : ℕ) (hj : j ≤ m) : e j = 0 := by
    cases j with
    | zero => simp [e, V]
    | succ j => exact htail j (by omega)
  have h1 := he i i.isLt.le
  have h2 := htail i i.isLt
  dsimp only [e, V, L] at h1 h2
  rw [digit_add_step hbp, digit_add_step hbp, digit_add_step hbp, digit_add_step hbp]
  linear_combination h1 - (b:ℤ) * h2

/-- A polynomial per digit suffices to encode the carries, and only two base
`Q` signature values (initial term and step) are needed in addition. -/
private theorem primary_patterns {b Q k m : ℕ} (hb : 0 < b) (hQ : 0 < Q) (hk : 2 ≤ k) :
    ∃ T : Finset (Fin k → ℕ),
      T.card ≤ (m*b*Q^m+1)^2 * ((10*(k+1))^12)^m ∧
        ∀ a d : ℕ, (∀ t : Fin k, a+t.val*d < b^m) →
          (fun t : Fin k ↦ signature b Q m (a+t.val*d)) ∈ T := by
  classical
  obtain ⟨C, hC, hCmem⟩ := carry_patterns k hk
  let S := m*b*Q^m+1
  let Code := Fin S × Fin S × (Fin m → C)
  let dec (z : Code) (t : Fin k) : ℕ :=
    ((z.1.val:ℤ) + t.val * (z.2.1.val:ℤ) + ((Q:ℤ)-b) *
      ∑ i : Fin m, (Q:ℤ)^i.val * ((z.2.2 i).val t:ℤ)).toNat
  refine ⟨(univ : Finset Code).image dec, ?_, ?_⟩
  · calc
      _ ≤ (univ : Finset Code).card := card_image_le
      _ = S^2 * C.card^m := by simp [Code, sq]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hC _)
  · intro a d hm
    let carr (i : Fin m) : C := ⟨fun t ↦ carry b a d (i.val+1) t.val,
      hCmem _ _ _ (Nat.mod_lt _ (pow_pos hb _)) (Nat.mod_lt _ (pow_pos hb _))⟩
    let z : Code := (⟨_, Nat.lt_succ_of_le (signature_le (n:=a) hb hQ)⟩,
      ⟨_, Nat.lt_succ_of_le (signature_le (n:=d) hb hQ)⟩, carr)
    refine mem_image.mpr ⟨z, mem_univ _, ?_⟩
    funext t
    dsimp [dec, z, carr]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (Q:ℤ)^i * (carry b a d (i+1) t.val : ℤ)) m,
      ← signature_add_step hb (hm t)]
    simp

/-- The compressed family and quadratic description for all valid trajectories. -/
theorem signatures (k m b : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (hb : weight k < b) :
    ∃ F G : ℕ → ℕ, ∃ T : Finset (Fin k → ℕ),
    T.card ≤ (m*b*(weight k)^m+1)^2 * ((10*(k+1))^12)^m ∧
      ∀ a d : ℕ, 0 < d → (∀ t : Fin k, a+t.val*d < b^m) →
      (fun t : Fin k ↦ F (a+t.val*d)) ∈ T ∧
        ∃ H U : ℕ, ∃ B D : ℕ → ℤ,
          0 < H ∧ H ≤ k ∧ 0 < U ∧ U ≤ m * b^2 ∧
          (∀ s, |B s| ≤ ((10*(k+1)^2*m*b^2 : ℕ) : ℤ)) ∧
          (∀ s, |D s| ≤ ((10*(k+1)^2*m*b^2 : ℕ) : ℤ)) ∧
          ∀ t : Fin k, (H : ℤ)^2 * (G (a+t.val*d) : ℤ) =
            (U:ℤ)*(t.val:ℤ)^2 + B (F (a+t.val*d)) * t.val + D (F (a+t.val*d)) := by
  have hQ : 0 < weight k := by simp [weight]
  have hbp := hQ.trans hb
  obtain ⟨T,hT,hmem⟩ := primary_patterns (Q:=weight k) (m:=m) hbp hQ hk
  refine ⟨signature b (weight k) m, energy b m, T, hT, fun a d hd hsz ↦ ⟨hmem a d hsz, ?_⟩⟩
  let X (t : Fin k) (i : Fin m) := digit b i (a+t.val*d)
  have hinj : Function.Injective X := by
    intro t u e
    by_contra hne
    have hdif : a + t.val*d ≠ a + u.val*d := by
      intro h; apply hne; exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h))
    obtain ⟨i,hi⟩ := digit_separates (by omega) (hsz t) (hsz u) hdif
    exact hi (congrFun e i)
  obtain ⟨H,U,B,D,hH,hHk,hU,hUb,hB,hD,he⟩ :=
    quadratic_from_slopes k m b hk hm hbp X (fun _ _ ↦ digit_lt hbp) hinj _ (common_slopes hk hb hsz)
  refine ⟨H,U,B,D,hH,hHk,hU,hUb,hB,hD,fun t ↦ ?_⟩
  simpa only [X, energy, Fin.sum_univ_eq_sum_range (fun i ↦ (digit b i (a+t.val*d))^2) m] using he t

end Erdos138.Radix
