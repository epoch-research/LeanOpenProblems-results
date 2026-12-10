import Submission.Common

/-! A budget on prime valuation deficits for distinct pair sums. -/

namespace Erdos126

private def freq {R : Type*} [DecidableEq R] (T : Finset ℕ) (g : ℕ → R) (r : R) := (T.filter (fun y => g y = r)).card

private lemma pair_count {R : Type*} [Fintype R] [DecidableEq R] (T : Finset ℕ) (g : ℕ → R) (h : R → R) :
    (∑ z ∈ T ×ˢ T, if g z.2 = h (g z.1) then 1 else 0 : ℕ) = ∑ r, freq T g r * freq T g (h r) := by
  let f := freq T g
  change _ = ∑ r, f r * f (h r)
  rw [Finset.sum_product]
  simp only [Finset.sum_boole, Nat.cast_id]
  change (∑ x ∈ T, f (h (g x))) = _
  rw [← Finset.sum_fiberwise T g (fun x => f (h (g x)))]
  apply Finset.sum_congr rfl; intro r _
  calc
    _ = ∑ _ ∈ T.filter (g · = r), f (h r) := Finset.sum_congr rfl fun x hx =>
      congrArg (fun t => f (h t)) (Finset.mem_filter.mp hx).2
    _ = _ := by simp [f, freq]

private lemma perm_collision {R : Type*} [Fintype R] [DecidableEq R]
    (T : Finset ℕ) (g : ℕ → R) (e : R ≃ R) :
    (∑ z ∈ T ×ˢ T, if g z.2 = e (g z.1) then 1 else 0 : ℕ) ≤
      ∑ z ∈ T ×ˢ T, if g z.2 = g z.1 then 1 else 0 := by
  classical
  let f := freq T g
  have count := pair_count T g
  have h := Finset.sum_le_sum (s := Finset.univ) (fun r _ => two_mul_le_add_sq (f r) (f (e r)))
  simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_add_distrib, e.sum_comp (fun r => (f r)^2)] at h
  rw [count e, (by simpa only [id_eq] using count id : (∑ z ∈ T ×ˢ T, if g z.2 = g z.1 then 1 else 0 : ℕ) = ∑ r, f r * f r)]
  change (∑ r, f r * f (e r)) ≤ ∑ r, f r * f r
  simp only [sq] at h; omega

private lemma eq_iff_dist {q i j : ℕ} : (i : ZMod q) = (j : ZMod q) ↔ q ∣ Nat.dist i j := by
  rcases le_total i j with h|h
  · rw [ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' h, Nat.dist_eq_sub_of_le h]
  · rw [eq_comm, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' h, Nat.dist_eq_sub_of_le_right h]

private def pairDist (z : ℕ × ℕ) := Nat.dist z.1 z.2
private def pairSum (z : ℕ × ℕ) := z.1 + z.2

private lemma pairDist_pos {T : Finset ℕ} {z : ℕ × ℕ} (hz : z ∈ T.offDiag) :
    0 < pairDist z := Nat.dist_pos_of_ne (Finset.mem_offDiag.mp hz).2.2

private lemma pairDist_le_sum (z : ℕ × ℕ) : pairDist z ≤ pairSum z := by
  dsimp [pairDist, pairSum, Nat.dist]
  omega

/-- Negation permutes the residue classes. Removing the diagonal can lose at most
`T.card` difference collisions. -/
private lemma off_collision (T : Finset ℕ) (q : ℕ) (hq : 0 < q) :
    (∑ z ∈ T.offDiag, if q ∣ pairSum z then 1 else 0 : ℕ) ≤
      T.card + ∑ z ∈ T.offDiag, if q ∣ pairDist z then 1 else 0 := by
  let : NeZero q := ⟨hq.ne'⟩
  let g (x : ℕ) : ZMod q := x
  let e := Equiv.neg (ZMod q)
  have plus (z : ℕ × ℕ) : q ∣ pairSum z ↔ g z.2 = e (g z.1) := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [pairSum, Nat.cast_add, g, e, Equiv.neg_apply]
    constructor <;> intro h <;> linear_combination (norm := abel) h
  have diff (z : ℕ × ℕ) : q ∣ pairDist z ↔ g z.2 = g z.1 :=
    eq_iff_dist.symm.trans eq_comm
  have h := perm_collision T g e
  simp only [← plus, ← diff, ← Finset.diag_union_offDiag T,
    Finset.sum_union (Finset.disjoint_diag_offDiag T)] at h
  have hdiag : (∑ z ∈ T.diag, if q ∣ pairDist z then 1 else 0 : ℕ) ≤ T.card := by
    rw [Finset.sum_boole]; exact (Finset.card_filter_le ..).trans_eq (Finset.diag_card T)
  omega

private lemma min_count (v m : ℕ) : (∑ j ∈ Finset.range m, if j+1 ≤ v then 1 else 0 : ℕ) = min m v := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; split <;> omega

private lemma sum_trunc_val {p : ℕ} (hp : p.Prime) (m : ℕ) (T : Finset ℕ)
    (F : ℕ × ℕ → ℕ) (hF : ∀ z ∈ T.offDiag, F z ≠ 0) :
    ∑ z ∈ T.offDiag, min m ((F z).factorization p) =
      ∑ j ∈ Finset.range m, ∑ z ∈ T.offDiag, if p^(j+1) ∣ F z then 1 else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z hz
  simpa only [hp.pow_dvd_iff_le_factorization (hF z hz)] using (min_count ((F z).factorization p) m).symm

private lemma val_budget (T : Finset ℕ) {q : ℕ} (hq : q.Prime) (m : ℕ) :
    (∑ z ∈ T.offDiag, min m ((pairSum z).factorization q)) ≤
      m * T.card + ∑ z ∈ T.offDiag, (pairDist z).factorization q := by
  rw [sum_trunc_val hq m T pairSum (fun z hz => ((pairDist_pos hz).trans_le (pairDist_le_sum z)).ne')]
  have h := Finset.sum_le_sum (s := Finset.range m) (fun j _ =>
    off_collision T (q ^ (j+1)) (pow_pos hq.pos _))
  rw [Finset.sum_add_distrib, ← sum_trunc_val hq m T pairDist (fun _ hz => (pairDist_pos hz).ne')] at h
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact h.trans (Nat.add_le_add_left (Finset.sum_le_sum (fun _ _ => min_le_right ..)) _)

private noncomputable def logPart (n q : ℕ) : ℝ := (n.factorization q : ℝ) * Real.log q

private lemma sum_logPart_eq {S : Finset ℕ} {n : ℕ} (h : n.primeFactors ⊆ S) :
    ∑ q ∈ S, logPart n q = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization n]
  exact (n.factorization.sum_of_support_subset h (fun q k => (k : ℝ) * Real.log q) (by simp)).symm

private lemma sum_logPart_le (S : Finset ℕ) (n : ℕ) : ∑ q ∈ S, logPart n q ≤ Real.log n := by
  rw [← sum_logPart_eq (n := n) (S := S ∪ n.primeFactors) Finset.subset_union_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun q _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q))

/-- Every power of `q` dividing a pair sum has exponent at most `log_q (2H)`. -/
private lemma prime_budget (B : Finset ℕ) {q H : ℕ} (hq : q.Prime) (hH : 0 < H)
    (hb : ∀ b ∈ B, b ≤ H) :
    (∑ z ∈ B.offDiag, (logPart (pairSum z) q - logPart (pairDist z) q)) ≤
      (B.card : ℝ) * Real.log (2 * (H : ℝ)) := by
  let m := Nat.log q (2 * H)
  have hm (z : ℕ × ℕ) (hz : z ∈ B.offDiag) : (pairSum z).factorization q ≤ m := by
    have ha := Finset.mem_offDiag.mp hz
    apply Nat.le_log_of_pow_le hq.one_lt
    apply (Nat.le_of_dvd ((pairDist_pos hz).trans_le (pairDist_le_sum z))
      (Nat.ordProj_dvd (pairSum z) q)).trans
    simpa only [pairSum, two_mul] using Nat.add_le_add (hb _ ha.1) (hb _ ha.2.1)
  have hnat : (∑ z ∈ B.offDiag, (pairSum z).factorization q) ≤
      m * B.card + ∑ z ∈ B.offDiag, (pairDist z).factorization q := calc
    _ = ∑ z ∈ B.offDiag, min m ((pairSum z).factorization q) :=
      Finset.sum_congr rfl fun z hz => (min_eq_right (hm z hz)).symm
    _ ≤ _ := val_budget B hq m
  have hreal : (∑ z ∈ B.offDiag, ((pairSum z).factorization q : ℝ)) ≤
      (m : ℝ) * B.card + ∑ z ∈ B.offDiag, ((pairDist z).factorization q : ℝ) := by
    exact_mod_cast hnat
  have hlog : (m : ℝ) * Real.log q ≤ Real.log (2 * (H : ℝ)) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _)
    exact_mod_cast (Nat.pow_log_le_self q (x := 2 * H) (by positivity))
  calc
    _ = ((∑ z ∈ B.offDiag, ((pairSum z).factorization q : ℝ)) -
          (∑ z ∈ B.offDiag, ((pairDist z).factorization q : ℝ))) * Real.log q := by
      simp only [logPart, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_mul]
    _ ≤ ((m : ℝ) * B.card) * Real.log q :=
      mul_le_mul_of_nonneg_right (by linarith only [hreal]) (Real.log_natCast_nonneg _)
    _ = (B.card : ℝ) * ((m : ℝ) * Real.log q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)

/-- A uniform deficit at `p` on distinct pairs is paid for by sum collisions
at the other allowed primes. -/
theorem collision_budget (B S : Finset ℕ) (H p : ℕ) (t : ℝ) (hm : 0 < B.card)
    (hb : ∀ b ∈ B, 0 < b ∧ b ≤ H) (hS : ∀ q ∈ S, Nat.Prime q) (hs : Supported B S)
    (hp : p ∈ S)
    (hdef : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → t ≤ (((Nat.dist b c).factorization p : ℝ) -
      ((b+c).factorization p : ℝ)) * Real.log p) :
    ((B.card : ℝ) - 1) * t ≤ (S.card : ℝ) * Real.log (2 * (H : ℝ)) := by
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp hm
  have hH := (hb b₀ hb₀).1.trans_le (hb b₀ hb₀).2
  let excess (q : ℕ) (z : ℕ × ℕ) := logPart (pairSum z) q - logPart (pairDist z) q
  have hpair (z : ℕ × ℕ) (hz : z ∈ B.offDiag) : t ≤ ∑ q ∈ S.erase p, excess q z := by
    have ha := Finset.mem_offDiag.mp hz
    have hsupport : (pairSum z).primeFactors ⊆ S := hs _ ha.1 _ ha.2.1 ha.2.2
    have htotal : 0 ≤ ∑ q ∈ S, excess q z := by
      simp only [excess, Finset.sum_sub_distrib, sub_nonneg, sum_logPart_eq hsupport]
      exact (sum_logPart_le S _).trans (Real.log_le_log (by exact_mod_cast pairDist_pos hz)
        (by exact_mod_cast pairDist_le_sum z))
    rw [← S.add_sum_erase (fun q => excess q z) hp] at htotal
    have hspecial : t ≤ -excess p z := by
      simpa only [excess, logPart, pairSum, pairDist, neg_sub, sub_mul] using
        hdef _ ha.1 _ ha.2.1 ha.2.2
    linarith only [htotal, hspecial]
  have hcard : (B.offDiag.card : ℝ) = (B.card : ℝ) * ((B.card : ℝ) - 1) := by
    rw [Finset.offDiag_card, ← Nat.mul_sub_one, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ B.card),
      Nat.cast_one]
  have hlog : 0 ≤ Real.log (2 * (H : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Real.log_natCast_nonneg (2 * H)
  apply (mul_le_mul_iff_right₀ (by exact_mod_cast hm : (0 : ℝ) < B.card)).mp
  calc
    (B.card : ℝ) * (((B.card : ℝ) - 1) * t) = ∑ _z ∈ B.offDiag, t := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_assoc]
    _ ≤ ∑ z ∈ B.offDiag, ∑ q ∈ S.erase p, excess q z := Finset.sum_le_sum hpair
    _ = ∑ q ∈ S.erase p, ∑ z ∈ B.offDiag, excess q z := Finset.sum_comm
    _ ≤ ∑ _q ∈ S.erase p, (B.card : ℝ) * Real.log (2 * (H : ℝ)) :=
      Finset.sum_le_sum fun q hq => prime_budget B (hS q (Finset.mem_of_mem_erase hq)) hH
        (fun b h => (hb b h).2)
    _ ≤ ∑ _q ∈ S, (B.card : ℝ) * Real.log (2 * (H : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..)
        (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) hlog)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end Erdos126
