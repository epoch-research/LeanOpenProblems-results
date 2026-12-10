import Submission.Defs

/-! Colourings and comparisons for the reduced local depths. -/

namespace Erdos126Aux

private theorem modEq_iff_dvd_dist {q a b : ℕ} :
    a ≡ b [MOD q] ↔ q ∣ Nat.dist a b := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
  · rw [Nat.ModEq.comm, Nat.dist_eq_sub_of_le_right h, Nat.modEq_iff_dvd' h]

/-- If divisibility of `s` makes divisibility of the two inputs equivalent,
any positive extra depth of `s` forces the input valuations to coincide. -/
private theorem depth_spec {p a b s t : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hs : s ≠ 0) (ht : 0 < t)
    (h : t ≤ s.factorization p - min (a.factorization p) (b.factorization p))
    (transfer : ∀ q, q ∣ s → (q ∣ a ↔ q ∣ b)) :
    a.factorization p = b.factorization p ∧ p ^ (a.factorization p + t) ∣ s := by
  let v := min (a.factorization p) (b.factorization p)
  have hle : v + t ≤ s.factorization p := by dsimp [v]; omega
  have hdiv : p ^ (v + 1) ∣ s := (hp.pow_dvd_iff_le_factorization hs).2 (by omega)
  have he := transfer _ hdiv
  rw [hp.pow_dvd_iff_le_factorization ha.ne', hp.pow_dvd_iff_le_factorization hb.ne'] at he
  have hv : a.factorization p = b.factorization p := by dsimp [v] at he; omega
  refine ⟨hv, (hp.pow_dvd_iff_le_factorization hs).2 ?_⟩
  simpa only [v, ← hv, min_self] using hle

private theorem plusDepth_spec {p a b t : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) (h : t ≤ plusDepth p a b) :
    a.factorization p = b.factorization p ∧ p ^ (a.factorization p + t) ∣ a + b := by
  apply depth_spec hp ha hb (by omega : a + b ≠ 0) ht h
  exact fun q hq => ⟨fun ha' => (Nat.dvd_add_iff_right ha').2 hq,
    fun hb' => (Nat.dvd_add_iff_left hb').2 hq⟩

private theorem minusDepth_spec {p a b t : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (ht : 0 < t) (h : t ≤ minusDepth p a b) :
    a.factorization p = b.factorization p ∧ p ^ (a.factorization p + t) ∣ Nat.dist a b := by
  apply depth_spec hp ha hb (Nat.dist_pos_of_ne hab).ne' ht h
  exact fun q hq => (modEq_iff_dvd_dist.2 hq).dvd_iff dvd_rfl

/-- Strip the common power of `p` from a homogeneous sum or distance. -/
private theorem strip_common {p a b t : ℕ} (hp : p.Prime) (f : ℕ → ℕ → ℕ)
    (hf : ∀ s x y, f (s * x) (s * y) = s * f x y)
    (hv : a.factorization p = b.factorization p) (h : p ^ (a.factorization p + t) ∣ f a b) :
    p ^ t ∣ f (ordCompl[p] a) (ordCompl[p] b) := by
  have hb : p ^ a.factorization p * ordCompl[p] b = b := by
    rw [hv, Nat.ordProj_mul_ordCompl_eq_self]
  apply (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (a.factorization p))).1
  rwa [← pow_add, ← hf, Nat.ordProj_mul_ordCompl_eq_self a p, hb]

private theorem cast_eq_neg_iff {a b q : ℕ} :
    (a : ZMod q) = -(b : ZMod q) ↔ q ∣ a + b := by
  rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]

/-- Units cannot be their own negatives at the chosen modulus (`p`, or `4` at `p = 2`). -/
private theorem not_dvd_double {p n : ℕ} (hp : p.Prime) (hn : ¬p ∣ n) :
    ¬p ^ ((if p = 2 then 1 else 0) + 1) ∣ n + n := by
  by_cases h₂ : p = 2
  · subst p
    change ¬4 ∣ n + n
    omega
  · simp only [if_neg h₂, zero_add, pow_one, ← two_mul]
    exact hp.not_dvd_mul (fun h => h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)) hn

theorem exists_colour {p : ℕ} (hp : p.Prime) : ∃ c : ℕ → Bool, ∀ {a b : ℕ},
    0 < a → 0 < b → a ≠ b → (if c a = c b then plusDepth p a b else minusDepth p a b) ≤
      (if p = 2 then 1 else 0) := by
  let k : ℕ := if p = 2 then 1 else 0
  let q := p ^ (k + 1)
  let : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  let u (n : ℕ) : ZMod q := (ordCompl[p] n : ℕ)
  let colour (x : ZMod q) := decide (x.val < (-x).val)
  have opposite (n : ℕ) (hn : 0 < n) : colour (-u n) ≠ colour (u n) := by
    have hdiv : ¬q ∣ ordCompl[p] n + ordCompl[p] n :=
      not_dvd_double hp (Nat.not_dvd_ordCompl hp hn.ne')
    have hne : u n ≠ -u n := fun h => hdiv (cast_eq_neg_iff.1 h)
    have hval : (u n).val ≠ (-u n).val := fun h => hne (ZMod.val_injective q h)
    simp only [colour, neg_neg, ne_eq, decide_eq_decide]
    omega
  refine ⟨fun n => colour (u n), ?_⟩
  intro a b ha hb hab
  change (if colour (u a) = colour (u b) then _ else _) ≤ k
  split_ifs with hc
  · apply le_of_not_gt
    intro h
    obtain ⟨hv, hd⟩ := plusDepth_spec hp ha hb (Nat.succ_pos k) h
    have hsum := strip_common hp (· + ·) (fun s x y => (Nat.mul_add s x y).symm) hv hd
    have he : u a = -u b := cast_eq_neg_iff.2 hsum
    exact opposite b hb (he ▸ hc)
  · apply le_of_not_gt
    intro h
    obtain ⟨hv, hd⟩ := minusDepth_spec hp ha hb hab (Nat.succ_pos k) h
    have hdist := strip_common hp Nat.dist Nat.dist_mul_left hv hd
    have he : u a = u b := (ZMod.natCast_eq_natCast_iff _ _ _).2 (modEq_iff_dvd_dist.2 hdist)
    exact hc (congrArg colour he)

theorem min_plusDepth_le_minusDepth {p z b d : ℕ} (hp : p.Prime) (hz : 0 < z) (hb : 0 < b)
    (hd : 0 < d) (hbd : b ≠ d) :
    min (plusDepth p z b) (plusDepth p z d) ≤ minusDepth p b d := by
  let t := min (plusDepth p z b) (plusDepth p z d)
  change t ≤ _
  by_cases h0 : t = 0
  · simp [h0]
  have ht := Nat.pos_of_ne_zero h0
  obtain ⟨hvb, hsum_b⟩ := plusDepth_spec hp hz hb ht (min_le_left _ _)
  obtain ⟨hvd, hsum_d⟩ := plusDepth_spec hp hz hd ht (min_le_right _ _)
  have hdist : p ^ (z.factorization p + t) ∣ Nat.dist b d := by
    rw [← Nat.dist_add_add_left z b d]
    exact dvd_add (Nat.dvd_sub hsum_b hsum_d) (Nat.dvd_sub hsum_d hsum_b)
  have hle := (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hbd).ne').1 hdist
  simp only [minusDepth, ← hvb, ← hvd, min_self]
  omega

end Erdos126Aux
