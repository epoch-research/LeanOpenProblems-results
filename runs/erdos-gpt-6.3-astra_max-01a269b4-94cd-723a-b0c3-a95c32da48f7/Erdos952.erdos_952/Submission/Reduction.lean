import Submission.Base

/-! Extract finite walks avoiding all split primes up to a prescribed bound from an
infinite injective sequence of Gaussian primes with bounded steps. -/

namespace Moat

/-- A Gaussian prime killed by reduction divides the rational prime:
otherwise their Bézout identity would reduce to `0 = 1`. -/
private theorem nn_le_of_red_zero {z : GaussianInt} (hz : Prime z) (i : SP)
    (hr : red i z = 0) : nn z ≤ i.p ^ 2 := by
  have hd : z ∣ (i.p : GaussianInt) := by
    apply hz.irreducible.dvd_iff_not_isCoprime.mpr
    intro hc
    have h := hc.map (red i)
    rw [hr, map_natCast, ZMod.natCast_self] at h
    exact not_isCoprime_zero_zero h
  apply Nat.le_of_dvd (pow_pos i.prime.pos 2)
  rw [← Int.natCast_dvd_natCast, nn_int, Nat.cast_pow, sq, ← Zsqrtd.norm_natCast (d := -1)]
  exact map_dvd Zsqrtd.normMonoidHom hd

private theorem box_of_nn_le {z : GaussianInt} {R : ℕ} (h : nn z ≤ R) : Box z R := by
  rw [nn_eq] at h
  exact ⟨(Nat.le_self_pow two_ne_zero _).trans ((Nat.le_add_right _ _).trans h),
    (Nat.le_self_pow two_ne_zero _).trans ((Nat.le_add_left _ _).trans h)⟩

/-- The indices at which an injective sequence visits a given box are bounded. -/
private theorem eventually_outside {x : ℕ → GaussianInt} (hx : Function.Injective x) (R : ℕ) :
    ∃ L : ℕ, ∀ t : ℕ, ¬ Box (x (L + t)) R := by
  have hinj : Function.Injective (fun n ↦ ((x n).re, (x n).im)) := by
    intro a b h
    exact hx (Zsqrtd.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have hf := Set.finite_Icc (-(R : ℤ)) R
  obtain ⟨B, hB⟩ := ((hf.prod hf).preimage hinj.injOn).bddAbove
  refine ⟨B + 1, fun t ht ↦ ?_⟩
  have h : B + 1 + t ≤ B := by
    apply hB
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc]
    unfold Box at ht
    omega
  omega

private theorem walk_of_steps {x : ℕ → GaussianInt} {K : ℕ} (hx : Function.Injective x)
    (hs : ∀ n, Box (x (n + 1) - x n) K) (N : ℕ) : Walk K N x := by
  have forward (a d : ℕ) : Box (x (a + d) - x a) (K * d) := by
    induction d with
    | zero => simp [Box]
    | succ d ih =>
      simpa only [Nat.add_succ, Nat.mul_succ, sub_add_sub_cancel'] using ih.add (hs (a + d))
  refine ⟨hx.injOn, fun a b _ _ ↦ ?_⟩
  rcases le_total b a with h | h
  · rw [Nat.dist_eq_sub_of_le_right h]
    simpa only [Nat.add_sub_of_le h] using forward b (a - b)
  · rw [Nat.dist_eq_sub_of_le h]
    simpa only [Nat.add_sub_of_le h, neg_sub] using (forward a (b - a)).neg

theorem reduction {x : ℕ → GaussianInt} {C : ℤ} (hx : Function.Injective x)
    (hh : ∀ n, Prime (x n) ∧ (x (n + 1) - x n).norm < C) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ M N : ℕ, ∃ z : ℕ → GaussianInt, Walk K N z ∧ Avoid M N z := by
  have hs (n : ℕ) : Box (x (n + 1) - x n) (C.natAbs + 1) := by
    apply box_of_nn_le
    have h := (hh n).2
    rw [← nn_int] at h
    omega
  refine ⟨C.natAbs + 1, Nat.succ_pos _, fun M N ↦ ?_⟩
  obtain ⟨L, hL⟩ := eventually_outside hx (M ^ 2)
  refine ⟨fun t ↦ x (L + t), (walk_of_steps hx hs (L + N)).sub le_rfl, ?_⟩
  intro i hi t _ hr
  exact hL t (box_of_nn_le ((nn_le_of_red_zero (hh (L + t)).1 i hr).trans
    (Nat.pow_le_pow_left hi 2)))

end Moat
