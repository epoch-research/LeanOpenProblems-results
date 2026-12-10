import Submission.Base
import Submission.LowerHost
import Submission.AsymUpper

/-! Realizing a pattern exponent by the ordinary extremal number of a single
finite bipartite graph. -/

namespace E571
open SimpleGraph Asymptotics Filter

/-- Induced subsampling from `m` to `n` vertices preserves the expected edge
density. In particular a bounded ratio of orders costs only a constant factor
in the extremal number. This does not require the forbidden graph to have
full support. -/
private theorem compare_orders {V : Type} (H : SimpleGraph V) {m n K : ℕ}
    (hn : 2 ≤ n) (hnm : n ≤ m) (hscale : m ≤ K * n) :
    (extremalNumber m H : ℝ) ≤ (2 * (K : ℝ) ^ 2) * extremalNumber n H := by
  have hcn : (0 : ℝ) < n.choose 2 := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hcm : (0 : ℝ) < m.choose 2 := Nat.cast_pos.mpr (Nat.choose_pos (hn.trans hnm))
  have hden := antitoneOn_extremalNumber_div_choose_two H hn (hn.trans hnm) hnm
  have hchoose : (m.choose 2 : ℝ) ≤ 2 * (K : ℝ) ^ 2 * (n.choose 2 : ℝ) := by
    have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hsq : (m : ℝ) ^ 2 ≤ ((K : ℝ) * n) ^ 2 := by gcongr; exact_mod_cast hscale
    have hnsq : (n : ℝ) ^ 2 ≤ 2 * ((n : ℝ) * (n - 1)) := by
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hnr)]
    rw [Nat.cast_choose_two, Nat.cast_choose_two]
    nlinarith only [hsq, Nat.cast_nonneg (α := ℝ) m,
      mul_le_mul_of_nonneg_left hnsq (sq_nonneg (K : ℝ))]
  apply (mul_le_mul_iff_left₀ hcn).mp
  calc
    _ ≤ (extremalNumber n H : ℝ) * m.choose 2 := (div_le_div_iff₀ hcm hcn).mp hden
    _ ≤ (extremalNumber n H : ℝ) * (2 * (K : ℝ) ^ 2 * (n.choose 2 : ℝ)) := by gcongr
    _ = _ := by ring

/-- Interpolate from the geometric field-size sequence. With `B = b ^ e`,
choose `t` so that `n ≤ B ^ t ≤ B * n` and subsample the host of order `2 * B ^ t`. -/
private theorem lower_of_geometric {V : Type} (H : SimpleGraph V) {e u b t₀ : ℕ} {α : ℝ}
    (hu : 0 < u) (ha : u ≤ e) (eq : α = 2 - (u : ℝ) / e) (hb : 1 < b)
    (host : ∀ t : ℕ, t₀ ≤ t → (b ^ t) ^ (2 * e - u) ≤ extremalNumber (2 * (b ^ t) ^ e) H) :
    (fun n : ℕ => (n : ℝ) ^ α) =O[atTop] (fun n : ℕ => (extremalNumber n H : ℝ)) := by
  have he : 0 < e := hu.trans_le ha
  have her : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have hexp : (e : ℝ) * α = (↑(2 * e - u) : ℝ) := by
    rw [eq, Nat.cast_sub (by omega : u ≤ 2 * e), Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have hα : 0 ≤ α := nonneg_of_mul_nonneg_right (hexp ▸ Nat.cast_nonneg _) her
  let B := b ^ e
  have hB : 1 < B := one_lt_pow₀ hb he.ne'
  refine isBigO_iff.mpr ⟨2 * ((2 * B : ℕ) : ℝ) ^ 2, eventually_atTop.mpr
    ⟨max 2 (B ^ t₀), fun n hn => ?_⟩⟩
  have hn₂ : 2 ≤ n := (le_max_left ..).trans hn
  let t := Nat.log B n + 1
  have ht : t₀ ≤ t := (Nat.le_log_of_pow_le hB ((le_max_right ..).trans hn)).trans (Nat.le_succ _)
  have hpow : (b ^ t) ^ e = B ^ t := pow_right_comm b t e
  have hnq : n ≤ (b ^ t) ^ e := by rw [hpow]; exact (Nat.lt_pow_succ_log_self hB n).le
  let m := 2 * (b ^ t) ^ e
  have hnm : n ≤ m := by dsimp only [m]; omega
  have hscale : m ≤ (2 * B) * n := calc
    m = 2 * (B ^ (Nat.log B n) * B) := by
      change 2 * (b ^ t) ^ e = _
      rw [hpow, show B ^ t = B ^ (Nat.log B n) * B from pow_succ B _]
    _ ≤ 2 * (n * B) := by gcongr; exact Nat.pow_log_le_self B (by omega)
    _ = _ := by ring
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  calc
    (n : ℝ) ^ α ≤ (↑((b ^ t) ^ e) : ℝ) ^ α :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnq) hα
    _ = (↑((b ^ t) ^ (2 * e - u)) : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _), hexp, Real.rpow_natCast]
      norm_cast
    _ ≤ (extremalNumber m H : ℝ) := by exact_mod_cast host t ht
    _ ≤ _ := compare_orders H hn₂ hnm hscale

/-- Include all old copies in the successor power, fixing the roots. -/
private theorem contained_succ_power (P : RP) (hb : P.Bip) (p : ℕ) :
    (P.power p).graph ⊑ (P.power (p + 1)).graph := by
  let f : (P.power p).V ↪ (P.power (p + 1)).V :=
    (Function.Embedding.refl P.R).sumMap (Fin.castSuccEmb.prodMap (.refl P.U))
  have hplace (i : Fin p) (v : P.R ⊕ P.U) : f (P.place i v) = P.place i.castSucc v := by
    cases v <;> rfl
  refine ⟨((P.power p).homOfSlots f ?_).toCopy f.injective⟩
  rintro ⟨i, e⟩
  change (P.power (p + 1)).graph.Adj (f (P.place i (P.l e))) (f (P.place i (P.r e)))
  rw [hplace, hplace]
  exact LowerHost.power_adj P hb (n := p + 1) (i.castSucc, e)

private theorem bipartite_power (P : RP) (hb : P.Bip) (p : ℕ) :
    (P.power p).graph.IsBipartite := by
  have hcol (i : Fin p) (v : P.R ⊕ P.U) : (P.power p).col (P.place i v) = P.col v := by
    cases v <;> rfl
  let c : (P.power p).graph.Coloring Bool := (P.power p).homOfSlots (P.power p).col (by
    rintro ⟨i, e⟩
    change (P.power p).col (P.place i (P.l e)) ≠ (P.power p).col (P.place i (P.r e))
    simpa only [hcol] using hb e)
  simpa using c.colorable

/-- A matching upper bound for every positive power of the rooted template
realizes its exponent by one finite bipartite graph. -/
theorem RP.realize (P : RP) (hb : P.Bip) (hs : P.Simple) (hr : P.RootIndependent)
    (hu : 0 < Fintype.card P.U) (ha : Fintype.card P.U ≤ Fintype.card P.E)
    (α : ℝ) (eq : α = 2 - (Fintype.card P.U : ℝ) / Fintype.card P.E)
    (up : ∀ p : ℕ, 0 < p → (P.power p).Upper α) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta Filter.atTop (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ α) := by
  obtain ⟨p, b, t₀, hb', host⟩ := P.lowerHost hb hs hr hu ha
  -- The successor retains the lower bound and is unconditionally a positive power.
  let H := (P.power (p + 1)).graph
  let iso := H.overFinIso rfl
  refine ⟨_, H.overFin rfl, Colorable.of_hom iso.symm.toHom (bipartite_power P hb (p + 1)), ?_⟩
  simp_rw [← extremalNumber_congr_right iso]
  refine ⟨(up (p + 1) (Nat.succ_pos _)).isBigO_extremalNumber, ?_⟩
  apply lower_of_geometric H (t₀ := t₀) hu ha eq hb'
  intro t ht
  exact (host t ht).trans (contained_succ_power P hb p).extremalNumber_le

end E571
