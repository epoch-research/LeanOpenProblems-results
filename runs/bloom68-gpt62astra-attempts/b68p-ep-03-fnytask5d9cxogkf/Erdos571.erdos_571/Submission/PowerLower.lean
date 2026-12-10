import Submission.PolyHost

/-! # The lower bound from polynomial hosts

The two tags orient each unordered edge uniquely. Its left point and the auxiliary
coordinates of its right point are free parameters; the output coordinates are forced.
To pass from binary field sizes to all vertex counts, use the next sufficiently large
field and compare extremal edge densities. This also works when the forbidden graph
has isolated vertices.
-/

namespace E571.Lower

open SimpleGraph

section Edges

variable (P : Seed) (h : SizeOK P) (m : ℕ) {K : Type} [CommSemiring K] (c : Coeff P m → K)

/-- Assemble the right point in the order prescribed by `split`. -/
private def rightPoint (x : Pt P K) (z : Aux P → K) : Pt P K :=
  Sum.elim (formula P m c (Sum.elim x z)) z ∘ (split P h).symm

private theorem host_adj_iff (x y : Pt P K) :
    (host P h m c).Adj (false, x) (true, y) ↔
      ∀ o, formula P m c (input P h x y) o = y (split P h (.inl o)) := by
  simp [host, fromRel_adj, dir]

private theorem rightPoint_spec (x : Pt P K) (z : Aux P → K) :
    (host P h m c).Adj (false, x) (true, rightPoint P h m c x z) ∧
      ∀ u, rightPoint P h m c x z (split P h (.inr u)) = z u := by
  rw [host_adj_iff]
  constructor <;> intro i <;> simp [input, rightPoint]

private theorem eq_rightPoint (x y : Pt P K)
    (hy : ∀ o, formula P m c (input P h x y) o = y (split P h (.inl o))) :
    y = rightPoint P h m c x (fun u => y (split P h (.inr u))) := by
  funext i
  obtain ⟨o | u, rfl⟩ := (split P h).surjective i
  · simpa [rightPoint, input] using (hy o).symm
  · simp [rightPoint]

/-- For each left point and each choice of auxiliary coordinates, exactly one right
neighbor has those auxiliary coordinates. -/
theorem host_existsUnique_right (x : Pt P K) (z : Aux P → K) :
    ∃! y : Pt P K, (host P h m c).Adj (false, x) (true, y) ∧
      ∀ u, y (split P h (.inr u)) = z u := by
  refine ⟨rightPoint P h m c x z, rightPoint_spec P h m c x z, ?_⟩
  rintro y ⟨hy, hz⟩
  simpa only [funext hz] using eq_rightPoint P h m c x y ((host_adj_iff P h m c x y).mp hy)

private def paramEdge (p : Pt P K × (Aux P → K)) : (host P h m c).edgeSet :=
  ⟨s((false, p.1), (true, rightPoint P h m c p.1 p.2)), (rightPoint_spec P h m c p.1 p.2).1⟩

private theorem paramEdge_bijective : Function.Bijective (paramEdge P h m c) := by
  constructor
  · rintro ⟨x, z⟩ ⟨x', z'⟩ he
    have he' : s((false, x), (true, rightPoint P h m c x z)) =
        s((false, x'), (true, rightPoint P h m c x' z')) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp he' with ⟨hx, hy⟩ | ⟨hs, _⟩
    · apply Prod.ext (congrArg Prod.snd hx)
      funext u
      simpa [rightPoint] using congrArg (fun v : Node P K => v.2 (split P h (.inr u))) hy
    · exact Bool.noConfusion (congrArg Prod.fst hs)
  · have oriented (v w : Node P K) (hd : dir P h m c v w) :
        ∃ p, (paramEdge P h m c p).val = s(v, w) := by
      obtain ⟨v, x⟩ := v
      obtain ⟨w, y⟩ := w
      obtain ⟨hv, hw, hy⟩ := hd
      change v = false at hv
      change w = true at hw
      subst v w
      refine ⟨(x, fun u => y (split P h (.inr u))), ?_⟩
      exact congrArg (fun t : Pt P K => s((false, x), (true, t))) (eq_rightPoint P h m c x y hy).symm
    rintro ⟨e, he⟩
    obtain ⟨⟨v, w⟩, rfl⟩ := Sym2.mk_surjective e
    change (host P h m c).Adj v w at he
    rcases he.2 with hd | hd
    · obtain ⟨p, hp⟩ := oriented v w hd
      exact ⟨p, Subtype.ext hp⟩
    · obtain ⟨p, hp⟩ := oriented w v hd
      exact ⟨p, Subtype.ext (hp.trans Sym2.eq_swap)⟩

open scoped Classical in
/-- Exact unordered edge count, with no restrictions on the coefficient array. -/
theorem host_card_edges [Fintype K] :
    (host P h m c).edgeFinset.card =
      Fintype.card K ^ (Fintype.card P.E + (Fintype.card P.E - Fintype.card P.I)) := by
  rw [edgeFinset_card, ← Fintype.card_congr (Equiv.ofBijective _ (paramEdge_bijective P h m c))]
  simp [Pt, Dim, Aux, pow_add]

end Edges

/-- The two sides have the same size, irrespective of the coefficients. -/
theorem host_card_vertices (P : Seed) (K : Type) [Fintype K] :
    Fintype.card (Node P K) = 2 * Fintype.card K ^ Fintype.card P.E := by
  simp [Node, Pt, Dim]

/-- Choose a binary field whose side of the host has at least `n` vertices and
whose whole host still has at most `(2 * 2 ^ b) * n` vertices. -/
private theorem field_window {b B n : ℕ} (hb : 0 < b) (hn : n ≠ 0) (hBn : B ^ b ≤ n) :
    ∃ m : ℕ, m ≠ 0 ∧ B < 2 ^ m ∧ n ≤ (2 ^ m) ^ b ∧
      2 * (2 ^ m) ^ b ≤ (2 * 2 ^ b) * n := by
  let d := 2 ^ b
  let k := Nat.log d n
  have hd : 1 < d := Nat.one_lt_pow hb.ne' (by decide)
  have hlow : d ^ k ≤ n := Nat.pow_log_le_self d hn
  have hhigh : n < d ^ (k + 1) := Nat.lt_pow_succ_log_self hd n
  have heq : (2 ^ (k + 1)) ^ b = d ^ (k + 1) := by
    dsimp only [d]
    rw [← pow_mul, ← pow_mul, mul_comm (k + 1) b]
  have hq : n < (2 ^ (k + 1)) ^ b := hhigh.trans_eq heq.symm
  refine ⟨k + 1, Nat.succ_ne_zero _, ?_, hq.le, ?_⟩
  · by_contra! hle
    exact (not_le_of_gt hq) ((Nat.pow_le_pow_left hle b).trans hBn)
  · calc
      _ = (2 * d) * d ^ k := by rw [heq, pow_succ]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hlow

/-- On a side of size `q ^ b`, the desired real exponent gives exactly the
edge count: `b * (2 - a / b) = b + (b - a)`. -/
private theorem rpow_le_edgeCount {a b n q : ℕ} (hab : a ≤ b) (hb : 0 < b) (hn : n ≤ q ^ b) :
    (n : ℝ) ^ (2 - (a : ℝ) / b) ≤ (q ^ (b + (b - a)) : ℕ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hf : (a : ℝ) / b ≤ 1 := (div_le_one₀ hb').mpr (by exact_mod_cast hab)
  have hexp : (b : ℝ) * (2 - (a : ℝ) / b) = ((b + (b - a) : ℕ) : ℝ) := by
    rw [mul_sub, mul_div_cancel₀ _ hb'.ne', Nat.cast_add, Nat.cast_sub hab]
    ring
  calc
    _ ≤ ((q : ℝ) ^ b) ^ (2 - (a : ℝ) / b) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by linarith)
    _ = _ := by
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg q), hexp, Real.rpow_natCast, Nat.cast_pow]

/-- Downsampling from `N ≤ D * n` costs at most a factor `2 * D ^ 2` in the
extremal number. No condition on the forbidden graph is needed. -/
private theorem extremal_compare {W : Type*} (H : SimpleGraph W) {n N D : ℕ}
    (hn : 2 ≤ n) (hnN : n ≤ N) (hN : N ≤ D * n) :
    (extremalNumber N H : ℝ) ≤ (2 * (D : ℝ) ^ 2) * extremalNumber n H := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN' : (N : ℝ) ≤ (D : ℝ) * n := by exact_mod_cast hN
  have hc : (N.choose 2 : ℝ) ≤ (2 * (D : ℝ) ^ 2) * (n.choose 2 : ℝ) := by
    calc
      _ ≤ (N : ℝ) ^ 2 / 2 := by
        rw [Nat.cast_choose_two]
        nlinarith [show 0 ≤ (N : ℝ) by positivity]
      _ ≤ ((D : ℝ) * n) ^ 2 / 2 := by gcongr
      _ = (2 * (D : ℝ) ^ 2) * ((n : ℝ) ^ 2 / 4) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Nat.cast_choose_two]
        nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr hn')]
  have hcn : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hcN : 0 < (N.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (hn.trans hnN)
  have hd := antitoneOn_extremalNumber_div_choose_two H hn (hn.trans hnN) hnN
  apply le_of_mul_le_mul_right _ hcn
  calc
    _ ≤ (extremalNumber n H : ℝ) * (N.choose 2 : ℝ) := (div_le_div_iff₀ hcN hcn).mp hd
    _ ≤ (extremalNumber n H : ℝ) * ((2 * (D : ℝ) ^ 2) * (n.choose 2 : ℝ)) := by gcongr
    _ = _ := by ring

/-- Avoidance on sufficiently large binary extensions yields the lower bound at
*every* sufficiently large vertex count, with a constant independent of `n`. -/
theorem lower_of_avoid (P : Seed) (h : SizeOK P) (hb : 0 < Fintype.card P.E) (T B : ℕ)
    (hav : ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod 2) K],
      B < Fintype.card K → ∃ c : Coeff P (degBox P) → K,
        ((P.power T).graph).Free (host P h (degBox P) c)) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (n : ℝ) ^ (2 - (Fintype.card P.I : ℝ) / (Fintype.card P.E : ℝ)))
      (fun n : ℕ => (extremalNumber n (P.power T).graph : ℝ)) := by
  classical
  let a := Fintype.card P.I
  let b := Fintype.card P.E
  let D := 2 * 2 ^ b
  let H := (P.power T).graph
  refine Asymptotics.isBigO_iff.mpr ⟨2 * (D : ℝ) ^ 2, Filter.eventually_atTop.mpr ?_⟩
  refine ⟨max 2 (B ^ b), fun n hn => ?_⟩
  have hn2 := (le_max_left 2 (B ^ b)).trans hn
  have hBn := (le_max_right 2 (B ^ b)).trans hn
  obtain ⟨m, hm, hB, hnq, hqn⟩ := field_window hb (by omega) hBn
  let K := GaloisField 2 m
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 m hm
  obtain ⟨c, hc⟩ := hav K (by rwa [hK])
  have he : (2 ^ m) ^ (b + (b - a)) ≤ extremalNumber (2 * (2 ^ m) ^ b) H := by
    simpa only [host_card_edges, host_card_vertices, hK] using card_edgeFinset_le_extremalNumber hc
  change ‖(n : ℝ) ^ (2 - (a : ℝ) / b)‖ ≤ 2 * (D : ℝ) ^ 2 * ‖(extremalNumber n H : ℝ)‖
  rw [Real.norm_natCast, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  calc
    _ ≤ (((2 ^ m) ^ (b + (b - a)) : ℕ) : ℝ) := rpow_le_edgeCount h hb hnq
    _ ≤ (extremalNumber (2 * (2 ^ m) ^ b) H : ℝ) := by exact_mod_cast he
    _ ≤ _ := extremal_compare H hn2 (hnq.trans (Nat.le_mul_of_pos_left _ (by decide))) hqn

end E571.Lower
