import Submission.FourierData
import Submission.ParamCount

/-! # Removing the fourth input by differencing

We average on the progression with step `2p` in the kernel of `P4 p`.
The second and third inputs localize all the translates well inside the
summation box. Thus the expanded square after Cauchy–Schwarz gives the
exact sums `triD`, with no truncation of their domains.
-/

noncomputable section
open Finset Filter
namespace E773.FI

namespace Shift

private def F (p : ZZ) (f g h : Fn) (a : ZZ) : ℂ :=
  f (P1 p a) * star (g (P2 p a)) * star (h (P3 p a))

private def step (p : ZZ) (t : ℤ) : ZZ := (p.1 * (2*t), p.2 * (2*t))

private lemma step_sub (p : ZZ) (s t : ℤ) : step p t + step p (s-t) = step p s := by
  ext <;> simp only [step, Prod.fst_add, Prod.snd_add] <;> ring

private lemma fixed (p a : ZZ) (t : ℤ) : P4 p (a + step p t) = P4 p a := by
  simp only [P4, step, Prod.fst_add, Prod.snd_add]
  ring

private lemma shifted (p a : ZZ) (f g h : Fn) (t : ℤ) :
    F p f g h (a + step p t) * star (F p f g h a) =
      F p (diff f (pyU p * (2*t))) (diff g (pyV p * (2*t))) (diff h (pyW p * (2*t))) a := by
  have h1 : P1 p (a + step p t) = P1 p a + pyU p * (2*t) := by
    simp only [P1, step, pyU, Prod.fst_add, Prod.snd_add]; ring
  have h2 : P2 p (a + step p t) = P2 p a + pyV p * (2*t) := by
    simp only [P2, step, pyV, Prod.fst_add, Prod.snd_add]; ring
  have h3 : P3 p (a + step p t) = P3 p a + pyW p * (2*t) := by
    simp only [P3, step, pyW, Prod.fst_add, Prod.snd_add]; ring
  simp only [F, diff, h1, h2, h3, star_mul, star_star]
  ring

section
variable [Scale] {i : ℕ} {p : ZZ} {f g h : Fn}

/-- Two support conditions already put the summation point in the smaller box. -/
private lemma small_box (hr : 0 < R i) (hp : p ∈ shell (R i)) {a : ZZ}
    (h2 : P2 p a ∈ bs (N i)) (h3 : P3 p a ∈ bs (N i)) :
    a ∈ box (2 * spanR i) := by
  have hp' : (R i : ℤ)^2 ≤ pyU p := by
    unfold pyU
    rcases le_max_iff.mp (mem_shell.mp hp).1 with hc | hd
    · have hc' : (R i : ℤ) ≤ |p.1| := by rw [← Int.natCast_natAbs]; exact_mod_cast hc
      exact (pow_le_pow_left₀ (by positivity) hc' 2).trans (by
        rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _))
    · have hd' : (R i : ℤ) ≤ |p.2| := by rw [← Int.natCast_natAbs]; exact_mod_cast hd
      exact (pow_le_pow_left₀ (by positivity) hd' 2).trans (by
        rw [sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _))
  have ha : pyU a ≤ ((↑(2 * spanR i : ℕ) : ℤ))^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (R i : ℤ)^2 by positivity)
    have hs (x : ℤ) (hx : x ∈ bs (N i)) : x^2 ≤ (N i : ℤ)^2 :=
      sq_le_sq.mpr ((mem_bs_abs.mp hx).trans (le_abs_self _))
    calc
      _ ≤ pyU p * pyU a := mul_le_mul_of_nonneg_right hp' (by unfold pyU; positivity)
      _ = P2 p a ^ 2 + P3 p a ^ 2 := (P1_sq_add_P4_sq p a).symm.trans (Pyth p a)
      _ ≤ (N i : ℤ)^2 + (N i : ℤ)^2 := add_le_add (hs _ h2) (hs _ h3)
      _ ≤ _ := by
        rw [show N i = R i * spanR i by rw [N_eq, Q, sq, spanR, mul_assoc]]
        push_cast
        nlinarith only [sq_nonneg ((R i : ℤ) * spanR i)]
  rw [mem_box, mem_bs_abs, mem_bs_abs]
  unfold pyU at ha
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans ha
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]; exact (le_add_of_nonneg_left (sq_nonneg _)).trans ha

private lemma off_box (hr : 0 < R i) (hp : p ∈ shell (R i))
    (hg : Supported (N i) g) (hh : Supported (N i) h) (f : Fn)
    (a : ZZ) (ha : a ∉ box (2 * spanR i)) : F p f g h a = 0 := by
  by_cases h2 : P2 p a ∈ bs (N i)
  · have h3 : P3 p a ∉ bs (N i) := fun h3 => ha (small_box hr hp h2 h3)
    simp [F, hh _ h3]
  · simp [F, hg _ h2]

private lemma sum_shift (hp : p ∈ shell (R i)) {t : ℤ} (ht : t ∈ bM i)
    (w : ZZ → ℂ) (hw : ∀ a, a ∉ box (2 * spanR i) → w a = 0) :
    ∑ a ∈ box (extent i), w (a + step p t) = ∑ a ∈ box (extent i), w a := by
  have coord {x y : ℤ} (hx : x ∈ bs (2 * spanR i)) (hy : y ∈ bs (2 * R i)) :
      x - y * (2*t) ∈ bs (extent i) := by
    apply mem_bs.mpr
    refine (Int.natAbs_sub_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_mul]
    calc
      _ ≤ 2 * spanR i + 2 * R i * (2 * M i) := Nat.add_le_add (mem_bs.mp hx)
        (Nat.mul_le_mul (mem_bs.mp hy) (Nat.mul_le_mul_left _ (mem_bs.mp ht)))
      _ ≤ extent i := by unfold extent spanR; nlinarith
  let B := box (2 * spanR i)
  have hs : B ⊆ box (extent i) := by
    intro a ha
    exact mem_box_max.mpr ((mem_box_max.mp ha).trans (by unfold extent; omega))
  have hs' : B ⊆ (box (extent i)).image (fun a => a + step p t) := by
    intro a ha
    obtain ⟨hx,hy⟩ := mem_box.mp ha
    obtain ⟨hc,hd⟩ := mem_box.mp (shell_subset_box _ hp)
    exact mem_image.mpr ⟨a - step p t, mem_box.mpr ⟨coord hx hc, coord hy hd⟩, sub_add_cancel _ _⟩
  calc
    _ = ∑ a ∈ (box (extent i)).image (fun a => a + step p t), w a :=
      (sum_image (by intro a _ b _ he; exact add_right_cancel he)).symm
    _ = ∑ a ∈ B, w a := (sum_subset hs' fun a _ => hw a).symm
    _ = _ := sum_subset hs fun a _ => hw a

private lemma shifted_raw (hr : 0 < R i) (hp : p ∈ shell (R i))
    (hg : Supported (N i) g) (hh : Supported (N i) h) (f v : Fn) {t : ℤ} (ht : t ∈ bM i) :
    ∑ a ∈ box (extent i), F p f g h (a + step p t) * v (P4 p a) =
      raw (extent i) p f g h v := by
  have he := sum_shift hp ht (fun a => F p f g h a * v (P4 p a))
    (fun a ha => by rw [off_box hr hp hg hh f a ha, zero_mul])
  simp only [fixed] at he
  exact he

private lemma shifted_pair (hr : 0 < R i) (hp : p ∈ shell (R i))
    (hg : Supported (N i) g) (hh : Supported (N i) h) (f : Fn) (s : ℤ) {t : ℤ} (ht : t ∈ bM i) :
    ∑ a ∈ box (extent i), F p f g h (a + step p s) * star (F p f g h (a + step p t)) =
      triD (extent i) p (s-t) f g h := by
  have he := sum_shift hp ht (fun a => F p f g h (a + step p (s-t)) * star (F p f g h a))
    (fun a ha => by rw [off_box hr hp hg hh f a ha, star_zero, mul_zero])
  simp only [add_assoc, step_sub] at he
  exact he.trans (sum_congr rfl fun a _ => shifted p a f g h (s-t))

end

/-! ## Averaging shifts and expanding the square -/

private lemma sq_cast (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The correlation of two translates only depends on the difference of
indices. For each first index, those differences lie injectively in `bs m`. -/
private lemma shift_cs {α : Type*} {m : ℕ} (hm : 0 < m) (A : Finset α)
    (w : ℕ → α → ℂ) (v : α → ℂ) (z : ℂ) (C : ℤ → ℂ)
    (hz : ∀ t ∈ range m, ∑ a ∈ A, w t a * v a = z)
    (hc : ∀ t ∈ range m, ∀ u ∈ range m,
      ∑ a ∈ A, w t a * star (w u a) = C ((t:ℤ)-u)) :
    (m:ℝ) * ‖z‖^2 ≤ (∑ a ∈ A, ‖v a‖^2) * ∑ t ∈ bs m, ‖C t‖ := by
  let W (a : α) := ∑ t ∈ range m, w t a
  have hz' : ∑ a ∈ A, W a * v a = (m:ℂ) * z := by
    simp only [W, sum_mul]
    rw [sum_comm, sum_congr rfl hz, sum_const, card_range, nsmul_eq_mul]
  have hex : ((∑ a ∈ A, ‖W a‖^2 : ℝ) : ℂ) =
      ∑ t ∈ range m, ∑ u ∈ range m, C ((t:ℤ)-u) := by
    simp only [Complex.ofReal_sum, sq_cast, W, star_sum, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t ht => ?_
    rw [sum_comm]
    exact sum_congr rfl (hc t ht)
  have hW : ∑ a ∈ A, ‖W a‖^2 ≤ (m:ℝ) * ∑ t ∈ bs m, ‖C t‖ := by
    rw [← Real.norm_of_nonneg (show 0 ≤ ∑ a ∈ A, ‖W a‖^2 by positivity),
      ← Complex.norm_real, hex]
    calc
      _ ≤ ∑ _ ∈ range m, ∑ t ∈ bs m, ‖C t‖ := by
        refine norm_sum_le_of_le _ fun t ht => (norm_sum_le _ _).trans ?_
        let J := (range m).image fun u : ℕ => (t:ℤ) - u
        have hJ : J ⊆ bs m := by
          intro x hx
          obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
          rw [mem_range] at ht hu
          rw [mem_bs_bounds]; omega
        calc
          _ = ∑ x ∈ J, ‖C x‖ := (sum_image (by
            intro a _ b _ he
            change (t:ℤ) - a = (t:ℤ) - b at he
            omega)).symm
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg hJ fun _ _ _ => norm_nonneg _
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : (0:ℝ) < m)
  calc
    _ = ‖(m:ℂ)*z‖^2 := by rw [norm_mul, Complex.norm_natCast]; ring
    _ ≤ (∑ a ∈ A, ‖W a‖ * ‖v a‖)^2 := by
      rw [← hz']
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      simpa only [norm_mul] using norm_sum_le A (fun a => W a * v a)
    _ ≤ (∑ a ∈ A, ‖W a‖^2) * ∑ a ∈ A, ‖v a‖^2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_right hW (by positivity)).trans (le_of_eq (by ring))

/-- An elementary large-value estimate, allowing one exceptional index `0`. -/
private lemma count_large {m : ℕ} (hm : 0 < m) {X L C : ℝ}
    (hX : 0 < X) (hL : 0 ≤ L) (hm' : 4 * L * C ≤ m)
    (u : ℤ → ℝ) (hav : (m:ℝ) * X ≤ L * ∑ t ∈ bs m, u t) (hub : ∀ t, u t ≤ C * X) :
    (m:ℝ) ≤ 4 * L * C * (((bs m).filter fun t => t ≠ 0 ∧ X ≤ 6 * L * u t).card : ℝ) := by
  let P (t : ℤ) := t ≠ 0 ∧ X ≤ 6 * L * u t
  let B := 6 * L * (C * X)
  have hb (t : ℤ) : 6 * L * u t ≤ B := mul_le_mul_of_nonneg_left (hub t) (by positivity)
  have ht (t : ℤ) : 6 * L * u t ≤ X + (if t = 0 then B else 0) + (if P t then B else 0) := by
    by_cases h0 : t = 0
    · rw [if_pos h0, if_neg (show ¬P t from fun h => h.1 h0), add_zero]
      exact (hb _).trans (le_add_of_nonneg_left hX.le)
    rw [if_neg h0, add_zero]
    by_cases hp : P t
    · rw [if_pos hp]; exact (hb _).trans (le_add_of_nonneg_left hX.le)
    rw [if_neg hp, add_zero]
    exact le_of_not_ge (fun h => hp ⟨h0,h⟩)
  have hs : 6 * L * ∑ t ∈ bs m, u t ≤
      (bs m).card * X + B + ((bs m).filter P).card * B := by
    rw [Finset.mul_sum]
    refine (sum_le_sum fun t _ => ht t).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq',
      if_pos (zero_mem_bs _), ← sum_filter, sum_const, nsmul_eq_mul]
  have hc : ((bs m).card : ℝ) ≤ 3 * m := by exact_mod_cast card_bs_le hm
  apply le_of_mul_le_mul_right _ hX
  dsimp only [B, P] at hs
  linarith only [hs, hav, mul_le_mul_of_nonneg_right hc hX.le,
    mul_le_mul_of_nonneg_right hm' hX.le]

variable [Scale] {i k : ℕ} {p : ZZ} {f g h v : Fn} {B : ℝ}

/-- The `P4` fibers give an L² cost at the scale of the area of the box. -/
private lemma energy (hr : 0 < R i) (hm : 0 < M i) (hp : Good (R i) k p)
    (hv : Supported (N i) v) (hv' : Minimize.normSq (bs (N i)) (N i) v ≤ B) :
    ∑ a ∈ box (extent i), ‖v (P4 p a)‖^2 ≤ (1 + 40 * (k:ℝ)) * B * (spanR i : ℝ)^2 := by
  have hf (x : ℤ) : (((box (extent i)).filter fun a => P4 p a = x).card : ℝ) ≤
      (1 + 40 * (k:ℝ)) * M i := by
    refine (fiber_P4_le hr hp.1 _ _).trans ?_
    have he : 2 * (extent i : ℝ) * p.1.gcd p.2 / R i =
        40 * (p.1.gcd p.2 : ℝ) * M i := by
      rw [extent, spanR, div_eq_iff (by positivity : (R i:ℝ) ≠ 0)]
      push_cast; ring
    rw [he, add_mul, one_mul]
    exact add_le_add (by exact_mod_cast hm) (by gcongr; exact hp.2.1)
  have hn : (N i:ℝ) ≠ 0 := by rw [N_eq, Q]; positivity
  calc
    _ = ∑ a ∈ box (extent i) with P4 p a ∈ bs (N i), ‖v (P4 p a)‖^2 := by
      symm
      refine sum_subset (filter_subset _ _) fun a ha hna => ?_
      simp [hv _ (fun e => hna (mem_filter.mpr ⟨ha,e⟩))]
    _ ≤ (1 + 40 * (k:ℝ)) * M i * ∑ x ∈ bs (N i), ‖v x‖^2 := by
      rw [← sum_fiberwise_eq_sum_filter _ _ (P4 p), Finset.mul_sum]
      refine sum_le_sum fun x _ => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hf x) (sq_nonneg _))
      rw [← nsmul_eq_mul, ← sum_const]
      exact le_of_eq (sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2])
    _ ≤ _ := by
      rw [Minimize.sum_sq_eq _ hn]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg _))
        (by positivity)).trans (le_of_eq ?_)
      rw [N_eq, Q, spanR]; push_cast; ring

private lemma large_sum (hr : 0 < R i) (hm : 0 < M i) (hp : Good (R i) k p)
    (hg : Supported (N i) g) (hh : Supported (N i) h) (hv : Supported (N i) v)
    (hv' : Minimize.normSq (bs (N i)) (N i) v ≤ B)
    (hz : (spanR i : ℝ)^2 ≤ k * ‖raw (extent i) p f g h v‖) :
    (M i : ℝ) * (spanR i : ℝ)^2 ≤ (k:ℝ)^2 * ((1 + 40 * k) * B) *
      ∑ t ∈ bM i, ‖triD (extent i) p t f g h‖ := by
  have ht (j : ℕ) (hj : j ∈ range (M i)) : (j:ℤ) ∈ bM i := by
    rw [mem_range] at hj
    rw [bM, mem_bs_bounds]; omega
  have hcs := shift_cs hm (box (extent i)) (fun t a => F p f g h (a + step p t))
    (fun a => v (P4 p a)) (raw (extent i) p f g h v) (fun t => triD (extent i) p t f g h)
    (fun j hj => shifted_raw hr hp.1 hg hh f v (ht j hj))
    (fun j _ l hl => shifted_pair hr hp.1 hg hh f j (ht l hl))
  have he := energy hr hm hp hv hv'
  apply le_of_mul_le_mul_right _ (show 0 < (spanR i:ℝ)^2 by unfold spanR; positivity)
  calc
    _ ≤ (M i:ℝ) * ((k:ℝ) * ‖raw (extent i) p f g h v‖)^2 := by
      rw [mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hz _) (by positivity)
    _ = (k:ℝ)^2 * ((M i:ℝ) * ‖raw (extent i) p f g h v‖^2) := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (hcs.trans
        (mul_le_mul_of_nonneg_right he (by positivity))) (sq_nonneg _)).trans (le_of_eq ?_)
      unfold bM; ring

private lemma pointwise (hr : 0 < R i) (hm : 0 < M i) (p : ZZ)
    (hf : Bounded B f) (hg : Bounded B g) (hh : Bounded B h) (t : ℤ) :
    ‖triD (extent i) p t f g h‖ ≤ 1681 * B^6 * (spanR i : ℝ)^2 := by
  have hs : 0 < spanR i := Nat.mul_pos hr hm
  have hc : ((box (extent i)).card : ℝ) ≤ 1681 * (spanR i : ℝ)^2 := by
    have hc' : (box (extent i)).card ≤ 1681 * spanR i ^ 2 := by
      rw [card_box, extent, show 1681 * spanR i ^ 2 = (41*spanR i)^2 by ring]
      gcongr; omega
    exact_mod_cast hc'
  have hd {w : Fn} (hw : Bounded B w) (u x : ℤ) : ‖diff w u x‖ ≤ B^2 := by
    rw [diff, norm_mul, norm_star, sq]
    exact mul_le_mul (hw _) (hw _) (norm_nonneg _) hw.nonneg
  unfold triD tri
  calc
    _ ≤ ∑ _ ∈ box (extent i), B^2 * B^2 * B^2 := by
      apply norm_sum_le_of_le
      intro a _
      simp only [norm_mul, norm_star]
      gcongr
      · exact hd hf _ _
      · exact hd hg _ _
      · exact hd hh _ _
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq (by ring))

end Shift

/-! ## Uniform thresholds and density -/

private lemma count_pairs (S : Finset ZZ) (T : Finset ℤ) (P : ZZ × ℤ → Prop)
    [DecidablePred P] :
    (((S ×ˢ T).filter P).card : ℝ) = ∑ p ∈ S, ((T.filter fun t => P (p,t)).card : ℝ) := by
  simp only [card_filter, sum_product, Nat.cast_sum]

private lemma good_mono {r k K : ℕ} {p : ZZ} (hp : Good r k p) (hk : k ≤ K) : Good r K p := by
  have h : (k:ℤ) ≤ K := by exact_mod_cast hk
  exact ⟨hp.1, hp.2.1.trans hk, hp.2.2.1.trans (mul_le_mul_of_nonneg_right h (abs_nonneg _)),
    hp.2.2.2.trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))⟩

private lemma common_bound [Scale] {f g h v : Fam}
    (hf : Bdd f) (hg : Bdd g) (hh : Bdd h) (hv : Ltwo v) :
    ∃ B : ℕ → ℝ, Mild (val B) ∧ ∀ᶠ i in U,
      Bounded (B i) (f i) ∧ Bounded (B i) (g i) ∧ Bounded (B i) (h i) ∧
      Minimize.normSq (bs (N i)) (N i) (v i) ≤ B i := by
  obtain ⟨a,ha,ha'⟩ := hf.2
  obtain ⟨b,hb,hb'⟩ := hg.2
  obtain ⟨c,hc,hc'⟩ := hh.2
  refine ⟨fun i => max (max (a i) (b i))
    (max (c i) (Minimize.normSq (bs (N i)) (N i) (v i))), (ha.max hb).max (hc.max hv.2), ?_⟩
  filter_upwards [ha', hb', hc'] with i ha₁ hb₁ hc₁
  exact ⟨ha₁.mono ((le_max_left _ _).trans (le_max_left _ _)),
    hb₁.mono ((le_max_right _ _).trans (le_max_left _ _)),
    hc₁.mono ((le_max_left _ _).trans (le_max_right _ _)),
    (le_max_right _ _).trans (le_max_right _ _)⟩

/-- A dense set of substantial rows yields a dense set of substantial
triples of differences at nonzero shifts `2t` along the coefficient pair. -/
theorem tri_hot [Scale] {f g h v : Fam} (hf : Bdd f) (hg : Bdd g) (hh : Bdd h)
    (hv : Ltwo v) (hbig : Hot f g h v) : TriHot f g h := by
  obtain ⟨S,k,hk,hd,hrows⟩ := hbig
  obtain ⟨B,hB,hbounds⟩ := common_bound hf hg hh hv
  -- A and C are respectively the losses in the lower mean and upper pointwise bounds.
  let A (i : ℕ) := (k i : ℝ)^2 * ((1 + 40 * k i) * B i)
  let C (i : ℕ) := 1681 * B i ^ 6
  have hA : Mild (val A) := (hk.pow 2).mul ((mild_one.add ((mild_const 40).mul hk)).mul hB)
  have hC : Mild (val C) := (mild_const 1681).mul (hB.pow 6)
  have hD := ((mild_const 4).mul hA).mul hC
  have hrm : rH ≤ mH := vn_le.mpr <| .of_forall fun i =>
    (Nat.le_self_pow (by decide : 2 ≠ 0) (R i)).trans (Nat.le_self_pow (by have := D_big; omega) _)
  have hm' : ∀ᶠ i in U, 4 * A i * C i ≤ M i := vle.mp (hD.lt_rH.le.trans hrm)
  obtain ⟨K,hK,hmaj⟩ := mild_majorant (hk.max ((mild_const 6).mul hA))
  have hmaj' := (le_abs_self _).trans hmaj
  have hkK : ∀ᶠ i in U, k i ≤ K i := vn_le.mp ((le_max_left _ _).trans hmaj')
  have hAK : ∀ᶠ i in U, 6 * A i ≤ K i := vle.mp ((le_max_right _ _).trans hmaj')
  let P (i : ℕ) (a : ZZ × ℤ) := a.2 ≠ 0 ∧ (spanR i : ℝ)^2 ≤
    6 * A i * ‖triD (extent i) a.1 a.2 (f i) (g i) (h i)‖
  let T (i : ℕ) := ((S i) ×ˢ bM i).filter (P i)
  refine ⟨T, K, hK, ?_, ?_⟩
  · rw [nH_mul]
    refine (hd.mul_right mH).trans (SLe.intro hD (mul_nonneg (sz_nonneg _) mH_pos.le) ?_)
    to_ev
    filter_upwards [R_pos, M_pos, hm', hrows, hbounds, hg.1, hh.1, hv.1]
      with i hr hm hmi hrow hb hsg hsh hsv
    obtain ⟨hbf,hbg,hbh,hbv⟩ := hb
    have hA₀ : 0 ≤ A i := by have := hbf.nonneg; unfold A; positivity
    unfold T
    rw [count_pairs, Finset.mul_sum, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hgood,hz⟩ := hrow p hp
    exact Shift.count_large hm (X := (spanR i:ℝ)^2) (by unfold spanR; positivity) hA₀ hmi
      (fun t => ‖triD (extent i) p t (f i) (g i) (h i)‖)
      (Shift.large_sum hr hm hgood hsg hsh hsv hbv hz) (Shift.pointwise hr hm p hbf hbg hbh)
  · filter_upwards [hrows, hkK, hAK] with i hrow hkk hAk
    intro a ha
    obtain ⟨hmem,hnz,hl⟩ := mem_filter.mp ha
    obtain ⟨hp,ht⟩ := mem_product.mp hmem
    exact ⟨good_mono (hrow _ hp).1 hkk, ht, hnz,
      hl.trans (mul_le_mul_of_nonneg_right hAk (norm_nonneg _))⟩

end E773.FI
