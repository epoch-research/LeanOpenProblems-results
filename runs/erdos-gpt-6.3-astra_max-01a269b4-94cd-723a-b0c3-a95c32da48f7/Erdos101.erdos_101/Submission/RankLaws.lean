import Submission.GridLimits

/-!
# A regular field of marked ranks

Retain a dense subset where the two pairs of ranks are bi-Lipschitz, then extend
the second pair as a Lipschitz field on the first rank grid. This gives a compact
model after recentering. The extreme-law argument supplies a trace with a positive
supply of marked centers at which the field is approximately linear on all large
scales. Each finite patch of the trace still comes from the original tables.
-/

/- A dense set of marked intersections on which the two pairs of ranks are bi-Lipschitz. -/
namespace Four
noncomputable section
open Finset

/-- On one diagonal, attach a radius and an interval of values to each center.
Separated centers have ordered intervals. Split at a largest radius, charging
all nearby centers to that interval and recursing on the two sides. -/
private lemma diagonal_count (s : Finset P) (x r lo hi : P → ℤ) (B : ℤ) (hB : 0 ≤ B)
    (hinj : Set.InjOn x (s : Set P)) (hr : ∀ p ∈ s, 1 ≤ r p)
    (hgap : ∀ p ∈ s, B * r p ≤ hi p - lo p)
    (hmono : ∀ p ∈ s, ∀ q ∈ s, x p + r p ≤ x q - r q → hi p ≤ lo q) :
    ∀ a b : ℤ, a ≤ b → (∀ p ∈ s, a ≤ lo p ∧ hi p ≤ b) →
      B * (s.card : ℤ) ≤ 5 * (b - a) := by
  suffices h : ∀ t : Finset P, t ⊆ s → ∀ a b : ℤ, a ≤ b →
      (∀ p ∈ t, a ≤ lo p ∧ hi p ≤ b) → B * (t.card : ℤ) ≤ 5 * (b - a) from
    h s (Subset.refl _)
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro hts a b hab hbox
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp only [card_empty, Nat.cast_zero, mul_zero]
      omega
    obtain ⟨p, hp, hmax⟩ := t.exists_max_image r ht
    have hrp := hr p (hts hp)
    let L := t.filter fun q => x q < x p - 2 * r p
    let R := t.filter fun q => x p + 2 * r p < x q
    let M := t.filter fun q => x p - 2 * r p ≤ x q ∧ x q ≤ x p + 2 * r p
    have hL : L ⊂ t := by
      refine ⟨filter_subset _ _, fun h => ?_⟩
      have := (mem_filter.mp (h hp)).2
      omega
    have hR : R ⊂ t := by
      refine ⟨filter_subset _ _, fun h => ?_⟩
      have := (mem_filter.mp (h hp)).2
      omega
    have hleft : B * (L.card : ℤ) ≤ 5 * (lo p - a) := by
      apply ih L hL (hL.1.trans hts) a (lo p) (hbox p hp).1
      intro q hq
      obtain ⟨hq, hx⟩ := mem_filter.mp hq
      refine ⟨(hbox q hq).1, hmono q (hts hq) p (hts hp) ?_⟩
      have := hmax q hq
      omega
    have hright : B * (R.card : ℤ) ≤ 5 * (b - hi p) := by
      apply ih R hR (hR.1.trans hts) (hi p) b (hbox p hp).2
      intro q hq
      obtain ⟨hq, hx⟩ := mem_filter.mp hq
      refine ⟨hmono p (hts hp) q (hts hq) ?_, (hbox q hq).2⟩
      have := hmax q hq
      omega
    have hmid : M.card ≤ (Icc (x p - 2 * r p) (x p + 2 * r p)).card := by
      apply card_le_card_of_injOn x
      · exact fun q hq => mem_Icc.mpr (mem_filter.mp hq).2
      · exact hinj.mono fun _ hq => hts (mem_filter.mp hq).1
    rw [Int.card_Icc] at hmid
    have hcover : t ⊆ L ∪ R ∪ M := by
      intro q hq
      simp only [L, R, M, mem_union, mem_filter, hq, true_and]
      omega
    have hsize : (t.card : ℤ) ≤ L.card + (R.card : ℤ) + 5 * r p := by
      have := card_le_card hcover
      have := card_union_le (L ∪ R) M
      have := card_union_le L R
      omega
    have hscaled := mul_le_mul_of_nonneg_left hsize hB
    linear_combination hscaled + hleft + hright + 5 * hgap p (hts hp)

private def radius (u v : Z) : ℤ := max |u.1 - v.1| |u.2 - v.2|

private lemma radius_cast (u v : Z) : (radius u v : ℝ) = ‖u - v‖ := by
  simp [radius, Prod.norm_def, Int.norm_eq_abs]

/-- Use coordinatewise extrema, since the two changes could have opposite signs. -/
private def lowVal (u v : Z) : ℤ := min u.1 v.1 + min u.2 v.2
private def highVal (u v : Z) : ℤ := max u.1 v.1 + max u.2 v.2

private lemma radius_le_range (u v : Z) : radius u v ≤ highVal u v - lowVal u v := by
  simp only [radius, highVal, lowVal, max_le_iff, abs_le]
  omega

private lemma range_order {u v w z : Z} (huw : u ≤ w) (huz : u ≤ z)
    (hvw : v ≤ w) (hvz : v ≤ z) : highVal u v ≤ lowVal w z :=
  add_le_add (max_le (le_min huw.1 huz.1) (le_min hvw.1 hvz.1))
    (max_le (le_min huw.2 huz.2) (le_min hvw.2 hvz.2))

/-- Squares whose centers are on one diagonal and separated by the sum of their
radii are ordered in opposite directions in the two coordinates. -/
private lemma separated {p q a b : Z} {r t : ℤ} (hd : p.1 + p.2 = q.1 + q.2)
    (hsep : p.1 + r ≤ q.1 - t) (ha : radius p a ≤ r) (hb : radius q b ≤ t) :
    a.1 ≤ b.1 ∧ b.2 ≤ a.2 := by
  simp only [radius, max_le_iff, abs_le] at ha hb
  omega

private def rankBox (n : ℤ) (z : Z) : Prop :=
  (1 ≤ z.1 ∧ z.1 ≤ n) ∧ (1 ≤ z.2 ∧ z.2 ≤ n)

private def bad (E : Finset P) (u v : P → Z) (B : ℤ) : Finset P :=
  E.filter fun p => ∃ q ∈ E, B * radius (u p) (u q) < radius (v p) (v q)

private lemma bad_line_count {E s : Finset P} {u v : P → Z} {n B d : ℤ}
    (hn : 0 ≤ n) (hB : 0 ≤ B) (hinj : Set.InjOn u (E : Set P))
    (hv : ∀ p ∈ E, rankBox n (v p))
    (hmono : ∀ {p q}, p ∈ E → q ∈ E → (u p).1 ≤ (u q).1 → (u q).2 ≤ (u p).2 → v p ≤ v q)
    (hs : s ⊆ bad E u v B) (hd : ∀ p ∈ s, (u p).1 + (u p).2 = d) :
    B * (s.card : ℤ) ≤ 10 * n := by
  have hsE : s ⊆ E := fun _ hp => (mem_filter.mp (hs hp)).1
  have hbad (p : P) (hp : p ∈ s) : ∃ q ∈ E, B * radius (u p) (u q) < radius (v p) (v q) :=
    (mem_filter.mp (hs hp)).2
  choose! w hw hgap using hbad
  let r (p : P) := radius (u p) (u (w p))
  have hr (p : P) (hp : p ∈ s) : 1 ≤ r p := by
    by_contra! h
    have he : radius (u p) (u (w p)) ≤ 0 := by change r p ≤ 0; omega
    simp only [radius, max_le_iff, abs_le] at he
    have hpw := hinj (hsE hp) (hw p hp) (Prod.ext (by omega) (by omega))
    have := hgap p hp
    rw [← hpw] at this
    simp [radius] at this
  refine le_trans (diagonal_count s (fun p => (u p).1) r (fun p => lowVal (v p) (v (w p)))
    (fun p => highVal (v p) (v (w p))) B hB ?_ hr ?_ ?_ 0 (2 * n) (by omega) ?_) (by omega)
  · intro p hp q hq he
    have := (hd p hp).trans (hd q hq).symm
    change (u p).1 = (u q).1 at he
    rw [he] at this
    exact hinj (hsE hp) (hsE hq) (Prod.ext he (add_left_cancel this))
  · exact fun p hp => (hgap p hp).le.trans (radius_le_range _ _)
  · intro p hp q hq hsep
    have cross {a b : P} (ha : a ∈ E) (hb : b ∈ E)
        (hra : radius (u p) (u a) ≤ r p) (hrb : radius (u q) (u b) ≤ r q) : v a ≤ v b := by
      have ho := separated ((hd p hp).trans (hd q hq).symm) hsep hra hrb
      exact hmono ha hb ho.1 ho.2
    have self (a : P) (ha : a ∈ s) : radius (u a) (u a) ≤ r a := by
      simp only [radius, sub_self, abs_zero, max_self]
      exact le_trans (by decide : (0 : ℤ) ≤ 1) (hr a ha)
    exact range_order (cross (hsE hp) (hsE hq) (self p hp) (self q hq))
      (cross (hsE hp) (hw q hq) (self p hp) le_rfl)
      (cross (hw p hp) (hsE hq) le_rfl (self q hq)) (cross (hw p hp) (hw q hq) le_rfl le_rfl)
  · intro p hp
    have h1 := hv p (hsE hp)
    have h2 := hv (w p) (hw p hp)
    unfold rankBox at h1 h2
    unfold lowVal highVal
    omega

/-- Sum the diagonal estimate over at most `2*n` diagonals. -/
private lemma bad_count (E : Finset P) (u v : P → Z) {n B : ℤ} (hn : 0 ≤ n) (hB : 0 ≤ B)
    (hinj : Set.InjOn u (E : Set P)) (hu : ∀ p ∈ E, rankBox n (u p))
    (hv : ∀ p ∈ E, rankBox n (v p))
    (hmono : ∀ {p q}, p ∈ E → q ∈ E → (u p).1 ≤ (u q).1 → (u q).2 ≤ (u p).2 → v p ≤ v q) :
    B * ((bad E u v B).card : ℤ) ≤ 20 * n ^ 2 := by
  let s := bad E u v B
  let D := Icc (1 : ℤ) (2 * n)
  let diag (p : P) := (u p).1 + (u p).2
  have hD (p : P) (hp : p ∈ s) : diag p ∈ D := by
    have h := hu p (mem_filter.mp hp).1
    unfold rankBox at h
    unfold diag
    exact mem_Icc.mpr (by omega)
  have hcard : (D.card : ℤ) = 2 * n := by
    unfold D
    rw [Int.card_Icc]
    omega
  calc
    B * (s.card : ℤ) = ∑ j ∈ D, B * ((s.filter fun p => diag p = j).card : ℤ) := by
      rw [← mul_sum, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr hD]
    _ ≤ ∑ _j ∈ D, 10 * n := by
      refine sum_le_sum fun j _ => ?_
      exact bad_line_count (d := j) hn hB hinj hv hmono (filter_subset _ _) fun p hp =>
        (mem_filter.mp hp).2
    _ = 20 * n ^ 2 := by rw [sum_const, nsmul_eq_mul, hcard]; ring

private lemma not_bad {E : Finset P} {u v : P → Z} {B : ℤ} {p q : P}
    (hp : p ∈ E) (hgood : p ∉ bad E u v B) (hq : q ∈ E) :
    ‖v p - v q‖ ≤ (B : ℝ) * ‖u p - u q‖ := by
  rw [← radius_cast, ← radius_cast, ← Int.cast_mul]
  exact Int.cast_le.mpr (le_of_not_gt fun h => hgood (mem_filter.mpr ⟨hp, q, hq, h⟩))

/-- Discard bad centers in each direction. Swapping the first pair of ranks in
the domain makes the two monotonicity statements take the same form. -/
theorem seedLemma : SeedLemma := by
  intro δ hδ
  obtain ⟨B, hB⟩ := exists_int_gt (max 1 (80 / δ))
  obtain ⟨hB₁, hB₂⟩ := max_lt_iff.mp hB
  have hBp : 0 < (B : ℝ) := zero_lt_one.trans hB₁
  have hB0 : 0 ≤ B := by exact_mod_cast hBp.le
  have hBδ : 80 ≤ (B : ℝ) * δ := (div_le_iff₀ hδ).mp hB₂.le
  refine ⟨B, hB₁.le, ?_⟩
  intro n T hbig
  let ba (p : P) := (T.ab p).swap
  let A := bad T.E ba T.cd B
  let C := bad T.E T.cd T.ab B
  have hab (p : P) (hp : p ∈ T.E) : rankBox n (T.ab p) :=
    ⟨T.rk_bounds hbig 0 hp, T.rk_bounds hbig 1 hp⟩
  have hcd (p : P) (hp : p ∈ T.E) : rankBox n (T.cd p) :=
    ⟨T.rk_bounds hbig 2 hp, T.rk_bounds hbig 3 hp⟩
  have hA : B * (A.card : ℤ) ≤ 20 * (n : ℤ) ^ 2 := by
    refine bad_count T.E ba T.cd (Int.natCast_nonneg n) hB0 ?_ ?_ hcd ?_
    · intro p hp q hq he
      have h : T.ab p = T.ab q := Prod.swap_inj.mp he
      exact T.rk_inj (i := 0) (j := 1) (by decide) hp hq
        (congrArg Prod.fst h) (congrArg Prod.snd h)
    · exact fun p hp => ⟨(hab p hp).2, (hab p hp).1⟩
    · intro p q hp hq hb ha
      exact T.cd_mono hq hp ha hb
  have hC : B * (C.card : ℤ) ≤ 20 * (n : ℤ) ^ 2 := by
    refine bad_count T.E T.cd T.ab (Int.natCast_nonneg n) hB0 ?_ hcd hab ?_
    · intro p hp q hq he
      exact T.rk_inj (i := 2) (j := 3) (by decide) hp hq
        (congrArg Prod.fst he) (congrArg Prod.snd he)
    · exact fun hp hq => T.ab_mono hp hq
  refine ⟨T.E \ (A ∪ C), ⟨sdiff_subset, ?_⟩, ?_⟩
  · intro p hp q hq
    obtain ⟨hp, hgood⟩ := mem_sdiff.mp hp
    rw [mem_union, not_or] at hgood
    have hqE := (mem_sdiff.mp hq).1
    have h := not_bad (u := ba) (v := T.cd) (B := B) hp hgood.1 hqE
    have hswap : ‖ba p - ba q‖ = ‖T.ab p - T.ab q‖ := by
      unfold ba
      rw [← Prod.swap_sub, Prod.norm_def, Prod.norm_def]
      exact max_comm _ _
    rw [hswap] at h
    exact ⟨h, not_bad hp hgood.2 hqE⟩
  · have hdrop : B * ((A ∪ C).card : ℤ) ≤ 40 * (n : ℤ) ^ 2 := by
      have hc : ((A ∪ C).card : ℤ) ≤ (A.card : ℤ) + C.card := by exact_mod_cast card_union_le A C
      have hs := mul_le_mul_of_nonneg_left hc hB0
      linear_combination hs + hA + hC
    have hloss : ((A ∪ C).card : ℝ) ≤ δ / 2 * (n : ℝ) ^ 2 := by
      apply (mul_le_mul_iff_right₀ hBp).mp
      have hr : (B : ℝ) * ((A ∪ C).card : ℝ) ≤ 40 * (n : ℝ) ^ 2 := by exact_mod_cast hdrop
      have hs := mul_le_mul_of_nonneg_right hBδ (sq_nonneg (n : ℝ))
      linear_combination hr + hs / 2
    have hrem : (T.E.card : ℝ) ≤ ((T.E \ (A ∪ C)).card : ℝ) + (A ∪ C).card := by
      exact_mod_cast (card_le_card_sdiff_add_card (s := T.E) (t := A ∪ C))
    linear_combination hbig.2 + hrem + hloss

end
end Four

/- Plant a dense set of marked ranks in a Lipschitz grid, normalized at the origin. -/
namespace Four
noncomputable section
open Finset

private lemma grid_gap {z : Z} (hz : z ≠ 0) : 1 ≤ ‖z‖ := by
  by_contra! h
  simp only [Prod.norm_def, max_lt_iff, Int.norm_eq_abs, abs_lt] at h
  norm_cast at h
  exact hz (Prod.ext (by change z.1 = 0; omega) (by change z.2 = 0; omega))

/-- Extend one coordinate over the reals and round down. Distinct grid points
are at distance at least one, so rounding costs at most one in the constant. -/
private lemma extend_coord {B : ℝ} (hB : 0 ≤ B) {s : Set Z} (f : Z → ℤ)
    (hf : ∀ i ∈ s, ∀ j ∈ s, ‖f i - f j‖ ≤ B * ‖i - j‖) :
    ∃ v : Z → ℤ, (∀ i ∈ s, v i = f i) ∧
      ∀ i j, ‖v i - v j‖ ≤ (B + 1) * ‖i - j‖ := by
  have hl : LipschitzOnWith (NNReal.mk B hB) (fun i => (f i : ℝ)) s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro i hi j hj
    simpa only [dist_eq_norm, Real.norm_eq_abs, Int.norm_eq_abs, Int.cast_sub,
      NNReal.coe_mk] using hf i hi j hj
  obtain ⟨v, hv, he⟩ := hl.extend_real
  refine ⟨fun i => ⌊v i⌋, fun i hi => ?_, fun i j => ?_⟩
  · simp only [← he hi, Int.floor_intCast]
  · by_cases hij : i = j
    · simp [hij]
    have hgap := grid_gap (sub_ne_zero.mpr hij)
    have hdist : |v i - v j| ≤ B * ‖i - j‖ := by
      simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_mk] using hv.dist_le_mul i j
    rw [Int.norm_eq_abs, Int.cast_sub, abs_le, add_mul, one_mul]
    constructor
    · linarith [(abs_le.mp hdist).1, Int.floor_le (v j), Int.lt_floor_add_one (v i)]
    · linarith [(abs_le.mp hdist).2, Int.floor_le (v i), Int.lt_floor_add_one (v j)]

private lemma extend_grid {B : ℝ} (hB : 0 ≤ B) {s : Set Z} (f : Z → Z)
    (hf : ∀ i ∈ s, ∀ j ∈ s, ‖f i - f j‖ ≤ B * ‖i - j‖) :
    ∃ v : Z → Z, (∀ i ∈ s, v i = f i) ∧
      ∀ i j, ‖v i - v j‖ ≤ (B + 1) * ‖i - j‖ := by
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, max_le_iff] at hf
  obtain ⟨x, hx, hx'⟩ := extend_coord hB (s := s) (fun i => (f i).1)
    (fun i hi j hj => (hf i hi j hj).1)
  obtain ⟨y, hy, hy'⟩ := extend_coord hB (s := s) (fun i => (f i).2)
    (fun i hi j hj => (hf i hi j hj).2)
  exact ⟨fun i => (x i, y i), fun i hi => Prod.ext (hx i hi) (hy i hi),
    fun i j => max_le (hx' i j) (hy' i j)⟩

/-- Plant precisely the first rank pairs of the seed. Only the second rank
pairs are extended; their common translation normalizes the resulting field. -/
private lemma plant_seed {B δ : ℝ} {n : ℕ} {H : Table → Prop} {T : Table} {S : Finset P}
    (hB : 0 ≤ B) (hT : H T) (hb : T.Big δ n) (hS : Seed B T S) :
    ∃ g ∈ frame (B + 1), (∀ s, Shown H (fun i => (g i).1) (fun i => up (g i).2) s) ∧
      S.card ≤ ((sq n).filter fun i => (g i).1 = true).card := by
  let W := S.image T.ab
  have hw : ∀ i ∈ W, ∃ p ∈ S, T.ab p = i := fun i hi => mem_image.mp hi
  choose! p hp hpab using hw
  let f (i : Z) := T.cd (p i)
  have hf (i : Z) (hi : i ∈ W) (j : Z) (hj : j ∈ W) :
      ‖f i - f j‖ ≤ B * ‖i - j‖ ∧ ‖i - j‖ ≤ B * ‖f i - f j‖ := by
    simpa only [f, hpab i hi, hpab j hj] using hS.2 (p i) (hp i hi) (p j) (hp j hj)
  obtain ⟨v, he, hv⟩ := extend_grid hB (s := (W : Set Z)) f
    (fun i hi j hj => (hf i hi j hj).1)
  let g : Plot := fun i => (decide (i ∈ W), v i - v 0)
  have marked (i : Z) : (g i).1 = true ↔ i ∈ W := by simp [g]
  refine ⟨g, ⟨by simp [g], ?_⟩, ?_, ?_⟩
  · intro i j
    have diff : (g i).2 - (g j).2 = v i - v j := sub_sub_sub_cancel_right _ _ _
    rw [diff]
    refine ⟨hv i j, fun hmi hmj => ?_⟩
    have hi := (marked i).mp hmi
    have hj := (marked j).mp hmj
    rw [he i hi, he j hj]
    exact (hf i hi j hj).2.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  · intro s
    refine ⟨T, hT, 0, up (v 0), p, ?_⟩
    intro i _ hmi
    have hi := (marked i).mp hmi
    refine ⟨hS.1 (hp i hi), by rw [hpab i hi, add_zero], ?_⟩
    change up (f i) = up (v i - v 0) + up (v 0)
    rw [up_sub, sub_add_cancel, he i hi]
  · have hcard : W.card = S.card := by
      apply card_image_of_injOn
      intro x hx y hy hxy
      exact T.rk_inj (i := 0) (j := 1) (by decide) (hS.1 hx) (hS.1 hy)
        (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
    rw [← hcard]
    apply card_le_card
    intro i hi
    refine mem_filter.mpr ⟨?_, (marked i).mpr hi⟩
    have hx := T.rk_bounds hb 0 (hS.1 (hp i hi))
    have hy := T.rk_bounds hb 1 (hS.1 (hp i hi))
    rw [← hpab i hi]
    simp only [Table.ab, sq, mem_Icc, Prod.le_def]
    omega

theorem plantLemma (hs : SeedLemma) : PlantLemma := by
  rintro H ⟨hH, δ, hδ, hbig⟩
  obtain ⟨B, hB, hseed⟩ := hs δ hδ
  refine ⟨B + 1, δ / 18, by linarith, by positivity, ?_⟩
  intro N
  obtain ⟨n, hn, T, hT, hb⟩ := hbig (max N 1)
  obtain ⟨S, hS, hc⟩ := hseed n T hb
  have hT' : H N T := hH (le_max_left N 1) T hT
  obtain ⟨g, hg, hshown, hmarks⟩ := plant_seed (by linarith : 0 ≤ B) hT' hb hS
  refine ⟨n, (le_max_left N 1).trans hn, g, hg, hshown, ?_⟩
  have hsq : (sq n).card ≤ (3 * n)^2 := by
    rw [sq_card]
    gcongr
    omega
  calc
    δ / 18 * ((sq n).card : ℝ) ≤ δ / 18 * (3 * (n : ℝ))^2 :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hsq) (by positivity)
    _ = δ / 2 * (n : ℝ)^2 := by ring
    _ ≤ S.card := hc
    _ ≤ _ := Nat.cast_le.mpr hmarks

end
end Four

/-
# An extreme law on normalized marked grids

The grids with a fixed Lipschitz bound form a compact space, on which shifts
recenter the displacement at the origin. Every finite pattern constraint is
clopen. We pass from growing boxes to an invariant law and maximize the
mark density in the face satisfying all these constraints.
-/

namespace Four
noncomputable section
open Finset Filter Topology MeasureTheory

section Grids

private theorem frame_closed (B : ℝ) : IsClosed (frame B) := by
  have hc (i : Z) : Continuous (fun g : Plot ↦ g i) := continuous_apply i
  rw [frame, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_eq (hc 0).snd continuous_const).inter (isClosed_iInter fun i ↦ ?_)
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun j ↦ ?_
  let S : Set ((Bool × Z) × (Bool × Z)) := {p |
    ‖p.1.2 - p.2.2‖ ≤ B * ‖i-j‖ ∧
    (p.1.1 = true → p.2.1 = true → ‖i-j‖ ≤ B * ‖p.1.2 - p.2.2‖)}
  exact (isClosed_discrete S).preimage ((hc i).prodMk (hc j))

variable {B : ℝ}

private theorem frame_bound (x : frame B) (i : Z) : ‖(x.val i).2‖ ≤ B * ‖i‖ := by
  simpa only [x.property.1, sub_zero] using (x.property.2 i 0).1

private theorem frame_compact (B : ℝ) : IsCompact (frame B) := by
  let K (i : Z) : Set (Bool × Z) := Set.univ ×ˢ Metric.closedBall 0 (B * ‖i‖)
  have hc (i : Z) : IsCompact (K i) := isCompact_univ.prod (isCompact_closedBall _ _)
  refine (isCompact_univ_pi hc).of_isClosed_subset (frame_closed B) ?_
  intro x hx i _
  refine ⟨Set.mem_univ _, Metric.mem_closedBall.mpr ?_⟩
  rw [dist_zero_right]
  exact frame_bound ⟨x, hx⟩ i

private theorem entry_cont (i : Z) : Continuous (fun x : frame B ↦ x.val i) :=
  (continuous_apply i).comp continuous_subtype_val

private def recenter (i : Z) (x : frame B) : frame B :=
  ⟨fun j ↦ ((x.val (j+i)).1, (x.val (j+i)).2 - (x.val i).2), by
    constructor
    · simp
    · intro j k
      simpa only [sub_sub_sub_cancel_right, add_sub_add_right_eq_sub] using
        x.property.2 (j+i) (k+i)⟩

private def gridAct (B : ℝ) : Act (frame B) where
  shift := recenter
  cont i := by
    refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
    exact (entry_cont (j+i)).fst.prodMk ((entry_cont (j+i)).snd.sub (entry_cont i).snd)
  zero x := by
    apply Subtype.ext
    funext j
    simp [recenter, x.property.1]
  add i j x := by
    apply Subtype.ext
    funext k
    simp [recenter, add_assoc, sub_sub_sub_cancel_right]

private def flag (x : frame B) : Bool := (x.val 0).1

private def fieldAt (x : frame B) (i : Z) : P := up (x.val i).2

private theorem flag_shift (x : frame B) (i : Z) :
    flag ((gridAct B).shift i x) = (x.val i).1 := by
  simp [flag, gridAct, recenter]

private theorem field_cont (i : Z) : Continuous (fun x : frame B ↦ fieldAt x i) :=
  (continuous_of_discreteTopology (f := up)).comp (entry_cont i).snd

private theorem field_shift (x : frame B) (i j : Z) :
    fieldAt ((gridAct B).shift i x) j = fieldAt x (j+i) - fieldAt x i :=
  up_sub _ _

private def marked (B : ℝ) : Set (frame B) := {x | flag x = true}

private theorem marked_clopen (B : ℝ) : IsClopen (marked B) :=
  (isClopen_discrete {true}).preimage (entry_cont 0).fst

private theorem mark_density (x : frame B) (n : ℕ) {δ : ℝ}
    (hd : δ * ((sq n).card : ℝ) ≤ ((sq n).filter fun i ↦ (x.val i).1 = true).card) :
    δ ≤ (gridAct B).avg n ((marked B).indicator 1) x := by
  have h (i : Z) : (marked B).indicator (1 : frame B → ℝ) ((gridAct B).shift i x) =
      if (x.val i).1 = true then 1 else 0 := by
    simp [Set.indicator, marked, flag_shift]
  have hpos : (0 : ℝ) < (sq n).card := by exact_mod_cast sq_card_pos n
  simp only [Act.avg, h, sum_boole]
  exact (le_div_iff₀ hpos).mpr hd

private def pattern (B : ℝ) (G : Table → Prop) (s : Finset Z) : Set (frame B) :=
  {x | Shown G (fun i ↦ (x.val i).1) (fieldAt x) s}

/-- Whether there is a realizing table depends only on the entries in `s`.
No topology or measurability of the predicate on tables is needed. -/
private theorem pattern_clopen (B : ℝ) (G : Table → Prop) (s : Finset Z) :
    IsClopen (pattern B G s) := by
  let r (x : frame B) : s → Bool × Z := fun i ↦ x.val i
  have hr : Continuous r := continuous_pi fun i ↦ entry_cont i
  have heq : pattern B G s = r ⁻¹' (r '' pattern B G s) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image r _) ?_
    rintro x ⟨y, hy, hxy⟩
    obtain ⟨T, hT, a, c, p, hp⟩ := hy
    refine ⟨T, hT, a, c, p, ?_⟩
    intro i hi
    have h : x.val i = y.val i := congrFun hxy.symm ⟨i, hi⟩
    simpa only [fieldAt, h] using hp i hi
  rw [heq]
  exact (isClopen_discrete _).preimage hr

/-- A translate uses the same table, with both rank offsets changed. -/
private theorem pattern_shift {H : ℕ → Table → Prop} (ha : Antitone H)
    {N n : ℕ} (hn : N ≤ n) (x : frame B) (h : ∀ s, x ∈ pattern B (H n) s)
    (s : Finset Z) (j : Z) : (gridAct B).shift j x ∈ pattern B (H N) s := by
  obtain ⟨T, hT, a, c, p, hp⟩ := h (s.image (· + j))
  refine ⟨T, ha hn T hT, j + a, fieldAt x j + c, fun i ↦ p (i+j), ?_⟩
  intro i hi hm
  obtain ⟨hE, hab, hcd⟩ := hp (i+j) (mem_image_of_mem (· + j) hi) hm
  refine ⟨hE, hab.trans (add_assoc _ _ _), hcd.trans ?_⟩
  rw [field_shift, ← add_assoc, sub_add_cancel]

private theorem orbit_data (hs : PlantLemma) {H : ℕ → Table → Prop} (hH : Huge H) :
    ∃ B δ : ℝ, 1 ≤ B ∧ 0 < δ ∧ ∃ (r : ℕ → ℕ) (x : ℕ → frame B),
      (∀ n, n ≤ r n) ∧
      (∀ n, δ ≤ (gridAct B).avg (r n) ((marked B).indicator 1) (x n)) ∧
      ∀ N s, ∀ᶠ n in atTop, ∀ j, (gridAct B).shift j (x n) ∈ pattern B (H N) s := by
  obtain ⟨B, δ, hB, hδ, h⟩ := hs H hH
  choose r hr g hg hpat hd using h
  let x (n : ℕ) : frame B := ⟨g n, hg n⟩
  refine ⟨B, δ, hB, hδ, r, x, hr, fun n ↦ mark_density (x n) (r n) (hd n), ?_⟩
  intro N s
  filter_upwards [eventually_ge_atTop N] with n hn
  exact pattern_shift hH.1 hn (x n) (hpat n) s

end Grids

section Laws

variable {X : Type} [TopologicalSpace X]

private def clopenTest {E : Set X} (hE : IsClopen E) : C(X, ℝ) :=
  ⟨E.indicator 1, hE.continuous_indicator continuous_const⟩

private theorem avg_test_eq_one (A : Act X) (n : ℕ) (x : X) {E : Set X} (hE : IsClopen E)
    (h : ∀ j, A.shift j x ∈ E) : A.avg n (clopenTest hE) x = 1 := by
  have he (i : Z) : clopenTest hE (A.shift i x) = 1 := Set.indicator_of_mem (h i) _
  have hpos : (0 : ℝ) < (sq n).card := by exact_mod_cast sq_card_pos n
  simp only [Act.avg, he, sum_const, nsmul_eq_mul, mul_one, div_self hpos.ne']

variable [MeasurableSpace X] [BorelSpace X]

private theorem integral_test (μ : ProbabilityMeasure X) {E : Set X} (hE : IsClopen E) :
    (∫ x, clopenTest hE x ∂(μ : Measure X)) = (μ : Measure X).real E :=
  integral_indicator_one hE.isOpen.measurableSet

private theorem ae_of_integral_test (μ : ProbabilityMeasure X) {E : Set X} (hE : IsClopen E)
    (h : (∫ x, clopenTest hE x ∂(μ : Measure X)) = 1) : ∀ᵐ x ∂(μ : Measure X), x ∈ E := by
  refine (mem_ae_iff_prob_eq_one hE.isOpen.measurableSet).mpr ?_
  rw [integral_test, measureReal_def] at h
  simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_one] using
    congrArg ENNReal.ofReal h

variable [CompactSpace X] [T2Space X] [SecondCountableTopology X]

/-- Any eventual lower bound for a continuous test on the growing orbit boxes
persists at a common invariant limit. The radii need not be consecutive. -/
private theorem orbit_limit (A : Act X) (r : ℕ → ℕ) (hr : ∀ n, n ≤ r n) (x : ℕ → X) :
    ∃ μ ∈ A.Inv, ∀ (f : C(X, ℝ)) (d : ℝ),
      (∀ᶠ n in atTop, d ≤ A.avg (r n) f (x n)) → d ≤ ∫ y, f y ∂(μ : Measure X) := by
  -- Pass to distinct radii, so that we can index the initial laws by radius.
  obtain ⟨φ, hφ, hq⟩ := strictMono_subseq_of_id_le hr
  let q := r ∘ φ
  change StrictMono q at hq
  let ν (n : ℕ) : ProbabilityMeasure X :=
    ⟨Measure.dirac (x (φ (Function.invFun q n))), inferInstance⟩
  let a (k : ℕ) := A.boxLaw (q k) (ν (q k))
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let μ := (U.map a).lim
  have ha : Tendsto a (U : Filter ℕ) (𝓝 μ) := (U.map a).le_nhds_lim
  refine ⟨μ, A.boxLaw_limit_inv (l := Filter.map q (U : Filter ℕ))
    (hq.tendsto_atTop.mono_left hU) ν (tendsto_map'_iff.mpr ha), ?_⟩
  intro f d hd
  apply ge_of_tendsto (((ProbabilityMeasure.continuous_integral_continuousMap f).tendsto μ).comp ha)
  filter_upwards [(hφ.tendsto_atTop.mono_left hU).eventually hd] with k hk
  change d ≤ ∫ y, f y ∂(A.boxLaw (q k) (ν (q k)) : Measure X)
  rw [A.integral_boxLaw]
  change d ≤ ∫ y, A.avg (q k) f y ∂Measure.dirac (x (φ (Function.invFun q (q k))))
  rw [integral_dirac, (Function.leftInverse_invFun hq.injective) k]
  exact hk

/-- Maximize a test inside the given face before extracting an extremal law. -/
private theorem extreme_max {A S : Set (ProbabilityMeasure X)} (hc : IsCompact S)
    (hf : Face A S) {μ : ProbabilityMeasure X} (hμ : μ ∈ S) (f : C(X, ℝ)) :
    ∃ ξ ∈ S, Extremal A ξ ∧ (∫ x, f x ∂(μ : Measure X)) ≤ ∫ x, f x ∂(ξ : Measure X) := by
  let F (ρ : ProbabilityMeasure X) := ∫ x, f x ∂(ρ : Measure X)
  have hF : Continuous F := ProbabilityMeasure.continuous_integral_continuousMap f
  obtain ⟨ν, hν, hm⟩ := hc.exists_isMaxOn ⟨μ, hμ⟩ hF.continuousOn
  obtain ⟨ξ, ⟨hξ, heq⟩, he⟩ := face_has_extremal
    (hc.inter_right (isClosed_eq hF (continuous_const (y := F ν)))) ⟨ν, hν, rfl⟩
    (hf.integral_max f (isMaxOn_iff.mp hm))
  exact ⟨ξ, hξ, he, (isMaxOn_iff.mp hm μ hμ).trans_eq (Eq.symm heq)⟩

/-- Choose an extremal invariant law with positive mass on `D` that almost
surely meets the countable family of constraints `G`. -/
private theorem extreme_orbit_law {ι : Type} [Countable ι] (A : Act X)
    {D : Set X} (hD : IsClopen D) (G : ι → Set X) (hG : ∀ i, IsClopen (G i))
    {δ : ℝ} (hδ : 0 < δ) (r : ℕ → ℕ) (hr : ∀ n, n ≤ r n) (x : ℕ → X)
    (hd : ∀ n, δ ≤ A.avg (r n) (D.indicator 1) (x n))
    (hp : ∀ i, ∀ᶠ n in atTop, ∀ j, A.shift j (x n) ∈ G i) :
    ∃ ξ, Extremal A.Inv ξ ∧ 0 < (ξ : Measure X).real D ∧
      ∀ᵐ y ∂(ξ : Measure X), ∀ i, y ∈ G i := by
  obtain ⟨μ, hμ, hb⟩ := orbit_limit A r hr x
  let test (i : ι) := clopenTest (hG i)
  let S := A.Inv ∩ {ρ | ∀ i, (∫ y, test i y ∂(ρ : Measure X)) = 1}
  have hc : IsCompact S := by
    apply A.compact_inv.inter_right
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_eq
      (ProbabilityMeasure.continuous_integral_continuousMap (test i)) continuous_const
  have hub (i : ι) (ρ : ProbabilityMeasure X) : (∫ y, test i y ∂(ρ : Measure X)) ≤ 1 :=
    (integral_test ρ (hG i)).trans_le measureReal_le_one
  have hf : Face A.Inv S := by
    refine ⟨Set.inter_subset_left, ?_⟩
    intro ρ ν ξ hρ hν hξ t ht ht' hmix
    have hh (i : ι) := ((Face.refl A.Inv).integral_max (test i) (fun σ _ ↦ hub i σ)).2
      ⟨hρ.1, hρ.2 i⟩ hν hξ ht ht' hmix
    exact ⟨⟨hν, fun i ↦ (hh i).1.2⟩, ⟨hξ, fun i ↦ (hh i).2.2⟩⟩
  have hs : μ ∈ S := by
    refine ⟨hμ, fun i ↦ (hub i μ).antisymm (hb (test i) 1 ?_)⟩
    filter_upwards [hp i] with n hn
    exact (avg_test_eq_one A (r n) (x n) (hG i) hn).ge
  obtain ⟨ξ, hξ, he, hge⟩ := extreme_max hc hf hs (clopenTest hD)
  refine ⟨ξ, he, ?_, ae_all_iff.mpr fun i ↦ ae_of_integral_test ξ (hG i) (hξ.2 i)⟩
  rw [← integral_test ξ hD]
  exact hδ.trans_le ((hb (clopenTest hD) δ (Eventually.of_forall hd)).trans hge)

end Laws

/-- Pass from arbitrarily large dense planted grids to an extreme invariant
law on their normalized shifts, retaining every finite pattern constraint. -/
theorem lawLemma (hs : PlantLemma) : LawLemma := by
  intro H hH
  obtain ⟨B, δ, hB, hδ, r, x, hr, hd, hp⟩ := orbit_data hs hH
  let : MeasurableSpace (frame B) := borel (frame B)
  let : BorelSpace (frame B) := ⟨rfl⟩
  let : CompactSpace (frame B) := isCompact_iff_compactSpace.mp (frame_compact B)
  let G (i : ℕ × Finset Z) := pattern B (H i.1) i.2
  obtain ⟨μ, he, hm, hG⟩ := extreme_orbit_law (gridAct B) (marked_clopen B) G
    (fun i ↦ pattern_clopen B (H i.1) i.2) hδ r hr x hd (fun i ↦ hp i.1 i.2)
  refine ⟨↥(frame B), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, gridAct B, μ, flag, fieldAt, B, he, (entry_cont 0).fst, hm, field_cont,
    field_shift, hB, ?_, ?_⟩
  · intro y i
    simpa only [fieldAt, up_norm] using frame_bound y i
  · filter_upwards [hG] with y hy
    constructor
    · intro i j hi hj
      rw [flag_shift] at hi hj
      simpa only [fieldAt, ← up_sub, up_norm] using (y.property.2 i j).2 hi hj
    · intro N s
      simp only [flag_shift]
      exact hy (N, s)

end
end Four

/- Returning from invariant rank laws to large finite tables. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

open scoped Classical in
def BulkCovers (G : Set Z) : Prop := ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ᶠ n : ℕ in atTop,
  (((sq n).filter fun z => ∀ a ∈ G, (K:ℝ) < ‖z-a‖).card : ℝ) ≤ ε * (n:ℝ)^2

/-- A field of ranks, seen at typical good centers (`G`) among marked points (`m`). -/
structure Trace where
  m : Z → Bool
  u : Z → P
  G : Set Z
  L : P →L[ℝ] P
  B : ℝ
  B1 : 1 ≤ B
  zero : (0:Z) ∈ G
  marks : ∀ i ∈ G, m i = true
  cover : BulkCovers G
  lo : ∀ i j, m i = true → m j = true → ‖i-j‖ ≤ B * ‖u i - u j‖
  hi : ∀ i j, ‖u i - u j‖ ≤ B * ‖i-j‖
  reg : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ a ∈ G, ∀ i ∈ sq n,
    ‖u (i+a) - u a - L (up i)‖ ≤ ε*n ∧ ∃ b, m b = true ∧ ‖b-(i+a)‖ ≤ ε*n
  T : ℕ → Table
  p : ℕ → Z → P
  ofst : ℕ → Z
  orig : ℕ → P
  patch : ∀ n, ∀ i ∈ sq n, m i = true →
    p n i ∈ (T n).E ∧ (T n).ab (p n i) = i+ofst n ∧ up ((T n).cd (p n i)) = u i + orig n

def TraceLemma : Prop := ∀ H, Huge H → ∃ t : Trace, ∀ n, H n (t.T n)

def CenterLemma : Prop := ∀ {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    (A : Act X) {μ : ProbabilityMeasure X}, Extremal A.Inv μ →
    ∀ (f : X → Bool) (u : X → Z → P) (L : P →L[ℝ] P),
    Continuous f → 0 < (μ : Measure X).real {x | f x = true} →
    (∀ i, Continuous (fun x => u x i)) →
    (∀ᵐ x ∂(μ : Measure X),
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i ∈ sq n, ‖u x i - L (up i)‖ ≤ ε*n) →
    ∃ W : Set X, MeasurableSet W ∧ 0 < (μ : Measure X).real W ∧
      (∀ x ∈ W, f x = true) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x ∈ W, ∀ i ∈ sq n,
        ‖u x i - L (up i)‖ ≤ ε*n ∧ ∃ b, f (A.shift b x) = true ∧ ‖b-i‖ ≤ ε*n

namespace Trace

def Goes (a : ℕ → Z) (r : ℕ → ℝ) (y : P) (i : ℕ → Z) :=
  Tendsto (fun n => (r n)⁻¹ • up (i n - a n)) atTop (𝓝 y)

def Profile (t : Trace) : Prop := Function.Bijective t.L ∧
  ∀ (a : ℕ → Z) (r : ℕ → ℝ), (∀ n, a n ∈ t.G) → Tendsto r atTop atTop →
    ∀ y : P, (∃ i, (∀ n, t.m (i n) = true) ∧ Goes a r y i) ∧
      ∀ i, Goes a r y i → Tendsto (fun n => (r n)⁻¹ • (t.u (i n) - t.u (a n))) atTop (𝓝 (t.L y))

def QS (t : Trace) := ∃ C : ℝ, 1 ≤ C ∧ ∃ K : ℕ, 1 ≤ K ∧
  ∀ a ∈ t.G, ∀ b c : Z, t.m b = true → t.m c = true → (K:ℝ) ≤ ‖b-a‖ →
    ‖c-a‖ ≤ 100 * ‖b-a‖ → ∀ᶠ n : ℕ in atTop, ‖t.p n c - t.p n a‖ ≤ C * ‖t.p n b - t.p n a‖
end Trace

def Cross (v : P) := v.1 * v.2 < 0

def SpreadLemma : Prop := ∀ (L : P →L[ℝ] P), Function.Bijective L →
  ∀ S : Set P, (∀ p ∈ S, ∀ q ∈ S, ∀ x : P, Cross (x-p) → Cross (L (x-q)) → x ∈ S) →
  0 ∈ S → ∀ q ∈ S, q ≠ 0 → S = Set.univ

def TransverseLemma : Prop := ∀ g : ℝ, 0 < g → ∃ C : ℝ, 1 ≤ C ∧
  ∀ T : Table, T.Mid g → ∀ p ∈ T.E, ∀ q ∈ T.E, ∀ r ∈ T.E,
    Cross (up (T.ab r - T.ab p)) → Cross (up (T.cd r - T.cd q)) → ‖r-p‖ ≤ C * ‖p-q‖

def QSLemma : Prop := ∀ g : ℝ, 0 < g → ∀ t : Trace, (∀ n, (t.T n).Mid g) → t.QS

end
end Four

/- # Uniform estimates on a positive-measure set of marked centers -/

namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset
open scoped ENNReal

/-- Positive averages on all translates at the smaller scale `n / D` supply
marks within `ε * n` of every point at the original scale. -/
private theorem marks_of_macro {X : Type} [TopologicalSpace X] (A : Act X)
    {S : Set X} {v : ℝ} {x : X} (hv : 0 < v)
    (hx : A.Macro (S.indicator 1) v x) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ sq n, ∃ b, A.shift b x ∈ S ∧ ‖b - i‖ ≤ ε * n := by
  obtain ⟨D, hDε⟩ := exists_nat_gt (1 / ε)
  have hD : 0 < D := Nat.cast_pos.mp (lt_trans (by positivity) hDε)
  have hone : 1 ≤ ε * D := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hε).mp hDε).le
  filter_upwards [(Nat.tendsto_div_const_atTop hD.ne').eventually
    (hx (2 * D) (v / 2) (half_pos hv)), eventually_ge_atTop D] with n hn hnD
  intro i hi
  have hsize : n ≤ (2 * D) * (n / D) := calc
    n ≤ D * (n / D + 1) := (Nat.lt_mul_div_succ n hD).le
    _ ≤ D * (n / D + n / D) := Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.div_pos hnD hD) _)
    _ = (2 * D) * (n / D) := by ring
  have hi' : i ∈ sq (2 * D * (n / D)) :=
    mem_sq.mpr ((mem_sq.mp hi).trans (Nat.cast_le.mpr hsize))
  obtain ⟨j, hj, hmark⟩ : ∃ j ∈ sq (n / D), A.shift (j + i) x ∈ S := by
    by_contra h
    have hzero : A.avg (n / D) (S.indicator 1) (A.shift i x) = 0 := by
      rw [Act.avg, sum_eq_zero, zero_div]
      intro j hj
      rw [← A.add]
      exact Set.indicator_of_notMem (fun h' => h ⟨j, hj, h'⟩) _
    have hlow := (abs_le.mp (hn i hi')).1
    rw [hzero] at hlow
    linarith
  refine ⟨j + i, hmark, ?_⟩
  rw [add_sub_cancel_right]
  calc
    ‖j‖ ≤ ((n / D : ℕ) : ℝ) := mem_sq.mp hj
    _ ≤ ε * D * ((n / D : ℕ) : ℝ) := le_mul_of_one_le_left (by positivity) hone
    _ ≤ ε * n := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_div_le n D) hε.le

/-- For countably many eventual estimates, remove a summable family of
exceptional sets to make each threshold independent of the center. -/
private theorem uniform_on_subset {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {S : Set X} (hS : MeasurableSet S) (hpos : 0 < μ.real S)
    (Q : ℕ → ℕ → X → Prop) (hQ : ∀ k n, MeasurableSet {x | Q k n x})
    (hae : ∀ k, ∀ᵐ x ∂μ, ∀ᶠ n in atTop, Q k n x) :
    ∃ W, MeasurableSet W ∧ 0 < μ.real W ∧ W ⊆ S ∧
      ∀ k, ∀ᶠ n in atTop, ∀ x ∈ W, Q k n x := by
  let bad (k N : ℕ) := {x | ∀ n ≥ N, Q k n x}ᶜ
  have hm (k N : ℕ) : MeasurableSet (bad k N) := by
    apply MeasurableSet.compl
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => (MeasurableSet.const _).imp (hQ k n)
  have hlim (k : ℕ) : Tendsto (μ ∘ bad k) atTop (𝓝 0) := by
    have hanti : Antitone (bad k) := by
      intro i j hij x hx hgood
      exact hx (fun n hn => hgood n (hij.trans hn))
    have hzero : μ (⋂ N, bad k N) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp (hae k))
      intro x hx he
      obtain ⟨N, hN⟩ := eventually_atTop.1 he
      exact Set.mem_iInter.mp hx N hN
    rw [← hzero]
    exact tendsto_measure_iInter_atTop (fun n => (hm k n).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
  have hne : μ S ≠ 0 := (measureReal_ne_zero_iff).mp hpos.ne'
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hne ℕ
  choose N hN using fun k => ((hlim k).eventually_lt_const (hδ k)).exists
  let B := ⋃ k, bad k (N k)
  have hB : μ B < μ S :=
    lt_of_le_of_lt ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun k => (hN k).le)) hsum
  refine ⟨S \ B, hS.diff (MeasurableSet.iUnion fun k => hm k (N k)), ?_,
    Set.sdiff_subset, ?_⟩
  · have hp : 0 < μ (S \ B) := (tsub_pos_iff_lt.mpr hB).trans_le le_measure_sdiff
    exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  · intro k
    filter_upwards [eventually_ge_atTop (N k)] with n hn x hx
    have hgood : x ∉ bad k (N k) := fun h => hx.2 (Set.mem_iUnion.mpr ⟨k, h⟩)
    exact (not_not.mp hgood) n hn

/-- A positive-measure subset of the marked points is simultaneously good
for sublinear error and for the density of shifted marks at every precision. -/
theorem centerLemma (hm : MacroLemma) : CenterLemma := by
  intro X _ _ _ _ _ _ A μ he f u L hf hp hu hsub
  let S := {x | f x = true}
  have hS : MeasurableSet S := (isClosed_eq hf continuous_const).measurableSet
  have hM := hm A he (f := S.indicator 1) ((integrable_const (1 : ℝ)).indicator hS)
    (measurable_const.indicator hS)
  rw [integral_indicator_one hS] at hM
  let δ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let Q (k n : ℕ) (x : X) := ∀ i ∈ sq n,
    ‖u x i - L (up i)‖ ≤ δ k * n ∧ ∃ b, A.shift b x ∈ S ∧ ‖b - i‖ ≤ δ k * n
  have hQ (k n : ℕ) : MeasurableSet {x | Q k n x} := by
    dsimp only [Q]
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => (MeasurableSet.const _).imp ?_
    rw [Set.ofPred_and, Set.ofPred_exists]
    refine MeasurableSet.inter ?_ (MeasurableSet.iUnion fun b => ?_)
    · exact (isClosed_le ((hu i).sub continuous_const).norm continuous_const).measurableSet
    · rw [Set.ofPred_and]
      exact (hS.preimage (A.cont b).measurable).inter (MeasurableSet.const _)
  have hae (k : ℕ) : ∀ᵐ x ∂(μ : Measure X), ∀ᶠ n in atTop, Q k n x := by
    have hk : 0 < δ k := by unfold δ; positivity
    filter_upwards [hsub, hM] with x hx hx'
    filter_upwards [hx (δ k) hk, marks_of_macro A hp hx' (δ k) hk] with n hn hm' i hi
    exact ⟨hn i hi, hm' i hi⟩
  obtain ⟨W, hW, hpos, hWS, hw⟩ := uniform_on_subset hS hp Q hQ hae
  refine ⟨W, hW, hpos, fun _ hx => hWS hx, ?_⟩
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hw k] with n hn x hx i hi
  obtain ⟨he', b, hb, hbi⟩ := hn x hx i hi
  have hle : δ k * n ≤ ε * n := mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg _)
  exact ⟨he'.trans hle, b, hb, hbi.trans hle⟩

end
end Four

/- # Traces of recurrent marked rank fields -/

namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

namespace Act

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [T2Space X] [SecondCountableTopology X] (A : Act X)
  {μ : ProbabilityMeasure X}

open scoped Classical in
/-- The frequency of visits to a measurable set equals its probability in the limit. -/
private theorem visit_freq_ae (he : Extremal A.Inv μ) {W : Set X} (hw : MeasurableSet W) :
    ∀ᵐ x ∂(μ : Measure X), Tendsto (fun n =>
      (((sq n).filter fun i => A.shift i x ∈ W).card : ℝ) / (sq n).card)
      atTop (𝓝 ((μ : Measure X).real W)) := by
  have h := A.avg_ae he (f := W.indicator 1) ((integrable_const (1 : ℝ)).indicator hw)
    (measurable_const.indicator hw)
  rw [integral_indicator_one hw] at h
  simpa only [avg, Set.indicator, Pi.one_apply, sum_boole] using h

/-- Orbits with no visit to `W` within radius `K` of the origin. -/
private def misses (W : Set X) (K : ℕ) : Set X :=
  {x | ∀ i ∈ sq K, A.shift i x ∉ W}

/-- Almost every orbit visits a positive-measure set often enough that the points
far from all visits have arbitrarily small upper density. -/
theorem covers_ae (he : Extremal A.Inv μ) {W : Set X} (hw : MeasurableSet W)
    (hp : 0 < (μ : Measure X).real W) :
    ∀ᵐ x ∂(μ : Measure X), BulkCovers {i | A.shift i x ∈ W} := by
  classical
  let D := A.misses W
  have hm (K : ℕ) : MeasurableSet (D K) := by
    dsimp only [D, misses]
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (MeasurableSet.const _).imp (hw.preimage (A.cont i).measurable).compl
  -- The sets of orbits missing W in a whole square decrease to a null set.
  have ha : Antitone D := by
    intro K M h x hx i hi
    exact hx i (mem_sq.mpr ((mem_sq.mp hi).trans (Nat.cast_le.mpr h)))
  have hzero : (μ : Measure X) (⋂ K, D K) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp (A.visit_freq_ae he hw))
    intro x hx hlim
    obtain ⟨K, hK⟩ := (hlim.eventually_const_lt hp).exists
    have hempty : (sq K).filter (fun i => A.shift i x ∈ W) = ∅ :=
      filter_false_of_mem (Set.mem_iInter.mp hx K)
    simp [hempty] at hK
  have hlim : Tendsto (fun K => (μ : Measure X).real (D K)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := (μ : Measure X))
      (fun K => (hm K).nullMeasurableSet) ha ⟨0, measure_ne_top _ _⟩
    rw [hzero] at h
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  -- Take the visit frequencies simultaneously for all integer radii.
  filter_upwards [ae_all_iff.mpr fun K => A.visit_freq_ae he (hm K)] with x hx
  intro ε hε
  obtain ⟨K, hK⟩ := (hlim.eventually_lt_const (show 0 < ε / 9 by positivity)).exists
  refine ⟨K, ?_⟩
  filter_upwards [(hx K).eventually_lt_const hK, eventually_ge_atTop 1] with n hn hn1
  have hsize : ((sq n).card : ℝ) ≤ 9 * (n : ℝ)^2 := by
    rw [sq_card]
    push_cast
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    calc
      (2 * (n : ℝ) + 1)^2 ≤ (3 * (n : ℝ))^2 := by gcongr; linarith
      _ = _ := by ring
  have hcount := (div_lt_iff₀ (Nat.cast_pos.mpr (sq_card_pos n))).mp hn
  refine le_trans ?_ (hcount.le.trans ?_)
  · apply Nat.cast_le.mpr
    refine card_le_card (monotone_filter_right _ ?_)
    intro z _ hfar i hi hw'
    rw [← A.add] at hw'
    have h := hfar (i + z) hw'
    rw [show z - (i + z) = -i by abel, norm_neg] at h
    exact (mem_sq.mp hi).not_gt h
  · calc
      ε / 9 * ((sq n).card : ℝ) ≤ ε / 9 * (9 * (n : ℝ)^2) := by gcongr
      _ = ε * (n : ℝ)^2 := by ring

end Act

/-- Choose a typical good center, use all its returns as good origins, and
realize the resulting marked patterns in finite tables one square at a time. -/
theorem traceLemma (hl : LawLemma) (hc : CenterLemma) (hu : CocycleLemma) : TraceLemma := by
  intro H hH
  obtain ⟨X, tX, mX, bX, cX, sX, scX, A, μ, f, u, B, he, hf, hp, hcont, hadd, hB,
    hbound, hae⟩ := hl H hH
  obtain ⟨L, hsub⟩ := hu A he u B hcont hadd hB hbound
  obtain ⟨W, hw, hpos, hmark, hgood⟩ := hc A he f u L hf hp hcont hsub
  have hne : (μ : Measure X) W ≠ 0 := (measureReal_ne_zero_iff).mp hpos.ne'
  obtain ⟨x, hx, ⟨hlo, hshown⟩, hcover⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hne
    (ae_restrict_of_ae (hae.and (A.covers_ae he hw hpos)))
  choose T hT a c p hpatch using fun n => hshown n (sq n)
  refine ⟨{
    m := fun i => f (A.shift i x)
    u := u x
    G := {i | A.shift i x ∈ W}
    L := L
    B := B
    B1 := hB
    zero := ?_
    marks := fun i hi => hmark (A.shift i x) hi
    cover := hcover
    lo := hlo
    hi := ?_
    reg := ?_
    T := T
    p := p
    ofst := a
    orig := c
    patch := hpatch
  }, hT⟩
  · change A.shift 0 x ∈ W
    rwa [A.zero]
  · intro i j
    have h := hbound (A.shift j x) (i-j)
    rwa [hadd, sub_add_cancel] at h
  · intro ε hε
    filter_upwards [hgood ε hε] with n hn z hz i hi
    obtain ⟨herr, b, hb, hnear⟩ := hn (A.shift z x) hz i hi
    rw [hadd] at herr
    refine ⟨herr, b + z, ?_, ?_⟩
    · simpa only [A.add] using hb
    · rwa [add_sub_add_right_eq_sub]

end
end Four
