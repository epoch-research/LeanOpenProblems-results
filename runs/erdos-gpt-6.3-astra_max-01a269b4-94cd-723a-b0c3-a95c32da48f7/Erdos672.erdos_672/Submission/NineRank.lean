import Submission.NineClass
import Submission.NineGap
import Submission.NineHeight
import Submission.Iso

/-! A 3-descent with explicit bounded search on `y² = x³ + 9`. -/

namespace Erdos672.Cubic.Nine

variable {x y u v : ℚ} {P Q : Pt}

private def Mult (P : Pt) : Prop := ∃ m : ℤ, P = m • G
private def Span (P : Pt) : Prop := Mult ((3:ℕ) • P)

private theorem multG : Mult G := ⟨1, (one_zsmul _).symm⟩
private theorem Mult.add (hp : Mult P) (hq : Mult Q) : Mult (P+Q) := by
  obtain ⟨i,rfl⟩ := hp
  obtain ⟨j,rfl⟩ := hq
  exact ⟨i+j, (add_zsmul ..).symm⟩
private theorem Mult.neg (hp : Mult P) : Mult (-P) := by
  obtain ⟨i,rfl⟩ := hp
  exact ⟨-i, (neg_zsmul ..).symm⟩
private theorem Mult.span (h : Mult P) : Span P := by
  unfold Span
  rw [show (3:ℕ) = 2+1 by rfl, add_smul, one_smul, two_smul]
  exact (h.add h).add h
private theorem Span.neg (hp : Span P) : Span (-P) := by
  unfold Span; rw [show (3:ℕ) • (-P) = -((3:ℕ) • P) by abel]; exact Mult.neg hp
private theorem Span.add (hp : Span P) (hq : Span Q) : Span (P+Q) := by
  unfold Span; rw [show (3:ℕ) • (P+Q) = (3:ℕ) • P + (3:ℕ) • Q by abel]; exact Mult.add hp hq
private theorem spanT : Span T := by unfold Span; rw [triple_T]; exact ⟨0,(zero_zsmul _).symm⟩

private theorem span_eq {h : y^2 = x^3+9} {h' : v^2 = u^3+9}
    (he : x = u) (hp : Span (pt u v h')) : Span (pt x y h) := by
  rcases (pt_x (h := h) (h' := h')).mp he with ht|ht
  · rw [ht]; exact hp
  · rw [ht]; exact hp.neg

private def Tiny (x : ℚ) := x = 0 ∨ x = -2 ∨ x = 3 ∨ x = 6

private theorem tiny_span (h : y^2 = x^3+9) (ht : Tiny x) : Span (pt _ _ h) := by
  have h1 : Span (pt 3 6 (by norm_num)) := by
    rw [← G_sub_T, sub_eq_add_neg]; exact multG.span.add spanT.neg
  have h2 : Span (pt 6 (-15) (by norm_num)) := by
    rw [← G_add_T]; exact multG.span.add spanT
  rcases ht with ht|ht|ht|ht
  · exact span_eq ht spanT
  · exact span_eq ht multG.span
  · exact span_eq ht h1
  · exact span_eq ht h2

private def smallTest : Bool := (List.range 3).all fun d => (List.range 79).all fun z =>
  let D := (d:ℤ)+1
  let X := (z:ℤ)-39
  let R := X^3+9*D^6
  (R != (R.toNat.sqrt:ℤ)^2) || X == 0 || X == -2*D^2 || X == 3*D^2 || X == 6*D^2

private theorem small_tiny (h : y^2 = x^3+9) (hl : ht x < 40) : Tiny x := by
  obtain ⟨X,Y,D,hp⟩ := rep_exists (x := x) (y := y) 9 (by push_cast; exact h)
  rw [ht,hp.xn,hp.xd] at hl
  have hd := hp.pos
  have h3 : D ≤ 3 := by by_contra! he; nlinarith [(max_lt_iff.mp hl).2]
  have hX := abs_lt.mp (max_lt_iff.mp hl).1
  have hc : smallTest := by decide +kernel
  have hc' := List.all_eq_true.mp (List.all_eq_true.mp hc _
    (List.mem_range.mpr (show (D-1).toNat < 3 by omega))) _
    (List.mem_range.mpr (show (X+39).toNat < 79 by omega))
  have hy : ((Y^2).toNat.sqrt:ℤ)^2 = Y^2 := by
    rw [show (Y^2).toNat = Y.natAbs ^ 2 by
      have h0 := Int.natAbs_of_nonneg (sq_nonneg Y)
      rw [Int.natAbs_pow] at h0; omega,
      Nat.sqrt_eq', Int.natCast_natAbs, sq_abs]
  have hD : ((D-1).toNat:ℤ)+1 = D := by omega
  have hz : ((X+39).toNat:ℤ)-39 = X := by omega
  simp only [hD, hz, ← hp.eqn, hy, bne_self_eq_false, Bool.false_or,
    Bool.or_eq_true, beq_iff_eq] at hc'
  rw [hp.fx]
  unfold Tiny
  rcases hc' with ((h|h)|h)|h <;> rw [h] <;> push_cast <;> field_simp <;> simp

private def Ind (L : ℤ) := ∀ a b : ℚ, ∀ h : b^2 = a^3+9, ht a < L → Span (pt a b h)

private theorem via_third {L : ℤ} (hL : 40 ≤ L) (ih : Ind L)
    (h : y^2 = x^3+9) (hx : x ≠ 0) (he : ∃ t : ℚ, y-3 = t^3)
    (hh : ht x ≤ 100*L^2) : Mult (pt _ _ h) := by
  obtain ⟨a,b,hq,ha,hf,hm⟩ := third h hx he
  have hl : ht a < L := by
    have hi := inverse_bound hq ha
    rw [hf] at hi
    by_contra! hu
    have h1 := pow_le_pow_left₀ (by omega : 0 ≤ L) hu 9
    have h2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 40) hL 7) (sq_nonneg L)
    linarith [sq_pos_of_pos (show 0 < L by omega)]
  have hs := ih a b hq hl
  rcases hm with hm | hm
  · rw [hm]; exact hs
  · rw [hm]; exact Mult.neg hs

private theorem step {h : y^2 = x^3+9} {L : ℤ} (hL : L = ht x) (h40 : 40 ≤ L) (ih : Ind L)
    (ht : ¬Tiny x) {m : ℕ} (hd : ∃ s : ℚ, y-3 = m*s^3)
    (a b : ℤ) (ha : |a| ≤ 6) (hb : |b| ≤ 15) (hr : (b:ℚ)^2 = (a:ℚ)^3+9)
    (hu : Tiny a) (hm : (∃ t : ℚ, t ≠ 0 ∧ (m:ℚ)*(b-3) = t^3) ∨ (b:ℚ)+3 = m) :
    Span (pt _ _ h) := by
  have hx : x ≠ 0 := fun hx => ht (.inl hx)
  have hn : x ≠ (a:ℚ) := fun he => ht (he.symm ▸ hu)
  obtain ⟨X,Y,hp,he,hX,hY⟩ := plus h hr hn
  have hs : Span (pt _ _ hp) := by
    by_cases hz : X = 0
    · exact tiny_span hp (.inl hz)
    refine (via_third h40 ih hp hz (class_move h hr hn hp hz hX hY ?_) ?_).span
    · obtain ⟨s,hs⟩ := hd
      have hs' : s ≠ 0 := by
        intro hn; rw [hn] at hs
        have hy : y = 3 := by norm_num at hs; linarith
        exact pow_ne_zero 3 hx (by rw [hy] at h; linarith)
      rcases hm with ⟨t,ht',he'⟩ | he'
      · exact .inl ⟨t*s, mul_ne_zero ht' hs', by rw [hs, mul_pow, ← he']; ring⟩
      · refine .inr ⟨x/s, div_ne_zero hx hs', ?_⟩
        rw [div_pow,eq_div_iff (pow_ne_zero 3 hs'),he']
        linear_combination h - (y+3)*hs
    · rw [hL]; exact translate_bound h hr hn ha hb hX
  rw [← he] at hs
  have hfin := hs.add (tiny_span hr hu).neg
  simpa using hfin

private theorem div36 {m : ℕ} (h : m ∣ 36) :
    m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=6 ∨ m=9 ∨ m=12 ∨ m=18 ∨ m=36 := by
  have hr : (List.range 37).all (fun i => !(decide (i ∣ 36)) ||
      [1,2,3,4,6,9,12,18,36].contains i) := by decide
  have ha := List.all_eq_true.mp hr _ (List.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.le_of_dvd (by decide) h)))
  simpa [h, List.contains_iff_mem] using ha

private theorem span_ind (L : ℕ) : Ind L := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro a b h hl
    by_cases hti : Tiny a
    · exact tiny_span h hti
    have hh : 40 ≤ ht a := le_of_not_gt (fun h' => hti (small_tiny h h'))
    have hI : Ind (ht a) := by
      have hi := ih (ht a).toNat (by omega)
      rw [Int.toNat_of_nonneg (ht_pos a).le] at hi; exact hi
    obtain ⟨m,hm,hd⟩ := unit_class h (fun h => hti (.inl h))
    have hg := step (h := h) rfl hh hI hti hd
    rcases div36 hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp only [Nat.cast_one,one_mul] at hd
      exact (via_third hh hI h (fun h => hti (.inl h)) hd (by nlinarith)).span
    · exact hg (-2) (-1) (by decide) (by decide) (by norm_num) (by norm_num [Tiny])
        (.inl ⟨-2, by norm_num, by norm_num⟩)
    · exact hg 3 (-6) (by decide) (by decide) (by norm_num) (by norm_num [Tiny])
        (.inl ⟨-3, by norm_num, by norm_num⟩)
    · exact hg (-2) 1 (by decide) (by decide) (by norm_num) (by norm_num [Tiny])
        (.inl ⟨-2, by norm_num, by norm_num⟩)
    · exact hg 0 3 (by decide) (by decide) (by norm_num) (by norm_num [Tiny]) (.inr (by norm_num))
    · exact hg 3 6 (by decide) (by decide) (by norm_num) (by norm_num [Tiny])
        (.inl ⟨3, by norm_num, by norm_num⟩)
    · exact hg 6 (-15) (by decide) (by decide) (by norm_num) (by norm_num [Tiny])
        (.inl ⟨-6, by norm_num, by norm_num⟩)
    · exact hg 6 15 (by decide) (by decide) (by norm_num) (by norm_num [Tiny])
        (.inl ⟨6, by norm_num, by norm_num⟩)
    · exact hg 0 (-3) (by decide) (by decide) (by norm_num) (by norm_num [Tiny])
        (.inl ⟨-6, by norm_num, by norm_num⟩)

private theorem no_torsion_add {s : ℚ} (h : y^2 = x^3+9) (hd : y-3 = -4*s^3)
    (he : pt x y h - G = T ∨ pt x y h - G = -T) : False := by
  have hy : y = -15 ∨ y = 6 := by
    rcases he with he|he
    · left
      have hm : pt x y h = G + T := by rw [← he]; abel
      rw [G_add_T] at hm
      exact (WeierstrassCurve.Affine.Point.some.inj hm).2
    · right
      have hm : pt x y h = G - T := by rw [sub_eq_add_neg, ← he]; abel
      rw [G_sub_T] at hm
      exact (WeierstrassCurve.Affine.Point.some.inj hm).2
  have hden : s.den^3 = 2 ∨ s.den^3 = 4 := by
    rcases hy with hy | hy
    · left; rw [← Rat.den_pow, show s^3 = (9:ℚ)/2 by linarith]; decide +kernel
    · right; rw [← Rat.den_pow, show s^3 = (-3:ℚ)/4 by linarith]; decide +kernel
  by_cases hs : s.den ≤ 1
  · have := Nat.pow_le_pow_left hs 3; omega
  · have := Nat.pow_le_pow_left (show 2 ≤ s.den by omega) 3; omega

theorem multiple {s : ℚ} (h : y^2 = x^3+9) (hd : y-3 = -4*s^3) (hs : s ≠ 0) :
    ∃ m : ℤ, pt x y h = m • G := by
  by_cases he : x = -2
  · rcases (pt_x (h := h) (v := -1) (u := -2) (h' := by norm_num)).mp he with he|he
    · rw [he]; exact multG
    · rw [he]; exact multG.neg
  obtain ⟨a,b,hq,heq,ha,hb⟩ := plus h (by norm_num : (1:ℚ)^2 = (-2:ℚ)^3+9) he
  have hn : -G = pt (-2) 1 (by norm_num) := by unfold G; rw [neg_pt]; norm_num
  rw [← hn, ← sub_eq_add_neg] at heq
  have ha' : a ≠ 0 := by
    intro hz
    apply no_torsion_add h hd
    rw [heq]
    exact (pt_x (h := hq) (u := 0) (v := 3) (h' := by norm_num)).mp hz
  have hc := class_move h (by norm_num : (1:ℚ)^2 = (-2:ℚ)^3+9) he hq ha' ha hb
    (.inl ⟨2*s, by positivity, by rw [hd]; ring⟩)
  obtain ⟨X,Y,hP,_,_,hc⟩ := third hq ha' hc
  have ht := span_ind ((ht X).toNat+1) X Y hP (by omega)
  have hm : Mult (pt a b hq) := by
    rcases hc with hc|hc
    · rw [hc]; exact ht
    · rw [hc]; exact Mult.neg ht
  rw [← heq] at hm
  simpa [Mult] using hm.add multG

end Erdos672.Cubic.Nine
