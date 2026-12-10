import Submission.NonFano.FanoDefs

/-! # The binary affine polarity construction

The two coordinates of a vertex can be read either as an affine point or as
line parameters. For the characteristic-two obstruction we use the pencil of
lines through `X`: on a ray of slope `s`, the reciprocal horizontal distance
from `X` to a transverse line is an affine function of `s`.
-/

namespace NonFano.BinaryPlane

open Finset SimpleGraph

variable {F : Type*} [Field F]

/-- The point `p` lies on the line of slope `l.1` and intercept `-l.2`. -/
def OnLine (p l : F × F) : Prop := p.2 + l.2 = p.1 * l.1

private theorem fst_ne_of_onLine {p q l : F × F} (hpq : p ≠ q)
    (hp : OnLine p l) (hq : OnLine q l) : p.1 ≠ q.1 := by
  intro h
  apply hpq
  apply Prod.ext h
  exact add_right_cancel (hp.trans ((congrArg (· * l.1) h).trans hq.symm))

private theorem slope_ne_of_onLine {p l m : F × F} (hlm : l ≠ m)
    (hl : OnLine p l) (hm : OnLine p m) : l.1 ≠ m.1 := by
  intro h
  apply hlm
  apply Prod.ext h
  exact add_left_cancel (hl.trans ((congrArg (p.1 * ·) h).trans hm.symm))

/-- Evaluate a pair of coefficients as an affine function on the slope axis. -/
private def ev (f : F × F) (s : F) : F := f.1 * s + f.2

private theorem ev_add (f g : F × F) (s : F) : ev (f + g) s = ev f s + ev g s := by
  change (f.1 + g.1) * s + (f.2 + g.2) = _
  dsimp [ev]; ring

private theorem eq_of_ev {f g : F × F} {s t : F} (hst : s ≠ t)
    (hs : ev f s = ev g s) (ht : ev f t = ev g t) : f = g := by
  dsimp [ev] at hs ht
  have hz : (f.1 - g.1) * (s - t) = 0 := by linear_combination hs - ht
  have hm := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hst))
  exact Prod.ext hm (add_left_cancel (hm ▸ hs))

/-- A line transverse to the pencil at `x`, in reciprocal-distance coordinates. -/
private def transverse (x l : F × F) : F × F :=
  let e := x.1 * l.1 - l.2 - x.2
  (1 / e, -l.1 / e)

private theorem ev_transverse {x p r l : F × F} (hpx : p ≠ x) (hrl : r ≠ l)
    (hxr : OnLine x r) (hpr : OnLine p r) (hpl : OnLine p l) :
    ev (transverse x l) r.1 = (p.1 - x.1)⁻¹ := by
  have hd := sub_ne_zero.mpr (fst_ne_of_onLine hpx hpr hxr)
  have hs := sub_ne_zero.mpr (slope_ne_of_onLine hrl hpr hpl)
  have h : x.1 * l.1 - l.2 - x.2 = (p.1 - x.1) * (r.1 - l.1) := by
    dsimp [OnLine] at hxr hpr hpl
    linear_combination hpr - hxr - hpl
  dsimp [ev, transverse]
  rw [h]
  field_simp [hd, hs]
  ring

/-- For lines AC, BD, AD, BC (represented by `f,g,h,i`), the two sums agree
at the slopes of AB and CD. In characteristic two their common sum vanishes
at the slopes of XY and XZ. If those slopes differ, AC and BD coincide in
this chart. -/
private theorem binary_pencil [CharP F 2] (f g h i : F × F) {m n t w : F}
    (hmn : m ≠ n) (htw : t ≠ w)
    (hA : ev f m = ev h m) (hB : ev g m = ev i m)
    (hC : ev f n = ev i n) (hD : ev g n = ev h n)
    (hY : ev f t = ev g t) (hZ : ev h w = ev i w) : f = g := by
  have sums : f + g = h + i := eq_of_ev hmn
    (by simp only [ev_add, hA, hB]) (by simp only [ev_add, hC, hD, add_comm])
  apply eq_of_ev htw hY
  apply CharTwo.add_eq_zero.mp
  rw [← ev_add, sums, ev_add, hZ, CharTwo.add_self_eq_zero]

/-- There is no injective realization of the `F₂` rows by affine points and
nonvertical lines over a field of characteristic two. No non-incidences are
assumed. -/
theorem no_incidence_frame [CharP F 2] (P : Fin 7 → F × F) (L : Fin 8 → F × F)
    (hp : Function.Injective P) (hl : Function.Injective L)
    (incidence : ∀ p l, p ∈ row l → OnLine (P p) (L l)) : False := by
  let f (l : Fin 8) := transverse (P 4) (L l)
  let s (r : Fin 8) := (L r).1
  let v (p : Fin 7) := ((P p).1 - (P 4).1)⁻¹
  have at_point (p : Fin 7) (r l : Fin 8)
      (h : p ≠ 4 ∧ r ≠ l ∧ 4 ∈ row r ∧ p ∈ row r ∧ p ∈ row l := by decide) :
      ev (f l) (s r) = v p := by
    obtain ⟨hpx, hrl, hxr, hpr, hpl⟩ := h
    exact ev_transverse (hp.ne hpx) (hl.ne hrl) (incidence 4 r hxr)
      (incidence p r hpr) (incidence p l hpl)
  have slopes (r l : Fin 8) (h : r ≠ l ∧ 4 ∈ row r ∧ 4 ∈ row l := by decide) :
      s r ≠ s l := slope_ne_of_onLine (hl.ne h.1) (incidence 4 r h.2.1) (incidence 4 l h.2.2)
  have heq : f 2 = f 3 := binary_pencil _ _ (f 4) (f 5) (slopes 0 1) (slopes 6 7)
    ((at_point 0 0 2).trans (at_point 0 0 4).symm)
    ((at_point 1 0 3).trans (at_point 1 0 5).symm)
    ((at_point 2 1 2).trans (at_point 2 1 5).symm)
    ((at_point 3 1 3).trans (at_point 3 1 4).symm)
    ((at_point 5 6 2).trans (at_point 5 6 3).symm)
    ((at_point 6 7 4).trans (at_point 6 7 5).symm)
  have hv : v 0 = v 1 := (at_point 0 0 2).symm.trans
    ((congrArg (ev · (s 0)) heq).trans (at_point 1 0 3))
  have hab : (P 0).1 ≠ (P 1).1 := fst_ne_of_onLine (hp.ne (by decide))
    (incidence 0 0 (by decide)) (incidence 1 0 (by decide))
  exact hab (by simpa [v] using hv)

variable (F) in
/-- The loopless affine polarity graph. -/
def polarityGraph : SimpleGraph (F × F) where
  Adj p q := p ≠ q ∧ OnLine p q
  symm := ⟨fun p q ⟨hne, h⟩ ↦ ⟨hne.symm, by simpa only [OnLine, add_comm, mul_comm] using h⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance [DecidableEq F] : DecidableRel (polarityGraph F).Adj := fun p q ↦
  inferInstanceAs (Decidable (p ≠ q ∧ p.2 + q.2 = p.1 * q.1))

/-- Two distinct points have at most one common incident line, hence at most
one common neighbor in the polarity graph. -/
theorem line_unique {p q l m : F × F} (hpq : p ≠ q) (hpl : OnLine p l) (hql : OnLine q l)
    (hpm : OnLine p m) (hqm : OnLine q m) : l = m := by
  by_contra hlm
  have hx := fst_ne_of_onLine hpq hpl hql
  have hs := slope_ne_of_onLine hlm hpl hpm
  apply mul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hs)
  dsimp [OnLine] at hpl hql hpm hqm
  linear_combination hpm + hql - hpl - hqm

/-- There is no ordinary four-cycle in the affine polarity graph. -/
theorem cycle_four_free : (cycleGraph 4).Free (polarityGraph F) := by
  rintro ⟨g⟩
  have incident (p l : Fin 4) (h : (cycleGraph 4).Adj p l := by decide) : OnLine (g p) (g l) :=
    (g.toHom.map_rel' h).2
  have h := line_unique (g.injective.ne (show (0 : Fin 4) ≠ 2 by decide))
    (incident 0 1) (incident 2 1) (incident 0 3) (incident 2 3)
  exact (by decide : (1 : Fin 4) ≠ 3) (g.injective h)

/-- An ordinary copy would restrict to an injective incidence frame on the
two summands of the pattern's vertex set. -/
theorem pattern_free [CharP F 2] : pattern.Free (polarityGraph F) := by
  rintro ⟨g⟩
  refine no_incidence_frame (fun p ↦ g (.inl p)) (fun l ↦ g (.inr l))
    (g.injective.comp Sum.inl_injective) (g.injective.comp Sum.inr_injective) ?_
  intro p l h
  exact (g.toHom.map_rel' (show pattern.Adj (.inl p) (.inr l) from h)).2

/-- Each choice of first coordinate other than `p.1` gives a different
neighbor, with second coordinate forced by incidence. -/
theorem degree_lower [Fintype F] [DecidableEq F] (p : F × F) :
    Fintype.card F - 1 ≤ (polarityGraph F).degree p := by
  let f : F ↪ F × F := ⟨fun c ↦ (c, p.1 * c - p.2), fun _ _ e ↦ congrArg Prod.fst e⟩
  have incl : (univ.erase p.1).map f ⊆ (polarityGraph F).neighborFinset p := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := mem_map.mp hx
    rw [mem_neighborFinset]
    refine ⟨?_, ?_⟩
    · intro he
      exact (mem_erase.mp hc).1 (congrArg Prod.fst he).symm
    · change p.2 + (p.1 * c - p.2) = p.1 * c
      abel
  simpa only [card_map, card_erase_of_mem (mem_univ _), card_univ, card_neighborFinset_eq_degree]
    using card_le_card incl

/-- The division-free lower bound on the edge count. -/
theorem twice_edges_lower [Fintype F] [DecidableEq F] :
    Fintype.card F ^ 2 * (Fintype.card F - 1) ≤ 2 * (polarityGraph F).edgeFinset.card := by
  rw [← sum_degrees_eq_twice_card_edges]
  calc
    _ = ∑ _ : F × F, (Fintype.card F - 1) := by simp [sq]
    _ ≤ _ := sum_le_sum fun p _ ↦ degree_lower p

/-- The order of the vertex set when the field has order `q = 2^k`. -/
theorem card_vertices (k : ℕ) (hk : 0 < k) :
    Nat.card (GaloisField 2 k × GaloisField 2 k) = (2 ^ k) ^ 2 := by
  rw [Nat.card_prod, GaloisField.card 2 k hk.ne', sq]

open scoped Classical in
/-- The high subsequence: for each `q = 2^k`, `k > 0`, there is a graph on
exactly `q²` vertices avoiding both ordinary copies, with at least
`q²(q-1)/2` edges. The inequality is stated without rounding. -/
theorem high_subsequence (k : ℕ) (hk : 0 < k) :
    let q : ℕ := 2 ^ k
    ∃ G : SimpleGraph (Fin (q ^ 2)), (cycleGraph 4).Free G ∧ pattern.Free G ∧
      q ^ 2 * (q - 1) ≤ 2 * G.edgeFinset.card := by
  classical
  let K := GaloisField 2 k
  let : Fintype K := Fintype.ofFinite K
  have hq : Fintype.card K = 2 ^ k := Nat.card_eq_fintype_card.symm.trans
    (GaloisField.card 2 k hk.ne')
  have hN : Fintype.card (K × K) = (2 ^ k) ^ 2 := Nat.card_eq_fintype_card.symm.trans
    (card_vertices k hk)
  let e := (polarityGraph K).overFinIso hN
  refine ⟨_, (free_congr_right e).mp cycle_four_free, (free_congr_right e).mp pattern_free, ?_⟩
  rw [← e.card_edgeFinset_eq, ← hq]
  exact twice_edges_lower

open scoped Classical in
/-- Finite real form: on `N = 4^k` vertices the edge count divided by
`N^(3/2)` is at least `(1 - 2⁻ᵏ)/2`. -/
theorem high_subsequence_real (k : ℕ) (hk : 0 < k) :
    ∃ G : SimpleGraph (Fin (4 ^ k)), (cycleGraph 4).Free G ∧ pattern.Free G ∧
      1 / 2 * (1 - (1 / 2 : ℝ) ^ k) ≤ (G.edgeFinset.card : ℝ) / ((4 : ℝ) ^ k) ^ (3 / 2 : ℝ) := by
  have h4 : (4 : ℕ) ^ k = (2 ^ k) ^ 2 := by norm_num [sq, ← mul_pow]
  have h4r : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by exact_mod_cast h4
  rw [h4]
  obtain ⟨G, hC, hF, he⟩ := high_subsequence k hk
  refine ⟨G, hC, hF, ?_⟩
  have hq : 1 ≤ (2 : ℕ) ^ k := Nat.succ_le_of_lt (by positivity)
  have heR : ((2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ k - 1) ≤ 2 * G.edgeFinset.card := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq, Nat.cast_one, Nat.cast_ofNat]
      using (Nat.cast_le (α := ℝ)).mpr he
  rw [h4r, Real.rpow_div_two_eq_sqrt _ (sq_nonneg _), Real.sqrt_sq (by positivity),
    Real.rpow_ofNat, le_div_iff₀ (by positivity)]
  calc
    _ = ((2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ k - 1) / 2 := by
      rw [div_pow, one_pow]
      field_simp
    _ ≤ _ := by linarith only [heR]

open Filter
open scoped Topology Classical in
/-- Thus the joint avoidance lower coefficient is at least `1/2` along the
powers of four. There is no assertion here about orders off this subsequence. -/
theorem eventually_high_subsequence (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ G : SimpleGraph (Fin (4 ^ k)), (cycleGraph 4).Free G ∧ pattern.Free G ∧
      1 / 2 - ε ≤ (G.edgeFinset.card : ℝ) / ((4 : ℝ) ^ k) ^ (3 / 2 : ℝ) := by
  have hgeom := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hlim : Tendsto (fun k : ℕ ↦ 1 / 2 * (1 - (1 / 2 : ℝ) ^ k)) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa using (hgeom.const_sub 1).const_mul (1 / 2 : ℝ)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlim.eventually_const_lt (sub_lt_self _ hε)]
    with k hk hc
  obtain ⟨G, hC, hF, he⟩ := high_subsequence_real k hk
  exact ⟨G, hC, hF, hc.le.trans he⟩

end NonFano.BinaryPlane
