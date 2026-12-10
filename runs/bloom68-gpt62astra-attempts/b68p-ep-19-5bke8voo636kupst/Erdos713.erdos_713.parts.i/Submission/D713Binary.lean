import Submission.D713Interfaces

/-! # A binary affine polarity graph avoiding the split diagonal

The two coordinates of a vertex can be read either as a point or as the data of
an affine line. In a putative ordinary copy of `Split` we make this choice by
*pattern label*, not by a bipartition of the host. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open SimpleGraph Finset Filter
open scoped Classical Topology

namespace D713.Binary

variable {K : Type*} [Field K]

/-- The point `p` is on the line with data `u` (before deleting loops). -/
def Incident (p u : K × K) : Prop := p.2 + u.2 = p.1 * u.1

/-- Fold the incidence relation and omit the loops. -/
def graph (K : Type*) [Field K] : SimpleGraph (K × K) where
  Adj p u := p ≠ u ∧ Incident p u
  symm := ⟨fun p u h ↦ ⟨h.1.symm, by simpa only [Incident, add_comm, mul_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem fst_ne {p q u : K × K} (hpq : p ≠ q) (hp : Incident p u)
    (hq : Incident q u) : p.1 ≠ q.1 := by
  intro hx
  apply hpq (Prod.ext hx ?_)
  unfold Incident at hp hq
  linear_combination hp - hq + u.1 * hx

private theorem unique_line {p q u v : K × K} (hpq : p ≠ q)
    (hpu : Incident p u) (hqu : Incident q u) (hpv : Incident p v) (hqv : Incident q v) : u = v := by
  have hx := fst_ne hpq hpu hqu
  unfold Incident at hpu hqu hpv hqv
  have h : (p.1 - q.1) * (u.1 - v.1) = 0 := by linear_combination hpv - hqv - hpu + hqu
  have ha := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hx))
  exact Prod.ext ha (by linear_combination hpu - hpv + p.1 * ha)

theorem squareFree : SquareFree (graph K) := fun _ _ _ _ h a b c d ↦ unique_line h a.2 b.2 c.2 d.2

/- We use affine forms `a*x+b*y+c`. Two zeros on a nonvertical line determine
such a form up to a scalar, which is precisely its `y` coefficient. -/

private abbrev Form (K : Type*) := K × K × K

private def ev (f : Form K) (p : K × K) := f.1 * p.1 + f.2.1 * p.2 + f.2.2
private def line (u : K × K) : Form K := (-u.1, 1, u.2)

private theorem ev_line (u p : K × K) : ev (line u) p = p.2 + u.2 - p.1 * u.1 := by
  unfold ev line; dsimp only; ring

private theorem ev_line_zero {u p : K × K} : ev (line u) p = 0 ↔ Incident p u := by
  rw [ev_line, sub_eq_zero]; rfl

private theorem ev_add (f g : Form K) (p : K × K) : ev (f + g) p = ev f p + ev g p := by
  simp only [ev, Prod.fst_add, Prod.snd_add]; ring

private theorem ev_sub (f g : Form K) (p : K × K) : ev (f - g) p = ev f p - ev g p := by
  simp only [ev, Prod.fst_sub, Prod.snd_sub]; ring

private theorem ev_scale (a : K) (f : Form K) (p : K × K) : ev (a • f) p = a * ev f p := by
  simp only [ev, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private theorem two_zeros {p q u : K × K} (hpq : p ≠ q) (hp : Incident p u) (hq : Incident q u)
    (f : Form K) (hfp : ev f p = 0) (hfq : ev f q = 0) (r : K × K) :
    ev f r = f.2.1 * ev (line u) r := by
  have root {t : K × K} (ht : Incident t u) (hf : ev f t = 0) :
      (f.1 + f.2.1 * u.1) * t.1 + (f.2.2 - f.2.1 * u.2) = 0 := by
    unfold Incident at ht; unfold ev at hf
    linear_combination hf - f.2.1 * ht
  have hs : f.1 + f.2.1 * u.1 = 0 := by
    have h : (f.1 + f.2.1 * u.1) * (p.1 - q.1) = 0 := by
      linear_combination root hp hfp - root hq hfq
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (fst_ne hpq hp hq))
  have hc : f.2.2 - f.2.1 * u.2 = 0 := by linear_combination root hp hfp - p.1 * hs
  rw [ev_line]; unfold ev
  linear_combination r.1 * hs + hc

private theorem agree_on_line {p q r u : K × K} (hpq : p ≠ q) (hp : Incident p u)
    (hq : Incident q u) (hr : Incident r u) {f g : Form K}
    (h₁ : ev f p = ev g p) (h₂ : ev f q = ev g q) : ev f r = ev g r := by
  have h := two_zeros hpq hp hq (f - g) (by rw [ev_sub, h₁, sub_self])
    (by rw [ev_sub, h₂, sub_self]) r
  simpa only [ev_sub, ev_line_zero.mpr hr, mul_zero, sub_eq_zero] using h

/-- In characteristic two the three diagonal points lie on the zero locus of
one nonzero form: the sum of the equations of `AB, AC, BC` normalized at `D`. -/
theorem split_free [CharP K 2] : Split.Free (graph K) := by
  rintro ⟨e⟩
  let p (i : Fin 7) := e (.inl i)
  let l (j : Fin 8) := e (.inr j)
  have pn {i k : Fin 7} (hi : i ≠ k) : p i ≠ p k := fun h ↦ hi (Sum.inl.inj (e.injective h))
  have ln {j k : Fin 8} (hj : j ≠ k) : l j ≠ l k := fun h ↦ hj (Sum.inr.inj (e.injective h))
  have inc (i : Fin 7) (j : Fin 8) (h : i ∈ side j) : Incident (p i) (l j) :=
    (e.toHom.map_rel (split_flag.mpr h)).2
  -- D is off each side of ABC: otherwise two of the six side lines coincide.
  have off (i : Fin 7) (j k : Fin 8) (hi : i ≠ 3) (hj : j ≠ k)
      (a : i ∈ side j) (b : i ∈ side k) (c : 3 ∈ side k) : ¬ Incident (p 3) (l j) :=
    fun h ↦ ln hj (unique_line (pn hi) (inc _ _ a) h (inc _ _ b) (inc _ _ c))
  let N (j : Fin 8) : Form K := (ev (line (l j)) (p 3))⁻¹ • line (l j)
  have zero (i : Fin 7) (j : Fin 8) (h : i ∈ side j) : ev (N j) (p i) = 0 := by
    simp only [N, ev_scale, ev_line_zero.mpr (inc _ _ h), mul_zero]
  have one (j : Fin 8) (h : ¬ Incident (p 3) (l j)) : ev (N j) (p 3) = 1 := by
    exact (ev_scale ..).trans (inv_mul_cancel₀ (ev_line_zero.not.mpr h))
  have d0 := one 0 (by apply off 0 0 4 <;> decide)
  have d2 := one 2 (by apply off 0 2 4 <;> decide)
  have d5 := one 5 (by apply off 1 5 3 <;> decide)
  -- At an opposite-side intersection, one normalized form vanishes and the
  -- other two agree: they agree at both endpoints of the side through D.
  have meet (i r : Fin 7) (s j k : Fin 8)
      (flags : i ≠ 3 ∧ i ∈ side s ∧ 3 ∈ side s ∧ r ∈ side s ∧ i ∈ side j ∧ i ∈ side k)
      (hD : ev (N j) (p 3) = ev (N k) (p 3)) : ev (N j) (p r) = ev (N k) (p r) := by
    obtain ⟨hi, a, b, c, d, g⟩ := flags
    exact agree_on_line (pn hi) (inc _ _ a) (inc _ _ b) (inc _ _ c) ((zero _ _ d).trans (zero _ _ g).symm) hD
  let f := N 0 + N 2 + N 5
  have hX : ev f (p 4) = 0 := by
    have h := meet 2 4 1 2 5 (by decide) (d2.trans d5.symm)
    simp only [f, ev_add, zero 4 0 (by decide), zero_add, h, CharTwo.add_self_eq_zero]
  have hY : ev f (p 5) = 0 := by
    have h := meet 1 5 3 0 5 (by decide) (d0.trans d5.symm)
    simp only [f, ev_add, zero 5 2 (by decide), add_zero, h, CharTwo.add_self_eq_zero]
  have hZ : ev f (p 6) = 0 := by
    have h := meet 0 6 4 0 2 (by decide) (d0.trans d2.symm)
    simp only [f, ev_add, zero 6 5 (by decide), h, CharTwo.add_self_eq_zero]
  have hD : ev f (p 3) = 1 := by simp only [f, ev_add, d0, d2, d5, CharTwo.add_self_eq_zero, zero_add]
  -- The equation of XY is proportional to f, with nonzero multiplier since f(D) = 1.
  have xy := two_zeros (pn (by decide : (4 : Fin 7) ≠ 5))
    (inc 4 6 (by decide)) (inc 5 6 (by decide)) f hX hY
  have hn : f.2.1 ≠ 0 := by
    intro hz
    simpa only [hD, hz, zero_mul, one_ne_zero] using xy (p 3)
  have z_on_xy : Incident (p 6) (l 6) :=
    ev_line_zero.mp ((mul_eq_zero.mp ((xy (p 6)).symm.trans hZ)).resolve_left hn)
  exact ln (by decide : (6 : Fin 8) ≠ 7) (unique_line (pn (by decide : (5 : Fin 7) ≠ 6))
    (inc 5 6 (by decide)) z_on_xy (inc 5 7 (by decide)) (inc 6 7 (by decide)))

variable [Fintype K]

/-- Before discarding loops, each first coordinate specifies exactly one neighbor. -/
private theorem card_incident (p : K × K) : (univ.filter (Incident p)).card = Fintype.card K := by
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr ⟨fun u ↦ u.val.1, fun a ↦ ⟨(a, p.1 * a - p.2), ?_⟩, ?_, fun _ ↦ rfl⟩
  · change p.2 + (p.1 * a - p.2) = p.1 * a
    ring
  · intro ⟨u, h⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    change p.1 * u.1 - p.2 = u.2
    unfold Incident at h
    linear_combination -h

/-- Precisely the vertices with zero first coordinate lose a neighbor to loop deletion. -/
theorem degree_add_loop [CharP K 2] (p : K × K) :
    (graph K).degree p + (if p.1 = 0 then 1 else 0) = Fintype.card K := by
  let S := univ.filter (Incident p)
  have nb : (graph K).neighborFinset p = S.erase p := by
    ext u
    rw [mem_neighborFinset]
    simp [S, graph, ne_comm]
  have loop : p ∈ S ↔ p.1 = 0 := by simp [S, Incident, CharTwo.add_self_eq_zero, eq_comm]
  rw [← card_neighborFinset_eq_degree, nb]
  by_cases h : p.1 = 0
  · rw [if_pos h, card_erase_add_one (loop.mpr h)]; exact card_incident p
  · rw [if_neg h, add_zero, erase_eq_of_notMem (loop.not.mpr h)]; exact card_incident p

/-- There are `q³` ordered incidences, of which `q` are loops. -/
theorem twice_edges_add_card [CharP K 2] :
    2 * (graph K).edgeFinset.card + Fintype.card K = Fintype.card K ^ 3 := by
  have loops : (∑ p : K × K, if p.1 = 0 then 1 else 0 : ℕ) = Fintype.card K := by
    rw [Fintype.sum_prod_type_right]; simp
  calc
    _ = (∑ p, (graph K).degree p) + ∑ p : K × K, (if p.1 = 0 then 1 else 0) := by
      rw [(graph K).sum_degrees_eq_twice_card_edges, loops]
    _ = ∑ _p : K × K, Fintype.card K := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun p _ ↦ degree_add_loop p
    _ = _ := by simp [pow_succ]

theorem score_graph [CharP K 2] : score (graph K) = (1 - 1 / (Fintype.card K : ℝ) ^ 2) / 2 := by
  let q : ℝ := Fintype.card K
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hh : 2 * ((graph K).edgeFinset.card : ℝ) + q = q ^ 3 := by
    dsimp only [q]; exact_mod_cast twice_edges_add_card (K := K)
  have he : ((graph K).edgeFinset.card : ℝ) = (q ^ 3 - q) / 2 := by linarith only [hh]
  have den : (q ^ 2) ^ (3 / 2 : ℝ) = q ^ 3 := by
    rw [← Real.rpow_natCast q 2, ← Real.rpow_mul hq.le]; norm_num
  rw [score, Fintype.card_prod, ← sq, Nat.cast_pow]
  change _ / (q ^ 2) ^ (3 / 2 : ℝ) = (1 - 1 / q ^ 2) / 2
  rw [den, he]
  field_simp [hq.ne']

private theorem score_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : score G = score H := by
  unfold score; rw [e.card_edgeFinset_eq, e.card_eq]

end D713.Binary

namespace D713
open Binary

/-- Folded binary affine planes realize the even-field lower bound in ordinary finite graphs. -/
theorem splitHigh : SplitHigh := by
  let q (i : ℕ) := 2 ^ (i + 1)
  let m (i : ℕ) := q i ^ 2
  have model (i : ℕ) : ∃ Q : SimpleGraph (Fin (m i)), SquareFree Q ∧ Split.Free Q ∧
      score Q = (1 - 1 / (m i : ℝ)) / 2 := by
    let K := GaloisField 2 (i + 1)
    let : Fintype K := Fintype.ofFinite _
    have hc : Fintype.card K = q i := by
      rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 (i + 1) (by omega)
    have hm : Fintype.card (K × K) = m i := by rw [Fintype.card_prod, hc]; exact (sq _).symm
    let e := (Fintype.equivFinOfCardEq hm).symm
    let Q := (graph K).comap e
    let iso : Q ≃g graph K := Iso.comap e _
    refine ⟨Q, ?_, (free_congr_right iso).mpr split_free, ?_⟩
    · intro p r u v h a b c d
      exact e.injective (squareFree (K := K) (e.injective.ne h) a b c d)
    · calc
        score Q = score (graph K) := score_iso iso
        _ = _ := by rw [score_graph, ← hm, Fintype.card_prod, Nat.cast_mul, sq]
  choose Q hsq hfree hscore using model
  have hq : Tendsto q atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp
    (tendsto_add_atTop_nat 1)
  have hm : Tendsto m atTop atTop := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hq
  refine ⟨m, Q, hm, hsq, hfree, ?_⟩
  have mt : Tendsto (fun i ↦ (m i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  simp_rw [hscore]
  simpa only [sub_zero] using ((mt.const_div_atTop 1).const_sub 1).div_const 2

end D713
