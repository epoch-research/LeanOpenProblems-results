import Submission.Counterbase

/-! # Affine polarity seeds in characteristic two -/

namespace E713

open SimpleGraph

variable (K : Type*) [Field K]

/-- The affine polarity graph, with the absolute-point loops deleted. -/
def affinePolarity : SimpleGraph (K × K) where
  Adj p q := p ≠ q ∧ p.2 + q.2 = p.1 * q.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa only [add_comm, mul_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {K}

private abbrev OnLine (p l : K × K) := p.2 + l.2 = p.1 * l.1

private lemma onLine_symm {p l : K × K} (hp : OnLine p l) : OnLine l p := by
  simpa only [OnLine, add_comm l.2, mul_comm l.1] using hp

private lemma fst_ne_onLine {p q l : K × K} (hp : OnLine p l) (hq : OnLine q l)
    (hpq : p ≠ q) : p.1 ≠ q.1 := by
  intro e
  apply hpq (Prod.ext e _)
  exact add_right_cancel (hp.trans ((congrArg (· * l.1) e).trans hq.symm))

private lemma onLine_rectangle {p q l m : K × K}
    (hpl : OnLine p l) (hpm : OnLine p m) (hql : OnLine q l) (hqm : OnLine q m) :
    p = q ∨ l = m := by
  by_contra! hn
  have h₁ := fst_ne_onLine hpl hql hn.1
  have h₂ := fst_ne_onLine (onLine_symm hpl) (onLine_symm hpm) hn.2
  apply mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂)
  linear_combination hpm + hql - hpl - hqm

theorem affinePolarity_linear : Linear (affinePolarity K) := by
  intro p q l m hpl hpm hql hqm
  exact onLine_rectangle hpl.2 hpm.2 hql.2 hqm.2

/-- Homogeneous representatives of finite points. -/
private def liftPt (p : K × K) : Fin 3 → K := ![p.1, p.2, 1]

private lemma liftPt_injective : Function.Injective (liftPt (K := K)) :=
  fun _ _ h => Prod.ext (congrFun h 0) (congrFun h 1)

private def lineForm (l : K × K) : (Fin 3 → K) →ₗ[K] K where
  toFun v := v 1 + v 2 * l.2 - v 0 * l.1
  map_add' v w := by simp only [Pi.add_apply]; ring
  map_smul' r v := by simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

private lemma form_zero {p l : K × K} (hp : OnLine p l) : lineForm l (liftPt p) = 0 := by
  change p.2 + 1 * l.2 - p.1 * l.1 = 0
  simpa only [one_mul, sub_eq_zero] using hp

/-- Write a third point on a join as a homogeneous combination with both weights nonzero. -/
private lemma join_weights {p q x l : K × K}
    (hp : OnLine p l) (hq : OnLine q l) (hx : OnLine x l) (hpq : p ≠ q)
    (hpx : p ≠ x) (hxq : x ≠ q) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ liftPt x = a • liftPt p + b • liftPt q := by
  have hden := sub_ne_zero.mpr (fst_ne_onLine hp hq hpq)
  refine ⟨(x.1 - q.1) / (p.1 - q.1), (p.1 - x.1) / (p.1 - q.1),
    div_ne_zero (sub_ne_zero.mpr (fst_ne_onLine hx hq hxq)) hden,
    div_ne_zero (sub_ne_zero.mpr (fst_ne_onLine hp hx hpx)) hden, ?_⟩
  funext i
  fin_cases i <;> simp [liftPt, smul_eq_mul, eq_sub_of_add_eq hp,
    eq_sub_of_add_eq hq, eq_sub_of_add_eq hx] <;>
    field_simp [hden] <;> ring

/-- Cramer's rule for a homogeneous point on two distinct lines through `p`,
including the assertion that a representative with last coordinate zero is zero. -/
private lemma meet_rep {l m p : K × K} {v : Fin 3 → K}
    (hlm : l ≠ m) (hp : OnLine p l) (hp' : OnLine p m)
    (hv : lineForm l v = 0) (hv' : lineForm m v = 0) : v = v 2 • liftPt p := by
  have hl := sub_ne_zero.mpr (fst_ne_onLine (onLine_symm hp) (onLine_symm hp') hlm)
  change v 1 + v 2 * l.2 - v 0 * l.1 = 0 at hv
  change v 1 + v 2 * m.2 - v 0 * m.1 = 0 at hv'
  have h : (v 0 - v 2 * p.1) * (l.1 - m.1) = 0 := by
    linear_combination hv' - hv + v 2 * (hp - hp')
  have h₀ := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hl)
  have h₁ : v 1 = v 2 * p.2 := by linear_combination hv - v 2 * hp + l.1 * h₀
  funext i
  fin_cases i <;> simp [liftPt, h₀, h₁, smul_eq_mul]

private lemma diff_on_join {p q l : K × K} (s t : K) (hp : OnLine p l) (hq : OnLine q l) :
    lineForm l (s • liftPt p - t • liftPt q) = 0 := by
  simp [form_zero hp, form_zero hq]

private lemma scaled_diff_ne {p q : K × K} {s t : K} (hpq : p ≠ q) (hs : s ≠ 0) :
    s • liftPt p - t • liftPt q ≠ 0 := by
  intro h
  have e := sub_eq_zero.mp h
  have est : s = t := by simpa [liftPt, smul_eq_mul] using congrFun e 2
  subst t
  exact hpq (liftPt_injective ((smul_right_inj hs).mp e))

/-- The diagonal-point obstruction for the labelled frame. Only positive flags are used. -/
private lemma split_frame_impossible [CharP K 2] (P : Pt → K × K) (L : Ln → K × K)
    (hP : Function.Injective P) (hL : Function.Injective L)
    (flag : ∀ p l, (p,l) ∈ flags → OnLine (P p) (L l)) : False := by
  have hit (p : Pt) (l : Ln) (hf : (p,l) ∈ flags := by decide) := flag p l hf
  have pts (p q : Pt) (hne : p ≠ q := by decide) := hP.ne hne
  have lns (l m : Ln) (hne : l ≠ m := by decide) := hL.ne hne
  -- Use X on AB and CD to rescale the four corners so that A + B = C + D.
  obtain ⟨a, b, _, hb, hAB⟩ := join_weights (hit 0 0) (hit 1 0) (hit 4 0)
    (pts 0 1) (pts 0 4) (pts 4 1)
  obtain ⟨c, d, _, _, hCD⟩ := join_weights (hit 2 1) (hit 3 1) (hit 4 1)
    (pts 2 3) (pts 2 4) (pts 4 3)
  let A := a • liftPt (P 0)
  let B := b • liftPt (P 1)
  let C := c • liftPt (P 2)
  let D := d • liftPt (P 3)
  change liftPt (P 4) = A + B at hAB
  change liftPt (P 4) = C + D at hCD
  have frame := hAB.symm.trans hCD
  -- The other two diagonal representatives lie on both of their respective joins.
  have hAC : A - C = D - B := sub_eq_sub_iff_add_eq_add.mpr (frame.trans (add_comm C D))
  have hBC : B - C = D - A := sub_eq_sub_iff_add_eq_add.mpr ((add_comm B A).trans
    (frame.trans (add_comm C D)))
  have hY : A - C = (A - C) 2 • liftPt (P 5) := by
    apply meet_rep (lns 2 3) (hit 5 2) (hit 5 3)
    · exact diff_on_join a c (hit 0 2) (hit 2 2)
    · rw [hAC]; exact diff_on_join d b (hit 3 3) (hit 1 3)
  have hZ : B - C = (B - C) 2 • liftPt (P 6) := by
    apply meet_rep (lns 4 5) (hit 6 4) (hit 6 5)
    · rw [hBC]; exact diff_on_join d a (hit 3 4) (hit 0 4)
    · exact diff_on_join b c (hit 1 5) (hit 2 5)
  have hz : (B - C) 2 ≠ 0 := by
    intro e
    exact scaled_diff_ne (t := c) (pts 1 2) hb (by simpa only [e, zero_smul] using hZ)
  -- In characteristic two the (1,1,0), (1,0,1), (0,1,1) diagonals are collinear.
  have diag : (A - C) + (B - C) = liftPt (P 4) := calc
    _ = A + B - (C + C) := by abel
    _ = _ := by rw [CharTwo.add_self_eq_zero, sub_zero, hAB]
  have hy0 : lineForm (L 6) (A - C) = 0 := by
    rw [hY, map_smul, form_zero (hit 5 6), smul_zero]
  have hz0 := congrArg (lineForm (L 6)) diag
  rw [map_add, hy0, zero_add, form_zero (hit 4 6)] at hz0
  rw [hZ, map_smul, smul_eq_mul] at hz0
  have hZ6 := (mul_eq_zero.mp hz0).resolve_left hz
  change (P 6).2 + 1 * (L 6).2 - (P 6).1 * (L 6).1 = 0 at hZ6
  have hZ6' : OnLine (P 6) (L 6) := by simpa only [one_mul, sub_eq_zero] using hZ6
  exact (onLine_rectangle (hit 4 6) (hit 4 7) hZ6' (hit 6 7)).elim (pts 4 6) (lns 6 7)

theorem affinePolarity_free [CharP K 2] : F.Free (affinePolarity K) := by
  rintro ⟨f⟩
  apply split_frame_impossible (fun p => f (.inl p)) (fun l => f (.inr l))
  · exact fun _ _ h => Sum.inl.inj (f.injective h)
  · exact fun _ _ h => Sum.inr.inj (f.injective h)
  · intro p l hp
    have he : F.Adj (.inl p) (.inr l) := ⟨Sum.inl_ne_inr, Or.inl hp⟩
    exact (f.toHom.map_adj he).2

open scoped Classical

/-- Each first coordinate other than `p.1` supplies a distinct neighbour of `p`. -/
private lemma affinePolarity_degree_lower [Fintype K] (p : K × K) :
    Fintype.card K - 1 ≤ (affinePolarity K).degree p := by
  let s := (Finset.univ : Finset K).erase p.1
  have hs : s.card = Fintype.card K - 1 := by simp [s, Finset.card_erase_of_mem]
  rw [← hs, ← card_neighborFinset_eq_degree]
  apply Finset.card_le_card_of_injOn (fun x : K => (x, p.1 * x - p.2))
  · intro x hx
    have hxp : x ≠ p.1 := (Finset.mem_erase.mp hx).1
    apply ((affinePolarity K).mem_neighborFinset p _).mpr
    exact ⟨fun e => hxp (congrArg Prod.fst e).symm, by dsimp; ring⟩
  · intro x _ y _ h
    exact congrArg Prod.fst h

theorem affinePolarity_twice_edges [Fintype K] :
    Fintype.card K ^ 3 - Fintype.card K ^ 2 ≤ 2 * (affinePolarity K).edgeFinset.card := calc
  _ = ∑ _p : K × K, (Fintype.card K - 1) := by simp [pow_succ, Nat.mul_sub]
  _ ≤ ∑ p : K × K, (affinePolarity K).degree p :=
    Finset.sum_le_sum fun p _ => affinePolarity_degree_lower p
  _ = _ := (affinePolarity K).sum_degrees_eq_twice_card_edges

theorem affinePolarity_edges [Fintype K] :
    (Fintype.card K ^ 3 - 2 * Fintype.card K ^ 2) / 2 ≤ (affinePolarity K).edgeFinset.card := by
  have h := affinePolarity_twice_edges (K := K)
  omega

theorem galoisPolarity_order (j : ℕ) (hj : 1 ≤ j) :
    Nat.card (GaloisField 2 j × GaloisField 2 j) = (2 ^ j) ^ 2 := by
  rw [Nat.card_prod, GaloisField.card 2 j (by omega), pow_two]

/-- A linear, split-Fano-free polarity seed of square order for each positive exponent. -/
theorem exists_polaritySeed (j : ℕ) (hj : 1 ≤ j) :
    ∃ G : SimpleGraph (Fin ((2 ^ j) ^ 2)), Linear G ∧ F.Free G ∧
      ((2 ^ j) ^ 3 - 2 * (2 ^ j) ^ 2) / 2 ≤ G.edgeFinset.card := by
  let K := GaloisField 2 j
  let _ : Fintype K := Fintype.ofFinite K
  have hq : Fintype.card K = 2 ^ j := Nat.card_eq_fintype_card.symm.trans
    (GaloisField.card 2 j (by omega))
  let e : Fin ((2 ^ j) ^ 2) ≃ K × K := (Fintype.equivFinOfCardEq
    (Nat.card_eq_fintype_card.symm.trans (galoisPolarity_order j hj))).symm
  let iso := Iso.comap e (affinePolarity K)
  refine ⟨(affinePolarity K).comap e, ?_, (free_congr_right iso).mpr affinePolarity_free, ?_⟩
  · intro u x v w huv huw hxv hxw
    rcases affinePolarity_linear (u := e u) (x := e x) (v := e v) (w := e w)
      huv huw hxv hxw with h | h
    · exact Or.inl (e.injective h)
    · exact Or.inr (e.injective h)
  · calc
      _ ≤ (affinePolarity K).edgeFinset.card := by simpa only [hq] using affinePolarity_edges (K := K)
      _ = _ := iso.symm.card_edgeFinset_eq

end E713
