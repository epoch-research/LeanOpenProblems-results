import Submission.NonFano.Pattern

/-! # The characteristic-two affine polarity graph

Points and lines have the same coordinate type. Removing the diagonal from the symmetric
incidence relation gives an ordinary simple graph.
-/

namespace NonFano
open SimpleGraph

variable {K : Type*} [Field K]

private def planeInc (p l : K × K) : Prop := p.2 + l.2 = p.1 * l.1

private theorem planeInc_symm {p l : K × K} (h : planeInc p l) : planeInc l p := by
  simpa only [planeInc, add_comm l.2, mul_comm l.1] using h

/-- The loopless affine polarity graph with incidence equation `y + b = x * m`. -/
def planeGraph (K : Type*) [Field K] : SimpleGraph (K × K) where
  Adj p l := p ≠ l ∧ planeInc p l
  symm.symm _ _ h := ⟨h.1.symm, planeInc_symm h.2⟩
  loopless.irrefl _ h := h.1 rfl

theorem planeGraph_adj {p l : K × K} :
    (planeGraph K).Adj p l ↔ p ≠ l ∧ p.2 + l.2 = p.1 * l.1 := Iff.rfl

private theorem planeInc_ext {p q l : K × K} (hp : planeInc p l) (hq : planeInc q l)
    (hx : p.1 = q.1) : p = q := by
  change p.2 + l.2 = p.1 * l.1 at hp
  change q.2 + l.2 = q.1 * l.1 at hq
  rw [hx] at hp
  exact Prod.ext hx (add_right_cancel (hp.trans hq.symm))

/-- A transversal `w` has a single intercept relative to `o`, independent of which
axis `m` and intersection point `p` are used to compute it. -/
private theorem plane_intercept {o p m w : K × K}
    (hom : planeInc o m) (hpm : planeInc p m) (hpw : planeInc p w) :
    (w.1 - m.1) * (p.1 - o.1) = o.2 + w.2 - w.1 * o.1 := by
  unfold planeInc at *
  linear_combination hpm - hom - hpw

/-- Along a transversal the inverse horizontal offsets are affine-linear in the
three axis slopes. Their slope-difference weighted sum therefore vanishes. -/
private theorem plane_balance {o a b s A B S w : K × K} (hao : a ≠ o) (hwA : w ≠ A)
    (hoA : planeInc o A) (hoB : planeInc o B) (hoS : planeInc o S)
    (haA : planeInc a A) (hbB : planeInc b B) (hsS : planeInc s S)
    (haw : planeInc a w) (hbw : planeInc b w) (hsw : planeInc s w) :
    (B.1 - S.1) * (a.1 - o.1)⁻¹ + (S.1 - A.1) * (b.1 - o.1)⁻¹ +
        (A.1 - B.1) * (s.1 - o.1)⁻¹ = 0 := by
  let c := o.2 + w.2 - w.1 * o.1
  have ha : (w.1 - A.1) * (a.1 - o.1) = c := plane_intercept hoA haA haw
  have hc : c ≠ 0 := by
    rw [← ha]
    exact mul_ne_zero (sub_ne_zero.mpr fun h =>
      hwA (planeInc_ext (planeInc_symm haw) (planeInc_symm haA) h))
      (sub_ne_zero.mpr fun h => hao (planeInc_ext haA hoA h))
  have lin {x m : K} (h : (w.1 - m) * x = c) : c * x⁻¹ = w.1 - m := by
    have hx : x ≠ 0 := fun hx => hc (by simpa [hx] using h.symm)
    rw [← h, mul_assoc, mul_inv_cancel₀ hx, mul_one]
  apply mul_left_cancel₀ hc
  calc
    _ = (B.1 - S.1) * (c * (a.1 - o.1)⁻¹) + (S.1 - A.1) * (c * (b.1 - o.1)⁻¹) +
          (A.1 - B.1) * (c * (s.1 - o.1)⁻¹) := by ring
    _ = c * 0 := by
      rw [lin ha, lin (plane_intercept hoB hbB hbw), lin (plane_intercept hoS hsS hsw)]
      ring

/-- No field of characteristic two admits the split rectangle in its polarity graph. -/
theorem planeGraph_free [CharP K 2] : pattern.Free (planeGraph K) := by
  intro h
  obtain ⟨p, l, hinj, hadj⟩ := (pattern_contained_iff _).mp h
  have hp : Function.Injective p := hinj.comp Sum.inl_injective
  have hl : Function.Injective l := hinj.comp Sum.inr_injective
  have inc (i : Fin 8) (k : Fin 7) (h : flag i k) : planeInc (p i) (l k) := (hadj i k h).2
  have hA := inc 0 0 (by decide)
  have hB := inc 0 1 (by decide)
  have hS := inc 0 2 (by decide)
  let D := (l 1).1 - (l 2).1
  let E := (l 2).1 - (l 0).1
  let F := (l 0).1 - (l 1).1
  let u (i : Fin 8) := ((p i).1 - (p 0).1)⁻¹
  have row (a b s : Fin 8) (w : Fin 7)
      (hf : a ≠ 0 ∧ w ≠ 0 ∧ flag a 0 ∧ flag b 1 ∧ flag s 2 ∧
        flag a w ∧ flag b w ∧ flag s w) : D * u a + E * u b + F * u s = 0 := by
    obtain ⟨ha, hw, haA, hbB, hsS, haw, hbw, hsw⟩ := hf
    exact plane_balance (hp.ne ha) (hl.ne hw) hA hB hS
      (inc _ _ haA) (inc _ _ hbB) (inc _ _ hsS) (inc _ _ haw) (inc _ _ hbw) (inc _ _ hsw)
  have e₀ := row 1 4 6 3 (by decide)
  have e₁ := row 2 4 7 4 (by decide)
  have e₂ := row 2 5 6 5 (by decide)
  have e₃ := row 3 5 7 6 (by decide)
  have hzero : D * (u 1 - u 3) = 0 := by
    have htwo : (2 : K) = 0 := CharTwo.two_eq_zero
    linear_combination e₀ + e₁ - e₂ - e₃ - E * (u 4 - u 5) * htwo
  have hD : D ≠ 0 := sub_ne_zero.mpr fun he => hl.ne (by decide : (1 : Fin 7) ≠ 2)
    (planeInc_ext (planeInc_symm hB) (planeInc_symm hS) he)
  have hu : u 1 = u 3 := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hD)
  apply hp.ne (by decide : (1 : Fin 8) ≠ 3)
  exact planeInc_ext (inc _ _ (by decide : flag 1 0)) (inc _ _ (by decide : flag 3 0))
    (sub_left_inj.mp (inv_inj.mp hu))

/-- Distinct points determine at most one common neighbor, over any field. -/
theorem planeGraph_commonNeighbors_subsingleton {p q : K × K} (hpq : p ≠ q) :
    ((planeGraph K).commonNeighbors p q).Subsingleton := by
  intro l hl w hw
  obtain ⟨⟨_, hpl⟩, ⟨_, hql⟩⟩ := hl
  obtain ⟨⟨_, hpw⟩, ⟨_, hqw⟩⟩ := hw
  have hx : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr fun h => hpq (planeInc_ext hpl hql h)
  have hz : (p.1 - q.1) * (l.1 - w.1) = 0 := by
    unfold planeInc at *
    linear_combination hpw + hql - hpl - hqw
  exact planeInc_ext (planeInc_symm hpl) (planeInc_symm hpw)
    (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hx))

open scoped Classical in
/-- Each slope different from `p.1` gives a distinct, non-loop neighbor of `p`. -/
theorem planeGraph_degree [Fintype K] (p : K × K) :
    Fintype.card K - 1 ≤ (planeGraph K).degree p := by
  classical
  let f (x : {x : K // x ≠ p.1}) : (planeGraph K).neighborSet p :=
    ⟨(x.1, p.1 * x.1 - p.2), ⟨fun h => x.2 (congrArg Prod.fst h).symm, by
      change p.2 + (p.1 * x.1 - p.2) = p.1 * x.1
      ring⟩⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun l : (planeGraph K).neighborSet p => l.1.1) h)
  have h := Fintype.card_le_of_injective f hf
  rw [card_neighborSet_eq_degree] at h
  simpa [Fintype.card_subtype_compl, Fintype.card_subtype_eq] using h

open scoped Classical in
/-- For each positive exponent, the characteristic-two affine polarity graph on `Fin (q^2)`
has minimum degree at least `q - 1`, codegree at most one off the diagonal, and no pattern. -/
theorem exists_planeGraph (j : ℕ) (hj : 1 ≤ j) :
    ∃ Q : SimpleGraph (Fin ((2 ^ j) ^ 2)),
      (∀ v, 2 ^ j - 1 ≤ Q.degree v) ∧
      (∀ v w, v ≠ w → Fintype.card (Q.commonNeighbors v w) ≤ 1) ∧ pattern.Free Q := by
  classical
  let K := GaloisField 2 j
  let : Fintype K := Fintype.ofFinite _
  have hcard : Fintype.card K = 2 ^ j := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 j (by omega)
  have hcardV : Fintype.card (K × K) = (2 ^ j) ^ 2 := by rw [Fintype.card_prod, hcard, pow_two]
  let e := (Fintype.equivFinOfCardEq hcardV).symm
  let Q := (planeGraph K).comap e
  let f : Q ≃g planeGraph K := Iso.comap e _
  refine ⟨Q, ?_, ?_, (free_congr_right f).mpr planeGraph_free⟩
  · intro v
    calc
      2 ^ j - 1 = Fintype.card K - 1 := congrArg (· - 1) hcard.symm
      _ ≤ (planeGraph K).degree (f v) := planeGraph_degree _
      _ = _ := f.degree_eq v
  · intro v w hvw
    apply Fintype.card_le_one_iff.mpr
    intro a b
    exact Subtype.ext (e.injective (planeGraph_commonNeighbors_subsingleton (e.injective.ne hvw)
      (show e a.1 ∈ (planeGraph K).commonNeighbors (e v) (e w) from a.2)
      (show e b.1 ∈ (planeGraph K).commonNeighbors (e v) (e w) from b.2)))

end NonFano
