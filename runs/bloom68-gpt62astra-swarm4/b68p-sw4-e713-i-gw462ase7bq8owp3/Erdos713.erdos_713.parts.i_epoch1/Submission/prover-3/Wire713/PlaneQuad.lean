import Submission.Wire713.Common
import Mathlib

/-!
# The characteristic-two affine polarity obstruction for `Wire713`

`ib` is the incidence of a point `(x,y)` with the line of slope `m` and
intercept `-b`, represented by its pole `(m,b)`. There is no loop exclusion.
The first six line labels are the six sides of a complete quadrangle; the
remaining four are two copies of each of two diagonal joins.
-/

namespace Wire713

variable {K : Type*} [Field K]


private theorem ordinate {p l : K × K} (h : ib p l) : p.2 = p.1 * l.1 - l.2 :=
  eq_sub_of_add_eq h


/-- The ordinary affine polarity graph removes loops; geometric arguments below
only use its underlying incidence equalities. -/
def affinePolarityGraph (K : Type*) [Field K] : SimpleGraph (K × K) where
  Adj p q := p ≠ q ∧ ib p q
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, ib_symm h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp] theorem affinePolarityGraph_adj {p q : K × K} :
    (affinePolarityGraph K).Adj p q ↔ p ≠ q ∧ ib p q := Iff.rfl

private theorem abscissa_ne {p q l : K × K} (hn : p ≠ q) (hp : ib p l) (hq : ib q l) :
    p.1 ≠ q.1 := fun h ↦ hn (Prod.ext h (by rw [ordinate hp, ordinate hq, h]))

/-- Two distinct incident points determine the pole. -/
theorem ib_unique_join {p q l m : K × K} (hn : p ≠ q)
    (hpl : ib p l) (hql : ib q l) (hpm : ib p m) (hqm : ib q m) : l = m := by
  have h : (p.1 - q.1) * (l.1 - m.1) = 0 := by
    unfold ib at hpl hql hpm hqm
    linear_combination -hpl + hpm + hql - hqm
  have hs : l.1 = m.1 := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (sub_ne_zero.mpr (abscissa_ne hn hpl hql)))
  exact Prod.ext hs (by rw [ordinate (ib_symm hpl), ordinate (ib_symm hpm), hs])

private theorem unique_meet {p q l m : K × K} (hn : l ≠ m)
    (hpl : ib p l) (hpm : ib p m) (hql : ib q l) (hqm : ib q m) : p = q :=
  ib_unique_join hn (ib_symm hpl) (ib_symm hpm) (ib_symm hql) (ib_symm hqm)

/-! ### The affine diagonal identity -/

/-- Signed area, twice the usual triangle area in characteristic zero. -/
private def area (a b c : K × K) : K :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Evaluation of a line equation. -/
private def ev (p l : K × K) : K := p.2 + l.2 - p.1 * l.1

private theorem ib_iff_ev {p l : K × K} : ib p l ↔ ev p l = 0 := sub_eq_zero.symm

private theorem area_factor {a b l : K × K} (ha : ib a l) (hb : ib b l) (t : K × K) :
    area a b t = (b.1 - a.1) * ev t l := by
  unfold area ev
  rw [ordinate ha, ordinate hb]
  ring

private theorem ev_on {p m : K × K} (hp : ib p m) (l : K × K) :
    ev p l = p.1 * (m.1 - l.1) + (l.2 - m.2) := by
  unfold ev
  rw [ordinate hp]
  ring

/-- Interpolating a line equation at the opposite-side intersection `z`. This
identity does not require any distinctness and involves no division. -/
private theorem diagonal_eval {a b c d z l m : K × K} (ha : ib a l) (hb : ib b l)
    (hc : ib c m) (hd : ib d m) (hz : ib z l) (hz' : ib z m) (t : K × K) :
    (area a b d - area a b c) * ev z t = area a b d * ev c t - area a b c * ev d t := by
  have h : (ev d l - ev c l) * ev z t - ev d l * ev c t + ev c l * ev d t =
      ev z l * (ev d t - ev c t) := by
    rw [ev_on hd l, ev_on hc l, ev_on hz' t, ev_on hc t, ev_on hd t, ev_on hz' l]
    ring
  rw [ib_iff_ev.mp hz, zero_mul] at h
  rw [area_factor ha hb d, area_factor ha hb c]
  linear_combination (b.1 - a.1) * h

private theorem diagonal_weight_ne {a b c d z l m : K × K}
    (hab : a ≠ b) (hcd : c ≠ d) (hlm : l ≠ m)
    (ha : ib a l) (hb : ib b l) (hc : ib c m) (hd : ib d m) (hz : ib z l) (hz' : ib z m) :
    area a b d - area a b c ≠ 0 := by
  have h : area a b d - area a b c = (b.1 - a.1) * (d.1 - c.1) * (m.1 - l.1) := by
    rw [area_factor ha hb d, area_factor ha hb c, ev_on hd l, ev_on hc l]
    ring
  rw [h]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (abscissa_ne hab ha hb).symm)
    (sub_ne_zero.mpr (abscissa_ne hcd hc hd).symm))
    (sub_ne_zero.mpr (abscissa_ne hlm (ib_symm hz) (ib_symm hz')).symm)

/-! ### Fiber bounds and repeated corners -/

/-- The part of the fiber bound needed here: four distinct labels cannot all
be sent to the same value. -/
private def NoFour {n : ℕ} {V : Type*} (F : Fin n → V) : Prop :=
  ∀ i j k l : Fin n, 3 < ({i,j,k,l} : Finset (Fin n)).card →
    F i = F j → F i = F k → F i = F l → False

private theorem noFour_of_cap {n : ℕ} {V : Type*} [DecidableEq V] (F : Fin n → V)
    (cap : ∀ v, (Finset.univ.filter (F · = v)).card ≤ 3) : NoFour F := by
  intro i j k l h4 hij hik hil
  have hs : ({i,j,k,l} : Finset (Fin n)) ⊆ Finset.univ.filter (F · = F i) := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> simp_all
  exact (Nat.not_lt_of_le ((Finset.card_le_card hs).trans (cap _))) h4

private theorem NoFour.comp {n m : ℕ} {V : Type*} {F : Fin n → V} (hf : NoFour F)
    {p : Fin m → Fin n} (hp : Function.Injective p) : NoFour (F ∘ p) := by
  intro i j k l hn e₁ e₂ e₃
  apply hf (p i) (p j) (p k) (p l) _ e₁ e₂ e₃
  let e : Fin m ↪ Fin n := ⟨p, hp⟩
  have h := (Finset.card_map (s := {i,j,k,l}) e).symm ▸ hn
  simpa only [Finset.map_insert, Finset.map_singleton, e, Function.Embedding.coeFn_mk] using h

/-- The six sides, in the order `01, 02, 03, 12, 13, 23`. Each also contains
its designated opposite-side intersection. -/
private structure Sides (A : Fin 7 → K × K) (B : Fin 10 → K × K) : Prop where
  h00 : ib (A 0) (B 0)
  h10 : ib (A 1) (B 0)
  h40 : ib (A 4) (B 0)
  h01 : ib (A 0) (B 1)
  h21 : ib (A 2) (B 1)
  h51 : ib (A 5) (B 1)
  h02 : ib (A 0) (B 2)
  h32 : ib (A 3) (B 2)
  h62 : ib (A 6) (B 2)
  h13 : ib (A 1) (B 3)
  h23 : ib (A 2) (B 3)
  h63 : ib (A 6) (B 3)
  h14 : ib (A 1) (B 4)
  h34 : ib (A 3) (B 4)
  h54 : ib (A 5) (B 4)
  h25 : ib (A 2) (B 5)
  h35 : ib (A 3) (B 5)
  h45 : ib (A 4) (B 5)

private theorem sides_of_flags {A : Fin 7 → K × K} {B : Fin 10 → K × K}
    (h : ∀ i j, j.val < 6 → flag i j → ib (A i) (B j)) : Sides A B := by
  constructor <;> exact h _ _ (by decide) (by unfold flag; decide)

/-- If the first two corners coincide, then either four line labels or four
point labels coincide. This argument does not use the characteristic. -/
private theorem corners01_ne {A : Fin 7 → K × K} {B : Fin 10 → K × K}
    (s : Sides A B) (nA : NoFour A) (nB : NoFour B) : A 0 ≠ A 1 := by
  intro h
  have h03 : ib (A 0) (B 3) := h.symm ▸ s.h13
  have h04 : ib (A 0) (B 4) := h.symm ▸ s.h14
  have j13 (u : A 0 ≠ A 2) : B 1 = B 3 := ib_unique_join u s.h01 s.h21 h03 s.h23
  have j24 (u : A 0 ≠ A 3) : B 2 = B 4 := ib_unique_join u s.h02 s.h32 h04 s.h34
  by_cases h₂ : A 0 = A 2
  · have u : A 0 ≠ A 3 := nA 0 1 2 3 (by decide) h h₂
    have v : A 0 ≠ A 4 := nA 0 1 2 4 (by decide) h h₂
    have h05 : ib (A 0) (B 5) := h₂.symm ▸ s.h25
    have j25 := ib_unique_join u s.h02 s.h32 h05 s.h35
    have j05 := ib_unique_join v s.h00 s.h40 h05 s.h45
    exact nB 2 4 5 0 (by decide) (j24 u) j25 (j25.trans j05.symm)
  by_cases h₃ : A 0 = A 3
  · have v : A 0 ≠ A 4 := nA 0 1 3 4 (by decide) h h₃
    have h05 : ib (A 0) (B 5) := h₃.symm ▸ s.h35
    have j15 := ib_unique_join h₂ s.h01 s.h21 h05 s.h25
    have j05 := ib_unique_join v s.h00 s.h40 h05 s.h45
    exact nB 1 3 5 0 (by decide) (j13 h₂) j15 (j15.trans j05.symm)
  -- Both other corners differ from the repeated one. The four cross joins
  -- come in two pairs; if not all equal their common diagonal meets are `A 0`.
  have hj : B 1 ≠ B 2 := fun e ↦ nB 1 2 3 4 (by decide) e (j13 h₂) (e.trans (j24 h₃))
  have p05 := unique_meet hj s.h01 s.h02 s.h51 ((j24 h₃).symm ▸ s.h54)
  have p06 := unique_meet hj s.h01 s.h02 ((j13 h₂).symm ▸ s.h63) s.h62
  exact nA 0 1 5 6 (by decide) h p05 p06

/-- An injective relabeling preserving just the core flags; the four tail
labels need not respect the symmetry of the quadrangle. -/
private def Chart (p : Fin 7 → Fin 7) (l : Fin 10 → Fin 10) : Prop :=
  (∀ i j, p i = p j → i = j) ∧ (∀ i j, l i = l j → i = j) ∧
    ∀ i j, j.val < 6 → flag i j → flag (p i) (l j)

private theorem relabeled_ne {A : Fin 7 → K × K} {B : Fin 10 → K × K}
    (inc : ∀ i j, flag i j → ib (A i) (B j)) (nA : NoFour A) (nB : NoFour B)
    (p : Fin 7 → Fin 7) (l : Fin 10 → Fin 10) (c : Chart p l) : A (p 0) ≠ A (p 1) :=
  corners01_ne (A := A ∘ p) (B := B ∘ l)
    (sides_of_flags fun i j hj hf ↦ inc _ _ (c.2.2 i j hj hf))
    (nA.comp fun {_ _} h ↦ c.1 _ _ h) (nB.comp fun {_ _} h ↦ c.2.1 _ _ h)

/-! ### The three diagonal values and the four tail lines -/

private def weight (A : Fin 7 → K × K) (i j k : Fin 7) : K :=
  area (A 0) (A i) (A k) - area (A 0) (A i) (A j)

/-- In characteristic two the three opposite-side intersections satisfy one
linear identity for *every* affine line equation. -/
private theorem diagonal_identity [CharP K 2] {A : Fin 7 → K × K} {B : Fin 10 → K × K}
    (s : Sides A B) (t : K × K) : weight A 1 2 3 * ev (A 4) t +
      weight A 2 1 3 * ev (A 5) t + weight A 3 1 2 * ev (A 6) t = 0 := by
  unfold weight
  rw [diagonal_eval s.h00 s.h10 s.h25 s.h35 s.h40 s.h45 t,
      diagonal_eval s.h01 s.h21 s.h14 s.h34 s.h51 s.h54 t,
      diagonal_eval s.h02 s.h32 s.h13 s.h23 s.h62 s.h63 t]
  calc
    _ = 2 * area (A 0) (A 1) (A 3) * ev (A 2) t := by unfold area; ring
    _ = 0 := by rw [CharTwo.two_eq_zero, zero_mul, zero_mul]

/-- The last two coefficients cannot vanish: their two pairs of corners are
distinct, as are the corresponding opposite joins. -/
private theorem weights_ne {A : Fin 7 → K × K} {B : Fin 10 → K × K}
    (inc : ∀ i j, flag i j → ib (A i) (B j)) (nA : NoFour A) (nB : NoFour B) (s : Sides A B) :
    weight A 2 1 3 ≠ 0 ∧ weight A 3 1 2 ≠ 0 := by
  have p02 : A 0 ≠ A 2 := relabeled_ne inc nA nB
    ![0,2,1,3,5,4,6] ![1,0,2,3,5,4,6,7,8,9] (by unfold Chart flag; decide)
  have p13 : A 1 ≠ A 3 := relabeled_ne inc nA nB
    ![1,3,0,2,5,4,6] ![4,0,3,2,5,1,6,7,8,9] (by unfold Chart flag; decide)
  have p03 : A 0 ≠ A 3 := relabeled_ne inc nA nB
    ![0,3,1,2,6,4,5] ![2,0,1,4,5,3,6,7,8,9] (by unfold Chart flag; decide)
  have p12 : A 1 ≠ A 2 := relabeled_ne inc nA nB
    ![1,2,0,3,6,4,5] ![3,0,4,1,5,2,6,7,8,9] (by unfold Chart flag; decide)
  have l14 : B 1 ≠ B 4 := by
    intro e
    have j12 := ib_unique_join p03 s.h01 (e.symm ▸ s.h34) s.h02 s.h32
    have j13 := ib_unique_join p12 (e.symm ▸ s.h14) s.h21 s.h13 s.h23
    exact nB 1 2 3 4 (by decide) j12 j13 e
  have l23 : B 2 ≠ B 3 := by
    intro e
    have j21 := ib_unique_join p02 s.h02 (e.symm ▸ s.h23) s.h01 s.h21
    have j24 := ib_unique_join p13 (e.symm ▸ s.h13) s.h32 s.h14 s.h34
    exact nB 2 1 4 3 (by decide) j21 j24 e
  exact ⟨diagonal_weight_ne p02 p13 l14 s.h01 s.h21 s.h14 s.h34 s.h51 s.h54,
    diagonal_weight_ne p03 p12 l23 s.h02 s.h32 s.h13 s.h23 s.h62 s.h63⟩

/-- The three diagonal labels cannot all coincide. Otherwise the first two
corners differ from this full fiber and each determines several equal joins. -/
private theorem diagonals_not_one {A : Fin 7 → K × K} {B : Fin 10 → K × K}
    (s : Sides A B) (nA : NoFour A) (nB : NoFour B) : A 4 ≠ A 5 ∨ A 4 ≠ A 6 := by
  by_cases h : A 4 = A 5
  · right
    intro h'
    have n04 : A 0 ≠ A 4 := fun e ↦ nA 4 5 6 0 (by decide) h h' e.symm
    have n14 : A 1 ≠ A 4 := fun e ↦ nA 4 5 6 1 (by decide) h h' e.symm
    have j01 := ib_unique_join n04 s.h00 s.h40 s.h01 (h.symm ▸ s.h51)
    have j02 := ib_unique_join n04 s.h00 s.h40 s.h02 (h'.symm ▸ s.h62)
    have j03 := ib_unique_join n14 s.h10 s.h40 s.h13 (h'.symm ▸ s.h63)
    exact nB 0 1 2 3 (by decide) j01 j02 j03
  · exact Or.inl h

open scoped Classical in
/-- Over a field of characteristic two there is no affine point/pole
realization of the 26 flags with both label fibers bounded by three. -/
theorem no_affine_triple_projection [CharP K 2] (A : Fin 7 → K × K) (B : Fin 10 → K × K)
    (inc : ∀ i j, flag i j → ib (A i) (B j))
    (capA : ∀ v, (Finset.univ.filter (A · = v)).card ≤ 3)
    (capB : ∀ v, (Finset.univ.filter (B · = v)).card ≤ 3) : False := by
  classical
  have nA := noFour_of_cap A capA
  have nB := noFour_of_cap B capB
  have s : Sides A B := sides_of_flags fun i j _ hf ↦ inc i j hf
  obtain ⟨w₅, w₆⟩ := weights_ne inc nA nB s
  have through45 {t : K × K} (h4 : ib (A 4) t) (h5 : ib (A 5) t) : ib (A 6) t := by
    have e := diagonal_identity s t
    simp only [ib_iff_ev.mp h4, ib_iff_ev.mp h5, mul_zero, zero_add] at e
    exact ib_iff_ev.mpr ((mul_eq_zero.mp e).resolve_left w₆)
  have through46 {t : K × K} (h4 : ib (A 4) t) (h6 : ib (A 6) t) : ib (A 5) t := by
    have e := diagonal_identity s t
    simp only [ib_iff_ev.mp h4, ib_iff_ev.mp h6, mul_zero, zero_add, add_zero] at e
    exact ib_iff_ev.mpr ((mul_eq_zero.mp e).resolve_left w₅)
  have hf : ∀ j : Fin 10, 6 ≤ j.val → flag 4 j ∧ (flag 5 j ∨ flag 6 j) := by
    unfold flag
    decide
  have full (j : Fin 10) (hj : 6 ≤ j.val) :
      ib (A 4) (B j) ∧ ib (A 5) (B j) ∧ ib (A 6) (B j) := by
    obtain ⟨f4, f5 | f6⟩ := hf j hj
    · exact ⟨inc 4 j f4, inc 5 j f5, through45 (inc 4 j f4) (inc 5 j f5)⟩
    · exact ⟨inc 4 j f4, through46 (inc 4 j f4) (inc 6 j f6), inc 6 j f6⟩
  have equal (j : Fin 10) (hj : 6 ≤ j.val) : B 6 = B j := by
    obtain ⟨a,b,c⟩ := full 6 (by decide)
    obtain ⟨a',b',c'⟩ := full j hj
    rcases diagonals_not_one s nA nB with h | h
    · exact ib_unique_join h a b a' b'
    · exact ib_unique_join h a c a' c'
  exact nB 6 7 8 9 (by decide) (equal 7 (by decide)) (equal 8 (by decide)) (equal 9 (by decide))

end Wire713
