import Mathlib

/-!
# Borel triple rows for a clipped four-slot event roster

The data are raw names, slopes, event times, and incidence reads. A test uses
only its three slots, **not** the fourth. The coefficients are added over slots
before pairing with a label array, so even repeated slots cause no double-counting
error. No enumeration of the ambient label or event space is used in the algebra.
-/

namespace Erdos101.EventRows25

noncomputable section

variable {I E : Type*}

abbrev Row (I : Type*) := I → ℝ × ℝ
abbrev Test (E : Type*) := E × Fin 4 × Fin 4 × Fin 4

/-- A signed scalar contribution to label `i` from the single label `a`. -/
def delta (a i : I) (c : ℝ) : ℝ := open Classical in if a = i then c else 0

/-- Cofactors in cyclic order. Distinctness of labels is *not* used to define a row. -/
def coeff (m : I → ℝ) (labels : Fin 4 → I) (k l j : Fin 4) (i : I) : ℝ :=
  delta (labels k) i (m (labels l) - m (labels j)) +
  delta (labels l) i (m (labels j) - m (labels k)) +
  delta (labels j) i (m (labels k) - m (labels l))

/-- Exactly the three tested labels must be retained. -/
def Selected (W : Finset I) (edge : E → Fin 4 → I) (active : E → Prop)
    (e : E) (k l j : Fin 4) : Prop :=
  active e ∧ edge e k ∈ W ∧ edge e l ∈ W ∧ edge e j ∈ W

section Deterministic

variable (W : Finset I) (m : I → ℝ) (time : E → ℝ) (edge : E → Fin 4 → I)
  (active : E → Prop) (R : ℝ)

/-- Actual coefficient pair: the gated cofactor times `(time e / R, 1)`. -/
def eventRow : Test E → Row I
  | (e, k, l, j), i => open Classical in
    if Selected W edge active e k l j then
      (coeff m (edge e) k l j i * (time e / R), coeff m (edge e) k l j i)
    else 0

/-- Finite pairing; `I` need not be finite and `z` need not vanish outside `W`. -/
def rowSum (z r : Row I) : ℝ := ∑ i ∈ W, ((z i).1 * (r i).1 + (z i).2 * (r i).2)

def RowsZero (z : Row I) : Prop := ∀ t, rowSum W z (eventRow W m time edge active R t) = 0

/-- The raw, clipped, scaled affine evaluation equation, only at active events. -/
def AffineOn (z : Row I) : Prop := ∀ e, active e → ∃ a b : ℝ, ∀ j, edge e j ∈ W →
  time e / R * (z (edge e j)).1 + (z (edge e j)).2 = a + b * m (edge e j)

/-- Determinant of the three rows `(1,y,x)`, with the same sign convention as `coeff`. -/
def cyclic {J : Type*} (x y : J → ℝ) (k l j : J) : ℝ :=
  y k * (x l - x j) + y l * (x j - x k) + y j * (x k - x l)

private theorem sum_delta (y : I → ℝ) {a : I} (ha : a ∈ W) (c : ℝ) :
    (∑ i ∈ W, y i * delta a i c) = y a * c := by
  classical simp [delta, mul_ite, ha]

/-- Collapsing the finite pairing gives precisely the three-slot determinant.
This is an identity for any labels (including coincidences), arrays and real widths. -/
theorem rowSum_eventRow (z : Row I) (e : E) (k l j : Fin 4) :
    rowSum W z (eventRow W m time edge active R (e, k, l, j)) = open Classical in
      if Selected W edge active e k l j then
        cyclic (fun q => m (edge e q))
          (fun q => time e / R * (z (edge e q)).1 + (z (edge e q)).2) k l j
      else 0 := by
  classical
  by_cases h : Selected W edge active e k l j
  · let y (i : I) := time e / R * (z i).1 + (z i).2
    rw [if_pos h]
    calc
      _ = ∑ i ∈ W, y i * coeff m (edge e) k l j i :=
        Finset.sum_congr rfl fun i _ => by simp only [eventRow, if_pos h, y]; ring
      _ = _ := by
        simp only [coeff, mul_add, Finset.sum_add_distrib, sum_delta W y h.2.1,
          sum_delta W y h.2.2.1, sum_delta W y h.2.2.2, cyclic, y]
  · simp [rowSum, eventRow, h]

/-- A row has no support outside the very same retained name roster. -/
theorem eventRow_notMem (t : Test E) {i : I} (hi : i ∉ W) :
    eventRow W m time edge active R t i = 0 := by
  classical
  obtain ⟨e, k, l, j⟩ := t
  by_cases h : Selected W edge active e k l j
  · have hne {q : Fin 4} (hq : edge e q ∈ W) : edge e q ≠ i := fun he => hi (he ▸ hq)
    simp [eventRow, h, coeff, delta, hne h.2.1, hne h.2.2.1, hne h.2.2.2]
  · simp [eventRow, h]

/-- Affine evaluation kills all rows, with no distinctness or rank hypothesis. -/
theorem rowsZero_of_affine (z : Row I) (hf : AffineOn W m time edge active R z) :
    RowsZero W m time edge active R z := by
  classical
  rintro ⟨e, k, l, j⟩
  rw [rowSum_eventRow]
  by_cases h : Selected W edge active e k l j
  · obtain ⟨a, b, hab⟩ := hf e h.1
    rw [if_pos h]
    simp only [cyclic, hab k h.2.1, hab l h.2.2.1, hab j h.2.2.2]; ring
  · rw [if_neg h]

/-- Two retained anchors determine the affine function. With one anchor a constant
suffices, and with none there are no interpolation conditions. -/
private theorem affine_of_triples {J : Type*} (P : J → Prop) (x y : J → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ k, P k → ∀ l, P l → ∀ j, P j → cyclic x y k l j = 0) :
    ∃ a b : ℝ, ∀ j, P j → y j = a + b * x j := by
  classical
  by_cases h₁ : ∃ k, P k
  · obtain ⟨k, hk⟩ := h₁
    by_cases h₂ : ∃ l, P l ∧ l ≠ k
    · obtain ⟨l, hl, hlk⟩ := h₂
      have hd : x l - x k ≠ 0 := sub_ne_zero.mpr (hx.ne hlk)
      let b := (y l - y k) / (x l - x k)
      refine ⟨y k - b * x k, b, ?_⟩
      intro j hj
      have h := ht k hk l hl j hj
      unfold cyclic at h
      dsimp [b]; field_simp [hd]; linear_combination -h
    · refine ⟨y k, 0, ?_⟩
      intro j hj
      have he : j = k := by by_contra hn; exact h₂ ⟨j, hj, hn⟩
      simp [he]
  · exact ⟨0, 0, fun j hj => (h₁ ⟨j, hj⟩).elim⟩

/-- Main deterministic criterion. Slopes are distinct **only at active events**.
There is no lower bound on the number of retained slots and no assumption on `R`. -/
theorem rowsZero_iff_affine (z : Row I)
    (hd : ∀ e, active e → Function.Injective (fun q => m (edge e q))) :
    RowsZero W m time edge active R z ↔ AffineOn W m time edge active R z := by
  classical
  refine ⟨?_, rowsZero_of_affine W m time edge active R z⟩
  intro h e he
  apply affine_of_triples (fun q => edge e q ∈ W) _ _ (hd e he)
  intro k hk l hl j hj
  have hgood : Selected W edge active e k l j := ⟨he, hk, hl, hj⟩
  simpa only [rowSum_eventRow, if_pos hgood] using h (e, k, l, j)

end Deterministic

/-- Optional physical clipping: the finite input can already have arbitrary exclusions.
Offsets `b` are used here, not in the incidence cofactor of an already specified `W`. -/
def clip (S : Finset I) (b : I → ℝ) (R : ℝ) : Finset I := S.filter fun i => |b i| ≤ R

@[simp] theorem mem_clip {S : Finset I} {b : I → ℝ} {R : ℝ} {i : I} :
    i ∈ clip S b R ↔ i ∈ S ∧ |b i| ≤ R := Finset.mem_filter

section Reads

variable {Ω : Type*} (W : Ω → Finset I) (m : Ω → I → ℝ) (time : Ω → E → ℝ)
  (edge : Ω → E → Fin 4 → I) (active : Ω → E → Prop) (R : Ω → ℝ)

/-- Fixed test menu for a sample-dependent family, in test/sample/label order. -/
def rowRead (t : Test E) (ω : Ω) : I → ℝ × ℝ :=
  eventRow (W ω) (m ω) (time ω) (edge ω) (active ω) (R ω) t

/-- Literal finite sum against the sample coefficients, for an *arbitrary* candidate
array. No measurability of `z`, dependency on a tangent, or support restriction. -/
theorem rowRead_iff_affine (z : I → ℝ × ℝ) (ω : Ω)
    (hd : ∀ e, active ω e → Function.Injective (fun q => m ω (edge ω e q))) :
    (∀ t : Test E, (∑ i ∈ W ω, ((z i).1 * (rowRead W m time edge active R t ω i).1 +
      (z i).2 * (rowRead W m time edge active R t ω i).2)) = 0) ↔
    ∀ e, active ω e → ∃ a b : ℝ, ∀ j, edge ω e j ∈ W ω →
      time ω e / R ω * (z (edge ω e j)).1 + (z (edge ω e j)).2 = a + b * m ω (edge ω e j) :=
  rowsZero_iff_affine (W ω) (m ω) (time ω) (edge ω) (active ω) (R ω) z hd

end Reads

section Borel

variable {Ω : Type*} [MeasurableSpace Ω] {W : Ω → Finset I} {m b : Ω → I → ℝ}
  {time : Ω → E → ℝ} {edge : Ω → E → Fin 4 → I} {active : Ω → E → Prop} {R : Ω → ℝ}

/-- Membership reads suffice even for the physical offset filter; no topology on names. -/
theorem measurable_clip (hW : Measurable W) (hb : ∀ i, Measurable fun ω => b ω i)
    (hR : Measurable R) : Measurable fun ω => clip (W ω) (b ω) (R ω) := by
  apply measurable_finset_iff.2
  intro i; simp only [mem_clip]
  exact (measurable_finset_iff.1 hW i).and (measurableSet_setOfPred.1 (measurableSet_le (hb i).abs hR))

/-- Countable lookup uses only singleton fibers of the readout; no measurable space
on its name type is needed if those fibers are given directly. -/
private theorem measurable_lookup [Countable I] {B : Type*} [MeasurableSpace B]
    {f : Ω → I → B} {n : Ω → I} (hf : ∀ i, Measurable fun ω => f ω i)
    (hn : ∀ i, MeasurableSet {ω | n ω = i}) : Measurable fun ω => f ω (n ω) := by
  intro s hs
  have H : (fun ω => f ω (n ω)) ⁻¹' s = ⋃ i, {ω | n ω = i} ∩ (fun ω => f ω i) ⁻¹' s := by
    ext ω; simp
  rw [H]; exact MeasurableSet.iUnion fun i => (hn i).inter (hf i hs)

/-- Measurability of the *constructed* row from raw coordinate reads. A name
returned by `edge` is allowed to vary with the sample, including inside `m` and `W`. -/
theorem measurable_rowRead_of_fibers [Countable I] (hW : Measurable W)
    (hm : ∀ i, Measurable fun ω => m ω i) (ht : ∀ e, Measurable fun ω => time ω e)
    (he : ∀ e q i, MeasurableSet {ω | edge ω e q = i}) (ha : ∀ e, MeasurableSet {ω | active ω e})
    (hR : Measurable R) (t : Test E) (i : I) :
    Measurable fun ω => rowRead W m time edge active R t ω i := by
  classical
  obtain ⟨e, k, l, j⟩ := t
  have hslope (q : Fin 4) : Measurable fun ω => m ω (edge ω e q) := measurable_lookup hm (he e q)
  have hmem (q : Fin 4) : MeasurableSet {ω | edge ω e q ∈ W ω} :=
    (measurable_lookup (f := fun ω a => a ∈ W ω) (measurable_finset_iff.1 hW) (he e q)).setOf
  have hδ (s u v : Fin 4) : Measurable fun ω =>
      delta (edge ω e s) i (m ω (edge ω e u) - m ω (edge ω e v)) :=
    Measurable.ite (he e s i) ((hslope u).sub (hslope v)) measurable_const
  have hc : Measurable fun ω => coeff (m ω) (edge ω e) k l j i :=
    ((hδ k l j).add (hδ l j k)).add (hδ j k l)
  have hgate : MeasurableSet {ω | Selected (W ω) (edge ω) (active ω) e k l j} :=
    (ha e).inter ((hmem k).inter ((hmem l).inter (hmem j)))
  exact Measurable.ite hgate ((hc.mul ((ht e).div hR)).prodMk hc) measurable_const

/-- Standard measurable name spaces (in particular `I = ℕ`): use ordinary
measurability of each name read. There is no finiteness assumption on `I`, `E` or `Ω`. -/
theorem measurable_rowRead [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (hW : Measurable W) (hm : ∀ i, Measurable fun ω => m ω i) (ht : ∀ e, Measurable fun ω => time ω e)
    (he : ∀ e q, Measurable fun ω => edge ω e q) (ha : ∀ e, MeasurableSet {ω | active ω e})
    (hR : Measurable R) (t : Test E) (i : I) :
    Measurable fun ω => rowRead W m time edge active R t ω i :=
  measurable_rowRead_of_fibers hW hm ht (fun e q i => ((he e q).eq_const i).setOf) ha hR t i

/-- The whole row family is a measurable map into the product coordinate space. -/
theorem measurable_rowFamily [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (hW : Measurable W) (hm : ∀ i, Measurable fun ω => m ω i) (ht : ∀ e, Measurable fun ω => time ω e)
    (he : ∀ e q, Measurable fun ω => edge ω e q) (ha : ∀ e, MeasurableSet {ω | active ω e})
    (hR : Measurable R) : Measurable fun ω t => rowRead W m time edge active R t ω :=
  measurable_pi_iff.2 fun t => measurable_pi_iff.2 (measurable_rowRead hW hm ht he ha hR t)

/-- Finite sums against random rows on the actual random finite set. -/
private theorem measurable_sum [Countable I] {z r : Ω → Row I} (hW : Measurable W)
    (hz : ∀ i, Measurable fun ω => z ω i) (hr : ∀ i, Measurable fun ω => r ω i) :
    Measurable fun ω => rowSum (W ω) (z ω) (r ω) := by
  apply measurable_lookup (f := fun ω S => rowSum S (z ω) (r ω)) _ (fun S => (hW.eq_const S).setOf)
  intro S
  exact S.measurable_fun_sum fun i _ => ((hz i).fst.mul (hr i).fst).add ((hz i).snd.mul (hr i).snd)

/-- Joint Borel relation on the sample and the candidate array, despite the affine
condition's existential quantification over *real* parameters for every active event. -/
theorem measurableSet_affineOn [Countable E] [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (hW : Measurable W) (hm : ∀ i, Measurable fun ω => m ω i) (ht : ∀ e, Measurable fun ω => time ω e)
    (he : ∀ e q, Measurable fun ω => edge ω e q) (ha : ∀ e, MeasurableSet {ω | active ω e})
    (hR : Measurable R) (hd : ∀ ω e, active ω e → Function.Injective (fun q => m ω (edge ω e q))) :
    MeasurableSet {p : Ω × Row I | AffineOn (W p.1) (m p.1) (time p.1) (edge p.1) (active p.1) (R p.1) p.2} := by
  have H : MeasurableSet {p : Ω × Row I | ∀ t, rowSum (W p.1) p.2 (rowRead W m time edge active R t p.1) = 0} := by
    refine (Measurable.forall fun t => ?_).setOf
    exact (measurable_sum (hW.comp measurable_fst) (fun i => (measurable_pi_apply i).comp measurable_snd)
      (fun i => (measurable_rowRead hW hm ht he ha hR t i).comp measurable_fst)).eq_const 0
  convert H using 1
  ext ⟨ω, z⟩; exact (rowRead_iff_affine W m time edge active R z ω (hd ω)).symm

end Borel

end

end Erdos101.EventRows25
