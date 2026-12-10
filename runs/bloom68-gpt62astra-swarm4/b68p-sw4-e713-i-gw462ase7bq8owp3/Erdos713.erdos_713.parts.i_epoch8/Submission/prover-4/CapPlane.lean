import Submission.CapTemplate

/-! # The characteristic-two lower construction for the cap template

The loop-deleted affine polarity graph has `q²` sites. We use the full affine
incidence equation for geometry, including on the diagonal: a projected point
and a projected line need not be different as sites.

Main results: `affine_no_typed_N`, `affine_no_square`, `peak_extremal_lower`
and `eventually_peak_lower_of_free`. The last two keep the combinatorial cap
projection external to this module.
-/

namespace Cap713

open Function SimpleGraph Finset

/-- The site `l` represents the (nonvertical) line of equation
`y = l.1 * x - l.2`. -/
def affineInc {F : Type*} [Field F] (p l : F × F) : Prop :=
  p.2 + l.2 = p.1 * l.1

private theorem affineInc_symm {F : Type*} [Field F] {p l : F × F}
    (h : affineInc p l) : affineInc l p := by
  simpa only [affineInc, add_comm l.2, mul_comm l.1] using h

/-- The ordinary graph: delete loops from the symmetric point--line incidence. -/
def affineGraph (F : Type*) [Field F] : SimpleGraph (F × F) where
  Adj x y := x ≠ y ∧ affineInc x y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, affineInc_symm h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance {F : Type*} [Field F] [DecidableEq F] : DecidableRel (affineGraph F).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ x.2 + y.2 = x.1 * y.1))

section Geometry

variable {F : Type*} [Field F]

/-- Different points of one nonvertical line have different first coordinates. -/
private theorem fst_ne_of_flags {a b l : F × F} (hab : a ≠ b)
    (ha : affineInc a l) (hb : affineInc b l) : a.1 ≠ b.1 := by
  intro he
  apply hab
  exact Prod.ext he (add_right_cancel (ha.trans ((congrArg (· * l.1) he).trans hb.symm)))

private theorem unique_join {x y a b : F × F} (hxy : x ≠ y)
    (hxa : affineInc x a) (hya : affineInc y a) (hxb : affineInc x b) (hyb : affineInc y b) :
    a = b := by
  have hn := sub_ne_zero.mpr (fst_ne_of_flags hxy hxa hya)
  dsimp only [affineInc] at hxa hya hxb hyb
  have hprod : (x.1 - y.1) * (a.1 - b.1) = 0 := by
    linear_combination -hxa + hya + hxb - hyb
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hn)
  exact Prod.ext he (add_left_cancel (hxa.trans ((congrArg (x.1 * ·) he).trans hxb.symm)))

/-- The exact common-neighbor uniqueness signature used by cap projection. -/
theorem affine_no_square (F : Type*) [Field F] :
    ∀ x y, x ≠ y → ∀ a b, (affineGraph F).Adj x a → (affineGraph F).Adj y a →
      (affineGraph F).Adj x b → (affineGraph F).Adj y b → a = b :=
  fun _ _ hxy _ _ hxa hya hxb hyb ↦ unique_join hxy hxa.2 hya.2 hxb.2 hyb.2

/-- Shear/translate the test line `l` to height zero. -/
private def shear (l a : F × F) : F × F := (a.1, a.2 + l.2 - a.1 * l.1)

/-- The homogeneous height of the point of intersection of `ab` and `cd`:
its vanishing tests whether that diagonal point is on the horizontal axis.
No division is used. -/
private def diagHeight (a b c d : F × F) : F :=
  (a.2 - b.2) * (d.1 * c.2 - c.1 * d.2) - (c.2 - d.2) * (b.1 * a.2 - a.1 * b.2)

/-- The three diagonal heights of a complete quadrangle sum to zero in
characteristic two. Before reducing modulo 2 the sum is twice a polynomial. -/
private theorem diagHeight_sum [CharP F 2] (a b c d : F × F) :
    diagHeight a b c d + diagHeight a c b d + diagHeight a d b c = 0 := calc
  _ = 2 * c.2 * (a.2 * (d.1 - b.1) + b.2 * (a.1 - d.1) + d.2 * (b.1 - a.1)) := by
    unfold diagHeight
    ring
  _ = 0 := by rw [CharTwo.two_eq_zero]; simp

private theorem point_eq {a l : F × F} (h : affineInc a l) : a.2 = a.1 * l.1 - l.2 :=
  eq_sub_iff_add_eq.mpr h

private theorem intercept_eq {a l : F × F} (h : affineInc a l) : l.2 = a.1 * l.1 - a.2 := by
  rw [eq_sub_iff_add_eq, add_comm]
  exact h

/-- If `e` is the intersection of `ab` and `cd`, the determinant test equals
its ordinary height times the three denominators of joins/meets. -/
private theorem diagHeight_flags (l : F × F) {a b c d u v e : F × F}
    (ha : affineInc a u) (hb : affineInc b u) (hc : affineInc c v) (hd : affineInc d v)
    (hu : affineInc e u) (hv : affineInc e v) :
    diagHeight (shear l a) (shear l b) (shear l c) (shear l d) =
      (a.1 - b.1) * (c.1 - d.1) * (v.1 - u.1) * (shear l e).2 := by
  dsimp only [diagHeight, shear]
  rw [point_eq ha, point_eq hb, point_eq hc, point_eq hd, intercept_eq hu, intercept_eq hv]
  ring

/-- No separately injective points and lines realize the nine blocks, even if
we allow *all* flags of the polarity, including absolute points' self-flags. -/
theorem affineInc_no_typed_N (F : Type*) [Field F] [CharP F 2] :
    ¬ ∃ (p : Fin 7 ↪ F × F) (l : Fin 9 ↪ F × F), ∀ i j, i ∈ block j → affineInc (p i) (l j) := by
  rintro ⟨p, l, h⟩
  -- Use `EF` (block 6) as height zero. Its incidence with `E,F` makes
  -- the first two terms in the diagonal identity vanish.
  have hE : (shear (l 6) (p 4)).2 = 0 := sub_eq_zero.mpr (h 4 6 (by decide))
  have hF : (shear (l 6) (p 5)).2 = 0 := sub_eq_zero.mpr (h 5 6 (by decide))
  have dE := diagHeight_flags (l 6) (h 0 0 (by decide)) (h 1 0 (by decide))
    (h 2 1 (by decide)) (h 3 1 (by decide)) (h 4 0 (by decide)) (h 4 1 (by decide))
  have dF := diagHeight_flags (l 6) (h 0 2 (by decide)) (h 2 2 (by decide))
    (h 1 3 (by decide)) (h 3 3 (by decide)) (h 5 2 (by decide)) (h 5 3 (by decide))
  have dG := diagHeight_flags (l 6) (h 0 4 (by decide)) (h 3 4 (by decide))
    (h 1 5 (by decide)) (h 2 5 (by decide)) (h 6 4 (by decide)) (h 6 5 (by decide))
  have hs := diagHeight_sum (shear (l 6) (p 0)) (shear (l 6) (p 1))
    (shear (l 6) (p 2)) (shear (l 6) (p 3))
  rw [dE, dF, dG, hE, hF] at hs
  simp only [mul_zero, zero_add] at hs
  -- For the last diagonal the three scale factors are nonzero: the endpoints
  -- are different, and the two different side lines meet at `G`.
  have hAD := fst_ne_of_flags (p.injective.ne (by decide : (0 : Fin 7) ≠ 3))
    (h 0 4 (by decide)) (h 3 4 (by decide))
  have hBC := fst_ne_of_flags (p.injective.ne (by decide : (1 : Fin 7) ≠ 2))
    (h 1 5 (by decide)) (h 2 5 (by decide))
  have h54 := fst_ne_of_flags (l.injective.ne (by decide : (5 : Fin 9) ≠ 4))
    (affineInc_symm (h 6 5 (by decide))) (affineInc_symm (h 6 4 (by decide)))
  have hn := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hAD) (sub_ne_zero.mpr hBC))
    (sub_ne_zero.mpr h54)
  have hG : affineInc (p 6) (l 6) := sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left hn)
  -- Thus `EF` and `FG` share both `F` and `G`, contradicting line injectivity.
  exact (l.injective.ne (by decide : (6 : Fin 9) ≠ 7))
    (unique_join (p.injective.ne (by decide : (5 : Fin 7) ≠ 6))
      (h 5 6 (by decide)) hG (h 5 7 (by decide)) (h 6 7 (by decide)))

/-- Raw `TypedNFree` signature, independent of the cap-projection module. -/
theorem affine_no_typed_N (F : Type*) [Field F] [CharP F 2] :
    ¬ ∃ (p : Fin 7 ↪ F × F) (l : Fin 9 ↪ F × F),
      ∀ i j, i ∈ block j → (affineGraph F).Adj (p i) (l j) := by
  rintro ⟨p, l, h⟩
  exact affineInc_no_typed_N F ⟨p, l, fun i j hij ↦ (h i j hij).2⟩

/-- In particular an ordinary copy (injective even across sorts) is excluded. -/
theorem affine_N_free (F : Type*) [Field F] [CharP F 2] : N.Free (affineGraph F) := by
  rintro ⟨f⟩
  exact affine_no_typed_N F ⟨Embedding.inl.trans f.toEmbedding, Embedding.inr.trans f.toEmbedding,
    fun i j hij ↦ f.toHom.map_adj (show N.Adj (.inl i) (.inr j) from hij)⟩

end Geometry

/-- In ordinary graph terminology the base is `C₄`-free. -/
theorem affine_C4_free (F : Type*) [Field F] : (cycleGraph 4).Free (affineGraph F) := by
  rintro ⟨f⟩
  exact f.injective.ne (by decide : (1 : Fin 4) ≠ 3)
    (affine_no_square F _ _ (f.injective.ne (by decide : (0 : Fin 4) ≠ 2)) _ _
      (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1))
      (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 1))
      (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 3))
      (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3)))

section Counting

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

theorem affine_commonNeighbors_card_le_one {x y : F × F} (hne : x ≠ y) :
    Fintype.card ((affineGraph F).commonNeighbors x y) ≤ 1 := by
  apply Fintype.card_le_one_iff.mpr
  intro a b
  exact Subtype.ext (affine_no_square F x y hne a b a.2.1 a.2.2 b.2.1 b.2.2)

/-- Every first coordinate specifies a unique incident site, and at most
one of the resulting `q` sites is lost by deleting the loop. -/
theorem affine_degree_lower (x : F × F) : Fintype.card F - 1 ≤ (affineGraph F).degree x := by
  let f (u : F) : F × F := (u, x.1 * u - x.2)
  have inj : Injective f := fun _ _ h ↦ congrArg Prod.fst h
  have h : (univ : Finset F).card ≤ (insert x ((affineGraph F).neighborFinset x)).card := by
    apply card_le_card_of_injOn f ?_ inj.injOn
    intro u _
    by_cases he : x = f u
    · rw [← he]
      exact mem_insert_self _ _
    · apply mem_insert_of_mem <| ((affineGraph F).mem_neighborFinset _ _).mpr ⟨he, ?_⟩
      dsimp [affineInc, f]
      ring
  rw [card_univ] at h
  exact Nat.sub_le_iff_le_add.mpr (h.trans (card_insert_le _ _))

/-- Doubled edge bound (no rounding). -/
theorem affine_edge_bound : Fintype.card F ^ 2 * (Fintype.card F - 1) ≤
    2 * (affineGraph F).edgeFinset.card := by
  rw [← (affineGraph F).sum_degrees_eq_twice_card_edges]
  calc
    _ = ∑ _ : F × F, (Fintype.card F - 1) := by simp [pow_two]
    _ ≤ _ := sum_le_sum fun x _ ↦ affine_degree_lower F x

/-- The same lower bound in natural-number division form. -/
theorem affine_edge_lower : Fintype.card F ^ 2 * (Fintype.card F - 1) / 2 ≤
    (affineGraph F).edgeFinset.card := Nat.div_le_of_le_mul (affine_edge_bound F)

end Counting

instance blowDecidableAdj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (blow G).Adj := fun x y ↦ inferInstanceAs (Decidable (G.Adj x.1 y.1))

/-- A neighbor in the base contributes every slot of its fiber. -/
theorem blow_degree_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V × Fin t) : (blow G).degree x = G.degree x.1 * t := by
  have hn : (blow G).neighborFinset x = G.neighborFinset x.1 ×ˢ (univ : Finset (Fin t)) := by
    ext y
    simp only [mem_neighborFinset, mem_product, mem_univ, and_true]
    rfl
  rw [← card_neighborFinset_eq_degree, hn, card_product, card_univ, Fintype.card_fin,
    card_neighborFinset_eq_degree]

/-- Each base edge contributes exactly `t²` ordinary edges in the independent blowup. -/
theorem blow_edge_count {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (blow G).edgeFinset.card = G.edgeFinset.card * t ^ 2 := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [← (blow G).sum_degrees_eq_twice_card_edges, ← mul_assoc,
    ← G.sum_degrees_eq_twice_card_edges, Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro v _
  simp_rw [blow_degree_eq]
  change (∑ _ : Fin t, G.degree v * t) = G.degree v * t ^ 2
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, pow_two, Nat.mul_left_comm]

/-- The exact order of the blown-up affine graph. -/
theorem affine_blow_order (F : Type*) [Fintype F] :
    Fintype.card ((F × F) × Fin t) = t * Fintype.card F ^ 2 := by
  simp [pow_two, mul_comm]

/-- Doubled edge lower bound in the blown-up affine graph. -/
theorem affine_blow_edge_bound (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    t ^ 2 * Fintype.card F ^ 2 * (Fintype.card F - 1) ≤
      2 * (blow (affineGraph F)).edgeFinset.card := by
  rw [blow_edge_count]
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
    Nat.mul_le_mul_left (t ^ 2) (affine_edge_bound F)

/-- Positive extension degrees: this field has exactly `2^(k+1)` elements. -/
abbrev PeakField (k : ℕ) := GaloisField 2 (k + 1)

abbrev PeakVertex (k : ℕ) := (PeakField k × PeakField k) × Fin t

noncomputable abbrev peakGraph (k : ℕ) : SimpleGraph (PeakVertex k) := blow (affineGraph (PeakField k))

theorem peakField_order (k : ℕ) : Nat.card (PeakField k) = 2 ^ (k + 1) :=
  GaloisField.card 2 (k + 1) (Nat.succ_ne_zero k)

theorem peakField_char (k : ℕ) : ringChar (PeakField k) = 2 := ringChar.eq _ 2

private theorem square_peak_order (k : ℕ) : (2 ^ (k + 1) : ℕ) ^ 2 = 4 ^ (k + 1) :=
  pow_right_comm 2 (k + 1) 2

theorem peak_vertex_count (k : ℕ) : Nat.card (PeakVertex k) = t * 4 ^ (k + 1) := by
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, peakField_order, ← sq, square_peak_order,
    Nat.mul_comm]

/-- `Nat.card` makes the peak edge bound independent of any implementation of
finite enumeration of the splitting field. -/
theorem peak_edge_bound (k : ℕ) : t ^ 2 * 4 ^ (k + 1) * (2 ^ (k + 1) - 1) ≤
    2 * Nat.card (peakGraph k).edgeSet := by
  classical
  let : Fintype (PeakField k) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, card_edgeSet]
  have h := affine_blow_edge_bound (PeakField k)
  rwa [← Nat.card_eq_fintype_card (α := PeakField k), peakField_order, square_peak_order] at h

/-- The finite subsequence bound, conditional just on freeness of the displayed witness. -/
theorem peak_extremal_lower_of_free (k : ℕ) (hf : H.Free (peakGraph k)) :
    t ^ 2 * 4 ^ (k + 1) * (2 ^ (k + 1) - 1) ≤ 2 * extremalNumber (t * 4 ^ (k + 1)) H := by
  classical
  let : Fintype (PeakField k) := Fintype.ofFinite _
  have hv := peak_vertex_count k
  rw [Nat.card_eq_fintype_card] at hv
  have h := peak_edge_bound k
  rw [Nat.card_eq_fintype_card, card_edgeSet] at h
  rw [← hv]
  exact h.trans (Nat.mul_le_mul_left 2 (card_edgeFinset_le_extremalNumber hf))

/-- Cap projection's interface, spelled out so this file only needs `CapTemplate`. -/
abbrev LinearBlowRejection : Prop := ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    (¬ ∃ (p : Fin 7 ↪ V) (l : Fin 9 ↪ V), ∀ i j, i ∈ block j → G.Adj (p i) (l j)) →
    (∀ x y, x ≠ y → ∀ a b, G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) →
    H.Free (blow G)

/-- Plug in e.g. `@Cap713.template_free_of_linear` from `CapProjection`. -/
theorem peak_free_of_rejection (reject : LinearBlowRejection) (k : ℕ) : H.Free (peakGraph k) := by
  let : Fintype (PeakField k) := Fintype.ofFinite _
  exact reject _ (affine_no_typed_N _) (affine_no_square _)

/-- The finite subsequence lower bound, directly from abstract rejection. -/
theorem peak_extremal_lower (reject : LinearBlowRejection) (k : ℕ) :
    t ^ 2 * 4 ^ (k + 1) * (2 ^ (k + 1) - 1) ≤ 2 * extremalNumber (t * 4 ^ (k + 1)) H :=
  peak_extremal_lower_of_free k (peak_free_of_rejection reject k)

section Normalization

open Filter

private theorem normalize_peak_bound {T q E : ℝ} (hT : 0 < T) (hq : 0 < q)
    (h : T ^ 2 * q ^ 2 * (q - 1) ≤ 2 * E) :
    Real.sqrt T / 2 * (1 - 1 / q) ≤ E / (T * q ^ 2) ^ (3 / 2 : ℝ) := by
  have hn : 0 < T * q ^ 2 := by positivity
  have hpow : (T * q ^ 2) ^ (3 / 2 : ℝ) = T * q ^ 2 * (Real.sqrt T * q) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn, Real.rpow_one,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul hT.le, Real.sqrt_sq hq.le]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hn _)).mpr
  rw [hpow]
  calc
    _ = (Real.sqrt T) ^ 2 * T * q ^ 2 * (q - 1) / 2 := by field_simp
    _ = T ^ 2 * q ^ 2 * (q - 1) / 2 := by rw [Real.sq_sqrt hT.le, sq T]
    _ ≤ E := by linarith only [h]

/-- The `n^(3/2)`-normalized lower bound retains its finite field-order error. -/
theorem peak_normalized_lower_of_free (k : ℕ) (hf : H.Free (peakGraph k)) :
    Real.sqrt t / 2 * (1 - 1 / (2 : ℝ) ^ (k + 1)) ≤
      (extremalNumber (t * 4 ^ (k + 1)) H : ℝ) / ((t * 4 ^ (k + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
  have hq : 1 ≤ (2 : ℕ) ^ (k + 1) := pow_pos (by decide : 0 < (2 : ℕ)) _
  have hs : ((2 : ℝ) ^ (k + 1)) ^ 2 = 4 ^ (k + 1) := by
    rw [pow_right_comm (2 : ℝ) (k + 1) 2]
    norm_num
  have h := Nat.cast_le (α := ℝ) |>.mpr (peak_extremal_lower_of_free k hf)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq, Nat.cast_one, Nat.cast_ofNat, ← hs] at h
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← hs]
  exact normalize_peak_bound (by exact_mod_cast (by decide : 0 < t)) (by positivity) h

private theorem tendsto_peak_floor :
    Tendsto (fun k : ℕ ↦ Real.sqrt t / 2 * (1 - 1 / (2 : ℝ) ^ (k + 1))) atTop
      (nhds (Real.sqrt t / 2)) := by
  have hq : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (k + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat 1)
  simpa only [sub_zero, mul_one] using
    (tendsto_const_nhds (x := Real.sqrt t / 2)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hq))

/-- Every constant below `√t/2` is eventually exceeded on the peak subsequence.
Unlike a real-valued `liminf`, this formulation needs no a priori upper bound. -/
theorem eventually_peak_lower_of_free (hf : ∀ k, H.Free (peakGraph k)) {c : ℝ}
    (hc : c < Real.sqrt t / 2) : ∀ᶠ k : ℕ in atTop, c <
      (extremalNumber (t * 4 ^ (k + 1)) H : ℝ) / ((t * 4 ^ (k + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
  filter_upwards [tendsto_peak_floor.eventually_const_lt hc] with k hk
  exact hk.trans_le (peak_normalized_lower_of_free k (hf k))

/-- Equivalently, the extended-real lower limit is at least `√t/2`. -/
theorem peak_liminf_lower_of_free (hf : ∀ k, H.Free (peakGraph k)) :
    ((Real.sqrt t / 2 : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
      (((extremalNumber (t * 4 ^ (k + 1)) H : ℝ) /
        ((t * 4 ^ (k + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ) : ℝ) : EReal)) atTop := by
  rw [← (EReal.tendsto_coe.mpr tendsto_peak_floor).liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun k ↦
    EReal.coe_le_coe_iff.mpr (peak_normalized_lower_of_free k (hf k)))

end Normalization

end Cap713

#print axioms Cap713.affine_no_square
#print axioms Cap713.affine_no_typed_N
#print axioms Cap713.peak_edge_bound
#print axioms Cap713.peak_extremal_lower
#print axioms Cap713.peak_liminf_lower_of_free
