import Submission.HamBase104

/-!
# The reference configuration for finite ham-sandwich parity

Give each color its own vertical line, ordering the labels by a finite enumeration
of their color fiber. The signed determinant of a rainbow tuple and a test label
is the difference of two heights on the same line. Hence only the tuple of fiber
medians is balanced. A general-position perturbation preserves all rainbow signs.
-/

namespace Erdos104.Ham.Geometry

open Finset Filter
open scoped Classical Topology
open Erdos104.Ham.Partition (Vec GeneralPosition fiber)

noncomputable section

universe u
variable {n : ℕ} {α : Type*}

/-- The raw vertical columns: the first `n` coordinates encode the color and the
last coordinate is the prescribed height. -/
def vertical (col : α → Fin n) (z : α → ℝ) (a : α) : Vec (n+1) :=
  Fin.snoc (fun j => if col a = j then 1 else 0) (z a)

/-- Subtracting the selected row of the test label's color leaves a last row
supported only in the last coordinate. The row ordering gives sign `+1`. -/
theorem detRow_vertical (col : α → Fin n) (z : α → ℝ) {t : Fin n → α}
    (ht : Flip.Rainbow col t) (a : α) :
    detRow (vertical col z) t a = z a - z (t (col a)) := by
  let L := Fin.last n
  let g := (col a).castSucc
  let c : Vec (n+1) := Fin.snoc (fun i => z (t i)) (z a - z (t (col a)))
  let B := (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ).updateCol L c
  let M := Matrix.of fun i j => vertical col z ((Fin.snoc t a : Fin (n+1) → α) i) j
  have hcol (i) : col (t i) = i := ht i
  have hM : M = B.updateRow L (B L + B g) := by
    ext i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp [M, B, L, g, c, vertical, Matrix.updateRow_apply,
        Matrix.one_apply, hcol, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]
  change M.det = _
  rw [hM, Matrix.det_updateRow_add_self B (Fin.castSucc_ne_last _).symm]
  change ((1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ).updateCol L c).det = _
  rw [← Matrix.cramer_apply, Matrix.cramer_one]
  simp [L, c]

/-- A signed sum is the positive count minus the negative count; zero tests are
not counted on either side. -/
private theorem sum_isign (s : Finset α) (f : α → ℝ) :
    ∑ a ∈ s, isign (f a) = ((s.filter fun a => 0 < f a).card : ℤ) -
      ((s.filter fun a => f a < 0).card : ℤ) := by
  have h (x : ℝ) : isign x = (if 0 < x then 1 else 0) - (if x < 0 then 1 else 0) := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [isign, hx, hx.not_gt]
    · simp [isign]
    · simp [isign, hx, hx.not_gt]
  simp_rw [h]
  rw [sum_sub_distrib, sum_boole, sum_boole]

private theorem rank_balance_iff {m : ℕ} (hm : Odd m) (r : Fin m) :
    (∑ j : Fin m, isign ((j.val : ℝ) - (r.val : ℝ))) = 0 ↔ r.val = m / 2 := by
  have hp : (univ.filter fun j : Fin m => 0 < (j.val : ℝ) - (r.val : ℝ)) = Ioi r := by
    ext j; simp [sub_pos]
  have hn : (univ.filter fun j : Fin m => (j.val : ℝ) - (r.val : ℝ) < 0) = Iio r := by
    ext j; simp [sub_neg]
  rw [sum_isign, hp, hn, Fin.card_Ioi, Fin.card_Iio]
  obtain ⟨k, hk⟩ := hm
  have := r.isLt
  omega

variable [Fintype α]

/-- Heights within each color are precisely `0, ..., m-1` for a fiber of size `m`.
Heights on *different* colors need not be distinct. -/
private def height (col : α → Fin n) (a : α) : ℝ :=
  (((fiber col (col a)).equivFin ⟨a, by simp [fiber]⟩).val : ℝ)

private theorem height_on_fiber (col : α → Fin n) {i : Fin n} (x : fiber col i) :
    height col x = (((fiber col i).equivFin x).val : ℝ) := by
  obtain ⟨a, ha⟩ := x
  have h : col a = i := (mem_filter.mp ha).2
  subst i
  rfl

private theorem height_injOn (col : α → Fin n) (i : Fin n) :
    Set.InjOn (height col) (fiber col i : Set α) := by
  intro a ha b hb h
  let x : fiber col i := ⟨a, ha⟩
  let y : fiber col i := ⟨b, hb⟩
  have hr : ((fiber col i).equivFin x).val = ((fiber col i).equivFin y).val := by
    exact_mod_cast (height_on_fiber col x).symm.trans (h.trans (height_on_fiber col y))
  exact congrArg Subtype.val ((fiber col i).equivFin.injective (Fin.ext hr))

private theorem vertical_color_balance (col : α → Fin n) {t : Fin n → α}
    (ht : Flip.Rainbow col t) (i : Fin n) (ho : Odd (fiber col i).card) :
    Flip.colorSum col (orient (vertical col (height col)) t) i = 0 ↔
      ((fiber col i).equivFin ⟨t i, by simp [fiber, ht i]⟩).val = (fiber col i).card / 2 := by
  let s := fiber col i
  let y : s := ⟨t i, by simp [s, fiber, ht i]⟩
  let r := s.equivFin y
  have hs : Flip.colorSum col (orient (vertical col (height col)) t) i =
      ∑ j : Fin s.card, isign ((j.val : ℝ) - (r.val : ℝ)) := calc
    _ = ∑ x : s, orient (vertical col (height col)) t x := (s.sum_attach _).symm
    _ = ∑ x : s, isign (((s.equivFin x).val : ℝ) - (r.val : ℝ)) := by
      apply sum_congr rfl
      intro x _
      have hx : col x.val = i := (mem_filter.mp x.property).2
      rw [orient, detRow_vertical col _ ht, hx, height_on_fiber col x,
        show height col (t i) = (r.val : ℝ) from height_on_fiber col y]
    _ = _ := s.equivFin.sum_comp (fun j => isign ((j.val : ℝ) - (r.val : ℝ)))
  rw [hs]
  exact rank_balance_iff ho r

private theorem vertical_singleton (col : α → Fin n) (ho : ∀ i, Odd (fiber col i).card) :
    ∃ m, Flip.balancedRain col (orient (vertical col (height col))) = {m} := by
  let med (i : Fin n) : fiber col i := (fiber col i).equivFin.symm
    ⟨(fiber col i).card / 2, Nat.div_lt_self (ho i).pos (by decide)⟩
  let m (i : Fin n) : α := (med i).val
  have hm : Flip.Rainbow col m := fun i => (mem_filter.mp (med i).property).2
  have hmed (i : Fin n) (x : fiber col i) :
      ((fiber col i).equivFin x).val = (fiber col i).card / 2 ↔ x.val = m i := by
    constructor
    · intro h
      apply congrArg Subtype.val (a₂ := med i)
      apply (fiber col i).equivFin.injective
      apply Fin.ext
      simpa [med] using h
    · intro h
      have he : x = med i := Subtype.ext h
      simp [he, med]
  refine ⟨m, ?_⟩
  ext t
  rw [Flip.mem_balancedRain, mem_singleton]
  constructor
  · rintro ⟨ht, hb⟩
    funext i
    exact (hmed i _).mp ((vertical_color_balance col ht i (ho i)).mp (hb i))
  · rintro rfl
    exact ⟨hm, fun i => (vertical_color_balance col hm i (ho i)).mpr ((hmed i _).mpr rfl)⟩

/-- If the rainbow determinants at omitted labels are nonzero, perturb to general
position without changing any rainbow signs. The selected-label determinants
vanish identically, independently of the perturbation. -/
theorem exists_generalPosition_same_rainbow_signs (col : α → Fin n) (V : α → Vec (n+1))
    (hn : ∀ t, Flip.Rainbow col t → ∀ a ∉ Flip.chosen t, detRow V t a ≠ 0) :
    ∃ W : α → Vec (n+1), GeneralPosition W ∧ ∀ t, Flip.Rainbow col t → orient W t = orient V t := by
  have hnear : ∀ᶠ W in 𝓝 V, ∀ (t : Fin n → α) (a : α), Flip.Rainbow col t →
      orient W t a = orient V t a := by
    refine eventually_all.mpr fun t => eventually_all.mpr fun a => ?_
    by_cases ht : Flip.Rainbow col t
    · by_cases ha : a ∈ Flip.chosen t
      · filter_upwards with W using fun _ => by simp [orient, detRow_selected ha]
      · have hc : Continuous (fun W : α → Vec (n+1) => detRow W t a) := by
          apply Continuous.matrix_det
          exact continuous_pi fun i => continuous_pi fun j =>
            (continuous_apply j).comp (continuous_apply ((Fin.snoc t a : Fin (n+1) → α) i))
        rcases lt_or_gt_of_ne (hn t ht a ha) with h | h
        · filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h] with W hW using
            fun _ => by simp [orient, isign, h, hW, h.not_gt, hW.not_gt]
        · filter_upwards [continuousAt_const.eventually_lt hc.continuousAt h] with W hW using
            fun _ => by simp [orient, isign, h, hW]
    · exact Eventually.of_forall fun _ h => (ht h).elim
  have hg : ∃ᶠ W in 𝓝 V, GeneralPosition W := mem_closure_iff_frequently.mp
    (Partition.dense_generalPosition α (n+1) V)
  obtain ⟨W, hW, he⟩ := (hg.and_eventually hnear).exists
  exact ⟨W, hW, fun t ht => funext fun a => he t a ht⟩

/-- There is a genuine general-position reference with exactly one balanced
rainbow tuple, for *any* labeling with odd color fibers. -/
theorem exists_generalPosition_singleton_balancedRain (col : α → Fin n)
    (ho : ∀ i, Odd (fiber col i).card) :
    ∃ W : α → Vec (n+1), GeneralPosition W ∧ ∃ m, Flip.balancedRain col (orient W) = {m} := by
  let V := vertical col (height col)
  have hnonzero (t) (ht : Flip.Rainbow col t) (a) (ha : a ∉ Flip.chosen t) :
      detRow V t a ≠ 0 := by
    rw [show V = vertical col (height col) from rfl, detRow_vertical col _ ht, sub_ne_zero]
    intro he
    have he' : a = t (col a) := height_injOn col (col a) (by simp [fiber])
      (by simp [fiber, ht (col a)]) he
    exact ha (mem_image.mpr ⟨col a, mem_univ _, he'.symm⟩)
  obtain ⟨W, hW, hwv⟩ := exists_generalPosition_same_rainbow_signs col V hnonzero
  obtain ⟨m, hm⟩ := vertical_singleton col ho
  refine ⟨W, hW, m, Eq.trans ?_ hm⟩
  ext t
  simp only [Flip.mem_balancedRain]
  exact and_congr_right fun ht => by simp only [Flip.Balanced, hwv t ht, V]

/-- The parity to which the invariance theorem can compare any general-position
configuration. -/
theorem exists_generalPosition_parity_one (col : α → Fin n) (ho : ∀ i, Odd (fiber col i).card) :
    ∃ W : α → Vec (n+1), GeneralPosition W ∧ parity col W = 1 := by
  obtain ⟨W, hW, m, hm⟩ := exists_generalPosition_singleton_balancedRain col ho
  exact ⟨W, hW, by simp [parity, hm]⟩

/-- The coefficients of expansion along the last row. -/
def cofactorNormal (rows : Fin n → Vec (n+1)) (j : Fin (n+1)) : ℝ :=
  (-1 : ℝ) ^ (n + j.val) * (Matrix.of fun i k : Fin n => rows i (j.succAbove k)).det

/-- For an arbitrary test vector `x`, appending it as the last row amounts to
applying the linear functional given by the cofactor normal. -/
theorem cofactorNormal_dotProduct (rows : Fin n → Vec (n+1)) (x : Vec (n+1)) :
    cofactorNormal rows ⬝ᵥ x = (Matrix.of (Fin.snoc rows x)).det := by
  let M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of (Fin.snoc rows x)
  change _ = M.det
  rw [Matrix.det_succ_row M (Fin.last n)]
  apply sum_congr rfl
  intro j _
  have hs : M.submatrix (Fin.last n).succAbove j.succAbove =
      Matrix.of fun i k : Fin n => rows i (j.succAbove k) := by
    ext i k; simp [M]
  rw [hs]
  simp [cofactorNormal, M, mul_right_comm]

omit [Fintype α] in
/-- In particular the dot product on a label recovers exactly `detRow`, with no
uncontrolled sign change. -/
theorem cofactorNormal_detRow (V : α → Vec (n+1)) (t : Fin n → α) (a : α) :
    cofactorNormal (V ∘ t) ⬝ᵥ V a = detRow V t a := by
  rw [cofactorNormal_dotProduct, detRow, minor]
  congr 1
  ext i j
  cases i using Fin.lastCases <;> simp

/-- Fewer than `d` rows have a common nonzero normal, without any genericity or
independence requirement. -/
theorem exists_common_normal_of_card_lt {d : ℕ} (V : α → Vec d) (h : Fintype.card α < d) :
    ∃ θ : Vec d, θ ≠ 0 ∧ ∀ a, θ ⬝ᵥ V a = 0 := by
  let M : Matrix α (Fin d) ℝ := Matrix.of V
  have hk : M.mulVecLin.ker ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_pi] using h)
  obtain ⟨θ, hmem, hθ⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hz : M.mulVecLin θ = 0 := hmem
  exact ⟨θ, hθ, fun a => (dotProduct_comm θ (V a)).trans (congrFun hz a)⟩

omit [Fintype α] in
private theorem halves_of_signed_sum_zero (s : Finset α) (f : α → ℝ)
    (h : ∑ a ∈ s, isign (f a) = 0) :
    2 * (s.filter fun a => 0 < f a).card ≤ s.card ∧
    2 * (s.filter fun a => f a < 0).card ≤ s.card := by
  rw [sum_isign] at h
  have hs := card_filter_add_card_filter_not (s := s) (fun a => 0 < f a)
  have hn : (s.filter fun a => f a < 0).card ≤ (s.filter fun a => ¬ 0 < f a).card :=
    card_le_card (monotone_filter_right s fun _ _ ha => ha.not_gt)
  omega

/-- An odd balanced-rainbow count yields a bisector. With at most `n` labels
we instead use a common normal: general position can be vacuous in this case. -/
theorem bisect_of_parity_one (col : α → Fin n) (V : α → Vec (n+1)) (hV : GeneralPosition V)
    (hp : parity col V = 1) : ∃ θ : Vec (n+1), θ ≠ 0 ∧ ∀ i,
      2 * ((fiber col i).filter fun a => 0 < θ ⬝ᵥ V a).card ≤ (fiber col i).card ∧
      2 * ((fiber col i).filter fun a => θ ⬝ᵥ V a < 0).card ≤ (fiber col i).card := by
  by_cases hs : Fintype.card α ≤ n
  · obtain ⟨θ, hθ, hz⟩ := exists_common_normal_of_card_lt V (by omega)
    exact ⟨θ, hθ, fun i => by simp [hz]⟩
  · have hpos : 0 < (Flip.balancedRain col (orient V)).card := by
      unfold parity at hp
      omega
    obtain ⟨t, ht⟩ := card_pos.mp hpos
    obtain ⟨hr, hb⟩ := Flip.mem_balancedRain.mp ht
    have htcard : (Flip.chosen t).card ≤ n := by
      simpa [Flip.chosen] using (card_image_le (s := univ) (f := t))
    obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card (s := Flip.chosen t)
      (t := (univ : Finset α)) (by rw [card_univ]; omega)
    have hdet : detRow V t a ≠ 0 := minor_ne V hV _ (snoc_inj (rainbow_inj hr) ha)
    let θ := cofactorNormal (V ∘ t)
    have hn : θ ≠ 0 := by
      intro hz
      apply hdet
      rw [← cofactorNormal_detRow, show cofactorNormal (V ∘ t) = 0 from hz, zero_dotProduct]
    refine ⟨θ, hn, fun i => halves_of_signed_sum_zero _ _ ?_⟩
    simpa only [θ, cofactorNormal_detRow, Flip.colorSum, orient, fiber] using hb i

/-- The reference-configuration reduction: parity invariance on general-position
endpoints at `n` colors implies the finite odd generic ham-sandwich statement
in the same label universe. -/
theorem oddGeneric_of_parity_invariant (n : ℕ)
    (hinv : ∀ (α : Type u) [Fintype α] (col : α → Fin n) (V W : α → Vec (n+1)),
      GeneralPosition V → GeneralPosition W → parity col V = parity col W) :
    Partition.OddGeneric.{u} n := by
  intro α _ _ col ho V hV
  obtain ⟨W, hW, hw⟩ := exists_generalPosition_parity_one col ho
  exact bisect_of_parity_one col V hV ((hinv α col V W hV hW).trans hw)

end
end Erdos104.Ham.Geometry
