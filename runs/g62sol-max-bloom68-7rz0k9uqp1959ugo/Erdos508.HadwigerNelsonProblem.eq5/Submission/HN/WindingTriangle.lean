import Submission.HN.WindingMap

/-!
# The triangle as the additive circle

Assign the three positively oriented sides angular lengths summing to one.
Varying the lengths from `(1,0,0)` to `(1/3,1/3,1/3)` homotopes the single-edge
character to a homeomorphism, with no arbitrary graph fundamental group involved.
-/

open Set Topology HN.PairCut HN.Rim
open scoped unitInterval BigOperators

namespace HN.Winding

noncomputable section

private theorem triangle_coords (w : triangleSkeleton) :
    0 ≤ w.val 0 ∧ 0 ≤ w.val 1 ∧ 0 ≤ w.val 2 ∧ w.val 0 + w.val 1 + w.val 2 = 1 :=
  ⟨coord_nonneg w 0, coord_nonneg w 1, coord_nonneg w 2, by simpa [Fin.sum_univ_three] using coord_sum w⟩

theorem triangle_has_zero (w : triangleSkeleton) : w.val 0 = 0 ∨ w.val 1 = 0 ∨ w.val 2 = 0 := by
  by_contra! h
  have hcard := (mem_skeleton_iff (⊤ : SimpleGraph (Fin 3)) w.val).1 w.2 |>.2.1
  have hp : positiveSupport w.val = Finset.univ := by
    ext i
    simp only [mem_positiveSupport, Finset.mem_univ, iff_true]
    fin_cases i
    · exact lt_of_le_of_ne (coord_nonneg w _) (Ne.symm h.1)
    · exact lt_of_le_of_ne (coord_nonneg w _) (Ne.symm h.2.1)
    · exact lt_of_le_of_ne (coord_nonneg w _) (Ne.symm h.2.2)
  simp [hp] at hcard

private theorem triangle_iff (w : Fin 3 → ℝ) :
    w ∈ triangleSkeleton ↔ w ∈ stdSimplex ℝ (Fin 3) ∧ (w 0 = 0 ∨ w 1 = 0 ∨ w 2 = 0) := by
  constructor
  · exact fun hw ↦ ⟨hw.1, triangle_has_zero ⟨w,hw⟩⟩
  · rintro ⟨hw, hz⟩
    rcases hz with h | h | h
    · exact ⟨hw, 1, 2, Or.inr (by decide), fun i h₁ h₂ ↦ by fin_cases i <;> simp_all⟩
    · exact ⟨hw, 0, 2, Or.inr (by decide), fun i h₁ h₂ ↦ by fin_cases i <;> simp_all⟩
    · exact ⟨hw, 0, 1, Or.inr (by decide), fun i h₁ h₂ ↦ by fin_cases i <;> simp_all⟩

instance : CompactSpace triangleSkeleton := by
  apply isCompact_iff_compactSpace.1
  have he : triangleSkeleton = stdSimplex ℝ (Fin 3) ∩
      ({w | w 0 = 0} ∪ {w | w 1 = 0} ∪ {w | w 2 = 0}) := by
    ext w
    simpa [or_assoc] using triangle_iff w
  rw [he]
  exact (isCompact_stdSimplex ℝ (Fin 3)).inter_right
    (((isClosed_eq (continuous_apply 0) continuous_const).union
      (isClosed_eq (continuous_apply 1) continuous_const)).union (isClosed_eq (continuous_apply 2) continuous_const))

/-- Real angular coordinate with the seam at vertex zero. It is continuous after
passing to the quotient, including at the seam. -/
private def rawAngle (s : I) (w : triangleSkeleton) : ℝ :=
  if w.val 2 = 0 then (1 - 2*(s : ℝ)/3)*w.val 1
  else if w.val 0 = 0 then 1 - 2*(s : ℝ)/3 + (s : ℝ)/3*w.val 2
  else 1 - (s : ℝ)/3 + (s : ℝ)/3*w.val 0

private theorem angle_side₂ {s : I} {w : triangleSkeleton} (h : w.val 2 = 0) :
    quotient (rawAngle s w) = quotient ((1 - 2*(s : ℝ)/3)*w.val 1) := by simp [rawAngle, h]

private theorem angle_side₀ {s : I} {w : triangleSkeleton} (h : w.val 0 = 0) :
    quotient (rawAngle s w) = quotient (1 - 2*(s : ℝ)/3 + (s : ℝ)/3*w.val 2) := by
  by_cases hz : w.val 2 = 0
  · have h1 : w.val 1 = 1 := by linarith only [(triangle_coords w).2.2.2, h, hz]
    simp [rawAngle, hz, h1]
  · simp [rawAngle, hz, h]

private theorem angle_side₁ {s : I} {w : triangleSkeleton} (h : w.val 1 = 0) :
    quotient (rawAngle s w) = quotient (1 - (s : ℝ)/3 + (s : ℝ)/3*w.val 0) := by
  by_cases hz : w.val 2 = 0
  · have h0 : w.val 0 = 1 := by linarith only [(triangle_coords w).2.2.2, h, hz]
    simp [rawAngle, hz, h, h0, quotient_apply, AddCircle.coe_period]
  · by_cases h₀ : w.val 0 = 0
    · have h2 : w.val 2 = 1 := by linarith only [(triangle_coords w).2.2.2, h, h₀]
      rw [rawAngle, if_neg hz, if_pos h₀, h2, h₀]
      congr 1
      ring
    · simp [rawAngle, hz, h₀]

private def angleFamily : C(I × triangleSkeleton, Torus) where
  toFun z := quotient (rawAngle z.1 z.2)
  continuous_toFun := by
    let D (i : Fin 3) : Set (I × triangleSkeleton) := {z | z.2.val i = 0}
    have hc (i : Fin 3) : Continuous fun z : I × triangleSkeleton ↦ z.2.val i :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    have hd (i : Fin 3) : IsClosed (D i) := isClosed_eq (hc i) continuous_const
    have hcov : D 0 ∪ D 1 ∪ D 2 = univ := by
      ext z
      exact ⟨fun _ ↦ trivial, fun _ ↦ by
        rcases triangle_has_zero z.2 with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h⟩
    rw [← continuousOn_univ, ← hcov]
    have h₀ : ContinuousOn (fun z : I × triangleSkeleton ↦ quotient (rawAngle z.1 z.2)) (D 0) := by
      refine (quotient.continuous.comp (f := fun z : I × triangleSkeleton ↦
        1 - 2*(z.1 : ℝ)/3 + (z.1 : ℝ)/3*z.2.val 2) (by fun_prop)).continuousOn.congr ?_
      exact fun _ h ↦ angle_side₀ h
    have h₁ : ContinuousOn (fun z : I × triangleSkeleton ↦ quotient (rawAngle z.1 z.2)) (D 1) := by
      refine (quotient.continuous.comp (f := fun z : I × triangleSkeleton ↦
        1 - (z.1 : ℝ)/3 + (z.1 : ℝ)/3*z.2.val 0) (by fun_prop)).continuousOn.congr ?_
      exact fun _ h ↦ angle_side₁ h
    have h₂ : ContinuousOn (fun z : I × triangleSkeleton ↦ quotient (rawAngle z.1 z.2)) (D 2) := by
      refine (quotient.continuous.comp (f := fun z : I × triangleSkeleton ↦
        (1 - 2*(z.1 : ℝ)/3)*z.2.val 1) (by fun_prop)).continuousOn.congr ?_
      exact fun _ h ↦ angle_side₂ h
    exact (h₀.union_of_isClosed h₁ (hd 0) (hd 1)).union_of_isClosed h₂ ((hd 0).union (hd 1)) (hd 2)

private def evenAngle : C(triangleSkeleton, Torus) :=
  angleFamily.comp ((ContinuousMap.const _ (1 : I)).prodMk (ContinuousMap.id _))

private theorem rawAngle_one (w : triangleSkeleton) : rawAngle 1 w =
    if w.val 2 = 0 then w.val 1/3 else if w.val 0 = 0 then (1+w.val 2)/3 else (2+w.val 0)/3 := by
  unfold rawAngle
  rw [show ((1 : I) : ℝ) = 1 from rfl]
  split_ifs <;> ring

private theorem rawAngle_ranges (w : triangleSkeleton) :
    (w.val 2 = 0 ∧ rawAngle 1 w = w.val 1/3 ∧ rawAngle 1 w ∈ Icc 0 (1/3)) ∨
    (w.val 0 = 0 ∧ rawAngle 1 w = (1+w.val 2)/3 ∧ rawAngle 1 w ∈ Ioc (1/3) (2/3)) ∨
    (w.val 1 = 0 ∧ rawAngle 1 w = (2+w.val 0)/3 ∧ rawAngle 1 w ∈ Ioo (2/3) 1) := by
  obtain ⟨h0,h1,h2,hs⟩ := triangle_coords w
  by_cases hz : w.val 2 = 0
  · rw [rawAngle_one, if_pos hz]
    exact Or.inl ⟨hz,rfl, by constructor <;> linarith⟩
  · by_cases ht : w.val 0 = 0
    · rw [rawAngle_one, if_neg hz, if_pos ht]
      have hp := lt_of_le_of_ne h2 (Ne.symm hz)
      exact Or.inr (Or.inl ⟨ht,rfl,by constructor <;> linarith⟩)
    · rw [rawAngle_one, if_neg hz, if_neg ht]
      have hp := lt_of_le_of_ne h0 (Ne.symm ht)
      have hp' := lt_of_le_of_ne h2 (Ne.symm hz)
      have h := (triangle_has_zero w).resolve_left ht |>.resolve_right hz
      exact Or.inr (Or.inr ⟨h,rfl,by constructor <;> linarith⟩)

private theorem rawAngle_one_mem (w : triangleSkeleton) : rawAngle 1 w ∈ Ico (0 : ℝ) 1 := by
  rcases rawAngle_ranges w with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩
  · exact ⟨h.1,h.2.trans_lt (by norm_num)⟩
  · exact ⟨(show (0:ℝ) ≤ 1/3 by norm_num).trans h.1.le,h.2.trans_lt (by norm_num)⟩
  · exact ⟨(show (0:ℝ) ≤ 2/3 by norm_num).trans h.1.le,h.2⟩

private theorem evenAngle_injective : Function.Injective evenAngle := by
  intro w v he
  have hr : rawAngle 1 w = rawAngle 1 v := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (p := (1:ℝ)) (a := 0) (by simpa using rawAngle_one_mem w) (by simpa using rawAngle_one_mem v)).1 he
  have hw := (triangle_coords w).2.2.2
  have hv := (triangle_coords v).2.2.2
  rcases rawAngle_ranges w with ⟨hzw,hww,hbw⟩ | ⟨hzw,hww,hbw⟩ | ⟨hzw,hww,hbw⟩ <;>
    rcases rawAngle_ranges v with ⟨hzv,hvv,hbv⟩ | ⟨hzv,hvv,hbv⟩ | ⟨hzv,hvv,hbv⟩
  all_goals
    first
    | exfalso; linarith only [hr, hbw.1, hbw.2, hbv.1, hbv.2]
    | apply Subtype.ext
      funext i
      fin_cases i
      · change w.val 0 = v.val 0
        linarith only [hr, hw, hv, hzw, hzv, hww, hvv]
      · change w.val 1 = v.val 1
        linarith only [hr, hw, hv, hzw, hzv, hww, hvv]
      · change w.val 2 = v.val 2
        linarith only [hr, hw, hv, hzw, hzv, hww, hvv]

private def trianglePoint (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1) (hz : a = 0 ∨ b = 0 ∨ c = 0) : triangleSkeleton :=
  ⟨![a,b,c], (triangle_iff _).2 ⟨⟨fun i ↦ by fin_cases i <;> assumption,
    by simpa [Fin.sum_univ_three] using hs⟩, hz⟩⟩

private theorem evenAngle_surjective : Function.Surjective evenAngle := by
  let : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
  intro z
  let t : ℝ := representative z
  have ht : t ∈ Ico (0:ℝ) 1 := by
    simpa [t, representative] using (AddCircle.equivIco (1:ℝ) 0 z).2
  rw [← quotient_representative z]
  change ∃ w, quotient (rawAngle 1 w) = quotient t
  have h₀ := ht.1
  have h₁ := ht.2
  by_cases h : t ≤ 1/3
  · refine ⟨trianglePoint (1-3*t) (3*t) 0 (by linarith) (by linarith) le_rfl (by ring) (Or.inr (Or.inr rfl)), ?_⟩
    congr 1
    rw [rawAngle_one]
    change (if (0:ℝ) = 0 then (3*t)/3 else _) = t
    simp
  · by_cases h' : t ≤ 2/3
    · refine ⟨trianglePoint 0 (2-3*t) (3*t-1) le_rfl (by linarith) (by linarith) (by ring) (Or.inl rfl), ?_⟩
      congr 1
      rw [rawAngle_one]
      change (if 3*t-1 = 0 then _ else if (0:ℝ)=0 then (1+(3*t-1))/3 else _) = t
      rw [if_neg (by linarith : 3*t-1 ≠ 0), if_pos rfl]
      ring
    · refine ⟨trianglePoint (3*t-2) 0 (3-3*t) (by linarith) le_rfl (by linarith) (by ring) (Or.inr (Or.inl rfl)), ?_⟩
      congr 1
      rw [rawAngle_one]
      change (if 3-3*t = 0 then _ else if 3*t-2=0 then _ else (2+(3*t-2))/3) = t
      rw [if_neg (by linarith : 3-3*t ≠ 0), if_neg (by linarith : 3*t-2 ≠ 0)]
      ring

/-- An explicitly oriented homeomorphism from the triangle boundary to `ℝ/ℤ`. -/
def triangleCircle : triangleSkeleton ≃ₜ Torus :=
  (isHomeomorph_iff_continuous_bijective.2 ⟨evenAngle.continuous, evenAngle_injective, evenAngle_surjective⟩).homeomorph

theorem triangleCircle_apply (w : triangleSkeleton) : triangleCircle w = quotient (rawAngle 1 w) := rfl

def triangleCircleMap : C(triangleSkeleton,Torus) := ⟨triangleCircle, triangleCircle.continuous⟩

theorem edgeCharacter_homotopic_triangleCircle :
    (edgeCharacter (0 : Fin 3) 1 (by decide)).Homotopic triangleCircleMap := by
  refine ⟨⟨angleFamily, ?_, fun _ ↦ rfl⟩⟩
  intro w
  have hs := (triangle_coords w).2.2.2
  have he : w.val 0 + w.val 1 = 1 ↔ w.val 2 = 0 := by constructor <;> intro h <;> linarith
  change quotient (rawAngle 0 w) = (if w.val 0 + w.val 1 = 1 then quotient (w.val 1) else 0)
  by_cases h : w.val 2 = 0
  · rw [if_pos (he.2 h)]
    simp [rawAngle, h]
  · rw [if_neg (mt he.1 h)]
    by_cases h₀ : w.val 0 = 0 <;> simp [rawAngle, h,h₀,quotient_apply,AddCircle.coe_period]

private theorem push_embedding_apply (e : Fin 3 ↪ Label) (w : Fin 3 → ℝ) (a : Fin 3) :
    push e w (e a) = w a := by
  classical
  unfold push
  rw [FunOnFinite.linearMap_apply_apply]
  have he : Finset.univ.filter (fun x ↦ e x = e a) = {a} := by
    ext x
    simp [e.injective.eq_iff]
  rw [he, Finset.sum_singleton]

theorem edgeCharacter_includeTriangle (e : Fin 3 ↪ Label) {a b : Fin 3} (hab : a ≠ b) :
    (edgeCharacter (e a) (e b) (e.injective.ne hab)).comp (includeTriangle e) = edgeCharacter a b hab := by
  ext w
  change (if push e w.val (e a) + push e w.val (e b) = 1 then quotient (push e w.val (e b)) else 0) =
    (if w.val a + w.val b = 1 then quotient (w.val b) else 0)
  rw [push_embedding_apply, push_embedding_apply]

end
end HN.Winding
