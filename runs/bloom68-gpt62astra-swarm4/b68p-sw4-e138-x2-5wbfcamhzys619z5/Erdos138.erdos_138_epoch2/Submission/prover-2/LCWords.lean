import FormalConjecturesUtil
import Submission.LCWordsGrid

/-! # Polynomial dictionaries for toral affine bin and dyadic-radius words

`binDictionary` and `radbinDictionary` provide the one-coordinate trace bounds;
`quadraticFloorDictionary` (imported) bounds the shell-score words with cubic dependence
on the number of thresholds. `zipDictionary` combines coordinate dictionaries.
-/

namespace LogCut

open Finset

private theorem reduced_fr {l : ℕ} (x y : ℝ) (i : Fin l) :
    fr (slot (fr x) (fr y) i) = fr (slot x y i) := by
  have he : slot (fr x) (fr y) i = slot x y i - ((⌊x⌋ + (i.val : ℤ)*⌊y⌋ : ℤ) : ℝ) := by
    change x - (⌊x⌋ : ℝ) + (i.val : ℝ)*(y - (⌊y⌋ : ℝ)) = _
    simp only [slot, Int.cast_add, Int.cast_mul, Int.cast_natCast]; ring
  rw [he]; exact Int.fract_sub_intCast _ _

private theorem reduced_bound {l : ℕ} (x y : ℝ) (i : Fin l) :
    0 ≤ slot (fr x) (fr y) i ∧ slot (fr x) (fr y) i ≤ (l : ℝ)+1 := by
  have hx : 0 ≤ fr x := Int.fract_nonneg _
  have hy : 0 ≤ fr y := Int.fract_nonneg _
  have hi : (i.val : ℝ) ≤ l := by exact_mod_cast i.isLt.le
  have h₁ : fr x ≤ 1 := (Int.fract_lt_one x).le
  have h₂ : fr y ≤ 1 := (Int.fract_lt_one y).le
  dsimp [slot]; constructor
  · exact add_nonneg hx (mul_nonneg (Nat.cast_nonneg _) hy)
  · linarith [mul_le_mul hi h₂ hy (Nat.cast_nonneg (α := ℝ) l)]

private theorem reduced_radius {l : ℕ} (x y : ℝ) (i : Fin l) :
    normT (slot x y i) = |slot (fr x) (fr y) i - round (slot (fr x) (fr y) i)| := by
  rw [abs_sub_round_eq_min]
  change min (fr _) (1-fr _) = min (fr _) (1-fr _)
  rw [reduced_fr]

private theorem floor_mul_fr (m : ℕ) (x : ℝ) : bin m x = ⌊(m : ℝ)*x⌋ - (m : ℤ)*⌊x⌋ := by
  unfold bin fr Int.fract
  rw [mul_sub, ← Int.floor_sub_intCast]
  push_cast; rfl

/-- The ordinary toral bin dictionary (in fact it also works for zero sizes). -/
theorem binDictionary (m l : ℕ) : ∃ T : Finset (Fin l → ℤ),
    T.card ≤ (128*(m+1)*(l+1))^14 ∧
    ∀ x y : ℝ, (fun i : Fin l => bin m (x + (i.val : ℝ)*y)) ∈ T := by
  classical
  let F := fineTable m l
  let dec (p : (Fin l → ℤ) × (Fin l → ℤ)) (i : Fin l) := p.1 i - (m : ℤ)*p.2 i
  refine ⟨(F ×ˢ F).image dec, card_image_le.trans ?_, ?_⟩
  · rw [card_product]
    calc F.card*F.card ≤ (dictBase m l)^7 * (dictBase m l)^7 := Nat.mul_le_mul (fineTable_card ..) (fineTable_card ..)
      _ = (dictBase m l)^14 := by ring
  intro x y
  let u := slot (l := l) (fr x) (fr y)
  have hM (i : Fin l) : |(m : ℝ)*u i| ≤ fineLimit m l := by
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (reduced_bound x y i).1)]
    exact (mul_le_mul_of_nonneg_left (reduced_bound x y i).2 (Nat.cast_nonneg m)).trans (by exact_mod_cast (fineLimit_covers m l).2.2.2)
  have hU (i : Fin l) : |u i| ≤ fineLimit m l := by
    rw [abs_of_nonneg (reduced_bound x y i).1]
    apply (reduced_bound x y i).2.trans
    exact_mod_cast (show l+1 ≤ fineLimit m l by have := (fineLimit_covers m l).2.2.1; omega)
  have h1 := (signedFloors_mem (fr x) (fr y) m hM).1
  have h2 : (fun i => ⌊u i⌋) ∈ F := by
    simpa only [one_mul,add_zero] using offsetFloor_mem (m := m) (fr x) (fr y) 1 0 (by simpa only [one_mul,add_zero] using hU)
  refine mem_image.mpr ⟨(_, _), mem_product.mpr ⟨h1,h2⟩, funext fun i => ?_⟩
  change ⌊(m : ℝ)*u i⌋ - (m : ℤ)*⌊u i⌋ = bin m (slot x y i)
  rw [← floor_mul_fr]; unfold bin; rw [show fr (u i) = _ from reduced_fr x y i]

/-- Integer floors of both orientations of the unwrapped chart determine the fine-grid
floor of the absolute residual at any specified integer lift. -/
private theorem residual_floor (C : ℕ) (v : ℝ) (z : ℤ) :
    ⌊(C : ℝ)*|v - z|⌋ = max (⌊(C : ℝ)*v⌋ - (C : ℤ)*z) (⌊-((C : ℝ)*v)⌋ + (C : ℤ)*z) := by
  have he : (C : ℝ)*|v - z| = |(C : ℝ)*v - (((C : ℤ)*z : ℤ) : ℝ)| := by
    rw [Int.cast_mul, Int.cast_natCast, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) C)]
  rw [he, floor_abs_eq, Int.floor_sub_intCast, show -((C : ℝ)*v - (((C : ℤ)*z : ℤ) : ℝ)) = -((C : ℝ)*v) + (((C : ℤ)*z : ℤ) : ℝ) by ring, Int.floor_add_intCast]

/-- Absolute-polynomial bound for the dyadic radius dictionary on affine toral clocks. -/
theorem radbinDictionary (m l : ℕ) (hm : 0 < m) (hl : 0 < l) :
    ∃ T : Finset (Fin l → ℤ), T.card ≤ (128*(m+1)*(l+1))^37 ∧
      ∀ x y : ℝ, (fun i : Fin l => radbin m (x + (i.val : ℝ)*y)) ∈ T := by
  classical
  obtain ⟨S,hS,hnear⟩ := absMantDictionary hm hl
  let F := fineTable m l
  let C := m * zoomSize l
  let D := F ×ˢ (F ×ˢ (F ×ˢ S))
  let dec (p : (Fin l → ℤ) × (Fin l → ℤ) × (Fin l → ℤ) × (Fin l → ℤ)) (i : Fin l) : ℤ :=
    let g := max (p.1 i - (C : ℤ)*p.2.2.1 i) (p.2.1 i + (C : ℤ)*p.2.2.1 i)
    if (m : ℤ) ≤ g then mantbin m ((g : ℝ) / m) else p.2.2.2 i
  refine ⟨D.image dec, card_image_le.trans ?_, ?_⟩
  · simp only [D,card_product]
    have hF : F.card ≤ (dictBase m l)^7 := fineTable_card m l
    calc F.card * (F.card * (F.card * S.card)) ≤ (dictBase m l)^7*((dictBase m l)^7*((dictBase m l)^7*(dictBase m l)^16)) := by gcongr
      _ = (dictBase m l)^37 := by ring
  intro x y
  let u := slot (l := l) (fr x) (fr y)
  let q (i : Fin l) := round (u i)
  let r (i : Fin l) := |u i - (q i : ℝ)|
  have hlim (i : Fin l) : |(C : ℝ)*u i| ≤ fineLimit m l := by
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (reduced_bound x y i).1)]
    exact (mul_le_mul_of_nonneg_left (reduced_bound x y i).2 (Nat.cast_nonneg C)).trans (by exact_mod_cast (fineLimit_covers m l).1)
  obtain ⟨hPlus,hMinus⟩ := signedFloors_mem (fr x) (fr y) C hlim
  have hround (i : Fin l) : |u i + 1/2| ≤ fineLimit m l := by
    have he := reduced_bound x y i
    have hu : 0 ≤ u i ∧ u i ≤ l+1 := he
    rw [abs_of_nonneg (by linarith : 0 ≤ u i + 1/2)]
    have hh : (l : ℝ) + 2 ≤ fineLimit m l := by exact_mod_cast (fineLimit_covers m l).2.2.1
    linarith
  have hQ : q ∈ F := by
    simpa only [q,round_eq,one_mul] using offsetFloor_mem (m := m) (fr x) (fr y) 1 (1/2)
      (by simpa only [one_mul] using hround)
  obtain ⟨a,b,hab⟩ := near_affine_lifts (fr x) (fr y) q
  let w (i : Fin l) := mantbin m |slot a b i|
  let p := ((fun i : Fin l => ⌊(C : ℝ)*u i⌋), (fun i : Fin l => ⌊-((C : ℝ)*u i)⌋), q, w)
  refine mem_image.mpr ⟨p, mem_product.mpr ⟨hPlus, mem_product.mpr ⟨hMinus,mem_product.mpr ⟨hQ,hnear a b⟩⟩⟩, funext fun i => ?_⟩
  have hg : max (⌊(C : ℝ)*u i⌋ - (C : ℤ)*q i) (⌊-((C : ℝ)*u i)⌋ + (C : ℤ)*q i) =
      ⌊(m : ℝ)*((zoomSize l : ℝ)*r i)⌋ := by
    rw [← residual_floor]; congr 1; dsimp only [C,r]; push_cast; ring
  have hiff : (m : ℤ) ≤ ⌊(m : ℝ)*((zoomSize l : ℝ)*r i)⌋ ↔ 1 ≤ (zoomSize l : ℝ)*r i := by
    rw [Int.le_floor, Int.cast_natCast]; conv_lhs => lhs; rw [← mul_one (m : ℝ)]
    exact mul_le_mul_iff_right₀ (by exact_mod_cast hm)
  have htarget : radbin m (slot x y i) = mantbin m (r i) := congrArg (mantbin m) (reduced_radius x y i)
  change dec p i = radbin m (slot x y i)
  simp only [dec,p,hg,hiff,htarget]
  split_ifs with h
  · rw [mantbin_quantize hm h]
    have hK : (zoomSize l : ℝ) = (2 : ℝ)^(zoomExp l : ℤ) := by simp [zoomSize]
    rw [hK, mantbin_zpow_mul _ _ (abs_nonneg _)]
  · have he : u i - (q i : ℝ) = slot a b i := hab i (lt_of_not_ge h)
    simp only [w,r,he]

/-- On one uninterrupted `D`-coordinate chart, squared-radius shell words have a cubic
bound in the score range `D*R^2`, not a polynomial of degree `D`. -/
theorem chartShellDictionary (l D R : ℕ) :
    ∃ T : Finset (Fin l → ℤ), T.card ≤ 4*(l*(2*(D*R^2)+1)+1)^3 ∧
      ∀ x y : Fin D → ℝ, (∀ (i : Fin l) j, |x j + (i.val : ℝ)*y j| ≤ 1) →
        (fun i : Fin l => ⌊(R : ℝ)^2 * ∑ j, (x j + (i.val : ℝ)*y j)^2⌋) ∈ T := by
  obtain ⟨T,hT,hQ⟩ := quadraticFloorDictionary l (D*R^2)
  refine ⟨T,hT,?_⟩
  intro x y hchart
  let a := (R : ℝ)^2 * ∑ j, (x j)^2
  let b := (R : ℝ)^2 * ∑ j, 2*x j*y j
  let c := (R : ℝ)^2 * ∑ j, (y j)^2
  have he (t : ℝ) : (R : ℝ)^2 * ∑ j, (x j + t*y j)^2 = a + t*b + t^2*c := by
    have h (j : Fin D) : (x j + t*y j)^2 = (x j)^2 + t*(2*x j*y j) + t^2*(y j)^2 := by ring
    simp_rw [h]; dsimp only [a,b,c]; rw [sum_add_distrib, sum_add_distrib, ←mul_sum, ←mul_sum]; ring
  simp_rw [he]
  apply hQ
  intro i
  rw [← he]
  have hpos : 0 ≤ (R : ℝ)^2 * ∑ j, (x j + (i.val : ℝ)*y j)^2 := by positivity
  rw [abs_of_nonneg (Int.floor_nonneg.mpr hpos)]
  have hs : (∑ j, (x j + (i.val : ℝ)*y j)^2) ≤ D := by
    calc _ ≤ ∑ _j : Fin D, (1 : ℝ) := sum_le_sum fun j _ => by
           have h := hchart i j
           calc _ = |x j + (i.val : ℝ)*y j|^2 := (sq_abs _).symm
             _ ≤ (1:ℝ)^2 := by gcongr
             _ = _ := by norm_num
      _ = _ := by simp
  apply Int.floor_le_iff.mpr
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (R : ℝ))]

/-- Zip any `D` coordinate dictionaries into a dictionary with product cardinality. -/
theorem zipDictionary {ι D : Type*} [Fintype D] {α : D → Type*} (S : (j : D) → Finset (ι → α j)) :
    ∃ T : Finset (ι → (j : D) → α j), T.card ≤ ∏ j, (S j).card ∧
      ∀ w : ι → (j : D) → α j, (∀ j, (fun i => w i j) ∈ S j) → w ∈ T := by
  classical
  let dec (p : (j : D) → ι → α j) (i : ι) (j : D) := p j i
  refine ⟨(Fintype.piFinset S).image dec, card_image_le.trans (Fintype.card_piFinset S).le, ?_⟩
  exact fun w hw => mem_image.mpr ⟨fun j i => w i j, Fintype.mem_piFinset.mpr hw, rfl⟩

end LogCut
