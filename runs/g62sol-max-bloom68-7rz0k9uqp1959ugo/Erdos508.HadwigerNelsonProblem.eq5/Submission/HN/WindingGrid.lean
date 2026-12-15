import Submission.HN.WindingGridEdge
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Oriented grid boundaries and common rectangular subdivision

We use dyadic grids, which suffice to isolate any compact clopen part of a relatively
closed obstacle. A refinement subdivides each old rectangle into four. Rectangles
can meet the obstacle in their interior or on their internal sides. The boundary
formula cancels the internal sides *before* any assertion that a path avoids it.
-/

open Set Topology Metric
open scoped BigOperators

namespace HN.Winding

noncomputable section

abbrev Cell := ℤ × ℤ

def tick (n : ℕ) (i : ℤ) : ℝ := (i : ℝ) / (2 : ℝ)^n

theorem tick_strictMono (n : ℕ) : StrictMono (tick n) := fun i j h ↦
  div_lt_div_of_pos_right (Int.cast_lt.mpr h) (by positivity)

@[simp] theorem tick_double (n : ℕ) (i : ℤ) : tick (n + 1) (2 * i) = tick n i := by
  simp only [tick, Int.cast_mul, Int.cast_ofNat, pow_succ]
  field_simp

theorem tick_width (n : ℕ) (i : ℤ) : tick n (i+1) - tick n i = 1 / (2 : ℝ)^n := by
  rw [tick, tick, ← sub_div]
  push_cast
  ring

/-- An oriented finite cell union is represented by its selected cells. -/
def cell (n : ℕ) (z : Cell) : Set Plane :=
  Icc (tick n z.1) (tick n (z.1 + 1)) ×ˢ Icc (tick n z.2) (tick n (z.2 + 1))

def patch (n : ℕ) (A : Finset Cell) : Set Plane := ⋃ z ∈ A, cell n z

theorem isCompact_cell (n : ℕ) (z : Cell) : IsCompact (cell n z) := isCompact_Icc.prod isCompact_Icc

theorem isCompact_patch (n : ℕ) (A : Finset Cell) : IsCompact (patch n A) :=
  A.finite_toSet.isCompact_biUnion (fun z _ ↦ isCompact_cell n z)

theorem mem_patch {n : ℕ} {A : Finset Cell} {x : Plane} :
    x ∈ patch n A ↔ ∃ z ∈ A, x ∈ cell n z := by simp [patch]

theorem exists_mem_cell (n : ℕ) (x : Plane) : ∃ z, x ∈ cell n z := by
  let s : ℝ := (2 : ℝ)^n
  have hs : 0 < s := by positivity
  have h (t : ℝ) : t ∈ Icc (tick n ⌊t * s⌋) (tick n (⌊t * s⌋ + 1)) := by
    change (⌊t*s⌋ : ℝ) / s ≤ t ∧ t ≤ ((⌊t*s⌋ + 1 : ℤ) : ℝ) / s
    rw [div_le_iff₀ hs, le_div_iff₀ hs, Int.cast_add, Int.cast_one]
    exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  exact ⟨(⌊x.1*s⌋,⌊x.2*s⌋), h x.1, h x.2⟩

theorem dist_le_cell_width {n : ℕ} {z : Cell} {x y : Plane} (hx : x ∈ cell n z) (hy : y ∈ cell n z) :
    dist x y ≤ 1 / (2 : ℝ)^n := by
  rw [Prod.dist_eq]
  apply max_le
  · rw [Real.dist_eq, abs_le]
    have hw := tick_width n z.1
    exact ⟨by linarith only [hx.1.1,hy.1.2,hw], by linarith only [hx.1.2,hy.1.1,hw]⟩
  · rw [Real.dist_eq, abs_le]
    have hw := tick_width n z.2
    exact ⟨by linarith only [hx.2.1,hy.2.2,hw], by linarith only [hx.2.2,hy.2.1,hw]⟩

def child (z : Cell) (q : Fin 2 × Fin 2) : Cell := (2 * z.1 + q.1.val, 2 * z.2 + q.2.val)

def parent (z : Cell) : Cell := (z.1 / 2, z.2 / 2)

@[simp] theorem parent_child (z : Cell) (q : Fin 2 × Fin 2) : parent (child z q) = z := by
  have h₁ := q.1.isLt
  have h₂ := q.2.isLt
  apply Prod.ext <;> simp only [parent,child] <;> omega

private theorem child_injective : Function.Injective (fun p : Cell × (Fin 2 × Fin 2) ↦ child p.1 p.2) := by
  rintro ⟨z,q⟩ ⟨z',q'⟩ h
  have hz : z = z' := by simpa using congrArg parent h
  subst z'
  congr 1
  apply Prod.ext <;> apply Fin.ext
  · have he := congrArg Prod.fst h
    simp only [child] at he
    omega
  · have he := congrArg Prod.snd h
    simp only [child] at he
    omega

def refineCells (A : Finset Cell) : Finset Cell :=
  (A ×ˢ (Finset.univ : Finset (Fin 2 × Fin 2))).map ⟨_, child_injective⟩

theorem mem_refineCells {A : Finset Cell} {z : Cell} : z ∈ refineCells A ↔ parent z ∈ A := by
  unfold refineCells
  simp only [Finset.mem_map, Finset.mem_product, Finset.mem_univ, and_true, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨z,q⟩, hz, rfl⟩
    simpa using hz
  · intro hz
    let q₁ : Fin 2 := ⟨(z.1 % 2).toNat, by omega⟩
    let q₂ : Fin 2 := ⟨(z.2 % 2).toNat, by omega⟩
    refine ⟨(parent z, (q₁,q₂)), hz, ?_⟩
    apply Prod.ext <;> simp only [child,parent,q₁,q₂] <;> omega

theorem cell_child_subset (n : ℕ) (z : Cell) (q : Fin 2 × Fin 2) : cell (n+1) (child z q) ⊆ cell n z := by
  have h (i : ℤ) (j : Fin 2) :
      Icc (tick (n+1) (2*i+j.val)) (tick (n+1) (2*i+j.val+1)) ⊆ Icc (tick n i) (tick n (i+1)) := by
    have hj := j.isLt
    rw [← tick_double n i, ← tick_double n (i+1)]
    exact Icc_subset_Icc ((tick_strictMono _).monotone (by omega)) ((tick_strictMono _).monotone (by omega))
  exact prod_mono (h z.1 q.1) (h z.2 q.2)

theorem cell_subset_parent (n : ℕ) (z : Cell) : cell (n+1) z ⊆ cell n (parent z) := by
  have hz : z ∈ refineCells {parent z} := mem_refineCells.2 (Finset.mem_singleton_self _)
  obtain ⟨⟨z',q⟩, hz', hh⟩ := Finset.mem_map.mp hz
  simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true] at hz'
  change child z' q = z at hh
  subst z'
  rw [← hh]
  simpa only [parent_child] using cell_child_subset n (parent z) q

def cellValue (d : RectCochain) (n : ℕ) (z : Cell) : ℤ :=
  d.rect (tick n z.1) (tick n (z.1+1)) (tick n z.2) (tick n (z.2+1))

def gridSum (d : RectCochain) (n : ℕ) (A : Finset Cell) : ℤ := ∑ z ∈ A, cellValue d n z

theorem gridSum_refine (d : RectCochain) (n : ℕ) (A : Finset Cell) :
    gridSum d (n+1) (refineCells A) = gridSum d n A := by
  unfold gridSum refineCells
  rw [Finset.sum_map, Finset.sum_product]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, Fintype.sum_prod_type, Fin.sum_univ_two, cellValue, child,
    Fin.val_zero, Fin.val_one, Int.ofNat_zero, Int.ofNat_one, add_zero, tick_double]
  have hx : 2*z.1+1+1 = 2*(z.1+1) := by omega
  have hy : 2*z.2+1+1 = 2*(z.2+1) := by omega
  rw [hx, hy, tick_double, tick_double,
    d.rect_split_x (tick n z.1) (tick (n+1) (2*z.1+1)) (tick n (z.1+1)),
    d.rect_split_y _ _ (tick n z.2) (tick (n+1) (2*z.2+1)) (tick n (z.2+1)),
    d.rect_split_y _ _ (tick n z.2) (tick (n+1) (2*z.2+1)) (tick n (z.2+1))]

def up : Cell ↪ Cell := ⟨fun z ↦ (z.1, z.2+1), by
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  simp_all⟩

def right : Cell ↪ Cell := ⟨fun z ↦ (z.1+1, z.2), by
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  simp_all⟩

@[simp] theorem up_apply (z : Cell) : up z = (z.1,z.2+1) := rfl

@[simp] theorem right_apply (z : Cell) : right z = (z.1+1,z.2) := rfl

def hside (n : ℕ) (z : Cell) : Set Plane :=
  horizontal (tick n z.2) '' Icc (tick n z.1) (tick n (z.1 + 1))

def vside (n : ℕ) (z : Cell) : Set Plane :=
  vertical (tick n z.1) '' Icc (tick n z.2) (tick n (z.2 + 1))

theorem hside_subset_cell (n : ℕ) (z : Cell) : hside n z ⊆ cell n z := by
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨ha, le_rfl, (tick_strictMono _).monotone (by omega)⟩

theorem vside_subset_cell (n : ℕ) (z : Cell) : vside n z ⊆ cell n z := by
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨⟨le_rfl, (tick_strictMono _).monotone (by omega)⟩, ha⟩

theorem hside_up_subset_cell (n : ℕ) (z : Cell) : hside n (up z) ⊆ cell n z := by
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨ha, (tick_strictMono _).monotone (show z.2 ≤ z.2+1 by omega), le_rfl⟩

theorem vside_right_subset_cell (n : ℕ) (z : Cell) : vside n (right z) ⊆ cell n z := by
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨⟨(tick_strictMono _).monotone (show z.1 ≤ z.1+1 by omega), le_rfl⟩, ha⟩

def hValue (d : RectCochain) (n : ℕ) (z : Cell) : ℤ := d.h (tick n z.2) (tick n z.1) (tick n (z.1+1))

def vValue (d : RectCochain) (n : ℕ) (z : Cell) : ℤ := d.v (tick n z.1) (tick n z.2) (tick n (z.2+1))

private theorem sum_sdiff_sub {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℤ) :
    (∑ z ∈ A, f z) - (∑ z ∈ B, f z) = (∑ z ∈ A \ B, f z) - (∑ z ∈ B \ A, f z) := by
  have ha := Finset.sum_sdiff (f := f) (Finset.inter_subset_left (s₁ := A) (s₂ := B))
  have hb := Finset.sum_sdiff (f := f) (Finset.inter_subset_right (s₁ := A) (s₂ := B))
  have h₁ : A \ (A ∩ B) = A \ B := by ext z; simp
  have h₂ : B \ (A ∩ B) = B \ A := by ext z; simp
  rw [h₁] at ha
  rw [h₂] at hb
  omega

/-- Internal sides cancel, including those on which the actual circle map may
not be defined. Four disjoint-in-each-direction classes give the signs. -/
theorem gridSum_eq_boundary (d : RectCochain) (n : ℕ) (A : Finset Cell) :
    gridSum d n A =
      ((∑ z ∈ A \ A.map up, hValue d n z) - (∑ z ∈ A.map up \ A, hValue d n z)) +
      ((∑ z ∈ A.map right \ A, vValue d n z) - (∑ z ∈ A \ A.map right, vValue d n z)) := by
  rw [← sum_sdiff_sub, ← sum_sdiff_sub, Finset.sum_map, Finset.sum_map]
  unfold gridSum
  simp only [cellValue, RectCochain.rect, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  change _ = ((∑ z ∈ A, hValue d n z) - ∑ z ∈ A, hValue d n (up z)) +
    ((∑ z ∈ A, vValue d n (right z)) - ∑ z ∈ A, vValue d n z)
  simp only [hValue, vValue, up_apply, right_apply]
  abel

/-- A selected patch with no bad point ambiguously on its exterior grid boundary.
If a bad point lies on a grid line, all incident cells make the same choice. -/
def Isolates (U : Set Plane) (n : ℕ) (A : Finset Cell) (C₀ : Set Plane) : Prop :=
  ∀ z : Cell, ∀ x ∈ cell n z, x ∉ U → (z ∈ A ↔ x ∈ C₀)

theorem Isolates.refine {U C₀ : Set Plane} {n : ℕ} {A : Finset Cell} (h : Isolates U n A C₀) :
    Isolates U (n+1) (refineCells A) C₀ := fun z x hx hu ↦
  mem_refineCells.trans (h (parent z) x (cell_subset_parent n z hx) hu)

theorem Isolates.hside_good {U C₀ : Set Plane} {n : ℕ} {A : Finset Cell} (h : Isolates U n A C₀)
    {z : Cell} (hz : (z ∈ A) ≠ (z ∈ A.map up)) : hside n z ⊆ U := by
  intro x hx
  by_contra hxU
  let w : Cell := (z.1,z.2-1)
  have hw : up w = z := by ext <;> simp [w]
  have hmem : z ∈ A.map up ↔ w ∈ A := by rw [← hw, Finset.mem_map']
  have he := h z x (hside_subset_cell n z hx) hxU
  have he' := h w x (hside_up_subset_cell n w (by rwa [hw])) hxU
  exact hz (propext (he.trans (he'.symm.trans hmem.symm)))

theorem Isolates.vside_good {U C₀ : Set Plane} {n : ℕ} {A : Finset Cell} (h : Isolates U n A C₀)
    {z : Cell} (hz : (z ∈ A) ≠ (z ∈ A.map right)) : vside n z ⊆ U := by
  intro x hx
  by_contra hxU
  let w : Cell := (z.1-1,z.2)
  have hw : right w = z := by ext <;> simp [w]
  have hmem : z ∈ A.map right ↔ w ∈ A := by rw [← hw, Finset.mem_map']
  have he := h z x (vside_subset_cell n z hx) hxU
  have he' := h w x (vside_right_subset_cell n w (by rwa [hw])) hxU
  exact hz (propext (he.trans (he'.symm.trans hmem.symm)))

theorem gridSum_congr_sides {d e : RectCochain} {n : ℕ} {A : Finset Cell}
    (hh : ∀ z, (z ∈ A) ≠ (z ∈ A.map up) → hValue d n z = hValue e n z)
    (hv : ∀ z, (z ∈ A) ≠ (z ∈ A.map right) → vValue d n z = vValue e n z) :
    gridSum d n A = gridSum e n A := by
  rw [gridSum_eq_boundary, gridSum_eq_boundary]
  -- Use membership/nonmembership in the two neighboring selections separately.
  have H (F F' : Cell → ℤ) (B : Finset Cell)
      (h : ∀ z, (z ∈ A) ≠ (z ∈ B) → F z = F' z) :
      (∑ z ∈ A \ B, F z) = (∑ z ∈ A \ B, F' z) ∧
      (∑ z ∈ B \ A, F z) = (∑ z ∈ B \ A, F' z) := by
    constructor <;> apply Finset.sum_congr rfl <;> intro z hz <;> apply h z
    · exact fun he ↦ (Finset.mem_sdiff.mp hz).2 (he ▸ (Finset.mem_sdiff.mp hz).1)
    · exact fun he ↦ (Finset.mem_sdiff.mp hz).2 (he.symm ▸ (Finset.mem_sdiff.mp hz).1)
  obtain ⟨h₀,h₁⟩ := H _ _ _ hh
  obtain ⟨v₀,v₁⟩ := H _ _ _ hv
  rw [h₀,h₁,v₀,v₁]

def boundaryCharge {U : Set Plane} (f : C(U, Torus)) (n : ℕ) (A : Finset Cell) : ℤ :=
  gridSum (rectCochain f) n A

theorem cellValue_eq_zero {U : Set Plane} (f : C(U, Torus)) {n : ℕ} {z : Cell}
    (h : cell n z ⊆ U) : cellValue (rectCochain f) n z = 0 := by
  apply rectCochain_rect_zero
  simpa only [cell, uIcc_of_le ((tick_strictMono n).monotone (show z.1 ≤ z.1+1 by omega)),
    uIcc_of_le ((tick_strictMono n).monotone (show z.2 ≤ z.2+1 by omega))] using h

theorem boundaryCharge_eq_same_grid {U C₀ : Set Plane} (f : C(U, Torus)) {n : ℕ} {A B : Finset Cell}
    (hA : Isolates U n A C₀) (hB : Isolates U n B C₀) : boundaryCharge f n A = boundaryCharge f n B := by
  have hz (z : Cell) (hz : (z ∈ A) ≠ (z ∈ B)) : cellValue (rectCochain f) n z = 0 := by
    apply cellValue_eq_zero f
    intro x hx
    by_contra hxu
    exact hz (propext ((hA z x hx hxu).trans (hB z x hx hxu).symm))
  have h := sum_sdiff_sub A B (cellValue (rectCochain f) n)
  have h₁ : (∑ z ∈ A \ B, cellValue (rectCochain f) n z) = 0 := by
    apply Finset.sum_eq_zero
    intro z hz'
    exact hz z (fun he ↦ (Finset.mem_sdiff.mp hz').2 (he ▸ (Finset.mem_sdiff.mp hz').1))
  have h₂ : (∑ z ∈ B \ A, cellValue (rectCochain f) n z) = 0 := by
    apply Finset.sum_eq_zero
    intro z hz'
    exact hz z (fun he ↦ (Finset.mem_sdiff.mp hz').2 (he.symm ▸ (Finset.mem_sdiff.mp hz').1))
  rw [h₁, h₂, sub_self, sub_eq_zero] at h
  exact h

theorem Isolates.exists_refine {U C₀ : Set Plane} {n m : ℕ} {A : Finset Cell} (hnm : n ≤ m)
    (h : Isolates U n A C₀) (d : RectCochain) :
    ∃ B : Finset Cell, Isolates U m B C₀ ∧ gridSum d m B = gridSum d n A := by
  induction m, hnm using Nat.le_induction with
  | base => exact ⟨A,h,rfl⟩
  | succ k hk ih =>
    obtain ⟨B,hB,hval⟩ := ih
    exact ⟨refineCells B,hB.refine,(gridSum_refine d k B).trans hval⟩

/-- Common rectangular subdivision, without having to parametrize the boundary
as a disjoint union of Jordan curves. -/
theorem boundaryCharge_eq_common {U C₀ : Set Plane} (f : C(U, Torus)) {n m : ℕ} {A B : Finset Cell}
    (hA : Isolates U n A C₀) (hB : Isolates U m B C₀) : boundaryCharge f n A = boundaryCharge f m B := by
  obtain ⟨A',hA',hvA⟩ := hA.exists_refine (le_max_left n m) (rectCochain f)
  obtain ⟨B',hB',hvB⟩ := hB.exists_refine (le_max_right n m) (rectCochain f)
  exact hvA.symm.trans ((boundaryCharge_eq_same_grid f hA' hB').trans hvB)

end
end HN.Winding
