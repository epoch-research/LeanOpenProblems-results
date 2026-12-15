import Submission.HN.WindingGrid
import Mathlib.Topology.Sets.Closeds

/-!
# The integer charge of a compact clopen part

Any compact set in an open buffer admits a finite dyadic rectangular neighborhood.
Applied to a clopen part of the obstacle this provides a representative for the
charge. The representation theorem uses the checked common subdivision, not a
Jordan-domain requirement or an assumption on coordinate projections of the obstacle.
-/

open Set Metric Topology TopologicalSpace
open scoped BigOperators unitInterval

namespace HN.Winding

noncomputable section

private theorem exists_finset_cells_of_bounded {W : Set Plane} (hW : Bornology.IsBounded W) (n : ℕ) :
    ∃ A : Finset Cell, ∀ z, z ∈ A ↔ (cell n z ∩ W).Nonempty := by
  classical
  obtain ⟨R, hR⟩ := hW.subset_ball (0 : Plane)
  let s : ℝ := (2 : ℝ)^n
  let J := Finset.Icc (⌊-R*s⌋ - 1) (⌈R*s⌉ : ℤ)
  refine ⟨(J ×ˢ J).filter (fun z ↦ (cell n z ∩ W).Nonempty), ?_⟩
  intro z
  simp only [Finset.mem_filter, Finset.mem_product, and_iff_right_iff_imp]
  rintro ⟨x, hx, hxW⟩
  have hb := hR hxW
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hb
  have hs : 0 < s := by positivity
  have h₁ (i : ℤ) (t : ℝ) (ht : t ∈ Icc (tick n i) (tick n (i+1))) (hr : dist t 0 < R) : i ∈ J := by
    rw [Real.dist_eq, sub_zero, abs_lt] at hr
    obtain ⟨hl,hu⟩ := ht
    change ((i : ℝ) / s ≤ t) at hl
    change (t ≤ ((i + 1 : ℤ) : ℝ) / s) at hu
    rw [div_le_iff₀ hs] at hl
    rw [le_div_iff₀ hs] at hu
    have hl' : (-R)*s ≤ ((i+1 : ℤ) : ℝ) := (mul_le_mul_of_nonneg_right hr.1.le hs.le).trans hu
    have hu' : (i : ℝ) ≤ R*s := hl.trans (mul_le_mul_of_nonneg_right hr.2.le hs.le)
    apply Finset.mem_Icc.mpr
    have hl₀ : ⌊-R*s⌋ ≤ i+1 := Int.cast_le.mp ((Int.floor_le _).trans hl')
    have hu₀ : i ≤ ⌈R*s⌉ := Int.cast_le.mp (hu'.trans (Int.le_ceil _))
    exact ⟨by omega, hu₀⟩
  exact ⟨h₁ z.1 x.1 hx.1 hb.1, h₁ z.2 x.2 hx.2 hb.2⟩

/-- Finite rectangular buffering inside an arbitrary open neighborhood. -/
theorem exists_patch_between {C₀ O : Set Plane} (hc : IsCompact C₀) (ho : IsOpen O) (hco : C₀ ⊆ O) :
    ∃ (n : ℕ) (A : Finset Cell), C₀ ⊆ interior (patch n A) ∧ patch n A ⊆ O := by
  obtain ⟨r, hr, hrO⟩ := hc.exists_thickening_subset_open ho hco
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (1/2 : ℝ)^n < r/2 := exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  rw [div_pow, one_pow] at hn
  let W := thickening (r/2) C₀
  obtain ⟨A, hA⟩ := exists_finset_cells_of_bounded hc.isBounded.thickening n
  have hW : W ⊆ patch n A := by
    intro x hx
    obtain ⟨z,hz⟩ := exists_mem_cell n x
    exact mem_patch.2 ⟨z, (hA z).2 ⟨x,hz,hx⟩, hz⟩
  refine ⟨n, A, fun x hx ↦ mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset
    (isOpen_thickening.mem_nhds (self_subset_thickening (by positivity : 0 < r/2) _ hx)) hW), ?_⟩
  intro x hx
  obtain ⟨z,hzA,hz⟩ := mem_patch.1 hx
  obtain ⟨y,hy,hyW⟩ := (hA z).1 hzA
  obtain ⟨w,hw,hyw⟩ := mem_thickening_iff.1 hyW
  apply hrO
  refine mem_thickening_iff.2 ⟨w,hw,?_⟩
  exact (dist_triangle x y w).trans_lt (by linarith only [dist_le_cell_width hz hy, hn, hyw])

private def cellOpen (n : ℕ) (z : Cell) : Set Plane :=
  Ioo (tick n z.1) (tick n (z.1 + 1)) ×ˢ Ioo (tick n z.2) (tick n (z.2 + 1))

private theorem closure_cellOpen (n : ℕ) (z : Cell) : closure (cellOpen n z) = cell n z := by
  unfold cellOpen cell
  rw [closure_prod_eq, closure_Ioo ((tick_strictMono n) (show z.1 < z.1+1 by omega)).ne,
    closure_Ioo ((tick_strictMono n) (show z.2 < z.2+1 by omega)).ne]

private theorem cell_eq_of_mem_cellOpen_mem_cell {n : ℕ} {z w : Cell} {x : Plane}
    (hz : x ∈ cellOpen n z) (hw : x ∈ cell n w) : z = w := by
  have H (i j : ℤ) (t : ℝ) (ht : t ∈ Ioo (tick n i) (tick n (i+1)))
      (h : t ∈ Icc (tick n j) (tick n (j+1))) : i = j := by
    have hj : tick n j < tick n (i+1) := h.1.trans_lt ht.2
    have hi : tick n i < tick n (j+1) := ht.1.trans_le h.2
    have hj' := (tick_strictMono n).lt_iff_lt.mp hj
    have hi' := (tick_strictMono n).lt_iff_lt.mp hi
    omega
  exact Prod.ext (H _ _ _ hz.1 hw.1) (H _ _ _ hz.2 hw.2)

/-- Every cell incident to an interior point of a patch is selected. -/
theorem mem_cells_of_mem_interior_patch {n : ℕ} {A : Finset Cell} {x : Plane} {z : Cell}
    (hx : x ∈ interior (patch n A)) (hz : x ∈ cell n z) : z ∈ A := by
  rw [← closure_cellOpen] at hz
  obtain ⟨y,hy,hy'⟩ := _root_.mem_closure_iff.1 hz _ isOpen_interior hx
  obtain ⟨w,hwA,hw⟩ := mem_patch.1 (interior_subset hy)
  exact (cell_eq_of_mem_cellOpen_mem_cell hy' hw).symm ▸ hwA

theorem Isolates.of_between {U C₀ : Set Plane} {n : ℕ} {A : Finset Cell}
    (h₀ : C₀ ⊆ interior (patch n A)) (h₁ : patch n A ⊆ U ∪ C₀) : Isolates U n A C₀ := by
  intro z x hx hu
  exact ⟨fun h ↦ (h₁ (mem_patch.2 ⟨z,h,hx⟩)).resolve_left hu,
    fun h ↦ mem_cells_of_mem_interior_patch (h₀ h) hx⟩

/-- An uncanceled horizontal side lies in the topological frontier of the patch. -/
theorem hside_subset_frontier_patch {n : ℕ} {A : Finset Cell} {z : Cell}
    (hz : (z ∈ A) ≠ (z ∈ A.map up)) : hside n z ⊆ frontier (patch n A) := by
  let w : Cell := (z.1,z.2-1)
  have hw : up w = z := by ext <;> simp [w]
  have hmem : z ∈ A.map up ↔ w ∈ A := by rw [← hw, Finset.mem_map']
  intro x hx
  have hxz := hside_subset_cell n z hx
  have hxw := hside_up_subset_cell n w (by rwa [hw])
  by_cases hza : z ∈ A
  · have hwa : w ∉ A := fun h ↦ hz (propext (iff_of_true hza (hmem.2 h)))
    exact ⟨subset_closure (mem_patch.2 ⟨z,hza,hxz⟩), fun h ↦ hwa (mem_cells_of_mem_interior_patch h hxw)⟩
  · have hwa : w ∈ A := by
      by_contra h; exact hz (propext (iff_of_false hza (fun he ↦ h (hmem.1 he))))
    exact ⟨subset_closure (mem_patch.2 ⟨w,hwa,hxw⟩), fun h ↦ hza (mem_cells_of_mem_interior_patch h hxz)⟩

/-- An uncanceled vertical side lies in the topological frontier of the patch. -/
theorem vside_subset_frontier_patch {n : ℕ} {A : Finset Cell} {z : Cell}
    (hz : (z ∈ A) ≠ (z ∈ A.map right)) : vside n z ⊆ frontier (patch n A) := by
  let w : Cell := (z.1-1,z.2)
  have hw : right w = z := by ext <;> simp [w]
  have hmem : z ∈ A.map right ↔ w ∈ A := by rw [← hw, Finset.mem_map']
  intro x hx
  have hxz := vside_subset_cell n z hx
  have hxw := vside_right_subset_cell n w (by rwa [hw])
  by_cases hza : z ∈ A
  · have hwa : w ∉ A := fun h ↦ hz (propext (iff_of_true hza (hmem.2 h)))
    exact ⟨subset_closure (mem_patch.2 ⟨z,hza,hxz⟩), fun h ↦ hwa (mem_cells_of_mem_interior_patch h hxw)⟩
  · have hwa : w ∈ A := by
      by_contra h; exact hz (propext (iff_of_false hza (fun he ↦ h (hmem.1 he))))
    exact ⟨subset_closure (mem_patch.2 ⟨w,hwa,hxw⟩), fun h ↦ hza (mem_cells_of_mem_interior_patch h hxz)⟩

private theorem hside_good_path {U : Set Plane} {n : ℕ} {z : Cell} (h : hside n z ⊆ U) :
    uIcc (tick n z.1) (tick n (z.1+1)) ⊆ horizontal (tick n z.2) ⁻¹' U := by
  intro x hx
  exact h ⟨x, by rwa [uIcc_of_le ((tick_strictMono _).monotone (show z.1 ≤ z.1+1 by omega))] at hx, rfl⟩

private theorem vside_good_path {U : Set Plane} {n : ℕ} {z : Cell} (h : vside n z ⊆ U) :
    uIcc (tick n z.2) (tick n (z.2+1)) ⊆ vertical (tick n z.1) ⁻¹' U := by
  intro x hx
  exact h ⟨x, by rwa [uIcc_of_le ((tick_strictMono _).monotone (show z.2 ≤ z.2+1 by omega))] at hx, rfl⟩

/-- The boundary cochain of a constant map on the frontier vanishes, regardless
of what happens in the cell interiors. -/
theorem boundaryCharge_zero_of_frontier_const {U C₀ : Set Plane} (f : C(U, Torus)) {n : ℕ}
    {A : Finset Cell} (hA : Isolates U n A C₀) (k : Torus)
    (hf : ∀ x : U, x.val ∈ frontier (patch n A) → f x = k) : boundaryCharge f n A = 0 := by
  let e : RectCochain := ⟨fun _ _ ↦ 0, fun _ _ ↦ 0⟩
  have he : gridSum e n A = 0 := by simp [gridSum, cellValue, RectCochain.rect, RectCochain.h, RectCochain.v, e]
  rw [boundaryCharge, ← he]
  apply gridSum_congr_sides
  · intro z hz
    have h := hside_good_path (hA.hside_good hz)
    change (rectCochain f).h _ _ _ = 0
    rw [rectCochain_h f h, lineImage_eq_comp]
    have hh : f.comp (linePath _ h) = .const I k := by
      ext t
      apply hf
      exact hside_subset_frontier_patch hz
        ⟨(intervalPath _ _ h t).val, by
          rw [← segment_eq_Icc ((tick_strictMono _).monotone (show z.1 ≤ z.1+1 by omega))]
          exact lineMap_mem_segment ℝ _ _ t.2, rfl⟩
    rw [hh, turn_const]
  · intro z hz
    have h := vside_good_path (hA.vside_good hz)
    change (rectCochain f).v _ _ _ = 0
    rw [rectCochain_v f h, lineImage_eq_comp]
    have hh : f.comp (linePath _ h) = .const I k := by
      ext t
      apply hf
      exact vside_subset_frontier_patch hz
        ⟨(intervalPath _ _ h t).val, by
          rw [← segment_eq_Icc ((tick_strictMono _).monotone (show z.2 ≤ z.2+1 by omega))]
          exact lineMap_mem_segment ℝ _ _ t.2, rfl⟩
    rw [hh, turn_const]

/-- A homotopy changes each boundary edge by the endpoint-track coboundary.
This proof applies to any chain with the indicated boundary clearance. -/
theorem boundaryCharge_eq_of_homotopic {U C₀ : Set Plane} {f g : C(U, Torus)} {n : ℕ}
    {A : Finset Cell} (hA : Isolates U n A C₀) (H : f.Homotopy g) :
    boundaryCharge f n A = boundaryCharge g n A := by
  classical
  let u (x : Plane) : ℤ := if hx : x ∈ U then turn (trace H ⟨x,hx⟩) else 0
  have hu (x : U) : u x = turn (trace H x) := dif_pos x.2
  have he : gridSum ((rectCochain g).subVertex u) n A = gridSum (rectCochain g) n A := by
    apply Finset.sum_congr rfl
    intro z _
    apply RectCochain.subVertex_rect
  rw [boundaryCharge, boundaryCharge, ← he]
  apply gridSum_congr_sides
  · intro z hz
    have h := hside_good_path (hA.hside_good hz)
    have hs := turn_comp_difference H (linePath _ h)
    rw [← lineImage_eq_comp, ← lineImage_eq_comp, ← rectCochain_h g h, ← rectCochain_h f h,
      ← hu, ← hu, linePath_zero_val, linePath_one_val] at hs
    simp only [horizontal_apply] at hs
    simp only [hValue, RectCochain.h, RectCochain.subVertex] at hs ⊢
    omega
  · intro z hz
    have h := vside_good_path (hA.vside_good hz)
    have hs := turn_comp_difference H (linePath _ h)
    rw [← lineImage_eq_comp, ← lineImage_eq_comp, ← rectCochain_v g h, ← rectCochain_v f h,
      ← hu, ← hu, linePath_zero_val, linePath_one_val] at hs
    simp only [vertical_apply] at hs
    simp only [vValue, RectCochain.v, RectCochain.subVertex] at hs ⊢
    omega

/-- Compact clopen part of the bad set, with relative openness expressed as
openness after adjoining the part to the map domain. -/
def Chargeable (U C₀ : Set Plane) : Prop := IsCompact C₀ ∧ C₀ ⊆ Uᶜ ∧ IsOpen (U ∪ C₀)

theorem Chargeable.exists_isolator {U C₀ : Set Plane} (h : Chargeable U C₀) :
    ∃ (n : ℕ) (A : Finset Cell), Isolates U n A C₀ := by
  obtain ⟨n,A,h₀,h₁⟩ := exists_patch_between h.1 h.2.2 subset_union_right
  exact ⟨n,A,Isolates.of_between h₀ h₁⟩

/-- Integer charge of the clopen part. -/
def charge {U C₀ : Set Plane} (f : C(U, Torus)) (h : Chargeable U C₀) : ℤ :=
  boundaryCharge f h.exists_isolator.choose h.exists_isolator.choose_spec.choose

/-- Evaluate the charge on *any* isolating rectangular cell chain. -/
theorem charge_eq_boundaryCharge {U C₀ : Set Plane} (f : C(U, Torus)) (h : Chargeable U C₀)
    {n : ℕ} {A : Finset Cell} (hA : Isolates U n A C₀) : charge f h = boundaryCharge f n A :=
  boundaryCharge_eq_common f h.exists_isolator.choose_spec.choose_spec hA

theorem charge_eq_of_homotopic {U C₀ : Set Plane} {f g : C(U, Torus)} (h : Chargeable U C₀)
    (H : f.Homotopic g) : charge f h = charge g h := by
  obtain ⟨n,A,hA⟩ := h.exists_isolator
  obtain ⟨H⟩ := H
  rw [charge_eq_boundaryCharge f h hA, charge_eq_boundaryCharge g h hA]
  exact boundaryCharge_eq_of_homotopic hA H

/-- A patch frontier on which an edge character is constant has zero charge. -/
theorem charge_zero_of_frontier_const {U C₀ : Set Plane} (f : C(U, Torus)) (h : Chargeable U C₀)
    {n : ℕ} {A : Finset Cell} (hA : Isolates U n A C₀) (k : Torus)
    (hf : ∀ x : U, x.val ∈ frontier (patch n A) → f x = k) : charge f h = 0 := by
  rw [charge_eq_boundaryCharge f h hA]
  exact boundaryCharge_zero_of_frontier_const f hA k hf

@[simp] theorem charge_empty {U : Set Plane} (f : C(U, Torus)) (h : Chargeable U ∅) : charge f h = 0 := by
  rw [charge_eq_boundaryCharge f h (n := 0) (A := ∅) (fun _ _ _ _ ↦ by simp)]
  simp [boundaryCharge, gridSum]

theorem Chargeable.union {U C₀ C₁ : Set Plane} (h₀ : Chargeable U C₀) (h₁ : Chargeable U C₁) :
    Chargeable U (C₀ ∪ C₁) :=
  ⟨h₀.1.union h₁.1, union_subset h₀.2.1 h₁.2.1, by
    have he : U ∪ (C₀ ∪ C₁) = (U ∪ C₀) ∪ (U ∪ C₁) := by
      ext x
      simp [or_assoc, or_left_comm]
    rw [he]
    exact h₀.2.2.union h₁.2.2⟩

theorem charge_union {U C₀ C₁ : Set Plane} (f : C(U, Torus)) (h₀ : Chargeable U C₀)
    (h₁ : Chargeable U C₁) (hd : Disjoint C₀ C₁) : charge f (h₀.union h₁) = charge f h₀ + charge f h₁ := by
  obtain ⟨n,A,hA⟩ := h₀.exists_isolator
  obtain ⟨m,B,hB⟩ := h₁.exists_isolator
  obtain ⟨A',hA',_⟩ := hA.exists_refine (le_max_left n m) (rectCochain f)
  obtain ⟨B',hB',_⟩ := hB.exists_refine (le_max_right n m) (rectCochain f)
  have hu : Isolates U (max n m) (A' ∪ B') (C₀ ∪ C₁) := by
    intro z x hx hu
    rw [Finset.mem_union, Set.mem_union, hA' z x hx hu, hB' z x hx hu]
  rw [charge_eq_boundaryCharge f _ hu, charge_eq_boundaryCharge f _ hA', charge_eq_boundaryCharge f _ hB']
  unfold boundaryCharge gridSum
  have hzero : (∑ z ∈ A' ∩ B', cellValue (rectCochain f) (max n m) z) = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    apply cellValue_eq_zero f
    intro x hx
    by_contra hf
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hz
    exact Set.disjoint_left.mp hd ((hA' z x hx hf).1 ha) ((hB' z x hx hf).1 hb)
  have hs := Finset.sum_union_inter (s₁ := A') (s₂ := B') (f := cellValue (rectCochain f) (max n m))
  rw [hzero, add_zero] at hs
  exact hs

/-- A charge can be restricted to a named compact obstacle in an open window. -/
theorem chargeable_clopen {O X : Set Plane} (ho : IsOpen O) (hX : IsCompact X) (hxo : X ⊆ O)
    (C₀ : Clopens X) : Chargeable (O \ X) (Subtype.val '' (C₀ : Set X)) := by
  let : CompactSpace X := isCompact_iff_compactSpace.mp hX
  have h₁ : IsCompact (Subtype.val '' (C₀ : Set X)) :=
    C₀.isClosed.isCompact.image continuous_subtype_val
  have h₂ : IsCompact (Subtype.val '' ((C₀ : Set X)ᶜ)) :=
    C₀.isOpen.isClosed_compl.isCompact.image continuous_subtype_val
  refine ⟨h₁, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩ hx
    exact hx.2 x.2
  · have he : (O \ X) ∪ (Subtype.val '' (C₀ : Set X)) = O \ (Subtype.val '' ((C₀ : Set X)ᶜ)) := by
      ext x
      constructor
      · rintro (⟨hx,hxX⟩ | ⟨y,hy,rfl⟩)
        · exact ⟨hx, fun ⟨y,_,hy⟩ ↦ hxX (hy ▸ y.2)⟩
        · refine ⟨hxo y.2, ?_⟩
          rintro ⟨z,hz,he⟩
          exact hz ((Subtype.ext he).symm ▸ hy)
      · rintro ⟨hx, hbad⟩
        by_cases hh : x ∈ X
        · exact Or.inr ⟨⟨x,hh⟩, by by_contra! hn; exact hbad ⟨⟨x,hh⟩,hn,rfl⟩, rfl⟩
        · exact Or.inl ⟨hx,hh⟩
    rw [he]
    exact ho.sdiff h₂.isClosed

def chargeOnClopens {O X : Set Plane} (ho : IsOpen O) (hX : IsCompact X) (hxo : X ⊆ O)
    (f : C(↥(O \ X), Torus)) (C₀ : Clopens X) : ℤ := charge f (chargeable_clopen ho hX hxo C₀)

@[simp] theorem chargeOnClopens_bot {O X : Set Plane} (ho : IsOpen O) (hX : IsCompact X) (hxo : X ⊆ O)
    (f : C(↥(O \ X), Torus)) : chargeOnClopens ho hX hxo f ⊥ = 0 := by
  unfold chargeOnClopens
  generalize (chargeable_clopen ho hX hxo (⊥ : Clopens X)) = h
  revert h
  simp only [Clopens.coe_bot, Set.image_empty]
  exact charge_empty f

theorem chargeOnClopens_sup {O X : Set Plane} (ho : IsOpen O) (hX : IsCompact X) (hxo : X ⊆ O)
    (f : C(↥(O \ X), Torus)) {C₀ C₁ : Clopens X} (hd : Disjoint C₀ C₁) :
    chargeOnClopens ho hX hxo f (C₀ ⊔ C₁) = chargeOnClopens ho hX hxo f C₀ + chargeOnClopens ho hX hxo f C₁ := by
  unfold chargeOnClopens
  have he : Subtype.val '' ((C₀ ⊔ C₁ : Clopens X) : Set X) =
      (Subtype.val '' (C₀ : Set X)) ∪ (Subtype.val '' (C₁ : Set X)) := image_union _ _ _
  have hd' : Disjoint (Subtype.val '' (C₀ : Set X)) (Subtype.val '' (C₁ : Set X)) :=
    (Set.disjoint_image_iff Subtype.val_injective).2 (by exact_mod_cast hd)
  generalize (chargeable_clopen ho hX hxo (C₀ ⊔ C₁)) = h
  revert h
  rw [he]
  intro h
  exact charge_union f (chargeable_clopen ho hX hxo C₀) (chargeable_clopen ho hX hxo C₁) hd'

end
end HN.Winding
