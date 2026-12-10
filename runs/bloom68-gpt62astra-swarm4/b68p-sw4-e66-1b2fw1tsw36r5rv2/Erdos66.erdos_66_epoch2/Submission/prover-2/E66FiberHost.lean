import Submission.E66BadFiber

/-! # Geometric and orientation adapters for mixed near fiber counting -/

noncomputable section
namespace E66BadFiber
open E66Layout Finset

/-- Remaining physical slots in an endpoint's own snapshot. Select any subset of
these as explicit raw native windows; all the rest remain implicit free bits. -/
def rawSlots (L : Layout) (C : Finset Link) := L.slots \ (C.image Link.xs ∪ C.image Link.ys)

private theorem slots_tiling {L : Layout} (h : L.Regular) : Layout.IsTiling L.slots 0 (2*L.half) := by
  have bounds (s : Slot) (hs : s ∈ L.slots) : 0 < s.bits ∧ 0 ≤ s.start ∧ s.stop ≤ 2*L.half := by
    rcases mem_union.mp hs with hx | hy
    · have hh := h.xpos.1 s hx; exact ⟨hh.1, hh.2.1, by omega⟩
    · have hh := h.ypos.1 s hy; exact ⟨hh.1, Nat.zero_le _, hh.2.2⟩
  refine ⟨bounds,?_⟩
  intro j _ hj
  by_cases lo : j < L.half
  · obtain ⟨s,hs,uniq⟩ := h.xpos.2 j (Nat.zero_le _) lo
    refine ⟨s,⟨mem_union_left _ hs.1,hs.2⟩,?_⟩
    intro v hv
    rcases mem_union.mp hv.1 with hx | hy
    · exact uniq v ⟨hx,hv.2⟩
    · have := (h.ypos.1 v hy).2.1; have := hv.2.1; omega
  · obtain ⟨s,hs,uniq⟩ := h.ypos.2 j (by omega) hj
    refine ⟨s,⟨mem_union_right _ hs.1,hs.2⟩,?_⟩
    intro v hv
    rcases mem_union.mp hv.1 with hx | hy
    · have := (h.xpos.1 v hx).2.2; have := hv.2.2; omega
    · exact uniq v ⟨hy,hv.2⟩

/-- `Chart.placed` from ordinary endpoint regularity. This works with different
layouts on the other endpoint and any subset of the displayed raw slots. -/
theorem placed_of_regular {L : Layout} (h : L.Regular) {C : Finset Link} {R : Finset Slot}
    (hC : C ⊆ L.links) (hR : R ⊆ rawSlots L C) {T : ℕ} (hT : 2*L.half ≤ T) :
    E66BitCylinder.Placed T (@window C R) := by
  have xmem (e : C) : e.val.xs ∈ L.xslots := mem_image_of_mem _ (hC e.property)
  have ymem (e : C) : e.val.ys ∈ L.yslots := mem_image_of_mem _ (hC e.property)
  have noxy (e f : C) : e.val.xs ≠ f.val.ys := by
    intro hf
    have hx := h.xpos.1 _ (xmem e)
    have hy := h.ypos.1 _ (ymem f)
    rw [hf] at hx; unfold Slot.stop at hx; omega
  have nrx (e : C) (r : R) : e.val.xs ≠ r.val := by
    rintro he; exact (mem_sdiff.mp (hR r.property)).2 (he ▸ mem_union_left _ (mem_image_of_mem _ e.property))
  have nry (e : C) (r : R) : e.val.ys ≠ r.val := by
    rintro he; exact (mem_sdiff.mp (hR r.property)).2 (he ▸ mem_union_right _ (mem_image_of_mem _ e.property))
  have inj : Function.Injective (@window C R) := by
    rintro (e| (e|r)) (f| (f|v)) he
    · exact congrArg Sum.inl (Subtype.ext (h.xmono (hC e.property) (hC f.property) he))
    · exact False.elim (noxy e f he)
    · exact False.elim (nrx e v he)
    · exact False.elim (noxy f e he.symm)
    · exact congrArg (fun i ↦ Sum.inr (Sum.inl i)) (Subtype.ext (h.ymono (hC e.property) (hC f.property) he))
    · exact False.elim (nry e v he)
    · exact False.elim (nrx f r he.symm)
    · exact False.elim (nry f r he.symm)
    · exact congrArg (fun i ↦ Sum.inr (Sum.inr i)) (Subtype.ext he)
  have mem (i : Index C R) : window i ∈ L.slots := by
    rcases i with e | (e|r)
    · exact mem_union_left _ (xmem e)
    · exact mem_union_right _ (ymem e)
    · exact (mem_sdiff.mp (hR r.property)).1
  have ht := slots_tiling h
  refine ⟨fun i ↦ (ht.1 _ (mem i)).2.2.trans hT,?_⟩
  intro i j hij
  by_contra! hov
  let k := max (window i).start (window j).start
  have hi : (window i).contains k := ⟨le_max_left ..,max_lt (by have := (ht.1 _ (mem i)).1; unfold Slot.stop; omega) hov.1⟩
  have hj : (window j).contains k := ⟨le_max_right ..,max_lt hov.2 (by have := (ht.1 _ (mem j)).1; unfold Slot.stop; omega)⟩
  exact hij (inj ((ht.2 k (Nat.zero_le _) (hi.2.trans_le (ht.1 _ (mem i)).2.2)).unique ⟨mem i,hi⟩ ⟨mem j,hj⟩))

/-- In the full complementary native raw family, *every* endpoint slot can be
flagged. No assertion that the other era has the same boundaries is used. -/
theorem exists_window {L : Layout} (C : Finset Link) {s : Slot} (hs : s ∈ L.slots) :
    ∃ i : Index C (rawSlots L C), window i = s := by
  by_cases hx : s ∈ C.image Link.xs
  · obtain ⟨e,he,h⟩ := mem_image.mp hx; exact ⟨.inl ⟨e,he⟩,h⟩
  by_cases hy : s ∈ C.image Link.ys
  · obtain ⟨e,he,h⟩ := mem_image.mp hy; exact ⟨.inr (.inl ⟨e,he⟩),h⟩
  exact ⟨.inr (.inr ⟨s,mem_sdiff.mpr ⟨hs,by simpa only [mem_union,not_or] using And.intro hx hy⟩⟩),rfl⟩

theorem exists_bottom_window {L : Layout} (h : L.Regular) (hh : 0 < L.half) (C : Finset Link) :
    ∃ i : Index C (rawSlots L C), (window i).start = 0 := by
  obtain ⟨s,hs,_⟩ := (slots_tiling h).2 0 (Nat.zero_le _) (by omega)
  obtain ⟨i,eq⟩ := exists_window C hs.1
  exact ⟨i,eq ▸ Nat.eq_zero_of_le_zero hs.2.1⟩

namespace Chart
variable {P : SitePlan} (D : Chart P)

/-- Swap the roles and install the *other* endpoint's native raw windows. The
larger common grid is retained, not replaced by the smaller clipped block. -/
def other (K : ℕ) (R : Finset Slot) (hr : E66BitCylinder.Placed D.T (@window D.common R)) : Chart P where
  T := D.T
  n := D.n
  J := K
  leftEra := D.rightEra
  rightEra := D.leftEra
  M := D.M
  posM := D.posM
  leftDvd := D.rightDvd
  rightDvd := D.leftDvd
  common := D.common
  raw := R
  placed := hr

theorem Primitive.other {x : ℕ × ℕ} (h : D.Primitive x) {K : ℕ} (hk : x.2/D.Q = K)
    (R : Finset Slot) (hr : E66BitCylinder.Placed D.T (@window D.common R)) :
    (D.other K R hr).Primitive x.swap := ⟨(Nat.add_comm ..).trans h.total, hk, h.right, h.left⟩

theorem reflect_invol {z : ℕ} (hz : z < D.M) :
    E66Slot.reflectDigit D.M D.n (E66Slot.reflectDigit D.M D.n z) = z := by
  have h := E66Slot.reflectDigit_add D.posM D.n z
  rw [Nat.add_comm] at h
  exact ((E66Slot.mod_eq_reflectDigit_iff D.posM).mpr h).symm.trans (Nat.mod_eq_of_lt hz)

theorem units_other (K : ℕ) (R : Finset Slot) (hr : E66BitCylinder.Placed D.T (@window D.common R))
    {z : ℕ} (hz : z < D.M) (hu : D.Units (E66Slot.reflectDigit D.M D.n z)) : (D.other K R hr).Units z := by
  intro e he
  obtain ⟨h₁,h₂,h₃⟩ := hu e he
  unfold rightTag at h₂ h₃
  rw [D.reflect_invol hz] at h₂ h₃
  exact ⟨h₂,h₁,(add_comm ..).trans_ne h₃⟩

/-- Reading original first summands instead of ordered pairs introduces no
multiplicity. This embedding is also valid for finite clipped source sets. -/
def sourcePair (n : ℕ) : ℕ ↪ ℕ × ℕ := ⟨fun a ↦ (a,n-a), fun _ _ he ↦ congrArg Prod.fst he⟩

theorem sum_sourcePair {M : Type*} [AddCommMonoid M] (A : Finset ℕ) (n : ℕ) (w : ℕ × ℕ → M) :
    ∑ x ∈ A.map (sourcePair n), w x = ∑ a ∈ A, w (a,n-a) := sum_map ..

/-- Precisely all pre-gate pairs in the macro (an additional block, era, or
strict-order clip may be taken with `filter`). -/
def candidates : Finset (ℕ × ℕ) :=
  open Classical in ((range (D.n+1)).map (sourcePair D.n)).filter D.Primitive

@[simp] theorem mem_candidates {x : ℕ × ℕ} : x ∈ D.candidates ↔ D.Primitive x := by
  classical
  constructor
  · intro h; exact (mem_filter.mp h).2
  · intro h; have hn := h.total
    exact mem_filter.mpr ⟨mem_map.mpr ⟨x.1,mem_range.mpr (by omega),Prod.ext rfl (show D.n-x.1=x.2 by omega)⟩,h⟩

/-- In a fixed first common-grid macro there are at most two possible reflected top
quotients, regardless of how many finer macro labels occur as one varies raw bits. -/
theorem Primitive.partner_block {x : ℕ × ℕ} (h : D.Primitive x) :
    x.2/D.Q = D.n/D.Q-D.J ∨ x.2/D.Q = D.n/D.Q-D.J-1 := by
  have lo : x.1/D.Q + x.2/D.Q ≤ (x.1+x.2)/D.Q := Nat.div_add_div_le_add_div
  have hi := Nat.add_div_le_div_add_div_add_one x.1 x.2 D.Q
  rw [h.total,h.block] at lo hi
  generalize hy : x.2/D.Q = y at lo hi ⊢
  generalize hn : D.n/D.Q = n at lo hi ⊢
  omega

abbrev flip : (ℕ × ℕ) ↪ ℕ × ℕ := (Equiv.prodComm ℕ ℕ).toEmbedding

theorem sum_flip {M : Type*} [AddCommMonoid M] (E : Finset (ℕ × ℕ)) (w : ℕ × ℕ → M) :
    ∑ x ∈ E.map flip, w x.swap = ∑ x ∈ E, w x := by rw [sum_map]; rfl

end Chart
end E66BadFiber
