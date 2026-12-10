import Submission.Proof.R10MaskPair

/-! Clean first-layer classification on the actual physical vertex carrier.
Large stars have only singleton/pair support rows; high/high pair rows force
identical triples. These necessary conditions imply a deliberately enlarged
scalar envelope, so no artificial completion or sampled profile is used. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset Cleanup MaskCleanup ActualContext
open Mask28.Patch
namespace Density160
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V]

def PatchClean (J H : SimpleGraph V) (s : V × Finset V) : Prop :=
  Disjoint (rows J H s) (cols J H s) ∧
  ¬ Occurs (Mask28.Patch.graph J H s) F160.Masks.Broom.mask0 (rows J H s) (cols J H s) ∧
  ¬ Occurs (Mask28.Patch.graph J H s) F160.Masks.Broom.mask1 (rows J H s) (cols J H s)

def Clean (J H : SimpleGraph V) : Prop :=
  ∀ x D, D ∈ parts J H x → PatchClean J H (x,D)

def support (J H : SimpleGraph V) (x : V) (D : Finset V) (z : V) : Finset V :=
  D.filter (fun y => z ∈ cell J H y x)

def sigma (J H : SimpleGraph V) (x : V) (D : Finset V) : ℕ :=
  ∑ z ∈ (univ : Finset V).erase x, (support J H x D z).card^2

@[simp] theorem mem_support (J H : SimpleGraph V) (x : V) (D : Finset V) (z y : V) :
    y ∈ support J H x D z ↔ y ∈ D ∧ z ∈ cell J H y x := by simp [support]

theorem column_arc (J H : SimpleGraph V) (x : V) (D : Finset V)
    {y z : V} (hy : y ∈ D) (hz : z ∈ cell J H y x) : (z,y) ∈ arcs J H (x,D) := by
  exact (mem_arcs J H (x,D) z y).mpr ⟨y,hy,hz,cell_self ((mem_cell J H y x z).mp hz).1.symm⟩

theorem root_arc (J H : SimpleGraph V) (hcl : LocallyClustered J H)
    {x : V} {D : Finset V} (hD : D ∈ parts J H x) {y : V} (hy : y ∈ D) :
    (x,y) ∈ arcs J H (x,D) := by
  have hxy := (J.mem_neighborFinset x y).mp (parts_subset_neighbors hD hy)
  exact column_arc J H x D hy (cell_self hxy.symm)

theorem whole_cols (J H : SimpleGraph V) (hcl : LocallyClustered J H)
    {x : V} {D : Finset V} (hD : D ∈ parts J H x) : D ⊆ cols J H (x,D) := by
  intro y hy
  exact mem_image.mpr ⟨(x,y),root_arc J H hcl hD hy,rfl⟩

theorem whole_root_row (J H : SimpleGraph V) {x : V} {D : Finset V}
    (hD : D ∈ parts J H x) : x ∈ rows J H (x,D) := by
  obtain ⟨y,hy⟩ := parts_nonempty hD
  have hxy := (J.mem_neighborFinset x y).mp (parts_subset_neighbors hD hy)
  exact mem_biUnion.mpr ⟨y,hy,cell_self hxy.symm⟩

theorem reverse_subset_rows (J H : SimpleGraph V) (x : V) (D : Finset V)
    {y : V} (hy : y ∈ D) : cell J H y x ⊆ rows J H (x,D) :=
  fun _ hz => mem_biUnion.mpr ⟨y,hy,hz⟩

theorem support_eq_inter (J H : SimpleGraph V) (hcl : LocallyClustered J H)
    {x : V} {D : Finset V} (hD : D ∈ parts J H x) {y z : V}
    (hy : y ∈ D) (hz : z ∈ cell J H y x) :
    support J H x D z = D ∩ cell J H z y := by
  ext v
  simp only [mem_support, mem_inter, mem_cell]
  have hxz := ((mem_cell J H y x z).mp hz).2
  constructor
  · rintro ⟨hv,hvz,_⟩
    have hrel : Related H y v := by
      rw [part_eq_cell hcl hD hy] at hv
      exact ((mem_cell J H x y v).mp hv).2
    exact ⟨hv,hvz.symm,hrel⟩
  · rintro ⟨hv,hzv,_⟩
    exact ⟨hv,hzv.symm,hxz⟩

theorem columns_clean (J H : SimpleGraph V) (hcl : LocallyClustered J H)
    {x : V} {D : Finset V} (hD : D ∈ parts J H x) (hc : PatchClean J H (x,D))
    {y v : V} (hy : y ∈ D) (hv : v ∈ D) (hyv : y ≠ v) :
    PairClean (cell J H y x) (cell J H v x) := by
  apply pairClean_of_no_broom (Mask28.Patch.graph J H (x,D))
    (rows J H (x,D)) (cols J H (x,D)) _ _ y v
    (whole_cols J H hcl hD hy) (whole_cols J H hcl hD hv) hyv
    (reverse_subset_rows J H x D hy) (reverse_subset_rows J H x D hv)
  · intro a ha; exact Or.inl (column_arc J H x D hy ha)
  · intro a ha; exact Or.inl (column_arc J H x D hv ha)
  · exact hc.2.1

theorem root_row_clean (J H : SimpleGraph V) (hcl : LocallyClustered J H)
    {x : V} {D : Finset V} (hD : D ∈ parts J H x) (hc : PatchClean J H (x,D))
    {y z : V} (hy : y ∈ D) (hz : z ∈ cell J H y x) (hzx : z ≠ x) :
    PairClean D (cell J H z y) := by
  apply pairClean_of_no_broom (Mask28.Patch.graph J H (x,D))
    (cols J H (x,D)) (rows J H (x,D)) _ _ x z
    (whole_root_row J H hD) (reverse_subset_rows J H x D hy hz) hzx.symm
    (whole_cols J H hcl hD)
  · intro v hv
    exact mem_image.mpr ⟨(z,v),(mem_arcs J H (x,D) z v).mpr ⟨y,hy,hz,hv⟩,rfl⟩
  · intro v hv; exact Or.inr (root_arc J H hcl hD hv)
  · intro v hv; exact Or.inr ((mem_arcs J H (x,D) z v).mpr ⟨y,hy,hz,hv⟩)
  · intro ho
    apply hc.2.2
    rw [broom_transpose]
    exact occurs_transpose ho

/-- For size at least four, every nonroot physical support has size ≤2.
This is the actual transpose-M argument, not an input rank-profile field. -/
theorem large_support_le_two (J H : SimpleGraph V) (hcl : LocallyClustered J H)
    {x : V} {D : Finset V} (hD : D ∈ parts J H x) (hc : PatchClean J H (x,D))
    (hlarge : 4 ≤ D.card) {z : V} (hzx : z ≠ x) :
    (support J H x D z).card ≤ 2 := by
  by_contra h
  have hs : 3 ≤ (support J H x D z).card := by omega
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < (support J H x D z).card)
  obtain ⟨hy,hz⟩ := (mem_support J H x D z y).mp hy
  have he := support_eq_inter J H hcl hD hy hz
  have hEc : 3 ≤ (cell J H z y).card := hs.trans (by rw [he]; exact card_le_card inter_subset_right)
  have hr := pairClean_rigid (root_row_clean J H hcl hD hc hy hz hzx)
    (by omega) hEc (by rw [← he]; omega)
  omega

theorem two_rows_in_reverse (J H : SimpleGraph V) {x y z : V}
    (hxy : J.Adj x y) (hz : z ∈ cell J H y x) (hzx : z ≠ x) :
    2 ≤ (cell J H y x).card := by
  have hsub : ({x,z} : Finset V) ⊆ cell J H y x := by
    intro a ha; rcases mem_insert.mp ha with rfl | ha
    · exact cell_self hxy.symm
    · exact mem_singleton.mp ha ▸ hz
  simpa [hzx.symm] using card_le_card hsub

/-- A pair row incident with two high columns forces identical reverse triples.
Consequently its high/high component is the isolated doubled pair; no exterior
physical identification is erased in this rigidity statement. -/
theorem high_pair_rigid (J H : SimpleGraph V) (hcl : LocallyClustered J H)
    {x : V} {D : Finset V} (hD : D ∈ parts J H x) (hc : PatchClean J H (x,D))
    {z y v : V} (hzx : z ≠ x) (hy : y ∈ support J H x D z)
    (hv : v ∈ support J H x D z) (hyv : y ≠ v)
    (hry : 3 ≤ (cell J H y x).card) (hrv : 3 ≤ (cell J H v x).card) :
    cell J H y x = cell J H v x ∧ (cell J H y x).card = 3 := by
  obtain ⟨hy,hzy⟩ := (mem_support J H x D z y).mp hy
  obtain ⟨hv,hzv⟩ := (mem_support J H x D z v).mp hv
  have hxy := (J.mem_neighborFinset x y).mp (parts_subset_neighbors hD hy)
  have hxv := (J.mem_neighborFinset x v).mp (parts_subset_neighbors hD hv)
  have hI : 2 ≤ (cell J H y x ∩ cell J H v x).card := by
    have hsub : ({x,z} : Finset V) ⊆ cell J H y x ∩ cell J H v x := by
      intro a ha; rcases mem_insert.mp ha with rfl | ha
      · exact mem_inter.mpr ⟨cell_self hxy.symm,cell_self hxv.symm⟩
      · exact mem_singleton.mp ha ▸ mem_inter.mpr ⟨hzy,hzv⟩
    simpa [hzx.symm] using card_le_card hsub
  exact pairClean_rigid (columns_clean J H hcl hD hc hy hv hyv) hry hrv hI

/-- Per-incidence charge: a rank-two column has one unit of reverse load,
a rank-three column has two. Thus either can fund at most two extra squares. -/
def pairCharge (r : ℕ) : ℕ := if r=2 then 2 else if r=3 then 1 else 0

theorem large_row_charge (J H : SimpleGraph V) (hcl : LocallyClustered J H)
    {x : V} {D : Finset V} (hD : D ∈ parts J H x) (hc : PatchClean J H (x,D))
    (hlarge : 4 ≤ D.card) {z : V} (hzx : z ≠ x) :
    (support J H x D z).card^2 ≤ (support J H x D z).card +
      ∑ y ∈ support J H x D z, pairCharge (cell J H y x).card := by
  have hsz := large_support_le_two J H hcl hD hc hlarge hzx
  by_cases h2 : (support J H x D z).card = 2
  · obtain ⟨y,v,hyv,he⟩ := card_eq_two.mp h2
    have hy : y ∈ support J H x D z := by simp [he]
    have hv : v ∈ support J H x D z := by simp [he]
    have hry := two_rows_in_reverse J H
      ((J.mem_neighborFinset x y).mp (parts_subset_neighbors hD ((mem_support J H x D z y).mp hy).1))
      ((mem_support J H x D z y).mp hy).2 hzx
    have hrv := two_rows_in_reverse J H
      ((J.mem_neighborFinset x v).mp (parts_subset_neighbors hD ((mem_support J H x D z v).mp hv).1))
      ((mem_support J H x D z v).mp hv).2 hzx
    have hw : 2 ≤ pairCharge (cell J H y x).card + pairCharge (cell J H v x).card := by
      by_cases hy2 : (cell J H y x).card = 2
      · simp [pairCharge,hy2]
      by_cases hv2 : (cell J H v x).card = 2
      · simp [pairCharge,hv2]
      have hh := high_pair_rigid J H hcl hD hc hzx hy hv hyv (by omega) (by omega)
      have hv3 : (cell J H v x).card = 3 := by rw [← hh.1]; exact hh.2
      simp [pairCharge,hh.2,hv3]
    simpa [he,hyv] using (by omega : 4 ≤ 2 + (pairCharge (cell J H y x).card + pairCharge (cell J H v x).card))
  · have h01 : (support J H x D z).card = 0 ∨ (support J H x D z).card = 1 := by omega
    rcases h01 with h | h <;> simp [h]

end
end Density160
