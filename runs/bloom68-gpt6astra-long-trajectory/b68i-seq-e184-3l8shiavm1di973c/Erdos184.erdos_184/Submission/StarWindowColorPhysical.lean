import Submission.StarWindowColorPalettes
import Submission.StarWindowSourceEndpoints

/-!
# Actual private and shared WHOLE-VERTEX occurrence bounds

Private roles are disjoint: selected centers, external exceptional interiors,
and source-host endpoints. Their counts come from original-edge ownership,
actual host order/external exposure, and the complete endpoint ledger.
Shared counts add normal centers, OLD normal-port interiors, and actual
returned endpoints; the last two roles may overlap at an anchor. These are
physical counts, not abstract occurrence hypotheses in a coloring oracle.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowColor
open StarWindowAtom StarWindowReturn
variable {V H : Type*} [Fintype V] [DecidableEq V] [DecidableEq H]

def hostVertices (home : V → Option H) (j : H) : Finset V := Finset.univ.filter fun v => home v = some j

def hostOrder (home : V → Option H) (j : H) : ℕ := (hostVertices home j).card

lemma hostVertices_coreHome {C : Finset (Finset V)}
    (hC : (↑C : Set (Finset V)).PairwiseDisjoint id) (j : C) :
    hostVertices (coreHome C) j = j.val := by
  ext v
  simp [hostVertices, coreHome_eq_some hC]
end StarWindowColor

namespace StarWindowReturn.Frozen
open StarWindowAtom StarWindowColor
variable {V I H : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [DecidableEq H]
variable {G : SimpleGraph V} {A S X : Finset V} {home : V → Option H}
variable {B : Atomization G S (retainedCross G S X home) (reservationRow G S X home) (spokeClass X home)}
variable (F : Frozen B.partition home I)

lemma centerCount_off_selected (D : Finset I) {v : V} (hv : v ∉ S) :
    B.partition.centerCount F.atom D v = 0 := by
  unfold Partition.centerCount
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact hv ((F.atom i).val.centers_selected (B.partition.valid _ (F.atom i).property) (Finset.mem_filter.mp hi).2)

/-- The degree term is `(m_i-1+t)/2`, using ACTUAL core order. -/
lemma private_center_count (Q : Geometry G A S X home B F) (j : H) {t : ℝ}
    (hexposure : ∀ v ∈ S, ((externalRow G home v).card : ℝ) ≤ t)
    (ht : t ≤ hostOrder home j) (v : V) :
    B.partition.centerCount F.atom (F.privateList j) v ≤ hostOrder home j := by
  by_cases hv : v ∈ S
  · by_cases hh : home v = some j
    · have hd := degree_le_host_order_add_external G home j hh
      have hc := B.partition.centerCount_twice_le_degree F.atom F.injective (F.privateList j) v
      have hdR : (G.degree v : ℝ) + 1 ≤ hostOrder home j + (externalRow G home v).card := by
        exact_mod_cast hd
      have hcR : 2 * (B.partition.centerCount F.atom (F.privateList j) v : ℝ) ≤ G.degree v := by exact_mod_cast hc
      have hf : (B.partition.centerCount F.atom (F.privateList j) v : ℝ) ≤ hostOrder home j := by
        linarith [hexposure v hv]
      exact_mod_cast hf
    · have hz : B.partition.centerCount F.atom (F.privateList j) v = 0 := by
        unfold Partition.centerCount
        rw [Finset.card_eq_zero]
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact hh (F.private_centers Q (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
      rw [hz]
      exact Nat.zero_le _
  · rw [F.centerCount_off_selected _ hv]
    exact Nat.zero_le _

/-- External X-port occurrences cannot exceed the number of original source
anchors in THIS host, regardless of how many other hosts use the same port. -/
lemma private_port_count (Q : Geometry G A S X home B F) (hSA : S ⊆ A) (j : H) (v : V) :
    B.partition.portCount F.atom (F.privateList j) v ≤ hostOrder home j := by
  have hc := B.partition.portCount_le_selected F.atom F.injective (F.privateList j)
    (fun _ => hostAnchors A home j) (by
      intro i hi b
      have hg := (F.atom i).val.request_geometry (B.partition.valid _ (F.atom i).property) b
      exact Finset.mem_filter.mpr ⟨hSA hg.2.2.1, F.private_sources Q hi b⟩) v
  apply hc.trans
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2⟩

/-- Actual private whole-path occurrences. Only the ENDPOINT role consumes the
complete source tariff; exceptional old interiors are counted separately. -/
theorem private_vertex_count (Q : Geometry G A S X home B F) (hSA : S ⊆ A) (j : H) {t : ℝ}
    (hexposure : ∀ v ∈ S, ((externalRow G home v).card : ℝ) ≤ t) (ht : t ≤ hostOrder home j)
    (hend : ∀ v, home v = some j → F.endpointCount Finset.univ v ≤ hostOrder home j) (v : V) :
    F.vertexCount (F.privateList j) v ≤ hostOrder home j := by
  by_cases hv : v ∈ S
  · rw [F.vertexCount_selected _ hv]
    exact F.private_center_count Q j hexposure ht v
  · have hc := F.centerCount_off_selected (F.privateList j) hv
    have hb := F.vertexCount_le_roles (F.privateList j) v
    rw [hc, Nat.zero_add] at hb
    by_cases hh : home v = some j
    · have hz : F.interiorCount (F.privateList j) v = 0 := by
        unfold interiorCount
        rw [Finset.card_eq_zero]
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact (F.private_old_interiors Q (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2).2 hh
      rw [hz, Nat.zero_add] at hb
      exact hb.trans ((F.endpointCount_mono (Finset.subset_univ _) v).trans (hend v hh))
    · have hz : F.endpointCount (F.privateList j) v = 0 := by
        unfold endpointCount
        rw [Finset.card_eq_zero]
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact hh (F.private_endpoints Q (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
      rw [hz, Nat.add_zero] at hb
      exact hb.trans ((F.interiorCount_le_ports _ v).trans (F.private_port_count Q hSA j v))

/-- The private `m_i^2` atom-count input for the retuned sixth-moment law. -/
theorem private_atom_count (Q : Geometry G A S X home B F) (j : H) {t : ℝ}
    (hexposure : ∀ v ∈ S, ((externalRow G home v).card : ℝ) ≤ t) (ht : t ≤ hostOrder home j) :
    (F.privateList j).card ≤ (hostOrder home j) ^ 2 := by
  apply B.partition.card_le_order_sq F.atom (F.privateList j) (hostVertices home j)
  · intro i hi
    refine ⟨(F.atom i).val.source false, ?_, F.source_center i⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, F.private_sources Q hi false⟩
  · intro v hv
    exact F.private_center_count Q j hexposure ht v

lemma shared_center_count {t : ℝ} (ht : 0 ≤ t)
    (hexposure : ∀ v ∈ S, ((externalRow G home v).card : ℝ) ≤ t) (v : V) :
    (B.partition.centerCount F.atom F.sharedList v : ℝ) ≤ t := by
  by_cases hv : v ∈ S
  · exact (show (B.partition.centerCount F.atom F.sharedList v : ℝ) ≤ (externalRow G home v).card by
        exact_mod_cast normal_centers_le_external G S X home B F.atom F.injective F.sharedList
          (fun i hi => (Finset.mem_filter.mp hi).2) v).trans (hexposure v hv)
  · rw [F.centerCount_off_selected _ hv, Nat.cast_zero]
    exact ht

/-- Old NORMAL ports are included, including ports inside retained cores. -/
lemma shared_port_count (hSA : S ⊆ A) {p q s : ℝ} (hbound : 0 ≤ 2 * p * q + s)
    (hscalar : ∀ v ∉ X, (selectedCount S (externalAnchors G A home v) : ℝ) ≤ 2 * p * q + s) (v : V) :
    (B.partition.portCount F.atom F.sharedList v : ℝ) ≤ 2 * p * q + s := by
  by_cases hv : v ∈ X
  · have hz : B.partition.portCount F.atom F.sharedList v = 0 := by
      unfold Partition.portCount
      rw [Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hiD, hp⟩ := Finset.mem_filter.mp hi
      obtain ⟨b, rfl⟩ := (Shape.mem_ports_iff _ _).mp hp
      exact (constructed_normal_ports G S X home B (F.atom i).property (Finset.mem_filter.mp hiD).2 b).1 hv
    rw [hz, Nat.cast_zero]
    exact hbound
  · exact (show (B.partition.portCount F.atom F.sharedList v : ℝ) ≤ selectedCount S (externalAnchors G A home v) by
      exact_mod_cast B.partition.portCount_le_selected F.atom F.injective F.sharedList
        (externalAnchors G A home) (fun _ hi b => F.normal_port_rows hSA hi b) v).trans (hscalar v hv)

/-- Entire shared-path occurrence, adding old-port and receiver roles even
when an anchor plays BOTH of those roles in different original atoms. -/
theorem shared_vertex_count (Q : Geometry G A S X home B F) (hSA : S ⊆ A)
    {p q s t B₀ : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B₀) (hbound : 0 ≤ 2 * p * q + s)
    (hexposure : ∀ v ∈ S, ((externalRow G home v).card : ℝ) ≤ t)
    (hscalar : ∀ v ∉ X, (selectedCount S (externalAnchors G A home v) : ℝ) ≤ 2 * p * q + s)
    (hreturn : ∀ v ∈ A, (F.returnedCount F.sharedList v : ℝ) ≤ B₀) (v : V) :
    (F.vertexCount F.sharedList v : ℝ) ≤ t + 2 * p * q + s + B₀ := by
  have hc := F.shared_center_count ht hexposure v
  have hp : (F.interiorCount F.sharedList v : ℝ) ≤ 2 * p * q + s :=
    (show (F.interiorCount F.sharedList v : ℝ) ≤ B.partition.portCount F.atom F.sharedList v by
      exact_mod_cast F.interiorCount_le_ports _ v).trans (F.shared_port_count hSA hbound hscalar v)
  have he : (F.endpointCount F.sharedList v : ℝ) ≤ B₀ := by
    rw [F.shared_endpoints_count Q]
    by_cases hv : v ∈ A
    · exact hreturn v hv
    · rw [F.returnedCount_off_anchor Q _ hv, Nat.cast_zero]
      exact hB
  have hh : (F.vertexCount F.sharedList v : ℝ) ≤
      B.partition.centerCount F.atom F.sharedList v + F.interiorCount F.sharedList v + F.endpointCount F.sharedList v := by
    exact_mod_cast F.vertexCount_le_roles _ v
  linarith

include F in
/-- Any original-edge sublist has at most `N^2` atoms when its actual original
labels lie in an N-label support. This is the conservative shared M6 count. -/
theorem atom_count_le_support_sq (D : Finset I) (Ω : Finset V)
    (hS : S ⊆ Ω) (hclosed : ∀ v ∈ S, ∀ w, G.Adj v w → w ∈ Ω) : D.card ≤ Ω.card ^ 2 := by
  let f : I → V × V := fun i => ((F.atom i).val.port false, (F.atom i).val.source false)
  have hinj : Function.Injective f := by
    intro i j hij
    have he : B.partition.requestEdge (F.atom i, false) = B.partition.requestEdge (F.atom j, false) := by
      exact congrArg (fun z : V × V => s(z.1, z.2)) hij
    exact F.injective (congrArg Prod.fst (B.partition.requestEdge_injective he))
  have hs : ∀ i ∈ D, f i ∈ Ω ×ˢ Ω := by
    intro i hi
    have hg := (F.atom i).val.request_geometry (B.partition.valid _ (F.atom i).property) false
    exact Finset.mem_product.mpr ⟨hclosed _ hg.2.2.1 _ hg.1.symm, hS hg.2.2.1⟩
  have hc := Finset.card_le_card_of_injOn f hs (fun i _ j _ h => hinj h)
  simpa [Finset.card_product, pow_two] using hc
end StarWindowReturn.Frozen
