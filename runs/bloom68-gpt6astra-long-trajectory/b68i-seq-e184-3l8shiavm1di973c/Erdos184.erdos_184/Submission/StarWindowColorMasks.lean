import Submission.StarWindowColorConstruction

/-!
# Full terminal-plus-old-port color masks on original labels

Masks are frozen PER ORIGINAL ATOM before coloring. A shared atom contributes
at most four labels (two original ports and two returned endpoints). Properness
of whole physical paths makes the color's terminal and shadow sets disjoint.
The active private source host has empty shadow; an exceptional port's own
host is inactive in that source-private color. Counts here are ready for the
other owner's generic scalar/matrix mask law, with no concentration theorem
or future-success conditioning assumed.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowReturn.Frozen
open StarWindowAtom StarWindowColor
variable {V I H C : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable [DecidableEq H] [DecidableEq C]
variable {G : SimpleGraph V} {S : Finset V} {home : V → Option H} {P : Partition G S}
variable (F : Frozen P home I)

def terminalMask (U : Finset V) (i : I) : Finset V := U ∩ (F.paths i).endpoints

def shadowMask (U : Finset V) (i : I) : Finset V := U ∩ F.oldInteriors i

def fullMask (U : Finset V) (i : I) : Finset V := F.terminalMask U i ∪ F.shadowMask U i

lemma oldInteriors_subset_support (i : I) : F.oldInteriors i ⊆ (F.paths i).support := by
  rw [F.support_roles]
  exact (Finset.subset_union_right).trans Finset.subset_union_left

lemma fullMask_subset_support (U : Finset V) (i : I) : F.fullMask U i ⊆ (F.paths i).support := by
  apply Finset.union_subset
  · exact Finset.inter_subset_right.trans (F.paths i).endpoints_subset
  · exact Finset.inter_subset_right.trans (F.oldInteriors_subset_support i)

/-- A full mask has at most FOUR labels, not the obsolete endpoint-only two. -/
lemma fullMask_card (U : Finset V) (i : I) : (F.fullMask U i).card ≤ 4 := by
  have hs : F.fullMask U i ⊆ (F.extension i).mask U := by
    intro v hv
    have hport : F.oldInteriors i ⊆ (F.atom i).val.ports := by
      unfold oldInteriors
      split_ifs <;> simp
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨hvU, hvE⟩ := Finset.mem_inter.mp hv
      apply Finset.mem_inter.mpr
      refine ⟨hvU, ?_⟩
      change v ∈ {(F.atom i).val.left, (F.atom i).val.right, (F.paths i).first, (F.paths i).last}
      rcases Finset.mem_insert.mp hvE with hvE | hvE
      · simp [hvE]
      · simp [Finset.mem_singleton.mp hvE]
    · obtain ⟨hvU, hvP⟩ := Finset.mem_inter.mp hv
      apply Finset.mem_inter.mpr
      refine ⟨hvU, ?_⟩
      have hvP' := hport hvP
      rcases Finset.mem_insert.mp hvP' with hvP' | hvP'
      · simp [hvP']
      · simp [Finset.mem_singleton.mp hvP']
  exact (Finset.card_le_card hs).trans ((F.extension i).mask_card U)

def colorTerminals (U : Finset V) (color : I → C) (c : C) : Finset V :=
  (Finset.univ.filter fun i => color i = c).biUnion (F.terminalMask U)

def colorShadows (U : Finset V) (color : I → C) (c : C) : Finset V :=
  (Finset.univ.filter fun i => color i = c).biUnion (F.shadowMask U)

/-- Whole-path properness, including old ports, rules out cross-atom collisions
between an endpoint and a forbidden interior of the same color. -/
theorem color_terminals_disjoint_shadows (U : Finset V) (color : I → C)
    (hproper : Proper F.paths color) (c : C) :
    Disjoint (F.colorTerminals U color c) (F.colorShadows U color c) := by
  apply Finset.disjoint_left.mpr
  intro v hvT hvD
  obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hvT
  obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hvD
  have hci := (Finset.mem_filter.mp hi).2
  have hcj := (Finset.mem_filter.mp hj).2
  have hvi' := (Finset.mem_inter.mp hvi).2
  have hvj' := (Finset.mem_inter.mp hvj).2
  by_cases hij : i = j
  · subst j
    exact Finset.disjoint_left.mp (F.oldInteriors_disjoint_endpoints i) hvj' hvi'
  · exact Finset.disjoint_left.mp (hproper i j hij (hci.trans hcj.symm))
      ((F.paths i).endpoints_subset hvi') (F.oldInteriors_subset_support j hvj')

/-- Literal complete-list mask occurrences, BEFORE the color is drawn. -/
def maskCount (D : Finset I) (U : Finset V) (v : V) : ℕ :=
  (D.filter fun i => v ∈ F.fullMask U i).card

lemma maskCount_le_vertexCount (D : Finset I) (U : Finset V) (v : V) :
    F.maskCount D U v ≤ F.vertexCount D v := by
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, F.fullMask_subset_support U i (Finset.mem_filter.mp hi).2⟩
end StarWindowReturn.Frozen

namespace StarWindowReturn.Frozen
open StarWindowAtom StarWindowColor
variable {V I H : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
variable {G : SimpleGraph V} {A S X : Finset V} {home : V → Option H}
variable {B : Atomization G S (retainedCross G S X home) (reservationRow G S X home) (spokeClass X home)}
variable (F : Frozen B.partition home I) (Q : Geometry G A S X home B F)
include Q

lemma private_shadowMask_empty (j : H) (U : Finset V) (hU : U ⊆ hostVertices home j)
    {i : I} (hi : i ∈ F.privateList j) : F.shadowMask U i = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hvU, hvD⟩ := Finset.mem_inter.mp hv
  exact (F.private_old_interiors Q hi hvD).2 (Finset.mem_filter.mp (hU hvU)).2

lemma private_mask_count (j : H) (U : Finset V) (hU : U ⊆ hostVertices home j) (v : V) :
    F.maskCount (F.privateList j) U v ≤ F.endpointCount Finset.univ v := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hiD, hv⟩ := Finset.mem_filter.mp hi
  rw [fullMask, F.private_shadowMask_empty Q j U hU hiD, Finset.union_empty] at hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hv).2⟩

/-- Every active source-private color has D EMPTY at that source host. -/
theorem private_color_shadow_empty (q : ℕ) (j : H) (c : Fin (16 * hostOrder home j))
    (color : I → Label (hostOrder home) q)
    (hpalette : ∀ i, color i ∈ palette (hostOrder home) q (F.block i))
    (U : Finset V) (hU : U ⊆ hostVertices home j) :
    F.colorShadows U color (Sum.inl ⟨j, c⟩) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨i, hi, hv⟩ := Finset.mem_biUnion.mp hv
  have hc := (Finset.mem_filter.mp hi).2
  have hb : F.block i = some j := by
    have h := (mem_palette _ _ _ _).mp (hpalette i)
    simpa only [hc, labelBlock] using h.symm
  have hiD : i ∈ F.privateList j := by simp [privateList, hb]
  rw [F.private_shadowMask_empty Q j U hU hiD] at hv
  exact Finset.notMem_empty v hv

/-- An exceptional external old port's own host is INACTIVE in that color.
It is not falsely treated as a terminal or an active private-host shadow. -/
theorem exceptional_port_host_inactive (q : ℕ) (color : I → Label (hostOrder home) q)
    (hpalette : ∀ i, color i ∈ palette (hostOrder home) q (F.block i))
    {j k : H} {i : I} (hi : i ∈ F.privateList j) {v : V} (hv : v ∈ F.oldInteriors i)
    (hhome : home v = some k) : color i ∉ active (hostOrder home) q k := by
  have hne : k ≠ j := by
    intro he
    exact (F.private_old_interiors Q hi hv).2 (hhome.trans (congrArg some he))
  have hb : labelBlock (color i) = some j :=
    ((mem_palette _ _ _ _).mp (hpalette i)).trans (Finset.mem_filter.mp hi).2
  intro hc
  rcases Finset.mem_union.mp hc with hc | hc
  · have hh := (mem_privatePalette _ _ _ _).mp hc
    exact hne (Option.some.inj (hh.symm.trans hb))
  · have hh := (mem_sharedPalette _ _ _).mp hc
    rw [hb] at hh
    cases hh
end StarWindowReturn.Frozen

namespace StarWindowColor
variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Correct retuned M6 dimension union. Private labels are local to their
source dimensions; a fictitious global-palette-times-hosts bill is not used. -/
theorem dimension_bill (m : H → ℕ) (q N : ℕ) (hm : (∑ i, m i) ≤ N) (hq : q ≤ N) :
    16 * (∑ i, (m i) ^ 2) + q * (∑ i, m i) ≤ 17 * N ^ 2 := by
  have hi (i : H) : m i ≤ N := (Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)).trans hm
  have hs : (∑ i, (m i) ^ 2) ≤ N ^ 2 := by
    calc
      _ ≤ ∑ i, N * m i := Finset.sum_le_sum fun i _ => by simpa [pow_two] using Nat.mul_le_mul_right (m i) (hi i)
      _ = N * ∑ i, m i := (Finset.mul_sum _ _ _).symm
      _ ≤ N * N := Nat.mul_le_mul_left N hm
      _ = _ := (pow_two N).symm
  have hq' : q * (∑ i, m i) ≤ N ^ 2 := by simpa [pow_two] using Nat.mul_le_mul hq hm
  omega
end StarWindowColor
