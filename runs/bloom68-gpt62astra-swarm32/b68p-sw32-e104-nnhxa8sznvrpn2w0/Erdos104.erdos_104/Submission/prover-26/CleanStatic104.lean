import Submission.CleanTwin104
import Submission.TwinTransfer104

/-! # From clean Euclidean marks to the static twin estimate

`bound_iff_marks` identifies the two finite problems *before* deleting exceptional sites.
`realStatic_of_clean` then pays for the bad sites with `Marks.exceptional_eventually` and
uses the clean estimate on the complementary restriction, each with factor `2*k`.
-/

namespace Erdos104
open Finset Filter
open scoped EuclideanGeometry

namespace CleanTwin.Marks

/-- The cardinal bounds are on distinct primary labels, not on mark occurrences. -/
def Budget (m : Marks) (n : ℕ) : Prop :=
  (m.sites.image m.a).card ≤ n ∧ (m.sites.image m.b).card ≤ n ∧ (m.sites.image m.c).card ≤ n

/-- `Marks` already enforces `a ≠ b`; these are the other two properness conditions. -/
def Proper (m : Marks) : Prop := ∀ q ∈ m.sites, m.a q ≠ m.c q ∧ m.b q ≠ m.c q

/-- Restrict the sites without changing any of the four label functions. In particular,
`Bad`, `shift`, and the companion of any given hub are unchanged on surviving sites. -/
def restrict (m : Marks) (S : Finset ℝ²) (hS : S ⊆ m.sites) : Marks where
  sites := S
  a := m.a
  b := m.b
  c := m.c
  twin := m.twin
  ab_ne q hq := m.ab_ne q (hS hq)
  c_ne q hq := m.c_ne q (hS hq)
  unit_a q hq := m.unit_a q (hS hq)
  unit_b q hq := m.unit_b q (hS hq)
  unit_c q hq := m.unit_c q (hS hq)
  unit_twin q hq := m.unit_twin q (hS hq)

theorem Budget.restrict {m : Marks} {n : ℕ} (h : m.Budget n) {S : Finset ℝ²} (hS : S ⊆ m.sites) :
    (m.restrict S hS).Budget n := by
  have le (f : ℝ² → ℝ²) : (S.image f).card ≤ (m.sites.image f).card :=
    card_le_card (image_subset_image hS)
  exact ⟨(le m.a).trans h.1, (le m.b).trans h.2.1, (le m.c).trans h.2.2⟩

theorem Proper.restrict {m : Marks} (h : m.Proper) {S : Finset ℝ²} (hS : S ⊆ m.sites) :
    (m.restrict S hS).Proper := fun q hq => h q (hS hq)

@[simp] theorem restrict_bad (m : Marks) {S : Finset ℝ²} (hS : S ⊆ m.sites) (q : ℝ²) :
    (m.restrict S hS).Bad q ↔ m.Bad q := Iff.rfl

end CleanTwin.Marks

namespace TwinTransfer
open CleanTwin RealLens
noncomputable section

/-- The remaining uniform estimate, solely on proper marks with no exceptional sites. -/
def CleanEstimate : Prop := ∀ k : ℕ, ∀ᶠ n in atTop, ∀ m : Marks,
  m.Budget n → m.Proper → (∀ q ∈ m.sites, ¬m.Bad q) → k * m.sites.card ≤ n^2

/-- Exact coordinate conversion. The metric used on the right is Euclidean; no use is
made of the product metric on the left. -/
def toPlane : Pt ℝ ≃ ℝ² := ((WithLp.equiv 2 (Fin 2 → ℝ)).trans (finTwoArrowEquiv ℝ)).symm

theorem inc_coords_iff (x y : ℝ²) : Inc (toPlane.symm x) (toPlane.symm y) ↔ dist x y = 1 := by
  have e : dist x y ^ 2 = distSq (toPlane.symm x) (toPlane.symm y) := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]; rfl
  change distSq _ _ = 1 ↔ _
  rw [← e]
  simpa only [one_pow] using (sq_eq_sq₀ (a := dist x y) dist_nonneg (zero_le_one : (0:ℝ) ≤ 1))

theorem dist_toPlane_iff (x y : Pt ℝ) : dist (toPlane x) (toPlane y) = 1 ↔ Inc x y := by
  simpa only [Equiv.symm_apply_apply] using (inc_coords_iff (toPlane x) (toPlane y)).symm

theorem flip_coords (a b q : ℝ²) :
    flip (toPlane.symm a) (toPlane.symm b) (toPlane.symm q) = toPlane.symm (a + b - q) := rfl

theorem toPlane_flip (a b q : Pt ℝ) : toPlane (flip a b q) = toPlane a + toPlane b - toPlane q := by
  apply toPlane.symm.injective
  rw [← flip_coords]; simp only [Equiv.symm_apply_apply]

/-- Choose one actual witnessing triple jointly for each `q`. The output has exactly the
transported sites. Its three images lie in the transported input sets and its twin is exactly
the conjugate of `d` (not a separate choice for each occurrence of a hub). -/
theorem exists_marks_of_witness {A B C Q : Finset (Pt ℝ)} {d : Pt ℝ → Pt ℝ}
    (hQ : ∀ q ∈ Q, Witness A B C d q) :
    ∃ m : Marks, m.sites = Q.map toPlane.toEmbedding ∧
      m.sites.image m.a ⊆ A.map toPlane.toEmbedding ∧ m.sites.image m.b ⊆ B.map toPlane.toEmbedding ∧
      m.sites.image m.c ⊆ C.map toPlane.toEmbedding ∧ m.Proper ∧ m.twin = toPlane ∘ d ∘ toPlane.symm := by
  classical
  let e := toPlane.toEmbedding
  let D := toPlane ∘ d ∘ toPlane.symm
  have hD (c : Pt ℝ) : D (toPlane c) = toPlane (d c) := by simp [D]
  have hw : ∀ q ∈ Q.map e, ∃ a ∈ A.map e, ∃ b ∈ B.map e, ∃ c ∈ C.map e,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ c ≠ D c ∧ dist q a = 1 ∧ dist b q = 1 ∧ dist q c = 1 ∧
      dist (a + b - q) (D c) = 1 := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hq
    obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc,hd,haq,hbq,hqc,hr⟩ := hQ p hp
    refine ⟨toPlane a, mem_map_of_mem e ha, toPlane b, mem_map_of_mem e hb, toPlane c, mem_map_of_mem e hc,
      toPlane.injective.ne hab, toPlane.injective.ne hac, toPlane.injective.ne hbc, ?_,
      (dist_toPlane_iff p a).2 (inc_comm.mp haq), (dist_toPlane_iff b p).2 hbq, (dist_toPlane_iff p c).2 hqc, ?_⟩
    · rw [hD]; exact toPlane.injective.ne hd.symm
    · change dist (toPlane a + toPlane b - toPlane p) (D (toPlane c)) = 1
      rw [hD, ← toPlane_flip]; exact (dist_toPlane_iff _ _).2 hr
  choose! a ha b hb c hc hab hac hbc hd ha' hb' hc' ht using hw
  let m : Marks := ⟨Q.map e, a, b, c, D, hab, hd, ha', hb', hc', ht⟩
  exact ⟨m, rfl, image_subset_iff.mpr ha, image_subset_iff.mpr hb, image_subset_iff.mpr hc,
    fun q hq => ⟨hac q hq, hbc q hq⟩, rfl⟩

/-- Conversely, the selected primaries of any proper mark witness the static relation. -/
theorem witness_of_marks {m : Marks} (hp : m.Proper) {q : ℝ²} (hq : q ∈ m.sites) :
    Witness ((m.sites.image m.a).map toPlane.symm.toEmbedding) ((m.sites.image m.b).map toPlane.symm.toEmbedding)
      ((m.sites.image m.c).map toPlane.symm.toEmbedding) (toPlane.symm ∘ m.twin ∘ toPlane) (toPlane.symm q) := by
  have mem (f : ℝ² → ℝ²) : toPlane.symm (f q) ∈ (m.sites.image f).map toPlane.symm.toEmbedding :=
    mem_map_of_mem _ (mem_image_of_mem f hq)
  have ht (c : ℝ²) : (toPlane.symm ∘ m.twin ∘ toPlane) (toPlane.symm c) = toPlane.symm (m.twin c) := by simp
  refine ⟨_, mem m.a, _, mem m.b, _, mem m.c, toPlane.symm.injective.ne (m.ab_ne q hq),
    toPlane.symm.injective.ne (hp q hq).1, toPlane.symm.injective.ne (hp q hq).2, ?_,
    inc_comm.mpr ((inc_coords_iff _ _).2 (m.unit_a q hq)), (inc_coords_iff _ _).2 (m.unit_b q hq),
    (inc_coords_iff _ _).2 (m.unit_c q hq), ?_⟩
  · rw [ht]; exact toPlane.symm.injective.ne (m.c_ne q hq).symm
  · rw [ht, flip_coords]; exact (inc_coords_iff _ _).2 (m.unit_twin q hq)

/-- Lossless, pointwise comparison of the static bound and the estimate for *all* proper
Euclidean marks. No `¬Bad` premise, no asymptotic quantifier and no factor of two here. -/
theorem bound_iff_marks (k n : ℕ) : Bound ℝ k n ↔
    ∀ m : Marks, m.Budget n → m.Proper → k * m.sites.card ≤ n^2 := by
  constructor
  · intro H m h hp
    let e := toPlane.symm.toEmbedding
    have bound := H ((m.sites.image m.a).map e) ((m.sites.image m.b).map e) ((m.sites.image m.c).map e)
      (m.sites.map e) (by simpa only [card_map] using h.1) (by simpa only [card_map] using h.2.1)
      (by simpa only [card_map] using h.2.2) (toPlane.symm ∘ m.twin ∘ toPlane) (by
        intro z hz; obtain ⟨q,hq,rfl⟩ := mem_map.mp hz; exact witness_of_marks hp hq)
    simpa only [card_map] using bound
  · intro H A B C Q hA hB hC d hQ
    obtain ⟨m,hS,ha,hb,hc,hp,_⟩ := exists_marks_of_witness hQ
    have cap {s : Finset ℝ²} {t : Finset (Pt ℝ)} (h : s ⊆ t.map toPlane.toEmbedding) (ht : t.card ≤ n) :
        s.card ≤ n := (card_le_card h).trans (by simpa only [card_map] using ht)
    simpa only [hS, card_map] using H m ⟨cap ha hA, cap hb hB, cap hc hC⟩ hp

/-- Count bad and nonbad sites separately, applying both estimates at `2*k`. -/
theorem realStatic_of_clean (H : CleanEstimate) : RealStatic := by
  classical
  intro k
  obtain ⟨N,hN⟩ := Marks.exceptional_eventually (2*k)
  filter_upwards [H (2*k), eventually_ge_atTop N] with n hclean hn
  apply (bound_iff_marks k n).2
  intro m h hp
  let S := m.sites.filter fun q => ¬m.Bad q
  have hS : S ⊆ m.sites := filter_subset ..
  have good : 2*k*S.card ≤ n^2 := hclean (m.restrict S hS) (h.restrict hS) (hp.restrict hS)
    (fun _ hq => (mem_filter.mp hq).2)
  have bad := hN n hn m h.1 h.2.1 h.2.2
  have parts : (m.sites.filter m.Bad).card + S.card = m.sites.card := card_filter_add_card_filter_not _
  have total := Nat.add_le_add bad good
  rw [← Nat.mul_add, parts, Nat.mul_assoc, two_mul] at total
  omega

/-- The clean estimate is precisely the remaining geometric content of `RealStatic`. -/
theorem cleanEstimate_iff_realStatic : CleanEstimate ↔ RealStatic :=
  ⟨realStatic_of_clean, fun H k => (H k).mono fun n h m hm hp _ => (bound_iff_marks k n).1 h m hm hp⟩

end
end TwinTransfer
end Erdos104
