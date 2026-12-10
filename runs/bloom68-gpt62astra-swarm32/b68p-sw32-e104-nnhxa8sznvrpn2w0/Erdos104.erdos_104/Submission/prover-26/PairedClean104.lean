import Submission.PairedTransfer104
import Submission.CleanStatic104

/-! # Reduction of the paired bound to nonexceptional Euclidean marks

Choose the entire witnessing triple together. The lens dichotomy then identifies its opposite
with the *given* `u q`, so passing to marks and restricting their sites preserves injectivity
of the opposite-site map as well as that of the hub map.
-/

namespace Erdos104.PairedTransfer
open CleanTwin RealLens Finset Filter
open TwinTransfer (toPlane dist_toPlane_iff toPlane_flip)
open scoped EuclideanGeometry

/-- The paired estimate on proper, nonexceptional marks. The two maps are only required to
be injective on the actually used hubs and sites, respectively. -/
def PairedCleanEstimate : Prop := ∀ k : ℕ, ∀ᶠ n in atTop, ∀ m : Marks,
  m.Budget n → m.Proper → (∀ q ∈ m.sites, ¬m.Bad q) →
  Set.InjOn m.twin (m.sites.image m.c) → Set.InjOn (fun q => m.a q + m.b q - q) m.sites →
  (∀ q ∈ m.sites, m.a q + m.b q - q ≠ q) → k * m.sites.card ≤ n^2

/-- Recover all the sites, the three image inclusions, and the two prescribed maps. In
particular the equality for the opposite holds for the very same `a,b` stored in `m`. -/
theorem exists_marks_of_pairedWitness {A B C Q : Finset (Pt ℝ)} {d u : Pt ℝ → Pt ℝ}
    (hQ : ∀ q ∈ Q, PairedWitness A B C d u q) :
    ∃ m : Marks, m.sites = Q.map toPlane.toEmbedding ∧
      m.sites.image m.a ⊆ A.map toPlane.toEmbedding ∧ m.sites.image m.b ⊆ B.map toPlane.toEmbedding ∧
      m.sites.image m.c ⊆ C.map toPlane.toEmbedding ∧ m.Proper ∧ m.twin = toPlane ∘ d ∘ toPlane.symm ∧
      ∀ q ∈ m.sites, m.a q + m.b q - q = (toPlane ∘ u ∘ toPlane.symm) q ∧ m.a q + m.b q - q ≠ q := by
  classical
  choose! a ha b hb c hc hab hac hbc hdc huq haq hbq hqc hau hbu hud using hQ
  have flip_eq (q) (hq : q ∈ Q) : u q = flip (a q) (b q) q :=
    (lens_dichotomy (hab q hq) (haq q hq) (hbq q hq) (hau q hq) (hbu q hq)).resolve_left (huq q hq)
  let S := Q.map toPlane.toEmbedding
  let T (v : Pt ℝ → Pt ℝ) := toPlane ∘ v ∘ toPlane.symm
  have memQ {q} (hq : q ∈ S) : toPlane.symm q ∈ Q := by
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hq
    simpa using hx
  have opposite (q) (hq : q ∈ S) : T a q + T b q - q = T u q := by
    simpa only [T, Function.comp_apply, toPlane_flip, Equiv.apply_symm_apply] using
      congrArg toPlane (flip_eq _ (memQ hq)).symm
  have moved (q) (hq : q ∈ S) : T u q ≠ q := by
    simpa only [T, Function.comp_apply, Equiv.apply_symm_apply] using toPlane.injective.ne (huq _ (memQ hq))
  let m : Marks := {
    sites := S, a := T a, b := T b, c := T c, twin := T d
    ab_ne q hq := toPlane.injective.ne (hab _ (memQ hq))
    c_ne q hq := by simpa [T] using toPlane.injective.ne (hdc _ (memQ hq)).symm
    unit_a q hq := by simpa [T] using (dist_toPlane_iff _ _).2 (inc_comm.mp (haq _ (memQ hq)))
    unit_b q hq := by simpa [T] using (dist_toPlane_iff _ _).2 (hbq _ (memQ hq))
    unit_c q hq := by simpa [T] using (dist_toPlane_iff _ _).2 (hqc _ (memQ hq))
    unit_twin q hq := by rw [opposite q hq]; simpa [T] using (dist_toPlane_iff _ _).2 (hud _ (memQ hq)) }
  have sub {P : Finset (Pt ℝ)} (v : Pt ℝ → Pt ℝ) (hv : ∀ x ∈ Q, v x ∈ P) :
      S.image (T v) ⊆ P.map toPlane.toEmbedding :=
    image_subset_iff.mpr fun _ hq => mem_map_of_mem _ (hv _ (memQ hq))
  exact ⟨m, rfl, sub a ha, sub b hb, sub c hc,
    fun q hq => ⟨toPlane.injective.ne (hac _ (memQ hq)), toPlane.injective.ne (hbc _ (memQ hq))⟩, rfl,
    fun q hq => ⟨opposite q hq, fun he => moved q hq ((opposite q hq).symm.trans he)⟩⟩

private theorem injOn_conj {α β : Type*} (e : α ≃ β) {v : α → α} {S : Finset α}
    (h : Set.InjOn v S) : Set.InjOn (e ∘ v ∘ e.symm) (S.map e.toEmbedding) := by
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
  exact congrArg e (h hi hj (by simpa using hxy))

/-- The lossless finite reduction, before incurring any exceptional-site loss. -/
theorem bound_of_paired_marks {k n : ℕ} (H : ∀ m : Marks, m.Budget n → m.Proper →
    Set.InjOn m.twin (m.sites.image m.c) → Set.InjOn (fun q => m.a q + m.b q - q) m.sites →
    (∀ q ∈ m.sites, m.a q + m.b q - q ≠ q) → k * m.sites.card ≤ n^2) : Bound ℝ k n := by
  intro A B C Q hA hB hC d u hd hu hQ
  obtain ⟨m, hS, ha, hb, hc, hp, ht, hflip⟩ := exists_marks_of_pairedWitness hQ
  have cap {s : Finset ℝ²} {P : Finset (Pt ℝ)} (hs : s ⊆ P.map toPlane.toEmbedding) (hP : P.card ≤ n) :
      s.card ≤ n := (card_le_card hs).trans (by simpa only [card_map] using hP)
  have hD : Set.InjOn m.twin (m.sites.image m.c) := by rw [ht]; exact (injOn_conj toPlane hd).mono hc
  have hU : Set.InjOn (toPlane ∘ u ∘ toPlane.symm) m.sites := by rw [hS]; exact injOn_conj toPlane hu
  simpa only [hS, card_map] using H m ⟨cap ha hA, cap hb hB, cap hc hC⟩ hp hD
    (hU.congr fun q hq => (hflip q hq).1.symm) (fun q hq => (hflip q hq).2)

/-- Restrict to the nonbad sites for the clean estimate. The discarded sites are paid for
by `Marks.exceptional_eventually`, with both bounds used at `2*k`. -/
theorem realPaired_of_clean (H : PairedCleanEstimate) : RealPaired := by
  classical
  intro k
  obtain ⟨N, hN⟩ := Marks.exceptional_eventually (2*k)
  filter_upwards [H (2*k), eventually_ge_atTop N] with n hclean hn
  apply bound_of_paired_marks
  intro m hm hp hd hu hmove
  let S := m.sites.filter fun q => ¬m.Bad q
  have hS : S ⊆ m.sites := filter_subset ..
  have good : 2*k*S.card ≤ n^2 := hclean (m.restrict S hS) (hm.restrict hS) (hp.restrict hS)
    (fun _ hq => (mem_filter.mp hq).2) (hd.mono (image_subset_image hS)) (hu.mono hS)
    (fun q hq => hmove q (hS hq))
  have bad := hN n hn m hm.1 hm.2.1 hm.2.2
  have parts : (m.sites.filter m.Bad).card + S.card = m.sites.card := card_filter_add_card_filter_not _
  have total := Nat.add_le_add bad good
  rw [← Nat.mul_add, parts, Nat.mul_assoc, two_mul] at total
  omega

end Erdos104.PairedTransfer
