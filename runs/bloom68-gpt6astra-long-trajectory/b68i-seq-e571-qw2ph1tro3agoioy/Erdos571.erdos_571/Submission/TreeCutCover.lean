import Submission.RootedPacking

/-!
# Finite proper-state covers and selected fibres

The recursive bound is proved, not assumed: an initial physical maximal
packing supplies `a²(t-1)` role/image branches, and every subsequent proper
state supplies at most `a²(q-1)` branches. A branch fixes a genuinely new
coordinate, while retaining all previous restrictions on the selected family.

`properStateCover_of_light_tests` derives the branch hypothesis from physical
packings of tests on unfixed coordinates. No role-tagged notion of packing is
used. The next module supplies these tests automatically from actual residuals.
-/

noncomputable section
open scoped Classical

namespace Erdos571.TreeCut
open Finset SimpleGraph RootedPacking

variable {I U V : Type*} [Fintype U]

/-- Retain all old selection conditions and fix the listed coordinates. -/
def fibre (C : Finset I) (x : I → U → V) (A : Finset U) (z : U → V) : Finset I :=
  C.filter (fun c => ∀ u ∈ A, x c u = z u)

@[simp] lemma mem_fibre (C : Finset I) (x : I → U → V) (A : Finset U)
    (z : U → V) (c : I) : c ∈ fibre C x A z ↔ c ∈ C ∧ ∀ u ∈ A, x c u = z u := by
  simp [fibre]

lemma fibre_insert (C : Finset I) (x : I → U → V) (A : Finset U) (z : U → V)
    (u : U) (v : V) (hu : u ∉ A) :
    fibre C x (insert u A) (Function.update z u v) =
      (fibre C x A z).filter (fun c => x c u = v) := by
  ext c
  simp only [mem_fibre, Finset.mem_filter, Finset.forall_mem_insert, Function.update_self]
  have hz : (∀ w ∈ A, x c w = Function.update z u v w) ↔ ∀ w ∈ A, x c w = z w := by
    apply forall₂_congr
    intro w hw
    rw [Function.update_of_ne (show w ≠ u from fun h => hu (h ▸ hw))]
  rw [hz]
  tauto

/-- An explicit finite cover of each nonempty proper partial state by role/image
branches, each of which fixes a previously unfixed role. -/
def ProperStateCover (C : Finset I) (x : I → U → V) (K : ℕ) : Prop :=
  ∀ (A : Finset U) (z : U → V), A.Nonempty → A ≠ Finset.univ →
    ∃ H : Finset (U × V), H.card ≤ K ∧
      (∀ b ∈ H, b.1 ∉ A) ∧
      ∀ c ∈ fibre C x A z, ∃ b ∈ H, x c b.1 = b.2

/-- Physical light tests imply finite proper-state covers. Each test is a
subset of the *unfixed* roles; its physical supports live in `V`, not `U × V`. -/
theorem properStateCover_of_light_tests (C : Finset I) (x : I → U → V) (q : ℕ)
    (htest : ∀ (A : Finset U) (z : U → V), A.Nonempty → A ≠ Finset.univ →
      ∃ P : Finset U, Disjoint P A ∧
        ¬HasPacking (fun c : fibre C x A z => Set.range (fun u : P => x c.val u.val)) q) :
    ProperStateCover C x ((Fintype.card U)^2 * (q-1)) := by
  intro A z hA hp
  obtain ⟨P, hPA, hno⟩ := htest A z hA hp
  obtain ⟨S, hS, hcover⟩ := exists_array_cover (fibre C x A z)
    (fun c (u : P) => x c u.val) hno
  refine ⟨P ×ˢ S, ?_, ?_, ?_⟩
  · have hP : P.card ≤ Fintype.card U := Finset.card_le_univ P
    simp only [Fintype.card_coe] at hS
    calc
      (P ×ˢ S).card = P.card * S.card := Finset.card_product _ _
      _ ≤ P.card * (P.card * (q-1)) := Nat.mul_le_mul_left _ hS
      _ = P.card^2 * (q-1) := by ring
      _ ≤ (Fintype.card U)^2 * (q-1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hP 2)
  · intro b hb ha
    exact Finset.disjoint_left.mp hPA (Finset.mem_product.mp hb).1 ha
  · intro c hc
    obtain ⟨u, hu⟩ := hcover c hc
    exact ⟨(u.val, x c u.val), Finset.mem_product.mpr ⟨u.property, hu⟩, rfl⟩

/-- A fully recursive completion bound for every nonempty partial fibre.
Only uniqueness after fixing *all* roles and the explicit branch covers are
assumptions; no intermediate completion count is assumed. -/
theorem card_fibre_le (C : Finset I) (x : I → U → V) {K : ℕ}
    (hinj : Set.InjOn x (C : Set I)) (hcover : ProperStateCover C x K)
    (A : Finset U) (z : U → V) (hA : A.Nonempty) :
    (fibre C x A z).card ≤ K ^ (Fintype.card U - A.card) := by
  suffices ∀ k : ℕ, ∀ A : Finset U, ∀ z : U → V, A.Nonempty →
      Fintype.card U - A.card = k → (fibre C x A z).card ≤ K^k from
    this _ A z hA rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A z hA hk
    by_cases hfull : A = Finset.univ
    · subst A
      have hk0 : k = 0 := by simpa using hk.symm
      rw [hk0, pow_zero]
      apply Finset.card_le_one.mpr
      intro c hc c' hc'
      obtain ⟨hc, hz⟩ := (mem_fibre _ _ _ _ _).mp hc
      obtain ⟨hc', hz'⟩ := (mem_fibre _ _ _ _ _).mp hc'
      apply hinj hc hc'
      funext u
      exact (hz u (Finset.mem_univ _)).trans (hz' u (Finset.mem_univ _)).symm
    · obtain ⟨H, hH, hnew, hhit⟩ := hcover A z hA hfull
      have ha : A.card < Fintype.card U := by
        have hss : A ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hfull⟩
        simpa using Finset.card_lt_card hss
      have hkpos : 0 < k := by omega
      have hbranch (b : U × V) (hb : b ∈ H) :
          ((fibre C x A z).filter (fun c => x c b.1 = b.2)).card ≤ K^(k-1) := by
        rw [← fibre_insert C x A z b.1 b.2 (hnew b hb)]
        apply ih (k-1) (by omega) (insert b.1 A) (Function.update z b.1 b.2)
          (Finset.insert_nonempty _ _)
        rw [Finset.card_insert_of_notMem (hnew b hb)]
        omega
      have hsub : fibre C x A z ⊆ H.biUnion
          (fun b => (fibre C x A z).filter (fun c => x c b.1 = b.2)) := by
        intro c hc
        obtain ⟨b, hb, hcb⟩ := hhit c hc
        exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨hc, hcb⟩⟩
      calc
        (fibre C x A z).card ≤ (H.biUnion
            (fun b => (fibre C x A z).filter (fun c => x c b.1 = b.2))).card :=
          Finset.card_le_card hsub
        _ ≤ ∑ b ∈ H, ((fibre C x A z).filter (fun c => x c b.1 = b.2)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ H, K^(k-1) := Finset.sum_le_sum hbranch
        _ = H.card * K^(k-1) := by simp
        _ ≤ K * K^(k-1) := Nat.mul_le_mul_right _ hH
        _ = K^k := by rw [← pow_succ', Nat.sub_add_cancel hkpos]

/-- Initial physical maximal packing plus the recursively proved proper-state
bound. This is the selected-core constant from the macro calculus. -/
theorem card_le_of_properStateCover (C : Finset I) (x : I → U → V) {t K : ℕ}
    (hinj : Set.InjOn x (C : Set I))
    (hno : ¬HasPacking (fun c : C => Set.range (x c.val)) t)
    (hcover : ProperStateCover C x K) :
    C.card ≤ (Fintype.card U)^2 * (t-1) * K^(Fintype.card U-1) := by
  apply card_le_of_no_array_packing C x hno
  intro u v
  have h := card_fibre_le C x hinj hcover {u} (fun _ => v) (Finset.singleton_nonempty _)
  simpa [fibre] using h

/-- The explicit `a²(t-1)[a²(q-1)]^(a-1)` selected-completion bound. -/
theorem selected_completion_bound (C : Finset I) (x : I → U → V) (t q : ℕ)
    (hinj : Set.InjOn x (C : Set I))
    (hno : ¬HasPacking (fun c : C => Set.range (x c.val)) t)
    (htest : ∀ (A : Finset U) (z : U → V), A.Nonempty → A ≠ Finset.univ →
      ∃ P : Finset U, Disjoint P A ∧
        ¬HasPacking (fun c : fibre C x A z => Set.range (fun u : P => x c.val u.val)) q) :
    C.card ≤ (Fintype.card U)^2 * (t-1) *
      ((Fintype.card U)^2 * (q-1))^(Fintype.card U-1) :=
  card_le_of_properStateCover C x hinj hno (properStateCover_of_light_tests C x q htest)

end Erdos571.TreeCut
