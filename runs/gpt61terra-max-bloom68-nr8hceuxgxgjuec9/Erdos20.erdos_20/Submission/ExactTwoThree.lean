import Submission.TriangleCounterexample

/-!
# The exact threshold for 2-uniform families and 3 petals

A maximal disjoint packing shows that a 2-uniform family without a
3-sunflower has at most six members.  Together with the two-triangle
counterexample, this proves `Erdos20.f 2 3 = 7`, independently of the
unfinished conjecture declarations.  This is a partial result, not a proof
or disproof of the general exponential conjecture.
-/
namespace Erdos20ExactTwoThree
open Finset Set Erdos20FiniteLemma

theorem inter_eq_one {α : Type} [DecidableEq α]
    {A B : Finset α} {x : α} (ha : A.card = 2) (hb : B.card = 2)
    (hxA : x ∈ A) (hxB : x ∈ B) (hAB : A ≠ B) : A ∩ B = {x} := by
  have hneq : A ∩ B ≠ A := by
    intro heq
    have hsub : A ⊆ B := by
      intro y hy
      have : y ∈ A ∩ B := by rw [heq]; exact hy
      exact (Finset.mem_inter.mp this).2
    apply hAB
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  have hlt : (A ∩ B).card < A.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hneq⟩)
  have hone : (A ∩ B).card ≤ 1 := by omega
  apply Finset.eq_singleton_iff_unique_mem.mpr
  have hx : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨hxA, hxB⟩
  exact ⟨hx, fun y hy => (Finset.card_le_one.mp hone) y hy x hx⟩

theorem three_common_vertex {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) (hF : ∀ A ∈ F, A.card = 2)
    {A B C : Finset α} {x : α}
    (hAF : A ∈ F) (hBF : B ∈ F) (hCF : C ∈ F)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hxA : x ∈ A) (hxB : x ∈ B) (hxC : x ∈ C) :
    ∃ S ⊆ F, S.card = 3 ∧ FinSunflower S := by
  refine ⟨{A, B, C}, ?_, ?_, ?_⟩
  · intro D hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl <;> assumption
  · simp [hAB, hAC, hBC]
  · refine ⟨{x}, ?_⟩
    intro D hD E hE hDE
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD hE
    have hDF : D ∈ F := by rcases hD with rfl | rfl | rfl <;> assumption
    have hEF : E ∈ F := by rcases hE with rfl | rfl | rfl <;> assumption
    have hxD : x ∈ D := by rcases hD with rfl | rfl | rfl <;> assumption
    have hxE : x ∈ E := by rcases hE with rfl | rfl | rfl <;> assumption
    exact inter_eq_one (hF D hDF) (hF E hEF) hxD hxE hDE

/-- A maximal matching has at most two edges, and its vertices cover all
    remaining edges; sunflower-freeness bounds each such vertex's incidence. -/
theorem no_sunflower_family_card_le_six {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) (hF : ∀ A ∈ F, A.card = 2)
    (hfree : ¬ ∃ S ⊆ F, S.card = 3 ∧ FinSunflower S) : F.card ≤ 6 := by
  classical
  obtain ⟨P, hPF, hPdisj, hPcover⟩ := exists_packing F
  have hPcard : P.card ≤ 2 := by
    by_contra h
    have h3 : 3 ≤ P.card := by omega
    obtain ⟨S, hSP, hScard⟩ := Finset.exists_subset_card_eq h3
    apply hfree
    refine ⟨S, hSP.trans hPF, hScard, ∅, ?_⟩
    intro A hA B hB hAB
    exact Finset.disjoint_iff_inter_eq_empty.mp (hPdisj (hSP hA) (hSP hB) hAB)
  let C := P.biUnion id
  let Q := F \ P
  let groups : α → Finset (Finset α) := fun x => Q.filter (fun A => x ∈ A)
  have hcover : Q ⊆ C.biUnion groups := by
    intro A hA
    have hAF : A ∈ F := (Finset.mem_sdiff.mp hA).1
    have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hF A hAF]; decide)
    obtain ⟨x, hxA, hxC⟩ := hPcover A hAF hAne
    exact Finset.mem_biUnion.mpr ⟨x, hxC, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
  have hgroups : ∀ x ∈ C, (groups x).card ≤ 1 := by
    intro x hx
    obtain ⟨E, hEP, hxE⟩ := Finset.mem_biUnion.mp hx
    apply Finset.card_le_one.mpr
    intro A hA B hB
    by_contra hAB
    have hAQ : A ∈ Q := (Finset.mem_filter.mp hA).1
    have hBQ : B ∈ Q := (Finset.mem_filter.mp hB).1
    have hxA : x ∈ A := (Finset.mem_filter.mp hA).2
    have hxB : x ∈ B := (Finset.mem_filter.mp hB).2
    have hAF : A ∈ F := (Finset.mem_sdiff.mp hAQ).1
    have hBF : B ∈ F := (Finset.mem_sdiff.mp hBQ).1
    have hAP : A ∉ P := (Finset.mem_sdiff.mp hAQ).2
    have hBP : B ∉ P := (Finset.mem_sdiff.mp hBQ).2
    have hEA : E ≠ A := fun heq => hAP (heq ▸ hEP)
    have hEB : E ≠ B := fun heq => hBP (heq ▸ hEP)
    exact hfree (three_common_vertex F hF (hPF hEP) hAF hBF hEA hEB hAB hxE hxA hxB)
  have hCcard : C.card ≤ P.card * 2 := by
    apply Finset.card_biUnion_le_card_mul P id 2
    intro A hAP
    simp [hF A (hPF hAP)]
  have hQcard : Q.card ≤ C.card := by
    calc
      Q.card ≤ (C.biUnion groups).card := Finset.card_le_card hcover
      _ ≤ C.card * 1 := Finset.card_biUnion_le_card_mul C groups 1 hgroups
      _ = C.card := by simp
  have hdecomp : Q.card + P.card = F.card := by
    have ht := Finset.card_sdiff_add_card F P
    rw [Finset.union_eq_left.mpr hPF] at ht
    exact ht
  omega

theorem finite_six_bound {α : Type} [DecidableEq α] (F : Finset (Finset α))
    (hF : ∀ A ∈ F, A.card = 2) (hsize : 7 ≤ F.card) :
    ∃ S ⊆ F, S.card = 3 ∧ FinSunflower S := by
  by_contra hfree
  have hle := no_sunflower_family_card_le_six F hF hfree
  omega


/-- Translate the sharp finite graph bound to the finite-ground specification. -/
theorem finite_threshold_seven : Erdos20Analysis.FiniteThreshold 2 3 7 := by
  classical
  intro α inst F hF
  have hFfin : F.Finite := Set.toFinite F
  let toFin : Set α → Finset α := fun A => (Set.toFinite A).toFinset
  have toFin_coe (A : Set α) : ((toFin A : Finset α) : Set α) = A :=
    (Set.toFinite A).coe_toFinset
  have htoFin : Function.Injective toFin := by
    intro A B heq
    calc
      A = (toFin A : Set α) := (toFin_coe A).symm
      _ = (toFin B : Set α) := congrArg (fun Z : Finset α => (Z : Set α)) heq
      _ = B := toFin_coe B
  let G : Finset (Finset α) := hFfin.toFinset.image toFin
  have hGcard : G.card = F.ncard := by
    change (hFfin.toFinset.image toFin).card = F.ncard
    rw [Finset.card_image_iff.mpr htoFin.injOn, Set.ncard_eq_toFinset_card F hFfin]
  have hGunif : ∀ A ∈ G, A.card = 2 := by
    intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    have hBF : B ∈ F := hFfin.mem_toFinset.mp hB
    have hBcard := hF.1 B hBF
    rw [Set.ncard_eq_toFinset_card B (Set.toFinite B)] at hBcard
    exact hBcard
  have hGlarge : 7 ≤ G.card := by rw [hGcard]; exact hF.2
  obtain ⟨T, hTG, hTcard, K, hK⟩ := finite_six_bound G hGunif hGlarge
  let S : Set (Set α) := ((↑) : Finset α → Set α) '' (T : Set (Finset α))
  have hSsub : S ⊆ F := by
    rintro A ⟨B, hBT, rfl⟩
    obtain ⟨C, hCF, hBC⟩ := Finset.mem_image.mp (hTG hBT)
    rw [← hBC, toFin_coe C]
    exact hFfin.mem_toFinset.mp hCF
  have hSsize : S.ncard = 3 := by
    change (((↑) : Finset α → Set α) '' (T : Set (Finset α))).ncard = 3
    rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset, hTcard]
  have hSsun : IsSunflower S := by
    refine ⟨(K : Set α), ?_⟩
    intro A hA B hB hAB
    obtain ⟨A', hA', rfl⟩ := hA
    obtain ⟨B', hB', rfl⟩ := hB
    have hne : A' ≠ B' := fun h => hAB (congrArg (fun Z : Finset α => (Z : Set α)) h)
    rw [← Finset.coe_inter]
    exact congrArg (fun Z : Finset α => (Z : Set α)) (hK A' hA' B' hB' hne)
  exact ⟨S, hSsub, hSsize, hSsun⟩

/-- The literal target function has threshold exactly 7 at rank 2 and 3 petals. -/
theorem f_two_three_eq_seven : Erdos20.f 2 3 = 7 := by
  apply Nat.le_antisymm
  · apply (Erdos20FiniteLemma.threshold_iff_ge_f 2 3 7 (by decide)).mp
    exact (Erdos20Analysis.finite_threshold_iff (by decide) (by decide)).mpr
      finite_threshold_seven
  · exact Erdos20TriangleCounterexample.f_two_three_ge_seven

end Erdos20ExactTwoThree
