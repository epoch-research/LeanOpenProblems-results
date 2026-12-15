import Submission.FiniteSunflower
import Submission.ExactCases

/-!
# A uniform quadratic improvement at rank two

A 2-uniform finite family is represented by a finset of two-element
finsets.  Its pairwise-disjoint subfamilies are graph matchings, and the
number of family members containing a vertex is its degree.  The graph
bound below needs only a maximal matching; it does not use either of the
unfinished declarations in `Submission.Spec`.
-/

namespace Erdos20RankTwoAll

open Finset Set Erdos20FiniteLemma

/-- Two different 2-edges containing `x` meet only in `x`. -/
theorem inter_eq_singleton_of_common {α : Type} [DecidableEq α]
    {A B : Finset α} {x : α} (ha : A.card = 2) (hb : B.card = 2)
    (hxA : x ∈ A) (hxB : x ∈ B) (hAB : A ≠ B) : A ∩ B = {x} := by
  have hneq : A ∩ B ≠ A := by
    intro heq
    have hsub : A ⊆ B := by
      intro y hy
      have : y ∈ A ∩ B := by rw [heq]; exact hy
      exact (Finset.mem_inter.mp this).2
    exact hAB (Finset.eq_of_subset_of_card_le hsub (by omega))
  have hlt : (A ∩ B).card < A.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hneq⟩)
  have hone : (A ∩ B).card ≤ 1 := by omega
  apply Finset.eq_singleton_iff_unique_mem.mpr
  have hx : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨hxA, hxB⟩
  exact ⟨hx, fun y hy => (Finset.card_le_one.mp hone) y hy x hx⟩

/-- Any family of two-element edges through a fixed vertex is a sunflower. -/
theorem star_fin_sunflower {α : Type} [DecidableEq α]
    (F S : Finset (Finset α)) (x : α)
    (hF : ∀ A ∈ F, A.card = 2) (hSF : S ⊆ F)
    (hx : ∀ A ∈ S, x ∈ A) : FinSunflower S := by
  refine ⟨{x}, ?_⟩
  intro A hA B hB hAB
  exact inter_eq_singleton_of_common (hF A (hSF hA)) (hF B (hSF hB))
    (hx A hA) (hx B hB) hAB

/-- Independent graph bound: `ν` bounds all matchings and `d` bounds all
    vertex degrees.  Counting each matching edge once, each of its endpoints
    supports at most `d - 1` further edges. -/
theorem graph_card_le_maximal_matching {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) (d ν : ℕ) (hd : 1 ≤ d)
    (hF : ∀ A ∈ F, A.card = 2)
    (hdegree : ∀ x : α, (F.filter (fun A => x ∈ A)).card ≤ d)
    (hmatching : ∀ P ⊆ F, DisjointPacking P → P.card ≤ ν) :
    F.card ≤ ν * (2 * (d - 1) + 1) := by
  classical
  obtain ⟨P, hPF, hPdisj, hPcover⟩ := exists_packing F
  have hPcard : P.card ≤ ν := hmatching P hPF hPdisj
  let C := P.biUnion id
  let Q := F \ P
  let groups : α → Finset (Finset α) := fun x => Q.filter (fun A => x ∈ A)
  have hcover : Q ⊆ C.biUnion groups := by
    intro A hA
    have hAF : A ∈ F := (Finset.mem_sdiff.mp hA).1
    have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hF A hAF]; decide)
    obtain ⟨x, hxA, hxC⟩ := hPcover A hAF hAne
    exact Finset.mem_biUnion.mpr ⟨x, hxC, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
  have hgroups : ∀ x ∈ C, (groups x).card ≤ d - 1 := by
    intro x hx
    obtain ⟨E, hEP, hxE⟩ := Finset.mem_biUnion.mp hx
    have hEnot : E ∉ groups x := by
      intro h
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hEP
    have hsubset : insert E (groups x) ⊆ F.filter (fun A => x ∈ A) := by
      intro A hA
      rcases Finset.mem_insert.mp hA with rfl | hA
      · exact Finset.mem_filter.mpr ⟨hPF hEP, hxE⟩
      · obtain ⟨hAQ, hxA⟩ := Finset.mem_filter.mp hA
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hAQ).1, hxA⟩
    have hc := (Finset.card_le_card hsubset).trans (hdegree x)
    rw [Finset.card_insert_of_notMem hEnot] at hc
    omega
  have hCcard : C.card ≤ P.card * 2 := by
    apply Finset.card_biUnion_le_card_mul P id 2
    intro A hAP
    exact (hF A (hPF hAP)).le
  have hQcard : Q.card ≤ C.card * (d - 1) := by
    calc
      Q.card ≤ (C.biUnion groups).card := Finset.card_le_card hcover
      _ ≤ C.card * (d - 1) := Finset.card_biUnion_le_card_mul C groups _ hgroups
  have hdecomp : Q.card + P.card = F.card := by
    have ht := Finset.card_sdiff_add_card F P
    rw [Finset.union_eq_left.mpr hPF] at ht
    exact ht
  calc
    F.card = Q.card + P.card := hdecomp.symm
    _ ≤ (P.card * 2) * (d - 1) + P.card :=
      Nat.add_le_add_right (hQcard.trans (Nat.mul_le_mul_right _ hCcard)) _
    _ = P.card * (2 * (d - 1) + 1) := by ring
    _ ≤ ν * (2 * (d - 1) + 1) := Nat.mul_le_mul_right _ hPcard

/-- In a sunflower-free rank-two family all vertex degrees and all matching
    sizes are less than the requested number of petals. -/
theorem sunflower_free_card_le {α : Type} [DecidableEq α]
    (k : ℕ) (hk : 2 ≤ k) (F : Finset (Finset α))
    (hF : ∀ A ∈ F, A.card = 2)
    (hfree : ¬ ∃ S ⊆ F, S.card = k ∧ FinSunflower S) :
    F.card ≤ (k - 1) * (2 * (k - 2) + 1) := by
  have hdeg : ∀ x : α, (F.filter (fun A => x ∈ A)).card ≤ k - 1 := by
    intro x
    by_contra h
    have hl : k ≤ (F.filter (fun A => x ∈ A)).card := by omega
    obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq hl
    have hSF : S ⊆ F := hS.trans (Finset.filter_subset _ _)
    have hx : ∀ A ∈ S, x ∈ A := fun A hA => (Finset.mem_filter.mp (hS hA)).2
    exact hfree ⟨S, hSF, hScard, star_fin_sunflower F S x hF hSF hx⟩
  have hmatch : ∀ P ⊆ F, DisjointPacking P → P.card ≤ k - 1 := by
    intro P hPF hPdisj
    by_contra h
    have hl : k ≤ P.card := by omega
    obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq hl
    apply hfree
    refine ⟨S, hS.trans hPF, hScard, ∅, ?_⟩
    intro A hA B hB hAB
    exact Finset.disjoint_iff_inter_eq_empty.mp (hPdisj (hS hA) (hS hB) hAB)
  have hb := graph_card_le_maximal_matching F (k - 1) (k - 1) (by omega) hF hdeg hmatch
  have heq : (k - 1) - 1 = k - 2 := by omega
  simpa only [heq] using hb

/-- Convert a finite-finset sunflower theorem to the finite-ground threshold
    predicate used for the original `Set.ncard` specification. -/
theorem finite_threshold_of_finsets (n k m : ℕ)
    (hfinite : ∀ {α : Type} [DecidableEq α] (G : Finset (Finset α)),
      (∀ A ∈ G, A.card = n) → m ≤ G.card →
        ∃ S ⊆ G, S.card = k ∧ FinSunflower S) :
    Erdos20Analysis.FiniteThreshold n k m := by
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
  have hGunif : ∀ A ∈ G, A.card = n := by
    intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    have hBF : B ∈ F := hFfin.mem_toFinset.mp hB
    have hBcard := hF.1 B hBF
    rw [Set.ncard_eq_toFinset_card B (Set.toFinite B)] at hBcard
    exact hBcard
  obtain ⟨T, hTG, hTcard, K, hK⟩ := hfinite G hGunif (by rw [hGcard]; exact hF.2)
  let S : Set (Set α) := ((↑) : Finset α → Set α) '' (T : Set (Finset α))
  have hSsub : S ⊆ F := by
    rintro A ⟨B, hBT, rfl⟩
    obtain ⟨C, hCF, hBC⟩ := Finset.mem_image.mp (hTG hBT)
    rw [← hBC, toFin_coe C]
    exact hFfin.mem_toFinset.mp hCF
  have hSsize : S.ncard = k := by
    change (((↑) : Finset α → Set α) '' (T : Set (Finset α))).ncard = k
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

/-- A concrete rank-two threshold. -/
theorem threshold_two_quadratic (k : ℕ) (hk : 2 ≤ k) :
    Erdos20Analysis.Threshold 2 k ((k - 1) * (2 * (k - 2) + 1) + 1) := by
  apply (Erdos20Analysis.finite_threshold_iff (by decide) (by omega)).mpr
  apply finite_threshold_of_finsets
  intro α inst F hF hlarge
  by_contra hfree
  have hle := sunflower_free_card_le k hk F hF hfree
  omega

/-- An explicit improved upper bound, stated for every `k`. -/
theorem f_two_le_quadratic (k : ℕ) :
    Erdos20.f 2 k ≤ (k - 1) * (2 * (k - 2) + 1) + 1 := by
  by_cases hk : 2 ≤ k
  · exact (Erdos20FiniteLemma.threshold_iff_ge_f 2 k _ (by decide)).mp
      (threshold_two_quadratic k hk)
  · have hk' : k ≤ 2 := by omega
    rw [Erdos20Analysis.f_eq_k_of_le_two 2 k hk']
    omega

/-- The bound is strictly smaller than the classical `2 (k-1)^2 + 1`
    threshold whenever `k ≥ 2`. -/
theorem quadratic_strictly_improves (k : ℕ) (hk : 2 ≤ k) :
    (k - 1) * (2 * (k - 2) + 1) + 1 < 2 * (k - 1)^2 + 1 := by
  have ha : (k - 2) + 1 = k - 1 := by omega
  have hb : 1 ≤ k - 1 := by omega
  nlinarith [ha]

end Erdos20RankTwoAll
