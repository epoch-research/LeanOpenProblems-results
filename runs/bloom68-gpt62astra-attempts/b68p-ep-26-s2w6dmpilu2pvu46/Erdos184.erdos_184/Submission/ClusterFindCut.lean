import Submission.Basic

/-! A locally optimal cut gives every vertex at least half of its neighbours on
its opposite side. We keep the side containing more high-degree vertices. -/
namespace EG.ClusterFindAux

private def cut (E : ES) (A B : VS) : ℕ := ∑ x ∈ A, (nb E B x).card

private lemma cut_comm (E : ES) (A B : VS) : cut E A B = cut E B A := by
  calc
    _ = ∑ y ∈ B, (A.filter (fun x => ed x y ∈ E)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x y => ed x y ∈ E)
    _ = _ := by unfold cut nb; congr 1; funext y; simp_rw [ed_comm _ y]

private lemma cut_insert (E : ES) (A B : VS) {x : ℕ} (hx : x ∉ A) :
    cut E (insert x A) B = (nb E B x).card + cut E A B := Finset.sum_insert hx

private lemma half_of_max {E : ES} {T A : VS} (hE : On E T) (hA : A ⊆ T)
    (hm : ∀ S ⊆ T, cut E S (T \ S) ≤ cut E A (T \ A)) {x : ℕ} (hx : x ∈ A) :
    (nb E T x).card ≤ 2 * (nb E (T \ A) x).card := by
  have hmove := hm (A.erase x) ((Finset.erase_subset _ _).trans hA)
  rw [Finset.sdiff_erase (hA hx), cut_comm E (A.erase x),
    cut_insert E (T \ A) _ (by simp [hx]), cut_comm E (T \ A) (A.erase x)] at hmove
  have hbefore := cut_insert E (A.erase x) (T \ A) (Finset.notMem_erase x A)
  rw [Finset.insert_erase hx] at hbefore
  have heq : nb E T x = nb E (A.erase x) x ∪ nb E (T \ A) x := by
    ext y
    simp only [nb, Finset.mem_filter, Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
    constructor
    · rintro ⟨hy, he⟩
      by_cases ha : y ∈ A
      · exact Or.inl ⟨⟨(hE.ed he).1.symm, ha⟩, he⟩
      · exact Or.inr ⟨⟨hy, ha⟩, he⟩
    · rintro (⟨⟨_, ha⟩, he⟩ | ⟨⟨hy, _⟩, he⟩)
      · exact ⟨hA ha, he⟩
      · exact ⟨hy, he⟩
  have hle := Finset.card_union_le (nb E (A.erase x) x) (nb E (T \ A) x)
  rw [← heq] at hle
  omega

lemma splitHigh {E : ES} {X T : VS} {d : ℕ} (hx : X ⊆ T) (hE : On E T)
    (hi : X.card ≤ 2 * (X.filter (fun x => d ≤ (nb E T x).card)).card) :
    ∃ H M : VS, H ⊆ X ∧ M ⊆ T ∧ Disjoint H M ∧ X.card ≤ 4 * H.card ∧
      ∀ x ∈ H, d ≤ 2 * (nb E M x).card := by
  let G := X.filter (fun x => d ≤ (nb E T x).card)
  change X.card ≤ 2 * G.card at hi
  have hGX : G ⊆ X := Finset.filter_subset _ _
  obtain ⟨A, ha, hm⟩ := T.powerset.exists_max_image (fun S => cut E S (T \ S))
    (Finset.powerset_nonempty T)
  have hA := Finset.mem_powerset.mp ha
  have hmax (S : VS) (hS : S ⊆ T) := hm S (Finset.mem_powerset.mpr hS)
  let B := T \ A
  have hB : B ⊆ T := Finset.sdiff_subset
  have hcomp : T \ B = A := Finset.sdiff_sdiff_eq_self hA
  have hmaxB (S : VS) (hS : S ⊆ T) : cut E S (T \ S) ≤ cut E B (T \ B) := by
    rw [hcomp, cut_comm E B A]; exact hmax S hS
  have hcard := Finset.card_inter_add_card_sdiff G A
  by_cases hsize : (G \ A).card ≤ (G ∩ A).card
  · refine ⟨G ∩ A, B, Finset.inter_subset_left.trans hGX, hB,
      Finset.disjoint_sdiff.mono_left Finset.inter_subset_right, by omega, ?_⟩
    intro x hx
    obtain ⟨hxG, hxA⟩ := Finset.mem_inter.mp hx
    exact (Finset.mem_filter.mp hxG).2.trans (half_of_max hE hA hmax hxA)
  · have hsub : G \ A ⊆ B := fun x h =>
      Finset.mem_sdiff.mpr ⟨hx (hGX (Finset.mem_sdiff.mp h).1), (Finset.mem_sdiff.mp h).2⟩
    refine ⟨G \ A, A, Finset.sdiff_subset.trans hGX, hA, Finset.sdiff_disjoint, by omega, ?_⟩
    intro x h
    have hhalf := half_of_max hE hB hmaxB (hsub h)
    rw [hcomp] at hhalf
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2.trans hhalf

end EG.ClusterFindAux
