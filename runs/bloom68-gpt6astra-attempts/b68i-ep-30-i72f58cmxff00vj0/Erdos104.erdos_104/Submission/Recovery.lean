import Submission.GeometryBounds

/-!
# Finite recovery from seven unit-circle stars

A target is admissible for a family of helper pairs if each helper pair and the target
lie on a unit circle, and these circles are distinct. Seven helper pairs leave at most
two admissible real targets. This is a finite recovery bound, not an asymptotic bound
for the original unit-circle conjecture.
-/

open EuclideanGeometry

namespace UnitCircleBounds

private lemma finite_ncard_le_two_of_three {α : Type*} (S : Set α)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → c = a ∨ c = b) :
    S.Finite ∧ S.ncard ≤ 2 := by
  classical
  by_cases hex : ∃ a ∈ S, ∃ b ∈ S, a ≠ b
  · obtain ⟨a, ha, b, hb, hab⟩ := hex
    have hsub : S ⊆ {a, b} := by
      intro c hc
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h a ha b hb c hc hab
    have hf : ({a, b} : Set α).Finite := Set.toFinite _
    refine ⟨hf.subset hsub, ?_⟩
    simpa only [Set.ncard_pair hab] using Set.ncard_le_ncard hsub hf
  · have hs : S.Subsingleton := by
      intro a ha b hb
      by_contra hab
      exact hex ⟨a, ha, b, hb, hab⟩
    exact ⟨hs.finite, ((Set.ncard_le_one hs.finite).mpr hs).trans (by decide)⟩

/-- The possible unit circles through a specified pair. -/
def throughPair (a b : Plane) : Set (Sphere Plane) :=
  {s | s.radius = 1 ∧ a ∈ s ∧ b ∈ s}

lemma throughPair_finite_bound {a b : Plane} (hab : a ≠ b) :
    (throughPair a b).Finite ∧ (throughPair a b).ncard ≤ 2 := by
  apply finite_ncard_le_two_of_three
  intro s₁ hs₁ s₂ hs₂ s hs hne
  exact circle_eq_or_eq_of_pair hab hne hs₁.1 hs₂.1 hs.1
    hs₁.2.1 hs₂.2.1 hs.2.1 hs₁.2.2 hs₂.2.2 hs.2.2

/-- All unit circles containing at least one pair from three distinct specified points. -/
def throughThreePairs (p q r : Plane) : Set (Sphere Plane) :=
  throughPair p q ∪ (throughPair p r ∪ throughPair q r)

lemma throughThreePairs_finite_bound {p q r : Plane}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (throughThreePairs p q r).Finite ∧ (throughThreePairs p q r).ncard ≤ 6 := by
  obtain ⟨hf₁, hn₁⟩ := throughPair_finite_bound hpq
  obtain ⟨hf₂, hn₂⟩ := throughPair_finite_bound hpr
  obtain ⟨hf₃, hn₃⟩ := throughPair_finite_bound hqr
  refine ⟨hf₁.union (hf₂.union hf₃), ?_⟩
  have h₁ := Set.ncard_union_le (throughPair p q) (throughPair p r ∪ throughPair q r)
  have h₂ := Set.ncard_union_le (throughPair p r) (throughPair q r)
  dsimp only [throughThreePairs]
  omega

/-- Distinct witness circles for a target and a fixed family of helper pairs. -/
def StarAdmissible {ι : Type*} (a b : ι → Plane) (p : Plane) : Prop :=
  (∀ i, p ≠ a i ∧ p ≠ b i) ∧
  ∃ s : ι → Sphere Plane, Function.Injective s ∧
    ∀ i, (s i).radius = 1 ∧ a i ∈ s i ∧ b i ∈ s i ∧ p ∈ s i

/-- Three distinct admissible targets allow at most six distinct helper stars. -/
lemma card_le_six_of_three_admissible {ι : Type*} [Fintype ι]
    (a b : ι → Plane) (hab : ∀ i, a i ≠ b i) {p q r : Plane}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : StarAdmissible a b p) (hq : StarAdmissible a b q)
    (hr : StarAdmissible a b r) : Fintype.card ι ≤ 6 := by
  classical
  obtain ⟨sp, hspinj, hsp⟩ := hp.2
  obtain ⟨sq, hsqinj, hsq⟩ := hq.2
  obtain ⟨sr, hsrinj, hsr⟩ := hr.2
  have hex : ∀ i, ∃ C : Sphere Plane,
      C ∈ throughPair (a i) (b i) ∧ C ∈ throughThreePairs p q r := by
    intro i
    by_cases he : sp i = sq i
    · refine ⟨sp i, ⟨(hsp i).1, (hsp i).2.1, (hsp i).2.2.1⟩, Or.inl ?_⟩
      exact ⟨(hsp i).1, (hsp i).2.2.2, he ▸ (hsq i).2.2.2⟩
    · have he' := circle_eq_or_eq_of_pair (hab i) he
        (hsp i).1 (hsq i).1 (hsr i).1
        (hsp i).2.1 (hsq i).2.1 (hsr i).2.1
        (hsp i).2.2.1 (hsq i).2.2.1 (hsr i).2.2.1
      rcases he' with he' | he'
      · refine ⟨sp i, ⟨(hsp i).1, (hsp i).2.1, (hsp i).2.2.1⟩,
          Or.inr (Or.inl ?_)⟩
        exact ⟨(hsp i).1, (hsp i).2.2.2, he' ▸ (hsr i).2.2.2⟩
      · refine ⟨sq i, ⟨(hsq i).1, (hsq i).2.1, (hsq i).2.2.1⟩,
          Or.inr (Or.inr ?_)⟩
        exact ⟨(hsq i).1, (hsq i).2.2.2, he' ▸ (hsr i).2.2.2⟩
  choose C hCa hCt using hex
  have hinj_of_mem (t : Plane) (ht : StarAdmissible a b t) {i j : ι}
      (he : C i = C j) (hm : t ∈ C i) : i = j := by
    obtain ⟨st, hstinj, hst⟩ := ht.2
    have hi : C i = st i := circle_eq_of_three (hab i) (ht.1 i).1.symm
      (ht.1 i).2.symm (hCa i).2.1 (hCa i).2.2 hm
      (hst i).2.1 (hst i).2.2.1 (hst i).2.2.2
    have hj : C j = st j := circle_eq_of_three (hab j) (ht.1 j).1.symm
      (ht.1 j).2.symm (hCa j).2.1 (hCa j).2.2 (he ▸ hm)
      (hst j).2.1 (hst j).2.2.1 (hst j).2.2.2
    exact hstinj (hi.symm.trans (he.trans hj))
  have hinj : Function.Injective C := by
    intro i j he
    rcases hCt i with h | h | h
    · exact hinj_of_mem p hp he h.2.1
    · exact hinj_of_mem p hp he h.2.1
    · exact hinj_of_mem q hq he h.2.1
  obtain ⟨hf, hn⟩ := throughThreePairs_finite_bound hpq hpr hqr
  let := hf.fintype
  let f : ι → throughThreePairs p q r := fun i => ⟨C i, hCt i⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    exact hinj (congrArg Subtype.val hij)
  have hcard := Fintype.card_le_of_injective f hf_inj
  rw [Set.fintypeCard_eq_ncard] at hcard
  exact hcard.trans hn

/-- Seven distinct helper stars leave at most two admissible real target positions. -/
lemma seven_star_finite_bound {ι : Type*} [Fintype ι]
    (a b : ι → Plane) (hab : ∀ i, a i ≠ b i) (hseven : 7 ≤ Fintype.card ι) :
    {p | StarAdmissible a b p}.Finite ∧ {p | StarAdmissible a b p}.ncard ≤ 2 := by
  apply finite_ncard_le_two_of_three
  intro p hp q hq r hr hpq
  by_contra h
  push Not at h
  have hn := card_le_six_of_three_admissible a b hab hpq h.1.symm h.2.symm hp hq hr
  omega

end UnitCircleBounds
