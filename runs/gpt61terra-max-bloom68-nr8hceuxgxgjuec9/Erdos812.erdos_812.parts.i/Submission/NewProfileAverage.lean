import Submission.AnchorRewire

/-!
# Double counting for correlated Ramsey profiles

This file proves the finite pair-averaging identity and the actual Ramsey
subgraph extraction step. It does not import or change the problem Spec.
-/

open Combinatorics
open scoped BigOperators

namespace Erdos812NewProfile

/-- Count the same anchor--anchor--profile triples in two ways. -/
theorem pair_count {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : Finset α) (B : Finset β) (Y : Finset γ) (P : α → γ → Prop) (Q : β → γ → Prop)
    [∀ a y, Decidable (P a y)] [∀ b y, Decidable (Q b y)] :
    (∑ y ∈ Y, (A.filter (fun a => P a y)).card * (B.filter (fun b => Q b y)).card) =
      ∑ a ∈ A, ∑ b ∈ B, (Y.filter (fun y => P a y ∧ Q b y)).card := by
  classical
  have hterm (y : γ) :
      (A.filter (fun a => P a y)).card * (B.filter (fun b => Q b y)).card =
        ∑ a ∈ A, ∑ b ∈ B, if P a y ∧ Q b y then (1 : ℕ) else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
    simp only [Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    by_cases hP : P a y <;> by_cases hQ : Q b y <;> simp [hP, hQ]
  calc
    _ = ∑ y ∈ Y, ∑ a ∈ A, ∑ b ∈ B,
          if P a y ∧ Q b y then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro y hy
      exact hterm y
    _ = ∑ a ∈ A, ∑ b ∈ B, ∑ y ∈ Y,
          if P a y ∧ Q b y then (1 : ℕ) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      exact Finset.sum_boole (fun y => P a y ∧ Q b y) Y

/-- If each pair of anchors accepts at most k profiles, their total product
of degrees is at most |A| |B| k. -/
theorem pair_average {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : Finset α) (B : Finset β) (Y : Finset γ) (P : α → γ → Prop) (Q : β → γ → Prop)
    [∀ a y, Decidable (P a y)] [∀ b y, Decidable (Q b y)]
    (k : ℕ) (hk : ∀ a ∈ A, ∀ b ∈ B, (Y.filter (fun y => P a y ∧ Q b y)).card ≤ k) :
    (∑ y ∈ Y, (A.filter (fun a => P a y)).card * (B.filter (fun b => Q b y)).card)
      ≤ A.card * B.card * k := by
  classical
  rw [pair_count A B Y P Q]
  calc
    _ ≤ ∑ _a ∈ A, ∑ _b ∈ B, k := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      exact hk a ha b hb
    _ = _ := by simp [Nat.mul_assoc]


/-- Profiles that see a red anchor in red and a blue anchor in blue. -/
noncomputable def pairProfiles {M : ℕ} (F : SimpleGraph (Fin M))
    (Y : Finset (Fin M)) (a b : Fin M) : Finset (Fin M) := by
  classical
  exact Y.filter (fun y => F.Adj a y ∧ Fᶜ.Adj b y)

lemma mem_pairProfiles {M : ℕ} (F : SimpleGraph (Fin M))
    (Y : Finset (Fin M)) (a b y : Fin M) :
    y ∈ pairProfiles F Y a b ↔ y ∈ Y ∧ F.Adj a y ∧ Fᶜ.Adj b y := by
  classical
  simp [pairProfiles]

/-- A red-complete and a blue-complete anchor force the core together with
all their compatible profiles to be n-free. By Ramsey's theorem that group
has at most k vertices when `|Q|+k+1` reaches `R(n)`. -/
theorem anchor_pair_bound {M n k : ℕ} (F : SimpleGraph (Fin M))
    (Q Y : Finset (Fin M)) (a b : Fin M)
    (hQY : Disjoint Q Y)
    (hred : ∀ q ∈ Q, F.Adj a q)
    (hblue : ∀ q ∈ Q, Fᶜ.Adj b q)
    (hfree : F.CliqueFree (n + 1)) (hfreec : Fᶜ.CliqueFree (n + 1))
    (hsize : Erdos812Gap.R n ≤ Q.card + k + 1) :
    (pairProfiles F Y a b).card ≤ k := by
  classical
  let S := pairProfiles F Y a b
  have hSY : S ⊆ Y := by
    intro x hx
    exact ((mem_pairProfiles F Y a b x).mp hx).1
  have hQS : Disjoint Q S := hQY.mono_right hSY
  have ha : ∀ x ∈ ({a} : Finset (Fin M)), ∀ v ∈ Q ∪ S, F.Adj x v := by
    intro x hx v hv
    have hxa : x = a := Finset.mem_singleton.mp hx
    subst x
    rcases Finset.mem_union.mp hv with hv | hv
    · exact hred v hv
    · exact ((mem_pairProfiles F Y a b v).mp hv).2.1
  have hb : ∀ x ∈ ({b} : Finset (Fin M)), ∀ v ∈ Q ∪ S, Fᶜ.Adj x v := by
    intro x hx v hv
    have hxb : x = b := Finset.mem_singleton.mp hx
    subst x
    rcases Finset.mem_union.mp hv with hv | hv
    · exact hblue v hv
    · exact ((mem_pairProfiles F Y a b v).mp hv).2.2
  by_contra hn
  change ¬ S.card ≤ k at hn
  have hs : k + 1 ≤ S.card := by omega
  have hu : Erdos812Gap.R n ≤ (Q ∪ S).card := by
    rw [Finset.card_union_of_disjoint hQS]
    omega
  obtain ⟨T, hT, hTcard⟩ := Finset.exists_subset_card_eq hu
  obtain ⟨C, hCT, hCcard, hc⟩ := Erdos812Rewire.ramsey_subset F T hTcard
  have hCsub : C ⊆ Q ∪ S := hCT.trans hT
  rcases hc with hc | hc
  · exact (Erdos812Rewire.core_clique_free F (Q ∪ S) {a}
        (Finset.singleton_nonempty a) ha hfree C hCsub hCcard) hc
  · exact (Erdos812Rewire.core_clique_free Fᶜ (Q ∪ S) {b}
        (Finset.singleton_nonempty b) hb hfreec C hCsub hCcard) hc


/-- Number of red edges from a profile to a specified anchor set. -/
noncomputable def redDegreeTo {M : ℕ} (F : SimpleGraph (Fin M))
    (A : Finset (Fin M)) (y : Fin M) : ℕ := by
  classical
  exact (A.filter (fun a => F.Adj a y)).card

/-- Number of blue edges from a profile to a specified anchor set. -/
noncomputable def blueDegreeTo {M : ℕ} (F : SimpleGraph (Fin M))
    (B : Finset (Fin M)) (y : Fin M) : ℕ := by
  classical
  exact (B.filter (fun b => Fᶜ.Adj b y)).card

/-- The pair-average bound specialized to Ramsey graphs. -/
theorem graph_anchor_average {M n k : ℕ} (F : SimpleGraph (Fin M))
    (Q Y A B : Finset (Fin M))
    (hQY : Disjoint Q Y)
    (hred : ∀ a ∈ A, ∀ q ∈ Q, F.Adj a q)
    (hblue : ∀ b ∈ B, ∀ q ∈ Q, Fᶜ.Adj b q)
    (hfree : F.CliqueFree (n + 1)) (hfreec : Fᶜ.CliqueFree (n + 1))
    (hsize : Erdos812Gap.R n ≤ Q.card + k + 1) :
    (∑ y ∈ Y, redDegreeTo F A y * blueDegreeTo F B y) ≤ A.card * B.card * k := by
  classical
  have hk : ∀ a ∈ A, ∀ b ∈ B,
      (Y.filter (fun y => F.Adj a y ∧ Fᶜ.Adj b y)).card ≤ k := by
    intro a ha b hb
    have hh := anchor_pair_bound F Q Y a b hQY (hred a ha) (hblue b hb) hfree hfreec hsize
    simpa [pairProfiles] using hh
  have hs := pair_average A B Y (fun a y => F.Adj a y)
      (fun b y => Fᶜ.Adj b y) k hk
  simpa [redDegreeTo, blueDegreeTo] using hs

/-- Middle profiles, each with at least t red A-neighbours and u blue
B-neighbours, must satisfy the explicit anchor-average cardinality bound. -/
theorem middle_card_bound {M n k t u : ℕ} (F : SimpleGraph (Fin M))
    (Q Y A B : Finset (Fin M))
    (hQY : Disjoint Q Y)
    (hred : ∀ a ∈ A, ∀ q ∈ Q, F.Adj a q)
    (hblue : ∀ b ∈ B, ∀ q ∈ Q, Fᶜ.Adj b q)
    (hfree : F.CliqueFree (n + 1)) (hfreec : Fᶜ.CliqueFree (n + 1))
    (hsize : Erdos812Gap.R n ≤ Q.card + k + 1)
    (hdegree : ∀ y ∈ Y, t ≤ redDegreeTo F A y ∧ u ≤ blueDegreeTo F B y) :
    Y.card * (t * u) ≤ A.card * B.card * k := by
  classical
  have low : Y.card * (t * u) ≤
      ∑ y ∈ Y, redDegreeTo F A y * blueDegreeTo F B y := by
    calc
      _ = ∑ _y ∈ Y, t * u := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro y hy
        exact Nat.mul_le_mul (hdegree y hy).1 (hdegree y hy).2
  exact low.trans (graph_anchor_average F Q Y A B hQY hred hblue hfree hfreec hsize)


/-- One class of profiles blue-complete to an old blue anchor has an
explicit off-diagonal Ramsey upper bound. No assumptions are made about
profile correlations or the new-layer edges. -/
theorem blue_anchor_class_bound {M n a : ℕ} (F : SimpleGraph (Fin M))
    (A S : Finset (Fin M))
    (hA : Fᶜ.IsClique A) (hcard : A.card + a = n)
    (hAS : Disjoint A S)
    (hblue : ∀ y ∈ S, ∀ x ∈ A, Fᶜ.Adj y x)
    (hfree : F.CliqueFree (n + 1)) (hfreec : Fᶜ.CliqueFree (n + 1)) :
    S.card < Nat.choose (n + a) a := by
  classical
  by_contra hsmall
  have hS : Nat.choose (a + n) a ≤ S.card := by
    simpa only [Nat.add_comm] using (Nat.le_of_not_gt hsmall)
  rcases Erdos812Rewire.shifted_ramsey_property a n (Erdos812Gap.graphColor F) S hS with
    ⟨T, hTS, hTcard, hTmono⟩ | ⟨T, hTS, hTcard, hTmono⟩
  · have hT : Fᶜ.IsClique T := by
      have h := (Erdos812Gap.mono_false_iff_clique_compl
        (Erdos812Gap.graphColor F) T).mp hTmono
      simpa only [Erdos812Gap.colorGraph_graphColor] using h
    have hAT : Disjoint A T := hAS.mono_right hTS
    have hU : Fᶜ.IsClique (↑(A ∪ T) : Set (Fin M)) := by
      intro x hx z hz hne
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hz with hz | hz
        · exact hA hx hz hne
        · exact (hblue z (hTS hz) x hx).symm
      · rcases Finset.mem_union.mp hz with hz | hz
        · exact hblue x (hTS hx) z hz
        · exact hT hx hz hne
    have hUcard : (A ∪ T).card = n + 1 := by
      rw [Finset.card_union_of_disjoint hAT, hTcard]
      omega
    exact hfreec _ ⟨hU, hUcard⟩
  · have hT : F.IsClique T := by
      have h := (Erdos812Gap.mono_true_iff_clique
        (Erdos812Gap.graphColor F) T).mp hTmono
      simpa only [Erdos812Gap.colorGraph_graphColor] using h
    exact hfree _ ⟨hT, hTcard⟩


/-- Red exceptions to a blue-complete anchor template. -/
noncomputable def redExceptions {M : ℕ} (F : SimpleGraph (Fin M))
    (A : Finset (Fin M)) (y : Fin M) : Finset (Fin M) := by
  classical
  exact A.filter (fun x => F.Adj y x)

lemma redExceptions_subset {M : ℕ} (F : SimpleGraph (Fin M))
    (A : Finset (Fin M)) (y : Fin M) : redExceptions F A y ⊆ A := by
  classical
  exact Finset.filter_subset _ _

/-- Profiles with at most h red exceptions on a blue anchor. -/
noncomputable def lowRedProfiles {M : ℕ} (F : SimpleGraph (Fin M))
    (A Y : Finset (Fin M)) (h : ℕ) : Finset (Fin M) := by
  classical
  exact Y.filter (fun y => (redExceptions F A y).card ≤ h)

/-- A verified union-of-fibres bound for arbitrary profiles close to a
blue-complete anchor. The uniform binomial factor is deliberately a little
larger than the size-by-size bound. -/
theorem low_red_profile_bound {M m a h : ℕ} (F : SimpleGraph (Fin M))
    (A Y : Finset (Fin M))
    (hA : Fᶜ.IsClique A) (hcard : A.card + a = m) (hAY : Disjoint A Y)
    (hfree : F.CliqueFree (m + 2)) (hfreec : Fᶜ.CliqueFree (m + 2)) :
    (lowRedProfiles F A Y h).card ≤
      ((∑ i ∈ Finset.range (h + 1), Nat.choose A.card i) *
        (Nat.choose ((m + 1) + (1 + a + h)) (1 + a + h) - 1)) := by
  classical
  let L := lowRedProfiles F A Y h
  let f := redExceptions F A
  let C := Nat.choose ((m + 1) + (1 + a + h)) (1 + a + h)
  let P : Finset (Finset (Fin M)) :=
    (Finset.range (h + 1)).biUnion (fun i => A.powersetCard i)
  have hLY : L ⊆ Y := by
    intro y hy
    exact (Finset.mem_filter.mp hy).1
  have himage : L.image f ⊆ P := by
    intro I hI
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hI
    have hyh : (f y).card ≤ h := (Finset.mem_filter.mp hy).2
    apply Finset.mem_biUnion.mpr
    refine ⟨(f y).card, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finset.mem_powersetCard.mpr ⟨redExceptions_subset F A y, rfl⟩
  have hP : P.card ≤ ∑ i ∈ Finset.range (h + 1), Nat.choose A.card i := by
    calc
      P.card ≤ ∑ i ∈ Finset.range (h + 1), (A.powersetCard i).card :=
        Finset.card_biUnion_le
      _ = _ := by simp only [Finset.card_powersetCard]
  have hcount : (L.image f).card ≤ ∑ i ∈ Finset.range (h + 1), Nat.choose A.card i :=
    (Finset.card_le_card himage).trans hP
  have hfiber : ∀ I ∈ L.image f, (L.filter (fun y => f y = I)).card ≤ C - 1 := by
    intro I hI
    obtain ⟨z, hz, hzI⟩ := Finset.mem_image.mp hI
    have hI : I ⊆ A := by
      rw [← hzI]
      exact redExceptions_subset F A z
    have hIh : I.card ≤ h := by
      have hh : (f z).card ≤ h := (Finset.mem_filter.mp hz).2
      simpa [hzI] using hh
    let S := L.filter (fun y => f y = I)
    have hSL : S ⊆ L := Finset.filter_subset _ _
    have hSY : S ⊆ Y := hSL.trans hLY
    have hAI : Fᶜ.IsClique (↑(A \ I : Finset (Fin M)) : Set (Fin M)) := by
      apply hA.subset
      intro x hx
      exact (Finset.mem_sdiff.mp hx).1
    have hAIcard : (A \ I).card + (1 + a + I.card) = m + 1 := by
      rw [Finset.card_sdiff_of_subset hI]
      have hc := Finset.card_le_card hI
      omega
    have hdis : Disjoint (A \ I) S := (hAY.mono_left Finset.sdiff_subset).mono_right hSY
    have hblue : ∀ y ∈ S, ∀ x ∈ A \ I, Fᶜ.Adj y x := by
      intro y hy x hx
      have hyY : y ∈ Y := hSY hy
      have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
      have hxI : x ∉ I := (Finset.mem_sdiff.mp hx).2
      have heq : f y = I := (Finset.mem_filter.mp hy).2
      have hne : y ≠ x := by
        intro he
        subst y
        exact (Finset.disjoint_left.mp hAY) hxA hyY
      have hnr : ¬ F.Adj y x := by
        intro hr
        apply hxI
        rw [← heq]
        exact Finset.mem_filter.mpr ⟨hxA, hr⟩
      exact ⟨hne, hnr⟩
    have hb := blue_anchor_class_bound F (A \ I) S hAI hAIcard hdis hblue hfree hfreec
    have hchoose : Nat.choose ((m + 1) + (1 + a + I.card)) (1 + a + I.card) ≤ C := by
      calc
        _ = Nat.choose ((m + 1) + (1 + a + I.card)) (m + 1) :=
          (Nat.choose_symm_add (a := m + 1) (b := 1 + a + I.card)).symm
        _ ≤ Nat.choose ((m + 1) + (1 + a + h)) (m + 1) :=
          Nat.choose_le_choose (m + 1) (by omega)
        _ = C := Nat.choose_symm_add
    change S.card ≤ C - 1
    omega
  calc
    L.card = ∑ I ∈ L.image f, (L.filter (fun y => f y = I)).card :=
      Finset.card_eq_sum_card_image f L
    _ ≤ ∑ _I ∈ L.image f, (C - 1) := Finset.sum_le_sum hfiber
    _ = (L.image f).card * (C - 1) := by simp
    _ ≤ (∑ i ∈ Finset.range (h + 1), Nat.choose A.card i) * (C - 1) :=
      Nat.mul_le_mul_right _ hcount


lemma redExceptions_card_eq {M : ℕ} (F : SimpleGraph (Fin M))
    (A : Finset (Fin M)) (y : Fin M) :
    (redExceptions F A y).card = redDegreeTo F A y := by
  classical
  simp only [redExceptions, redDegreeTo, SimpleGraph.adj_comm]

lemma blueExceptions_card_eq {M : ℕ} (F : SimpleGraph (Fin M))
    (B : Finset (Fin M)) (y : Fin M) :
    (redExceptions Fᶜ B y).card = blueDegreeTo F B y := by
  classical
  simp [redExceptions, blueDegreeTo, SimpleGraph.adj_comm]

/-- A numerical upper bound for the profiles with few exceptions. -/
noncomputable def boundaryBudget (m a N h : ℕ) : ℕ :=
  (∑ i ∈ Finset.range (h + 1), Nat.choose N i) *
    (Nat.choose ((m + 1) + (1 + a + h)) (1 + a + h) - 1)

/-- Profiles that have many usable edges to both anchor sets. -/
noncomputable def middleProfiles {M : ℕ} (F : SimpleGraph (Fin M))
    (A B Y : Finset (Fin M)) (hA hB : ℕ) : Finset (Fin M) := by
  classical
  exact Y.filter (fun y => hA < redDegreeTo F A y ∧ hB < blueDegreeTo F B y)

/-- Fully finite two-anchor flat-step inequality. The old core can be
arbitrarily recoloured, and there are no conditions on the new-layer edges. -/
theorem flat_step_bound {M m a b hA hB k : ℕ} (F : SimpleGraph (Fin M))
    (Q A B Y : Finset (Fin M))
    (hQY : Disjoint Q Y) (hAY : Disjoint A Y) (hBY : Disjoint B Y)
    (hAclique : Fᶜ.IsClique A) (hBclique : F.IsClique B)
    (hcardA : A.card + a = m) (hcardB : B.card + b = m)
    (hred : ∀ a ∈ A, ∀ q ∈ Q, F.Adj a q)
    (hblue : ∀ b ∈ B, ∀ q ∈ Q, Fᶜ.Adj b q)
    (hfree : F.CliqueFree (m + 2)) (hfreec : Fᶜ.CliqueFree (m + 2))
    (hsize : Erdos812Gap.R (m + 1) ≤ Q.card + k + 1) :
    Y.card * ((hA + 1) * (hB + 1)) ≤
      (boundaryBudget m a A.card hA + boundaryBudget m b B.card hB) *
        ((hA + 1) * (hB + 1)) + A.card * B.card * k := by
  classical
  let LA := lowRedProfiles F A Y hA
  let LB := lowRedProfiles Fᶜ B Y hB
  let T := middleProfiles F A B Y hA hB
  have hLA : LA.card ≤ boundaryBudget m a A.card hA := by
    simpa [LA, boundaryBudget] using low_red_profile_bound F A Y hAclique hcardA hAY hfree hfreec
  have hB' : (Fᶜ)ᶜ.IsClique B := by simpa using hBclique
  have hfree' : (Fᶜ)ᶜ.CliqueFree (m + 2) := by simpa using hfree
  have hLB : LB.card ≤ boundaryBudget m b B.card hB := by
    simpa [LB, boundaryBudget] using low_red_profile_bound Fᶜ B Y hB' hcardB hBY hfreec hfree'
  have hTsub : T ⊆ Y := by
    intro y hy
    exact (Finset.mem_filter.mp hy).1
  have hTdegree : ∀ y ∈ T, hA + 1 ≤ redDegreeTo F A y ∧ hB + 1 ≤ blueDegreeTo F B y := by
    intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    omega
  have hT : T.card * ((hA + 1) * (hB + 1)) ≤ A.card * B.card * k := by
    exact middle_card_bound F Q T A B (hQY.mono_right hTsub) hred hblue hfree hfreec hsize hTdegree
  have hcover : Y ⊆ LA ∪ LB ∪ T := by
    intro y hy
    by_cases hr : redDegreeTo F A y ≤ hA
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨hy, by simpa [redExceptions_card_eq] using hr⟩
    · by_cases hb : blueDegreeTo F B y ≤ hB
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨hy, by simpa [blueExceptions_card_eq] using hb⟩
      · apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨hy, by omega⟩
  have hsplit : Y.card ≤ LA.card + LB.card + T.card := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (LA ∪ LB) T
    have h3 := Finset.card_union_le LA LB
    omega
  have hlow : LA.card + LB.card ≤ boundaryBudget m a A.card hA + boundaryBudget m b B.card hB :=
    Nat.add_le_add hLA hLB
  have hs := Nat.mul_le_mul_right ((hA + 1) * (hB + 1)) hsplit
  have hb := Nat.mul_le_mul_right ((hA + 1) * (hB + 1)) hlow
  nlinarith

#print axioms pair_count
#print axioms pair_average
#print axioms anchor_pair_bound
#print axioms graph_anchor_average
#print axioms middle_card_bound
#print axioms blue_anchor_class_bound
#print axioms low_red_profile_bound
#print axioms flat_step_bound

end Erdos812NewProfile
