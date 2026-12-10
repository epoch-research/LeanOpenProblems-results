import FormalConjecturesUtil

/-! # Recursive pruning of fixed-length paths

At step `j` we view the `j`-segment at each position in the current path family as a family
of shorter paths. Short segments of those paths have already been pruned, so an estimate for
exceptional endpoint pairs applies. The quantitative loss from deleting all bad long paths is
bounded by the maximum degree extension estimate. The constants are chosen before the host.
-/

open Finset

namespace Erdos571.CleanAbund

universe u v

variable {V : Type u} {l : ℕ}

/-- Contiguous subtuple, specified by its start and number of consecutive edges. -/
def slice (p : Fin (l + 1) → V) (a j : ℕ) (h : a + j ≤ l) : Fin (j + 1) → V :=
  fun i => p ⟨a + i.val, by omega⟩

open scoped Classical in
noncomputable def project (S : Finset (Fin (l + 1) → V)) (a j : ℕ) (h : a + j ≤ l) :
    Finset (Fin (j + 1) → V) :=
  S.image fun p => slice p a j h

lemma project_mono {S T : Finset (Fin (l + 1) → V)} (hST : S ⊆ T)
    (a j : ℕ) (h : a + j ≤ l) : project S a j h ⊆ project T a j h := by
  classical
  exact Finset.image_mono _ hST

lemma project_project (S : Finset (Fin (l + 1) → V)) (a j b t : ℕ)
    (ha : a + j ≤ l) (hb : b + t ≤ j) :
    project (project S a j ha) b t hb = project S (a + b) t (by omega) := by
  classical
  simp only [project, Finset.image_image]
  congr 1
  funext p i
  simp [slice, Nat.add_assoc]

open scoped Classical in
noncomputable def fiber (S : Finset (Fin (l + 1) → V)) (x y : V) :
    Finset (Fin (l + 1) → V) := S.filter fun p => p 0 = x ∧ p (Fin.last l) = y

lemma fiber_mono {S T : Finset (Fin (l + 1) → V)} (hST : S ⊆ T) (x y : V) :
    fiber S x y ⊆ fiber T x y := by
  classical
  exact Finset.filter_subset_filter _ hST

/-- Every contiguous segment of edge length at most `t` has at most `B` different projected
paths between each pair of endpoints (at each position). -/
def bounded (S : Finset (Fin (l + 1) → V)) (t B : ℕ) : Prop :=
  ∀ a j (h : a + j ≤ l), j ≤ t → ∀ x y, (fiber (project S a j h) x y).card ≤ B

lemma bounded_mono {S T : Finset (Fin (l + 1) → V)} {s t A B : ℕ}
    (h : bounded S t B) (hTS : T ⊆ S) (hst : s ≤ t) (hBA : B ≤ A) : bounded T s A := by
  intro a j h2 hjs x y
  exact (Finset.card_le_card (fiber_mono (project_mono hTS _ _ _) _ _)).trans
    ((h a j h2 (hjs.trans hst) x y).trans hBA)

lemma bounded_project {S : Finset (Fin (l + 1) → V)} {t B : ℕ}
    (h : bounded S t B) (a j : ℕ) (ha : a + j ≤ l) : bounded (project S a j ha) t B := by
  intro b q hq hqt x y
  rw [project_project]
  exact h (a+b) q _ hqt x y

lemma bounded_one (S : Finset (Fin (l + 1) → V)) : bounded S 1 1 := by
  classical
  intro a j haj hj x y
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨-, px, py⟩ := Finset.mem_filter.mp hp
  obtain ⟨-, qx, qy⟩ := Finset.mem_filter.mp hq
  funext i
  have hi : i = 0 ∨ i = Fin.last j := by
    rcases eq_or_ne (i : ℕ) 0 with h | h
    · exact Or.inl (Fin.ext h)
    · right; apply Fin.ext; change i.val = j; omega
  rcases hi with rfl | rfl
  · exact px.trans qx.symm
  · exact py.trans qy.symm

open scoped Classical in
noncomputable def exceptional (S : Finset (Fin (l + 1) → V)) (C : ℕ) :
    Finset (Fin (l + 1) → V) :=
  S.filter fun p => C < (fiber S (p 0) (p (Fin.last l))).card

/-- The multiplier in the estimate needed for the exceptional `j`-path family. -/
def lossScale (l j K Q : ℕ) := 2 * Q * (l+1) * K^(l-j)

/-- Delete the long paths that at some position project onto a bad `j`-segment. -/
lemma prune {j K Q n d B C : ℕ} (hj : j ≤ l) (S : Finset (Fin (l+1) → V))
    (hmass : n*d^l ≤ Q*S.card) (hshort : bounded S (j-1) B)
    (hbad : ∀ a (ha : a+j≤l),
      lossScale l j K Q * (exceptional (project S a j ha) C).card ≤ n*d^j)
    (hext : ∀ a (ha : a+j≤l), ∀ A : Finset (Fin (l+1)→V), A ⊆ S →
      ∀ F : Finset (Fin (j+1)→V), (∀ p ∈ A, slice p a j ha ∈ F) →
      A.card ≤ F.card*(K*d)^(l-j)) :
    ∃ S' ⊆ S, bounded S' j (max B C) ∧ n*d^l ≤ (2*Q)*S'.card := by
  classical
  let I := Fin (l-j+1)
  have hi (a : I) : a.val+j ≤ l := by have := a.isLt; omega
  let bad (a : I) := exceptional (project S a.val j (hi a)) C
  let fail (a : I) := S.filter fun p => slice p a.val j (hi a) ∈ bad a
  let U := Finset.univ.biUnion fail
  have hUS : U ⊆ S := by
    intro p hp
    obtain ⟨i, -, hpi⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hpi).1
  let T := S \ U
  have hTS : T ⊆ S := Finset.sdiff_subset
  refine ⟨T, hTS, ?_, ?_⟩
  · intro a q haq hq x y
    by_cases hqj : q = j
    · subst q
      let i : I := ⟨a, by omega⟩
      by_cases h : (fiber (project S a j haq) x y).card ≤ C
      · exact (Finset.card_le_card (fiber_mono (project_mono hTS _ _ _) _ _)).trans
          (h.trans (le_max_right B C))
      have hempty : fiber (project T a j haq) x y = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨hei, h0, hlast⟩ := Finset.mem_filter.mp he
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hei
        obtain ⟨hpS, hpU⟩ := Finset.mem_sdiff.mp hp
        apply hpU
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hpS, ?_⟩⟩
        change slice p a j haq ∈ exceptional (project S a j haq) C
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_image_of_mem _ hpS, ?_⟩
        change C < (fiber _ ((slice p a j haq) 0) ((slice p a j haq) (Fin.last j))).card
        change (slice p a j haq) 0 = x at h0
        change (slice p a j haq) (Fin.last j) = y at hlast
        rwa [h0, hlast, lt_iff_not_ge]
      simp [hempty]
    · exact (bounded_mono hshort hTS (show q ≤ j-1 by omega) (le_max_left B C)) a q haq le_rfl x y
  · have hf (a : I) : (2*Q*(l+1))*(fail a).card ≤ n*d^l := by
      have he := hext a (hi a) (fail a) (Finset.filter_subset _ _) (bad a)
        (fun p hp => (Finset.mem_filter.mp hp).2)
      calc
        (2*Q*(l+1))*(fail a).card ≤ (2*Q*(l+1))*((bad a).card*(K*d)^(l-j)) :=
          Nat.mul_le_mul_left _ he
        _ = (lossScale l j K Q * (bad a).card) * d^(l-j) := by simp only [lossScale, mul_pow]; ring
        _ ≤ (n*d^j)*d^(l-j) := Nat.mul_le_mul_right _ (hbad _ (hi a))
        _ = n*d^l := by rw [Nat.mul_assoc, ←pow_add, Nat.add_sub_of_le hj]
    obtain ⟨a, -, ham⟩ := Finset.exists_max_image (Finset.univ : Finset I) (fun a => (fail a).card)
      (by exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
    have hunion : U.card ≤ (l+1)*(fail a).card := calc
      U.card ≤ ∑ b : I, (fail b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b : I, (fail a).card := Finset.sum_le_sum ham
      _ = (l-j+1)*(fail a).card := by simp [I]
      _ ≤ (l+1)*(fail a).card := Nat.mul_le_mul_right _ (by omega)
    have hremoved : (2*Q)*U.card ≤ n*d^l := calc
      _ ≤ (2*Q)*((l+1)*(fail a).card) := Nat.mul_le_mul_left _ hunion
      _ = (2*Q*(l+1))*(fail a).card := by ring
      _ ≤ _ := hf a
    have hcard : T.card + U.card = S.card := Finset.card_sdiff_add_card_eq_card hUS
    have heq : (2*Q)*T.card + (2*Q)*U.card = 2*(Q*S.card) := by rw [←Nat.mul_add, hcard]; ring
    omega

/-- Data at one host and at a chosen degree `d`. The function `P j` is its set of valid
length-`j` paths. The functions `cut` and `deg` depend in order on a length, a bound for
proper projections, and the desired inverse exceptional fraction. -/
structure HostData {V : Type u} (k l K W n d : ℕ)
    (cut deg : ℕ → ℕ → ℕ → ℕ) (P : (j : ℕ) → Finset (Fin (j+1) → V)) : Prop where
  enough : n*d^l ≤ W*(P l).card
  slice_mem : ∀ a j (ha : a+j ≤ l) p, p ∈ P l → slice p a j ha ∈ P j
  extend_bound : ∀ a j (ha : a+j ≤ l) (S : Finset (Fin (l+1) → V)), S ⊆ P l →
    ∀ F : Finset (Fin (j+1) → V), (∀ p ∈ S, slice p a j ha ∈ F) →
    S.card ≤ F.card*(K*d)^(l-j)
  few_exceptional : ∀ j, 2 ≤ j → j ≤ k → ∀ B r, deg j B r ≤ d →
    ∀ S : Finset (Fin (j+1) → V), S ⊆ P j → bounded S (j-1) B →
    r*(exceptional S (cut j B r)).card ≤ n*d^j

/-- Given a pruning threshold and a minimum degree threshold for each short path length / prior
bound / desired exceptional fraction, obtain a uniform threshold and a large family of long
paths with all short projections bounded.  All constants precede `n`, `d`, and the vertex type. -/
theorem uniform (k l K W : ℕ) (hkl : k ≤ l) (cut deg : ℕ → ℕ → ℕ → ℕ) :
    ∃ B D Q : ℕ, 0 < B ∧ 0 < Q ∧ ∀ {V : Type u} {n d : ℕ}
      (P : (j : ℕ) → Finset (Fin (j+1) → V)), HostData k l K W n d cut deg P → D ≤ d →
      ∃ S ⊆ P l, bounded S k B ∧ n*d^l ≤ Q*S.card := by
  classical
  suffices ∀ t, t ≤ k → ∃ B D Q : ℕ, 0 < B ∧ 0 < Q ∧ ∀ {V : Type u} {n d : ℕ}
      (P : (j : ℕ) → Finset (Fin (j+1) → V)), HostData k l K W n d cut deg P → D ≤ d →
      ∃ S ⊆ P l, bounded S t B ∧ n*d^l ≤ Q*S.card by exact this k le_rfl
  intro t htk
  induction t with
  | zero =>
    refine ⟨1, 0, W+1, by decide, by omega, ?_⟩
    intro V n d P hP _
    refine ⟨P l, Finset.Subset.rfl, bounded_mono (bounded_one _) Finset.Subset.rfl
      (by decide : 0 ≤ 1) le_rfl, hP.enough.trans (Nat.mul_le_mul_right _ (by omega))⟩
  | succ t ih =>
    by_cases ht : t = 0
    · subst t
      refine ⟨1, 0, W+1, by decide, by omega, ?_⟩
      intro V n d P hP _
      exact ⟨P l, Finset.Subset.rfl, bounded_one _, hP.enough.trans (Nat.mul_le_mul_right _ (by omega))⟩
    obtain ⟨B, D, Q, hB, hQ, ih⟩ := ih (Nat.le_of_succ_le htk)
    let j := t+1
    let r := lossScale l j K Q
    refine ⟨max B (cut j B r), max D (deg j B r), 2*Q, lt_of_lt_of_le hB (le_max_left ..),
      by omega, ?_⟩
    intro V n d P hP hD
    obtain ⟨S, hSP, hS, hmass⟩ := ih P hP ((le_max_left ..).trans hD)
    have hj : j ≤ l := htk.trans hkl
    have hSj : bounded S (j-1) B := by simpa [j] using hS
    obtain ⟨S', hS'S, hgood, hmass'⟩ := prune hj S hmass hSj (C := cut j B r)
      (fun a ha => hP.few_exceptional j (by dsimp [j]; omega) htk B r ((le_max_right ..).trans hD)
        (project S a j ha) (by
          rintro s hs
          obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
          exact hP.slice_mem a j ha p (hSP hp))
        (bounded_project hSj a j ha))
      (fun a ha A hAS => hP.extend_bound a j ha A (hAS.trans hSP))
    exact ⟨S', hS'S.trans hSP, hgood, hmass'⟩

end Erdos571.CleanAbund
