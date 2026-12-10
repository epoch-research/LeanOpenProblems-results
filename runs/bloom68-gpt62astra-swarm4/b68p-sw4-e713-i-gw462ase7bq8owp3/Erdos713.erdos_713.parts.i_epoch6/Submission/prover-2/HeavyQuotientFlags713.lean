import Submission.HeavySkeleton713
import Mathlib.Combinatorics.SimpleGraph.Density

/-! Deterministic choices in finitely many dense blocks. All error counts are
counts of **ordered** pairs. No independence or regularity hypothesis is used. -/
namespace HeavyTag713
open SimpleGraph Finset
open scoped Classical

/-- Missing ordered flags in the indicated rectangle. -/
noncomputable def missingFlags {V : Type*} (G : SimpleGraph V) (A D : Finset V) : ℕ :=
  ((A ×ˢ D).filter fun z => ¬ G.Adj z.1 z.2).card

/-- Rewrite the classical count using a supplied adjacency decision procedure. -/
theorem missingFlags_eq_filter {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A D : Finset V) : missingFlags G A D = ((A ×ˢ D).filter fun z => ¬ G.Adj z.1 z.2).card :=
  congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- The complementary count in mathlib's `SimpleGraph.interedges` convention.
This identity needs no disjointness, nonemptiness or equal-size hypothesis. -/
theorem interedges_add_missingFlags {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A D : Finset V) : (G.interedges A D).card + missingFlags G A D = A.card*D.card := by
  rw [missingFlags_eq_filter G A D,G.interedges_def,← card_product]
  exact card_filter_add_card_filter_not _

/-- Exact conversion if a class extractor bounds present flags from below. -/
theorem missingFlags_le_iff {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A D : Finset V) (δ : ℝ) : (missingFlags G A D : ℝ) ≤ δ*A.card*D.card ↔
    (1-δ)*A.card*D.card ≤ ((G.interedges A D).card : ℝ) := by
  have h : ((G.interedges A D).card : ℝ) + missingFlags G A D = (A.card:ℝ)*D.card :=
    by exact_mod_cast interedges_add_missingFlags G A D
  constructor <;> intro he <;> nlinarith only [h,he]

namespace QuotientLift
variable {V I : Type*}

noncomputable def missRow (G : SimpleGraph V) (D : Finset V) (x : V) : Finset V :=
  D.filter fun y => ¬ G.Adj x y

theorem adj_of_notMem_missRow {G : SimpleGraph V} {D : Finset V} {x y : V} (hy : y ∈ D)
    (hh : y ∉ missRow G D x) : G.Adj x y := by
  by_contra h; exact hh (mem_filter.mpr ⟨hy,h⟩)

theorem missingFlags_eq_sum (G : SimpleGraph V) (A D : Finset V) :
    missingFlags G A D = ∑ x ∈ A, (missRow G D x).card := by
  simp only [missingFlags,missRow,card_filter,sum_product]

/-- Markov in a single block, with a strictly positive integral denominator. -/
theorem badRow_bound (G : SimpleGraph V) (A D : Finset V) (t : ℕ)
    (hm : missingFlags G A D < (t+1)^2) : (A.filter fun x => t < (missRow G D x).card).card ≤ t := by
  classical
  let T := A.filter fun x => t < (missRow G D x).card
  have h : T.card*(t+1) ≤ missingFlags G A D := calc
    T.card*(t+1) = ∑ _ ∈ T, (t+1) := by simp
    _ ≤ ∑ x ∈ T, (missRow G D x).card := sum_le_sum fun _ hx => (mem_filter.mp hx).2
    _ ≤ ∑ x ∈ A, (missRow G D x).card := sum_le_sum_of_subset (filter_subset ..)
    _ = _ := (missingFlags_eq_sum ..).symm
  by_contra! hh
  have hc := Nat.mul_le_mul_right (t+1) (show t+1 ≤ T.card from hh)
  exact hm.not_ge (by simpa only [sq] using hc.trans h)

noncomputable def badCell (G : SimpleGraph V) (R : SimpleGraph I) (P : I → Finset V)
    (t : ℕ) (i j : I) : Finset V :=
  if R.Adj i j then (P i).filter (fun x => t < (missRow G (P j) x).card) else ∅

/-- Typical into every requested *neighbor class*, not into all ambient classes. -/
noncomputable def goodPool [Fintype I] (G : SimpleGraph V) (R : SimpleGraph I) (P : I → Finset V)
    (t : ℕ) (i : I) : Finset V := P i \ univ.biUnion (badCell G R P t i)

theorem goodPool_spec [Fintype I] {G : SimpleGraph V} {R : SimpleGraph I} {P : I → Finset V}
    {t : ℕ} {i : I} {x : V} (hx : x ∈ goodPool G R P t i) :
    x ∈ P i ∧ ∀ j, R.Adj i j → (missRow G (P j) x).card ≤ t := by
  obtain ⟨hP,h⟩ := mem_sdiff.mp hx
  refine ⟨hP,fun j hij => ?_⟩
  by_contra! hb
  exact h (mem_biUnion.mpr ⟨j,mem_univ _, by simp [badCell,hij,hP,hb]⟩)

theorem goodPool_budget [Fintype I] (G : SimpleGraph V) (R : SimpleGraph I) (P : I → Finset V)
    (t : ℕ) (hm : ∀ i j, R.Adj i j → missingFlags G (P i) (P j) < (t+1)^2) (i : I) :
    (P i).card ≤ (goodPool G R P t i).card + Fintype.card I*t := by
  have h := card_biUnion_le_card_mul univ (badCell G R P t i) t (by
    intro j _; by_cases e : R.Adj i j
    · simpa only [badCell,if_pos e] using badRow_bound G _ _ t (hm i j e)
    · simp [badCell,e])
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (by simpa using h) _)

/-- Embed the bounded initial labels sequentially. The new choice avoids the
old labels and the missing rows of the previously chosen adjacent labels. -/
theorem chooseSeeds [Fintype I] {A : Type*} [Fintype A] [Nonempty V]
    (G : SimpleGraph V) (R : SimpleGraph I) (P : I → Finset V) (t : ℕ) (home : A → I)
    (hsize : ∀ a, Fintype.card A + Fintype.card A*t < (goodPool G R P t (home a)).card) :
    ∃ f : A ↪ V, (∀ a, f a ∈ goodPool G R P t (home a)) ∧
      ∀ a b, R.Adj (home a) (home b) → G.Adj (f a) (f b) := by
  classical
  let U := goodPool G R P t
  have aux (T : Finset A) : ∃ f : A → V, Set.InjOn f (↑T) ∧ (∀ a ∈ T, f a ∈ U (home a)) ∧
      ∀ a ∈ T, ∀ b ∈ T, R.Adj (home a) (home b) → G.Adj (f a) (f b) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨fun _ => Classical.arbitrary V, by simp, by simp, by simp⟩
    | @insert a T ha ih =>
      obtain ⟨f,hi,hu,he⟩ := ih
      let B (b : A) := if R.Adj (home b) (home a) then missRow G (P (home a)) (f b) else ∅
      let S := T.image f ∪ T.biUnion B
      have hT := card_le_univ T
      have hb : (T.biUnion B).card ≤ T.card*t := card_biUnion_le_card_mul _ _ _ (by
        intro b hbt; by_cases e : R.Adj (home b) (home a)
        · simpa only [B,if_pos e] using (goodPool_spec (hu b hbt)).2 _ e
        · simp [B,e])
      have hs : S.card ≤ Fintype.card A + Fintype.card A*t :=
        (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans hT) (hb.trans (Nat.mul_le_mul_right _ hT)))
      obtain ⟨x,hx,hnot⟩ := Finset.not_subset.mp (show ¬ U (home a) ⊆ S from
        fun h => (hsize a).not_ge ((card_le_card h).trans hs))
      have fresh (b : A) (hb : b ∈ T) : x ≠ f b := fun e => hnot <| mem_union_left _ <|
        mem_image.mpr ⟨b,hb,e.symm⟩
      have edge (b : A) (hb : b ∈ T) (e : R.Adj (home b) (home a)) : G.Adj (f b) x := by
        apply adj_of_notMem_missRow (goodPool_spec hx).1
        exact fun hn => hnot <| mem_union_right _ <| mem_biUnion.mpr ⟨b,hb,by simpa only [B,if_pos e] using hn⟩
      let F (z : A) := if z = a then x else f z
      have old (b : A) (hb : b ∈ T) : F b = f b := if_neg (show b ≠ a from fun e => ha (e ▸ hb))
      have new : F a = x := if_pos rfl
      refine ⟨F,?_,?_,?_⟩
      · intro b hb c hc hbc
        rcases mem_insert.mp hb with hba | hb' <;> rcases mem_insert.mp hc with hca | hc'
        · exact hba.trans hca.symm
        · subst b; exact (fresh c hc' (new.symm.trans (hbc.trans (old c hc')))).elim
        · subst c; exact (fresh b hb' (new.symm.trans (hbc.symm.trans (old b hb')))).elim
        · exact hi hb' hc' ((old b hb').symm.trans (hbc.trans (old c hc')))
      · intro b hb; rcases mem_insert.mp hb with rfl | hb
        · rwa [new]
        · rw [old b hb]; exact hu b hb
      · intro b hb c hc e
        rcases mem_insert.mp hb with hba | hb' <;> rcases mem_insert.mp hc with hca | hc'
        · subst b c; exact (e.ne rfl).elim
        · subst b; rw [new,old c hc']; exact (edge c hc' e.symm).symm
        · subst c; rw [old b hb',new]; exact edge b hb' e
        · rw [old b hb',old c hc']; exact he b hb' c hc' e
  obtain ⟨f,hi,hu,he⟩ := aux univ
  exact ⟨⟨f,fun _ _ e => hi (mem_univ _) (mem_univ _) e⟩,fun a => hu a (mem_univ _),
    fun a b => he a (mem_univ _) b (mem_univ _)⟩

/-- A bounded list of distinct choices, allowing a different exclusion set
for each index. Used for the clones and for their matched private vertices. -/
theorem choosePool [Nonempty V] {n d : ℕ} (S U : Finset V) (B : Fin n → Finset V)
    (hB : ∀ i, (B i).card ≤ d) (hU : S.card+n+d < U.card) :
    ∃ f : Fin n ↪ V, ∀ i, f i ∈ U ∧ f i ∉ S ∧ f i ∉ B i := by
  classical
  obtain ⟨f,hi,hs,hb⟩ := Core.chooseFresh S (fun i => U \ B i) (by
    intro i
    have h := (card_le_card_sdiff_add_card (s := U) (t := B i)).trans (Nat.add_le_add_left (hB i) _)
    simp only [Fintype.card_fin]; omega)
  exact ⟨⟨f,hi⟩,fun i => ⟨(mem_sdiff.mp (hb i)).1,hs i,(mem_sdiff.mp (hb i)).2⟩⟩

end QuotientLift
end HeavyTag713
