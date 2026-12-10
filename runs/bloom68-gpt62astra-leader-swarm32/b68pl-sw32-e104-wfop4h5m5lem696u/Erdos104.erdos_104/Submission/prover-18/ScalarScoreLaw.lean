import Submission.PolarScoreCells
import Submission.RationalQuota

/-! # Physical sparsity for the degree-two scalar roster -/

namespace Erdos104.ScalarScoreLaw
open Finset StaticGerms MarkedTiles
open PolarScores (ScalarRoster Cap width)
universe u v w z uA uB uC

open Classical in
/-- The cutoff is chosen before the frame, mark set, score field, or roster. -/
theorem sparse_on (R : Type u) [Field R] (static : RationalQuota.Static R) (T μ k : ℕ) :
    ∃ N : ℕ, ∀ (n : ℕ), N ≤ n → ∀ {E : Type v} {I : Fin 3 → Type w}
      {K : Type z} [Field K] [CharZero K] (F : Frame R E I) (M : Finset E) (x : I 2 → K),
      (∀ r, (M.image (F.mark · r)).card ≤ n) →
      (∀ r s, ∀ i ∈ M.image (F.mark · r), ∀ j ∈ M.image (F.mark · s),
        F.site r i = F.site s j → r = s) →
      (∀ e ∈ M, ∀ r, UnitPair (F.center e) (F.site r (F.mark e r))) →
      Cap M (F.mark · 0) (F.mark · 2) μ → Cap M (F.mark · 1) (F.mark · 2) μ →
      Nonempty (ScalarRoster M (F.mark · 0) (F.mark · 1) (F.mark · 2) x T) →
      k * M.card < n^2 := by
  obtain ⟨N, H⟩ := RationalQuota.sparse_on.{u,v,w,z} R static 2 T μ k
  refine ⟨N, ?_⟩
  intro n hn E I K _ _ F M x cards roles units ac bc ⟨s⟩
  let f (i : I 0) : FieldRoster.Record K := ⟨(s.left i).1, (s.left i).2, (s.degL i).2.2⟩
  let g (i : I 1) : FieldRoster.Record K := ⟨(s.right i).1, (s.right i).2, (s.degR i).2.2⟩
  exact H n hn F M f g x cards roles units ac bc s.multiplicity
    (fun i _ => ⟨(s.degL i).1, (s.degL i).2.1⟩) (fun i _ => ⟨(s.degR i).1, (s.degR i).2.1⟩)
    (fun e he => ⟨sub_ne_zero.mpr (s.hits e he).2, (s.hits e he).1⟩)

private def three {P : Fin 3 → Type*} (a : P 0) (b : P 1) (c : P 2) : (r : Fin 3) → P r :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun j => j.elim0)))

section
attribute [local instance] Classical.propDecidable Classical.decEq
variable {E A B C R K : Type*} {T μ : ℕ}

/-- Number only active labels, so all three numbered roles live in `Type 0`. -/
private noncomputable def markNo (M : Finset E) (a : E → A) (e : M) : Fin (M.image a).card :=
  (M.image a).equivFin ⟨a e, mem_image_of_mem _ e.property⟩

private noncomputable def label (s : Finset A) : Fin s.card ↪ A :=
  s.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

private theorem label_mem (s : Finset A) (i : Fin s.card) : label s i ∈ s :=
  (s.equivFin.symm i).property

private theorem label_markNo (M : Finset E) (a : E → A) (e : M) :
    label (M.image a) (markNo M a e) = a e := by simp [label, markNo]

private noncomputable def placed (s : Finset A) (p : A → R) (hp : Set.InjOn p s) : Fin s.card ↪ R :=
  ⟨fun i => p (label s i), fun _ _ h => (label s).injective (hp (label_mem ..) (label_mem ..) h)⟩

private theorem number_cap {M : Finset E} {a : E → A} {c : E → C} (cap : Cap M a c μ) :
    Cap (univ : Finset M) (markNo M a) (markNo M c) μ := by
  let _ : DecidableEq (Fin (M.image a).card) := Classical.decEq _
  let _ : DecidableEq (Fin (M.image c).card) := Classical.decEq _
  intro i j
  refine le_trans (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn)
    (cap (label _ i) (label _ j))
  intro e he
  obtain ⟨h, h'⟩ := (mem_filter.mp he).2
  exact mem_filter.mpr ⟨e.property, (label_markNo ..).symm.trans (congrArg (label _) h),
    (label_markNo ..).symm.trans (congrArg (label _) h')⟩

private theorem number_roster [Field K] {M : Finset E} {a : E → A} {b : E → B} {c : E → C}
    {x : C → K} (s : ScalarRoster M a b c x T) :
    Nonempty (ScalarRoster (univ : Finset M) (markNo M a) (markNo M b) (markNo M c)
      (x ∘ label (M.image c)) T) := by
  refine ⟨⟨s.left ∘ label _, s.right ∘ label _, ?_, fun i => s.degL _, fun i => s.degR _, ?_⟩⟩
  · intro t
    refine le_trans (card_le_card_of_injOn (label (M.image c)) ?_ (label _).injective.injOn)
      (s.multiplicity t)
    exact fun i hi => mem_filter.mpr ⟨label_mem _ i, (mem_filter.mp hi).2⟩
  · intro e _
    simpa only [Function.comp_apply, label_markNo] using s.hits e.val e.property
end

open Classical in
/-- Unbundled physical maps need be injective and separated only on the participating sets.
The mark and the three label types may have four different universes. -/
theorem sparse_of_injOn (R : Type u) [Field R] (static : RationalQuota.Static R) (T μ k : ℕ) :
    ∃ N : ℕ, ∀ (n : ℕ), N ≤ n → ∀ {E : Type v} {A : Type uA} {B : Type uB} {C : Type uC}
      {K : Type z} [Field K] [CharZero K] (M : Finset E) (a : E → A) (b : E → B) (c : E → C)
      (q : E → R × R) (pa : A → R × R) (pb : B → R × R) (pc : C → R × R) (x : C → K),
      width M a b c ≤ n → Set.InjOn q M → Set.InjOn pa (M.image a) →
      Set.InjOn pb (M.image b) → Set.InjOn pc (M.image c) →
      (∀ e ∈ M, ∀ f ∈ M, pa (a e) ≠ pb (b f) ∧ pa (a e) ≠ pc (c f) ∧ pb (b e) ≠ pc (c f)) →
      (∀ e ∈ M, UnitPair (q e) (pa (a e)) ∧ UnitPair (q e) (pb (b e)) ∧ UnitPair (q e) (pc (c e))) →
      Cap M a c μ → Cap M b c μ → Nonempty (ScalarRoster M a b c x T) → k * M.card < n^2 := by
  obtain ⟨N, H⟩ := sparse_on.{u,v,0,z} R static T μ k
  refine ⟨N, ?_⟩
  intro n hn E A B C K _ _ M a b c q pa pb pc x hw hq ha hb hc colors units ac bc ⟨s⟩
  let I (r : Fin 3) := Fin (![(M.image a).card, (M.image b).card, (M.image c).card] r)
  let F : Frame R M I := {
    center := ⟨fun e => q e, hq.injective⟩
    site := three (P := fun r => I r ↪ R × R) (placed _ pa ha) (placed _ pb hb) (placed _ pc hc)
    mark := fun e => three (P := I) (markNo M a e) (markNo M b e) (markNo M c e) }
  let pos (e : E) := ![pa (a e), pb (b e), pc (c e)]
  have flag (e : M) (r : Fin 3) : F.site r (F.mark e r) = pos e r := by
    fin_cases r
    · exact congrArg pa (label_markNo M a e)
    · exact congrArg pb (label_markNo M b e)
    · exact congrArg pc (label_markNo M c e)
  have bound := H n hn F univ (x ∘ label (M.image c)) (fun r => (card_le_univ _).trans (by
    change Fintype.card (Fin _) ≤ n
    rw [Fintype.card_fin]
    rcases max_le_iff.mp hw with ⟨h₀,h⟩
    rcases max_le_iff.mp h with ⟨h₁,h₂⟩
    fin_cases r <;> assumption)) (by
      intro r t i hi j hj eq
      let _ : DecidableEq (I r) := Classical.decEq _
      let _ : DecidableEq (I t) := Classical.decEq _
      obtain ⟨e, _, rfl⟩ := mem_image.mp hi
      obtain ⟨f, _, rfl⟩ := mem_image.mp hj
      rw [flag, flag] at eq
      have ef := colors e e.property f f.property
      have fe := colors f f.property e e.property
      fin_cases r <;> fin_cases t <;> first | rfl | (dsimp [pos] at eq; grind))
    (by intro e _ r; rw [flag]; have h := units e e.property; fin_cases r <;> tauto)
    (number_cap ac) (number_cap bc) (number_roster s)
  simpa only [card_univ, Fintype.card_coe] using bound

end Erdos104.ScalarScoreLaw
