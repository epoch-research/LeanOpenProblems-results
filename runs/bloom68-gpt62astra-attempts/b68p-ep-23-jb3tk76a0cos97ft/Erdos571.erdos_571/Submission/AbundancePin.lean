import Submission.AbundanceCopies
import Submission.Erdos571PinSelection

/-! # Ample ordered root tuples and finite obstruction lists

`Packed` forbids *cross-role* collisions between different rows. A test whose
nonempty interior lies in the free set survives restriction of a packed
family without loss of multiplicity. Only this obstruction certificate, not
one-pin admissibility or minimality of the test, is used below.
-/
namespace E571.Abundance
open Finset SimpleGraph Erdos571PinSelection
noncomputable section

variable {A V : Type*} {T : SimpleGraph A} {n M : ℕ} {H : Host n} {c : A → Bool}

/-- The ordered tuple indexed by the actual root roles. -/
abbrev labels (R : Finset A) (f : A → V) : ↥R → V := f ∘ Subtype.val

open scoped Classical in
/-- `M` distinct oriented copies with these roots, pairwise vertex-disjoint
off the roots. Injectivity within each row also prevents hitting a root. -/
def Ample [Fintype A] (T : SimpleGraph A) (H : Host n) (c : A → Bool) (R : Finset A)
    (M : ℕ) (r : ↥R → Fin n) : Prop :=
  ∃ P ⊆ copies T H c, M ≤ #P ∧ (∀ f ∈ P, labels R f = r) ∧ Packed Rᶜ P

open scoped Classical in
/-- Count *copies*, not just root tuples; alternatives need not agree with the
observed interior. -/
def ampleCopies [Fintype A] (T : SimpleGraph A) (H : Host n) (c : A → Bool) (R : Finset A) (M : ℕ) :=
  (copies T H c).filter fun f => Ample T H c R M (labels R f)

@[simp] lemma mem_ampleCopies [Fintype A] {R : Finset A} {f : A → Fin n} :
    f ∈ ampleCopies T H c R M ↔ IsCopy T H c f ∧ Ample T H c R M (labels R f) := by
  classical simp [ampleCopies]

/-- Each blocked label can spoil at most one packed alternative, even when
`Z` contains root labels. -/
theorem Ample.exists_avoiding [Fintype A] {R : Finset A} {r : ↥R → Fin n} (amp : Ample T H c R M r)
    (Z : Finset (Fin n)) (room : #Z < M) :
    ∃ f, IsCopy T H c f ∧ labels R f = r ∧ ∀ v ∉ R, f v ∉ Z := by
  classical
  obtain ⟨P,sub,size,fixed,pack⟩ := amp
  by_contra no
  have hit (f : ↥P) : ∃ v ∉ R, f.val v ∈ Z := by
    by_contra! avoid
    exact no ⟨f.val,mem_copies.mp (sub f.property),fixed _ f.property,avoid⟩
  choose v hv hz using hit
  let key (f : ↥P) : ↥Z := ⟨f.val (v f), hz f⟩
  have inj : Function.Injective key := by
    intro f g he
    by_contra hn
    exact pack _ f.property _ g.property (Subtype.val_injective.ne hn) _ (mem_compl.mpr (hv f))
      _ (mem_compl.mpr (hv g)) (congrArg Subtype.val he)
  exact (not_lt_of_ge (card_le_card_of_injective inj)) (room.trans_le size)

namespace Position

/-- Test rows on their inherited orientation at this particular placement. -/
abbrev observations (p : Position T) (H : Host n) (c : A → Bool) (M : ℕ) :=
  ampleCopies p.graph H (p.view c) p.roots M

/-- Certificate on positions only. Every root is pinned, every other role is
free, and at least one such role exists (essential for distinct restrictions). -/
structure Detects (p : Position T) (U : Finset A) : Prop where
  interior : ∃ v, v ∉ p.roots
  free : ∀ v ∉ p.roots, p.place v ∈ U
  fixed : ∀ v ∈ p.roots, p.place v ∉ U

/-- Restricting a packed family to a detecting test makes *every* restricted
row an ample observation on that test. -/
theorem observation_of_packed (p : Position T) {U : Finset A} (detect : p.Detects U)
    {P : Finset (A → Fin n)} (rows : ∀ f ∈ P, IsCopy T H c f) (size : M ≤ #P)
    (fixed : FixedOutside U P) (pack : Packed U P) {f : A → Fin n} (hf : f ∈ P) :
    p.view f ∈ p.observations H c M := by
  classical
  have inj : (P : Set (A → Fin n)).InjOn (p.view (V := Fin n)) := by
    intro g hg k hk eqn
    obtain ⟨v,hv⟩ := detect.interior
    by_contra hn
    exact pack g hg k hk hn _ (detect.free v hv) _ (detect.free v hv) (congrFun eqn v)
  refine mem_ampleCopies.mpr ⟨(rows f hf).restrict p.place, P.image p.view, ?_, ?_, ?_, ?_⟩
  · intro g hg; obtain ⟨k,hk,rfl⟩ := mem_image.mp hg
    exact mem_copies.mpr ((rows k hk).restrict p.place)
  · rwa [card_image_of_injOn inj]
  · intro g hg; obtain ⟨k,hk,rfl⟩ := mem_image.mp hg
    exact funext fun v => fixed k hk f hf _ (detect.fixed v v.property)
  · intro g hg k hk hne i hi j hj
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hg; obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
    exact pack b hb a ha (fun h => hne (congrArg p.view h)) _ (detect.free i (mem_compl.mp hi))
      _ (detect.free j (mem_compl.mp hj))

end Position

open scoped Classical in
/-- Use a finite list of positions, typically including `Position.whole T hc R`
for `U = Rᶜ`. The cover property suffices; the list need not be irredundant. -/
def Obstructs [Fintype A] (R : Finset A) (tests : Finset (Position T)) : Prop :=
  ∀ U ⊆ Rᶜ, U.Nonempty → ∃ p ∈ tests, p.Detects U

open scoped Classical in
/-- The whole tree detects the case in which no extra role was pinned. -/
lemma Position.whole_detects [Fintype A] (T : SimpleGraph A) (hc : T.Connected) (R : Finset A)
    (hfree : Rᶜ.Nonempty) : (Position.whole T hc R).Detects Rᶜ := by
  obtain ⟨a,ha⟩ := hfree
  exact ⟨⟨a,mem_compl.mp ha⟩, fun _ => mem_compl.mpr, fun _ hv hn => (mem_compl.mp hn) hv⟩

open scoped Classical in
/-- When including the whole template, only *proper* nonempty free subsets
need to be handled by the remaining obstruction list. -/
theorem obstructs_insert_whole [Fintype A] (hc : T.Connected) (R : Finset A) (tests : Finset (Position T))
    (proper : ∀ U ⊂ Rᶜ, U.Nonempty → ∃ p ∈ tests, p.Detects U) :
    Obstructs R (insert (Position.whole T hc R) tests) := by
  classical
  intro U sub nonempty
  by_cases he : U = Rᶜ
  · subst U; exact ⟨_,mem_insert_self ..,Position.whole_detects T hc R nonempty⟩
  obtain ⟨p,hp,hp'⟩ := proper U (ssubset_of_subset_of_ne sub he) nonempty
  exact ⟨p,mem_insert_of_mem hp,hp'⟩

open scoped Classical in
/-- Exact fibre cap from `pin_extract`, `s = |A \\ R|`. -/
def pinBudget [Fintype A] (R : Finset A) (M : ℕ) := let s := Rᶜ.card; (s * (s * M)) ^ s

open scoped Classical in
/-- Safe rows with the same original roots never exceed the pinning budget. -/
theorem card_safe_fiber [Fintype A] {R : Finset A} {tests : Finset (Position T)}
    (ob : Obstructs R tests) (hM : 0 < M) (F : Finset (A → Fin n))
    (rows : ∀ f ∈ F, IsCopy T H c f) (fixed : FixedOutside Rᶜ F)
    (safe : ∀ f ∈ F, ∀ p ∈ tests, p.view f ∉ p.observations H c M) : #F ≤ pinBudget R M := by
  classical
  by_contra! h
  obtain ⟨U,hU,hu,P,hP,hsize,hfix,hpack⟩ := pin_extract Rᶜ F Rᶜ.card M le_rfl fixed h
  obtain ⟨p,hp,detect⟩ := ob U hU hu
  obtain ⟨f,hf⟩ := card_pos.mp (hM.trans_le hsize)
  exact safe f (hP hf) p hp (p.observation_of_packed detect (fun g hg => rows g (hP hg)) hsize hfix hpack hf)

/-- Pigeonhole by the *original* ordered root tuple, not by a tuple with all
of the extra pins introduced during extraction. -/
theorem card_safe [Fintype A] {R : Finset A} {tests : Finset (Position T)}
    (ob : Obstructs R tests) (hM : 0 < M) (F : Finset (A → Fin n)) (rows : ∀ f ∈ F, IsCopy T H c f)
    (safe : ∀ f ∈ F, ∀ p ∈ tests, p.view f ∉ p.observations H c M) :
    #F ≤ pinBudget R M * n^R.card := by
  classical
  have bound := card_le_mul_card_image_of_maps_to (s := F) (f := labels R) (t := univ) (fun _ _ => mem_univ _)
    (pinBudget R M) (by
      intro r _
      apply card_safe_fiber ob hM _ (fun f hf => rows f (mem_filter.mp hf).1) _ (fun f hf => safe f (mem_filter.mp hf).1)
      intro f hf g hg a ha
      have eqn := (mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm
      exact congrFun eqn ⟨a, by simpa using ha⟩)
  simpa using bound

end
end E571.Abundance
