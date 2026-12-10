import Submission.MotionCommon24

/-!
# Standard finite patches inside spatial ultraproducts

A priori the finite exceptional-time/center sets of a moving curve are
*external* sets: there is no assumption they vary definably with a parameter
sequence. Therefore one cannot simply count their total number on the entire
pseudofinite edge family. Instead use a genuine standard-size dense patch at
each index and stabilize its finite row-coincidence diagram. Bounded external
sets can be counted by elementary addition on this standard patch.
-/
noncomputable section
namespace Erdos101.ExternalPatch24
open Finset Filter MotionCommon24
open scoped Classical

variable {I S J X α β γ : Type*}

private lemma image_of_kernel (s : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ a ∈ s, ∀ b ∈ s, f a = f b → g a = g b) :
    (s.image g).card ≤ (s.image f).card := by
  classical
  let t := s.image f
  choose r hr using fun v : t => mem_image.mp v.property
  let M (v : t) : s.image g := ⟨g (r v), mem_image_of_mem g (hr v).1⟩
  have hs : Function.Surjective M := by
    rintro ⟨v,hv⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    let q : t := ⟨f a,mem_image_of_mem _ ha⟩
    exact ⟨q,Subtype.ext (h _ (hr q).1 a ha (hr q).2)⟩
  simpa [t] using Fintype.card_le_of_surjective M hs

variable [Fintype S] {Y : S → Type*} [Fintype J]

/-- Counting on an actual standard patch: every slot has at most B rows, each
has at most D forbidden centers; per slot, the center and row pin the event. -/
theorem standard_escape (x : J → X) (y : ∀ s, J → Y s) (B D : ℕ)
    (bad : ∀ s, Y s → Finset X) (badbound : ∀ s r, (bad s r).card ≤ D)
    (inj : ∀ s, Function.Injective (fun j => (x j, y s j)))
    (hr : ∀ s, (univ.image (y s)).card ≤ B) (hd : Fintype.card S*B*D < Fintype.card J) :
    ∃ j, ∀ s, x j ∉ bad s (y s j) := by
  classical
  let blocked (s : S) := univ.filter fun j => x j ∈ bad s (y s j)
  have hblock (s : S) : (blocked s).card ≤ B*D := by
    let R := univ.image (y s)
    calc
      _ = ∑ r ∈ R, ((blocked s).filter fun j => y s j=r).card :=
        card_eq_sum_card_fiberwise fun j _ => mem_image_of_mem _ (mem_univ j)
      _ ≤ ∑ _ ∈ R, D := by
        apply sum_le_sum
        intro r _
        apply le_trans (fiber_bound _ x (y s) r (bad s r) (inj s).injOn ?_) (badbound s r)
        intro j hj he
        exact he ▸ (mem_filter.mp hj).2
      _ ≤ B*D := by simpa [R] using Nat.mul_le_mul_right D (hr s)
  by_contra! hn
  have hu : (univ : Finset J) ⊆ univ.biUnion blocked := by
    intro j _
    obtain ⟨s,hs⟩ := hn j
    exact mem_biUnion.mpr ⟨s,mem_univ _,mem_filter.mpr ⟨mem_univ j,hs⟩⟩
  have := (card_le_card hu).trans (card_biUnion_le.trans (sum_le_sum (fun s _ => hblock s)))
  simp only [card_univ,sum_const,smul_eq_mul] at this
  exact hd.not_ge (by simpa [Nat.mul_assoc] using this)

variable {U : Ultrafilter I} {E A : I → Type*} {R : S → I → Type*}

/-- The quotient is used solely for bookkeeping: two rows get the same key
exactly when their input labels are eventually equal. No named coordinate
system, countability, or Borel enumeration of curve or time data is needed. -/
def ID {K : I → Type*} (U : Ultrafilter I) (r : ∀ i, K i) : (U : Filter I).Product K :=
  (r : (U : Filter I).Product K)

theorem ID_eq {K : I → Type*} (r s : ∀ i, K i) : ID U r = ID U s ↔ ∀ᶠ i in U, r i = s i := Quotient.eq'

/-- Pair-equality of a fixed finite list stabilizes simultaneously, even when
its ambient finite row spaces have unbounded size. -/
theorem stable_list {K : I → Type*} (r : ∀ i, J → K i) :
    ∀ᶠ i in U, ∀ j k, r i j = r i k → ID U (fun i => r i j) = ID U (fun i => r i k) := by
  rw [eventually_all]
  intro j
  rw [eventually_all]
  intro k
  by_cases he : ID U (fun i => r i j) = ID U (fun i => r i k)
  · exact .of_forall fun _ _ => he
  · exact (Ultrafilter.eventually_not.mpr <| (ID_eq _ _).not.mp he).mono fun _ h h' => (h h').elim

/-- Actual unbounded-size diagrams with internal patches beating BD incidences
produce ONE limiting edge avoiding *all arbitrary, not necessarily internal*
external finite forbidden-center sets assigned to its indexed rows. -/
theorem escape [∀ i, Nonempty (E i)] (H : Pts U A X) (a : ∀ i, E i → A i)
    (r : ∀ s i, E i → R s i) (F : ∀ i, Finset (E i)) (B D : ℕ)
    (hpatch : ∀ᶠ i in U, ∃ p : Finset (E i), p ⊆ F i ∧ Fintype.card S*B*D < p.card ∧
        ∀ s, (p.image (r s i)).card ≤ B)
    (hpair : ∀ᶠ i in U, ∀ s, ((F i : Set (E i))).InjOn fun e => (a i e,r s i e))
    (bad : ∀ s, (U : Filter I).Product (R s) → Finset X)
    (hb : ∀ s v, (bad s v).card ≤ D) :
    ∃ e : ∀ i, E i, (∀ᶠ i in U, e i ∈ F i) ∧
      ∀ s, H.p (fun i => a i (e i)) ∉ bad s (ID U (fun i => r s i (e i))) := by
  classical
  let t := Fintype.card S*B*D + 1
  obtain ⟨p,hp⟩ := choose_along.mp hpatch
  have he : ∀ᶠ i in U, ∃ e : Fin t → E i, Function.Injective e ∧ ∀ j, e j ∈ p i := by
    filter_upwards [hp] with i hi
    have hc : Fintype.card (Fin t) ≤ Fintype.card (p i) := by simpa [t] using Nat.succ_le_of_lt hi.2.1
    obtain ⟨e⟩ := Function.Embedding.nonempty_iff_card_le.mpr hc
    exact ⟨fun j => (e j).1,Subtype.val_injective.comp e.injective,fun j => (e j).2⟩
  obtain ⟨e,he⟩ := choose_along.mp he
  let x (j : Fin t) := H.p (fun i => a i (e i j))
  let y (s : S) (j : Fin t) := ID U (fun i => r s i (e i j))
  have hr (s : S) : (univ.image (y s)).card ≤ B := by
    obtain ⟨i,⟨hp,he⟩,hs⟩ := ((hp.and he).and (stable_list (U := U) (fun i j => r s i (e i j)))).exists
    apply (image_of_kernel univ (fun j => r s i (e i j)) (y s) fun j _ k _ h => hs j k h).trans
    refine (card_le_card ?_).trans (hp.2.2 s)
    rintro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact mem_image_of_mem _ (he.2 j)
  have hinj (s : S) : Function.Injective (fun j => (x j, y s j)) := by
    intro j k hj
    have hx := H.sep (fun i => a i (e i j)) (fun i => a i (e i k)) (congrArg Prod.fst hj)
    have hy := (ID_eq _ _).mp (congrArg Prod.snd hj)
    obtain ⟨i,⟨⟨⟨hp,he⟩,hpair⟩,hx⟩,hy⟩ := ((((hp.and he).and hpair).and hx).and hy).exists
    exact he.1 (hpair s (hp.1 (he.2 j)) (hp.1 (he.2 k)) (Prod.ext hx hy))
  obtain ⟨j,h⟩ := standard_escape x y B D bad hb hinj hr (by simp [t])
  exact ⟨fun i => e i j,(hp.and he).mono fun i ⟨hp,he⟩ => hp.1 (he.2 j),h⟩

/-- Interface for hereditary cuts such as `HereditaryCut.exists_patch` (f252).
The patch scale k is fixed AFTER D, never after any finite template size; it is
therefore standard. A pair-slot patch bound from a cut gives one for its slot. -/
theorem hereditary_escape [∀ i, Nonempty (E i)] (H : Pts U A X) (a : ∀ i, E i → A i)
    (r : ∀ s i, E i → R s i) (F : ∀ i, Finset (E i)) (L M D : ℕ) 
    (cut : ∀ k : ℕ, 0<k → ∀ᶠ i in U, ∃ p : Finset (E i), p ⊆ F i ∧ k^2 ≤ L*p.card ∧
        ∀ s, (p.image (r s i)).card ≤ M*k)
    (hpair : ∀ᶠ i in U, ∀ s, ((F i : Set (E i))).InjOn fun e => (a i e,r s i e))
    (bad : ∀ s, (U : Filter I).Product (R s) → Finset X)
    (hb : ∀ s v, (bad s v).card ≤ D) :
    ∃ e : ∀ i, E i, (∀ᶠ i in U, e i ∈ F i) ∧
      ∀ s, H.p (fun i => a i (e i)) ∉ bad s (ID U (fun i => r s i (e i))) := by
  let K := Fintype.card S * L * M * D + 1
  have hK : 0 < K := Nat.succ_pos _
  apply escape H a r F (M*K) D _ hpair bad hb
  filter_upwards [cut K hK] with i hi
  obtain ⟨p,hp,hd,hr⟩ := hi
  refine ⟨p,hp,?_,hr⟩
  apply Nat.lt_of_mul_lt_mul_left (a := L)
  refine lt_of_lt_of_le ?_ hd
  calc L*(Fintype.card S*(M*K)*D) = (Fintype.card S*L*M*D)*K := by ring
       _ < K^2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hK
end Erdos101.ExternalPatch24
