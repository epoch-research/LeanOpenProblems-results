import Submission.Proof.RectangleIncidenceThreshold
import Submission.Proof.RectangleIncidenceTwins

/-! # A rank-one projected sign locus is sparse on *every* scalar grid

For transcendental first coordinates the vertical fibers are countable and
therefore uniformly bounded. The exceptions are now themselves projected
from one iterated threshold chart, and are all algebraic constants. -/
namespace Audit104.RectangleIncidence
noncomputable section
open Set Finset PacketBlock
open scoped Classical

variable {α β : Type*}

/-- Count a finite set by buckets, including unused buckets. -/
theorem bucket_bound [DecidableEq β] {s : Finset α} {t : Finset β} (f : α → β) (hm : ∀ a ∈ s, f a ∈ t) {N : ℕ}
    (h : ∀ b ∈ t, (s.filter fun a ↦ f a = b).card ≤ N) : s.card ≤ t.card * N := by
  rw [Finset.card_eq_sum_card_fiberwise hm]; exact (sum_le_sum h).trans (by simp)

theorem sample_bound {s : Finset α} {t : Set β} (f : α → β) (hm : Set.MapsTo f s t)
    (hi : Set.InjOn f s) {N : ℕ} (h : t.encard ≤ N) : s.card ≤ N := by
  exact_mod_cast (show (s.card:ℕ∞) ≤ N by simpa using (encard_le_encard_of_injOn hm hi).trans h)

private theorem mem_pure {k : Type} [Field k] [Algebra k ℝ] {x y : ℝ} (h : Transcendental k x)
    (hn : ¬ AlgebraicIndependent k ![x,y]) : y ∈ acl k {x} := by
  by_contra hm; apply hn
  let V (_ : Unit) := x
  have hi : AlgebraicIndependent k V := (algebraicIndependent_singleton_iff ()).mpr h
  let W (i : Option Unit) := i.elim y V
  have rangeV : Set.range V = {x} := by ext z; simp [V,eq_comm]
  have hw : AlgebraicIndependent k W := (hi.option_iff_transcendental _).mpr fun H ↦ hm <|
    mem_acl.mpr (by rw [← rangeV]; exact IntermediateField.isAlgebraic_adjoin_iff.mpr H)
  let m : Fin 2 → Option Unit := ![some (),none]
  have e : W ∘ m = ![x,y] := by funext i; fin_cases i <;> rfl
  exact e ▸ hw.comp m (by decide)

namespace Chart

def manyAtoms (K A B : ℕ) := (K+1)*A + ((K+1)*B + ((K+1)*(K+1))*2)

def sparsePrice (v A d : ℕ) := let K := slicePrice v A 1 d
  K + projectionPrice ((K+1)*v) (manyAtoms K A 1) d

/-- Version for an arbitrary finite subset of the grid, so no inverse map
from a grid label to a preferred lift is part of the input. -/
theorem dependent_grid {k v A : Type} [Field k] [Algebra k ℝ] [Countable k] [Fintype v] [Fintype A]
    {d : ℕ} (C : Chart v A d) (hd : 1 ≤ d) (a b : v)
    (hn : ∀ w, C.ok w → ¬ AlgebraicIndependent k ![w a,w b]) {n : ℕ} {X Y : Finset ℝ}
    (hx : X.card ≤ n) (hy : Y.card ≤ n) (s : Finset (ℝ × ℝ)) (hs : s ⊆ X ×ˢ Y)
    (hw : ∀ p ∈ s, ∃ w, C.ok w ∧ w a = p.1 ∧ w b = p.2) :
    s.card ≤ sparsePrice (Fintype.card v) (Fintype.card A) d * n := by
  let K := slicePrice (Fintype.card v) (Fintype.card A) 1 d
  let f (_ : Unit) := a
  let E (x : ℝ) := C.fiber f (fun _ ↦ x) b b
  let D := C.many hd K f b b
  let hot (x : ℝ) := (K:ℕ∞) < (E x).encard
  have alg {x} (h : hot x) : IsAlgebraic k x := by
    by_contra htr
    have cp := acl_countable (K := k) (M := ℝ) (Set.countable_singleton x)
    have cf : (E x).Countable := by
      apply (cp.prod cp).mono; rintro p ⟨w,ok,hf,h₁,h₂⟩
      have e := hf (); change w a = x at e
      have tr := e.symm ▸ htr
      have al := mem_pure tr (hn w ok)
      exact ⟨h₁ ▸ e ▸ al,h₂ ▸ e ▸ al⟩
    exact h.not_ge (by simpa [K] using C.fiber_bound hd f (fun _ ↦ x) b b cf)
  have he (x : ℝ) : x ∈ D.values (0,a) ↔ hot x := by
    rw [show hot x ↔ _ from (C.many_spec hd K f b b (fun _ ↦ x)).symm]
    constructor
    · rintro ⟨w,h,rfl⟩; exact ⟨w,h,fun _ ↦ rfl⟩
    · rintro ⟨w,h,hf⟩; exact ⟨w,h,hf ()⟩
  have cnt : (D.values (0,a)).Countable := (Algebraic.countable k ℝ).mono fun x h ↦ alg ((he x).mp h)
  let T := X.filter hot
  let H := s.filter fun p ↦ hot p.1
  let G := s.filter fun p ↦ ¬hot p.1
  have hT : T.card ≤ projectionPrice ((K+1)*Fintype.card v) (manyAtoms K (Fintype.card A) 1) d := by
    apply sample_bound id (t := D.values (0,a)) (fun x hh ↦ (he x).mpr (mem_filter.mp hh).2) Function.injective_id.injOn
    simpa [ManyTest,Sample,manyAtoms] using D.value_bound (0,a) cnt
  have gh (p) (h : p ∈ s) := mem_product.mp (hs h)
  have HH : H ⊆ T ×ˢ Y := fun p hp ↦ mem_product.mpr ⟨mem_filter.mpr ⟨(gh p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩,
    (gh p (mem_filter.mp hp).1).2⟩
  have hH := (Finset.card_le_card HH).trans (card_product ..).le
  have hG : G.card ≤ X.card*K := by
    apply bucket_bound Prod.fst (fun p hp ↦ (gh p (mem_filter.mp hp).1).1)
    intro x _; by_cases hh : hot x
    · have eq : (G.filter fun p ↦ p.1=x) = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp ↦
        (mem_filter.mp (mem_filter.mp hp).1).2 ((mem_filter.mp hp).2.symm ▸ hh)
      change (G.filter fun p ↦ p.1=x).card ≤ K
      rw [eq]; exact Nat.zero_le _
    · apply sample_bound (fun p : ℝ × ℝ ↦ (p.2,p.2)) (t := E x) _ _ (le_of_not_gt hh)
      · intro p hp; obtain ⟨w,ok,ha,hb⟩ := hw p (mem_filter.mp (mem_filter.mp hp).1).1
        exact ⟨w,ok,fun _ ↦ ha.trans (mem_filter.mp hp).2,hb,hb⟩
      · intro p hp q hq e; exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) (Prod.mk.inj e).1
  have hc : s.card = H.card+G.card := (card_filter_add_card_filter_not ..).symm
  rw [hc,add_comm,sparsePrice,add_mul]
  exact Nat.add_le_add (hG.trans (by simpa [mul_comm] using Nat.mul_le_mul_right K hx)) (hH.trans (Nat.mul_le_mul hT hy))

end Chart
end
end Audit104.RectangleIncidence
