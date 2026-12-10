import Submission.RichHits14
import Submission.PairDerange

/-! # Avoiding bounded forbidden sets in decorated five-walk fibers

Toggling each witness of a given bag by a fixed cyclic shift gives two distinct witnesses,
with unchanged marginals. For a fiber in which no avoiding placement exists, cover its walks
by four cross tests and two vertex hit tests per side per forbidden label. -/
namespace Erdos713.Rich
open SimpleGraph Finset E713.PairDerange
open scoped BigOperators
universe u
variable {V : Type u} [DecidableEq V]

private def num (s t : Finset V) (P : V → V → Prop) [DecidableRel P] : ℕ :=
  ((s ×ˢ t).filter (fun z ↦ P z.1 z.2)).card

private theorem bag_budget (s t T : Finset V) (L R : V → Finset V)
    (bad : ∀ x ∈ s, ∀ y ∈ t,
      (∀ i j, Disjoint (L (pick s i x)) (R (pick t j y))) →
      (∀ i, Disjoint (L (pick s i x)) T) → (∀ j, Disjoint (R (pick t j y)) T) → False) :
    s.card*t.card ≤ 4*num s t (fun x y ↦ ¬Disjoint (L x) (R y)) +
      2 * ∑ w ∈ T, (num s t (fun x _ ↦ w ∈ L x) + num s t (fun _ y ↦ w ∈ R y)) := by
  classical
  let D := s ×ˢ t
  let C (i : Bool × Bool) := D.filter fun z ↦ ¬Disjoint (L (pick s i.1 z.1)) (R (pick t i.2 z.2))
  let M (w : V) (i : Bool) := D.filter fun z ↦ w ∈ L (pick s i z.1)
  let N (w : V) (i : Bool) := D.filter fun z ↦ w ∈ R (pick t i z.2)
  let E := (univ : Finset (Bool × Bool)).biUnion C
  let F := T.biUnion fun w ↦ (univ : Finset Bool).biUnion (M w)
  let H := T.biUnion fun w ↦ (univ : Finset Bool).biUnion (N w)
  have sub : D ⊆ E ∪ F ∪ H := by
    rintro ⟨x,y⟩ hxy
    have hx := (mem_product.mp hxy).1
    have hy := (mem_product.mp hxy).2
    by_contra hn
    apply bad x hx y hy
    · intro i j
      by_contra h
      exact hn (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
        ⟨(i,j),mem_univ _,mem_filter.mpr ⟨hxy,h⟩⟩)))
    · intro i
      refine disjoint_left.mpr ?_
      intro w hw hT
      exact hn (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨w,hT,mem_biUnion.mpr
        ⟨i,mem_univ _,mem_filter.mpr ⟨hxy,hw⟩⟩⟩)))
    · intro i
      refine disjoint_left.mpr ?_
      intro w hw hT
      exact hn (mem_union_right _ (mem_biUnion.mpr ⟨w,hT,mem_biUnion.mpr
        ⟨i,mem_univ _,mem_filter.mpr ⟨hxy,hw⟩⟩⟩))
  have hc (i : Bool × Bool) : (C i).card = num s t (fun x y ↦ ¬Disjoint (L x) (R y)) := by
    convert! paired_count s t i.1 i.2 (fun x y ↦ ¬Disjoint (L x) (R y))
    unfold num; congr
  have hm (w : V) (i : Bool) : (M w i).card = num s t (fun x _ ↦ w ∈ L x) := by
    convert! paired_count s t i false (fun x _ ↦ w ∈ L x)
    unfold num; congr
  have hn (w : V) (i : Bool) : (N w i).card = num s t (fun _ y ↦ w ∈ R y) := by
    convert! paired_count s t false i (fun _ y ↦ w ∈ R y)
    unfold num; congr
  have hE : E.card ≤ 4*num s t (fun x y ↦ ¬Disjoint (L x) (R y)) := by
    calc E.card ≤ ∑ i : Bool × Bool, (C i).card := card_biUnion_le
         _ = _ := by simp [hc]
  have hF : F.card ≤ ∑ w ∈ T, 2*num s t (fun x _ ↦ w ∈ L x) := by
    calc F.card ≤ ∑ w ∈ T, (univ.biUnion (M w)).card := card_biUnion_le
         _ ≤ ∑ w ∈ T, ∑ i : Bool, (M w i).card := sum_le_sum fun _ _ ↦ card_biUnion_le
         _ = _ := by simp [hm]
  have hH : H.card ≤ ∑ w ∈ T, 2*num s t (fun _ y ↦ w ∈ R y) := by
    calc H.card ≤ ∑ w ∈ T, (univ.biUnion (N w)).card := card_biUnion_le
         _ ≤ ∑ w ∈ T, ∑ i : Bool, (N w i).card := sum_le_sum fun _ _ ↦ card_biUnion_le
         _ = _ := by simp [hn]
  have hv := card_le_card sub
  have hD : D.card = s.card*t.card := card_product ..
  have hEF := card_union_le E F
  have hEH := card_union_le (E ∪ F) H
  simp only [← mul_sum] at hF hH
  rw [sum_add_distrib]
  omega

variable [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj] (bag F : V → V → Finset V)

/-- All actual length-5 walks, restricted to these endpoint/anchor bags. -/
def fiberMass (A B : V) : ℕ := ∑ a, ∑ b, if J.Adj a b then (bag A a).card * (bag B b).card else 0

-- Abstract avoiding relation, allowing actual `E713.RichSelect.LiftPair`.
variable (fit : V → V → Finset V → Prop)

/-- Producing a placement from a center edge, two pairs of distinct witnesses in the given
bags, and disjointness/avoidance of their four palettes. -/
def FitsArms : Prop := ∀ (A B a b : V) (T : Finset V), J.Adj a b → ∀ x y : Bool → V,
    (∀ z, x z ∈ bag A a) → (∀ z, y z ∈ bag B b) → x false ≠ x true → y false ≠ y true →
    (∀ z z', Disjoint (F a (x z)) (F b (y z'))) → (∀ z, Disjoint (F a (x z)) T) →
    (∀ z, Disjoint (F b (y z)) T) → fit A B T

/-- Numerical weight in one bad fiber, with the *actual* forbidden set. -/
theorem fiber_le_of_not_fit
    (htwo : ∀ A a x, x ∈ bag A a → 2 ≤ (bag A a).card) (arms : FitsArms J bag F fit)
    (A B : V) (T : Finset V) (hfail : ¬fit A B T) :
    fiberMass J bag A B ≤ 4 * crossJ J bag F A B + 2 * ∑ w ∈ T,
      (sideHit J bag F A B w false + sideHit J bag F A B w true) := by
  classical
  let cross (a b : V) := num (bag A a) (bag B b) (fun x y ↦ ¬Disjoint (F a x) (F b y))
  let lc (a b w : V) := num (bag A a) (bag B b) (fun x _ ↦ w ∈ F a x)
  let rc (a b w : V) := num (bag A a) (bag B b) (fun _ y ↦ w ∈ F b y)
  have loc (a b : V) (hab : J.Adj a b) :
      (bag A a).card * (bag B b).card ≤ 4 * cross a b + 2*∑ w ∈ T, (lc a b w + rc a b w) := by
    refine bag_budget _ _ _ _ _ ?_
    intro x hx y hy hcross hL hR
    apply hfail (arms A B a b T hab (fun z ↦ pick (bag A a) z x) (fun z ↦ pick (bag B b) z y)
      (fun z ↦ (pick_mem ..).mpr hx) (fun z ↦ (pick_mem ..).mpr hy) ?_ ?_ hcross hL hR)
    · simpa [pick] using (ne_self (htwo _ _ _ hx) hx).symm
    · simpa [pick] using (ne_self (htwo _ _ _ hy) hy).symm
  let β (w a b : V) := if J.Adj a b then lc a b w + rc a b w else 0
  have hβ (w : V) : (∑ a, ∑ b, β w a b) = sideHit J bag F A B w false + sideHit J bag F A B w true := by
    simp only [β, sideHit, if_true, Bool.true_eq_false, if_false, lc, rc, num,
      ← sum_add_distrib]; congr 1; ext a; congr 1; ext b; split <;> simp_all
  calc
    fiberMass J bag A B ≤ ∑ a, ∑ b, (4*(if J.Adj a b then cross a b else 0) +
        2*∑ w ∈ T, β w a b) := by
      refine sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ ?_
      by_cases h : J.Adj a b
      · simpa only [h, if_true, β] using loc a b h
      · simp only [h, if_false, β, sum_const_zero, Nat.mul_zero, zero_add, le_refl]
    _ = 4 * crossJ J bag F A B + 2 * ∑ w ∈ T, (∑ a, ∑ b, β w a b) := by
      simp only [sum_add_distrib, ← mul_sum]
      congr 2
      calc
        _ = ∑ a, ∑ w ∈ T, ∑ b, β w a b := sum_congr rfl fun _ _ ↦ sum_comm
        _ = _ := sum_comm
    _ = _ := by simp_rw [hβ]

open scoped Classical in
/-- Count the entire weight of all leader pairs that admit a forbidden-set obstruction,
without enumerating candidate forbidden sets. Use one small certificate per bad pair. -/
theorem bad_mass_le (Q : ℕ) (htwo : ∀ A a x, x ∈ bag A a → 2 ≤ (bag A a).card)
    (arms : FitsArms J bag F fit) :
    (∑ A, ∑ B, if (∀ T : Finset V, T.card ≤ Q → fit A B T) then 0 else fiberMass J bag A B) ≤
      4*(∑ A, ∑ B, crossJ J bag F A B) +
      2*Q*(∑ A, ∑ B, ((univ.sup fun w ↦ sideHit J bag F A B w false) +
        (univ.sup fun w ↦ sideHit J bag F A B w true))) := by
  classical
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun A _ ↦ ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun B _ ↦ ?_
  split_ifs with h
  · exact Nat.zero_le _
  push Not at h
  obtain ⟨T,hT,hf⟩ := h
  grw [fiber_le_of_not_fit J bag F fit htwo arms A B T hf]
  let M (s : Bool) := univ.sup fun w ↦ sideHit J bag F A B w s
  have hh (w : V) (s : Bool) : sideHit J bag F A B w s ≤ M s := le_sup (f := fun k ↦ sideHit J bag F A B k s) (mem_univ w)
  calc
    _ ≤ 4*crossJ J bag F A B + 2*∑ _w ∈ T, (M false + M true) := by
      gcongr with w; exacts [hh _ _, hh _ _]
    _ ≤ _ := by simp only [sum_const, nsmul_eq_mul]; rw [← mul_assoc]; gcongr; exact_mod_cast hT

open scoped Classical in
/-- Uniform graph-facing bound for the weighted failure of any marked-incidence relation
that accepts the two-arm sampler. The mass on the left is unnormalized. -/
theorem eventually_bad_mass.{v} (h P Q : ℕ) {K L ε : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L) (he : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ {V : Type v} [Fintype V] [DecidableEq V]
      (J : SimpleGraph V) [DecidableRel J.Adj], Fintype.card V ≤ n →
      (completeBipartiteGraph (Fin h) (Fin h)).Free J → (J.maxDegree : ℝ) ≤ K*Real.sqrt n →
      ∀ (bag F : V → V → Finset V) (fit : V → V → Finset V → Prop),
      (∀ A a x, x ∈ bag A a → J.Adj A x ∧ J.Adj a x) →
      (∀ A a x, x ∈ bag A a → 2 ≤ (bag A a).card) → FitsArms J bag F fit →
      (∀ e : J.Dart, (F e.fst e.snd).card ≤ P) → (∀ w, (dartFlagLoad J F w : ℝ) ≤ L*Real.sqrt n) →
      (∑ A, ∑ B, if (∀ T : Finset V, T.card ≤ Q → fit A B T) then (0:ℝ) else (fiberMass J bag A B:ℝ))
        ≤ ε*(n:ℝ)^3*Real.sqrt n := by
  filter_upwards [eventually_hit_budget.{v} h P Q hK hL he] with n hn V _ _ J _ hv hfree hd bag F fit hb ht ha hp hl
  have htotal := hn J hv hfree hd bag F hb hp hl
  have hbd := bad_mass_le J bag F fit Q ht ha
  have hcast := (Nat.cast_le (α := ℝ)).mpr hbd
  have heq : (∑ A, ∑ B, if (∀ T : Finset V, T.card ≤ Q → fit A B T) then (0:ℝ) else (fiberMass J bag A B:ℝ)) =
      ((∑ A, ∑ B, if (∀ T : Finset V, T.card ≤ Q → fit A B T) then (0:ℕ) else fiberMass J bag A B : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [heq]; exact hcast.trans htotal

end Erdos713.Rich
