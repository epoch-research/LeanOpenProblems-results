import Submission.SplitApexPathContract

/-!
# Threshold stability and whole-interior endpoint packing

All predicates in this file are the original `OrientedTheta` predicates.
In particular, changing a threshold at or above `j` does not change
admissibility at length `j`. Packings use physical vertices, not role labels.
-/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.SplitApex.Rich
open SimpleGraph Finset OrientedTheta RootedPacking

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Goodness only uses thresholds up to and including its length. -/
theorem good_threshold_congr (F F' : ℕ → ℕ) (n : ℕ)
    (hF : ∀ i, i ≤ n → F i = F' i) (p : Path G n) :
    Good G F n p ↔ Good G F' n p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · simp [Good]
    · simp [Good]
    · rw [good_iff G F (by omega),good_iff G F' (by omega)]
      have ha (q : Path G (n+2)) :
          Admissible G F (n+2) q ↔ Admissible G F' (n+2) q := by
        unfold Admissible
        apply forall_congr'
        intro k
        apply forall_congr'
        intro hk
        apply forall_congr'
        intro hkn
        apply forall_congr'
        intro r
        apply forall_congr'
        intro hr
        exact ih k hkn (fun i hi => hF i (by omega)) _
      have hf : admFibre G F (n+2) p.first p.last =
          admFibre G F' (n+2) p.first p.last := by
        ext q
        simp only [mem_admFibre,ha]
      rw [ha,hf,hF (n+2) le_rfl]

/-- At the current length only strictly earlier thresholds matter. -/
theorem admissible_threshold_congr (F F' : ℕ → ℕ) (n : ℕ)
    (hF : ∀ i, i < n → F i = F' i) (p : Path G n) :
    Admissible G F n p ↔ Admissible G F' n p := by
  unfold Admissible
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  apply forall_congr'
  intro hkn
  apply forall_congr'
  intro r
  apply forall_congr'
  intro hr
  exact good_threshold_congr G F F' k (fun i hi => hF i (by omega)) _

theorem bad_threshold_congr (F F' : ℕ → ℕ) (n : ℕ)
    (hF : ∀ i, i ≤ n → F i = F' i) (p : Path G n) :
    Bad G F n p ↔ Bad G F' n p := by
  rw [Bad,Bad,good_threshold_congr G F F' n hF,
    admissible_threshold_congr G F F' n (fun i hi => hF i (by omega))]

theorem badAdmissiblePaths_threshold_congr (F F' : ℕ → ℕ) (n : ℕ)
    (hF : ∀ i, i ≤ n → F i = F' i) :
    badAdmissiblePaths G F n = badAdmissiblePaths G F' n := by
  ext p
  simp only [badAdmissiblePaths,mem_filter,mem_univ,true_and]
  exact @bad_threshold_congr V _ G (fun a b => Classical.propDecidable _) F F' n hF p

/-- Exact product bound; no monotonicity assumption on the threshold list. -/
theorem fixed_role_product_bound (F : ℕ → ℕ) (hF : 1 ≤ F 1)
    (n k : ℕ) (hk : 0 < k) (hkn : k < n)
    (C : Finset (Path G n)) (x y v : V)
    (hc : ∀ p ∈ C, p.first = x ∧ p.last = y ∧ Admissible G F n p) :
    (C.filter (fun p => p ⟨k,by omega⟩ = v)).card ≤ F k * F (n-k) := by
  let A := goodFibre G F k x v
  let B := goodFibre G F (n-k) v y
  let D := C.filter (fun p => p ⟨k,by omega⟩ = v)
  let f (p : Path G n) := (p.subpath k 0 (by omega),p.subpath (n-k) k (by omega))
  have hm : Set.MapsTo f (D : Set _) ((A.product B) : Set _) := by
    intro p hp
    obtain ⟨hpC,hpv⟩ := mem_filter.mp hp
    obtain ⟨hp0,hp1,hpa⟩ := hc p hpC
    apply mem_product.mpr
    dsimp only [f]
    constructor
    · apply (mem_goodFibre G _ _ _ _ _).mpr
      refine ⟨?_,?_,hpa k hk hkn 0 (by omega)⟩
      · simpa only [Path.subpath_first,Nat.zero_add,Path.first,Fin.mk_zero] using hp0
      · simpa only [Path.subpath_last,Nat.zero_add] using hpv
    · apply (mem_goodFibre G _ _ _ _ _).mpr
      refine ⟨?_,?_,hpa (n-k) (by omega) (by omega) k (by omega)⟩
      · simpa only [Path.subpath_first] using hpv
      · have he : k+(n-k) = n := by omega
        simpa only [Path.last,Path.subpath_apply,Fin.val_last,he,Fin.last] using hp1
  calc
    D.card ≤ (A ×ˢ B).card := card_le_card_of_injOn f hm
      (Path.split_injective k (by omega)).injOn
    _ = A.card*B.card := card_product A B
    _ ≤ F k * F (n-k) := Nat.mul_le_mul
      (goodFibre_card_le G F hF k hk x v)
      (goodFibre_card_le G F hF (n-k) (by omega) v y)

/-- A convenient finite bound using only the strictly earlier thresholds. -/
def previousProduct (F : ℕ → ℕ) (n : ℕ) : ℕ :=
  (range (n-1)).sup (fun k => F (k+1) * F (n-(k+1)))

theorem product_le_previousProduct (F : ℕ → ℕ) {n k : ℕ} (hk0 : 0 < k) (hk : k < n) :
    F k * F (n-k) ≤ previousProduct F n := by
  have hh := le_sup (f := fun t => F (t+1)*F (n-(t+1)))
    (mem_range.mpr (show k-1 < n-1 by omega))
  simpa only [show k-1+1 = k by omega,previousProduct] using hh

/-- The product budget is strictly earlier: zero is not an interior position. -/
theorem previousProduct_congr (F F' : ℕ → ℕ) (n : ℕ)
    (hF : ∀ k, k < n → F k = F' k) : previousProduct F n = previousProduct F' n := by
  unfold previousProduct
  apply Finset.sup_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  rw [hF (k+1) (by omega),hF (n-(k+1)) (by omega)]

/-- Any retained endpoint subfamily with no whole-interior `t`-packing is small.
The square counts collisions at unequal interior positions as well. -/
theorem whole_packing_cover_bound (F : ℕ → ℕ) (hF : 1 ≤ F 1)
    (a t : ℕ) (C : Finset (Path G (a+1))) (x y : V)
    (hc : ∀ p ∈ C, p.first = x ∧ p.last = y ∧ Admissible G F (a+1) p)
    (hno : ¬ HasPacking (fun p : C => (p.val.interior : Set V)) t) :
    C.card ≤ a^2*(t-1)*previousProduct F (a+1) := by
  have he (p : Path G (a+1)) :
      (p.interior : Set V) = Set.range (fun i : Fin a => p (Path.inner a i)) := by
    rw [Path.interior_eq_image]
    simp only [coe_image,coe_univ,Set.image_univ]
  simp_rw [he] at hno
  apply (card_le_of_no_array_packing C
    (fun p (i : Fin a) => p (Path.inner a i)) (B := previousProduct F (a+1)) hno ?_).trans_eq (by
      simp only [Fintype.card_fin])
  intro i v
  exact (fixed_role_product_bound G F hF (a+1) (i.val+1) (by omega)
    (by have := i.isLt; omega) C x y v hc).trans
    (product_le_previousProduct F (by omega) (by have := i.isLt; omega))

/-- A bad endpoint fibre supplies an arbitrarily prescribed fixed physical packing. -/
theorem bad_pair_has_fixed_packing (F : ℕ → ℕ) (hF : 1 ≤ F 1)
    (a t : ℕ) (ha : 0 < a) (p : Path G (a+1)) (hp : Bad G F (a+1) p)
    (hlarge : a^2*(t-1)*previousProduct F (a+1) ≤ F (a+1)) :
    HasPacking (fun q : admFibre G F (a+1) p.first p.last =>
      (q.val.interior : Set V)) t := by
  by_contra hn
  have hc := whole_packing_cover_bound G F hF a t
    (admFibre G F (a+1) p.first p.last) p.first p.last
    (fun q hq => (mem_admFibre G _ _ _ _ _).mp hq) hn
  have hb := ((bad_iff G F (by omega) p).mp hp).2
  omega

/-- Whole interiors are nonempty at the lengths used in extraction. -/
theorem interior_nonempty {n : ℕ} (hn : 2 ≤ n) (p : Path G n) :
    p.interior.Nonempty := by
  rw [← card_pos,Path.card_interior p (by omega)]
  omega

/-- A physical packing at length at least two has distinct path indices. -/
theorem packing_injective {n t : ℕ} (hn : 2 ≤ n) (p : Fin t → Path G n)
    (hp : Pairwise (fun i k => Disjoint (p i).interior (p k).interior)) :
    Function.Injective p := by
  intro i k he
  by_contra hik
  obtain ⟨v,hv⟩ := interior_nonempty G hn (p i)
  exact Finset.disjoint_left.mp (hp hik) hv (he ▸ hv)

end Erdos571.SplitApex.Rich
