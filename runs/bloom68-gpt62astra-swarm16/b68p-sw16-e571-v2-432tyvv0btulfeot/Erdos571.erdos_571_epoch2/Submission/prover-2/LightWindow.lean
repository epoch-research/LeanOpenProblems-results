import Submission.WalkSupply
import Submission.WalkExtension

/-! # Finding a light window from walk-multiplicity moments

A bound for the second moment at every length up to `s` implies that many
length-`s+2` paths have no segment of large multiplicity. The two endpoints
are chosen by averaging. Everything is counted with natural numbers.
-/

namespace Erdos571.Low
open Finset SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]

/-- Upper cutoff for the number of walks between the endpoints of a short segment. -/
def thresh (s K M : ℕ) : ℕ := 2^(s+3) * ((s+3)^2 * (K+M+1)^(s+2))

/-- A word is light when each segment of length at most `s` has few possible
replacements with the same endpoints. -/
def Light (s L : ℕ) (f : Fin (s+3) → V) : Prop :=
  ∀ i l (h : i+l ≤ s+2), 0 < l → l ≤ s →
    Fintype.card (Fixed G l (f ⟨i,by omega⟩) (f ⟨i+l,by omega⟩)) ≤ L

private noncomputable def badAt {k : ℕ} (s L : ℕ) (i j : Fin (k+1)) : Finset (Raw G k) := by
  classical
  exact univ.filter (fun p ↦ i < j ∧ j.val-i.val ≤ s ∧
    L < Fintype.card (Fixed G (j.val-i.val) (p.val i) (p.val j)))

private theorem badAt_bound {k s L K M d : ℕ} (i j : Fin (k+1))
    (hmax : ∀v,G.degree v ≤ K*d) (hmom : ∀ l ≤ s,
       ∑ x : V, ∑ y : V, Fintype.card (Fixed G l x y)^2 ≤ Fintype.card V * (M*d)^l) :
    L * (badAt G s L i j).card ≤ Fintype.card V * ((K+M+1)*d)^k := by
  classical
  let t := j.val - i.val
  by_cases hij : i < j
  · by_cases hts : t ≤ s
    · let A := badAt G s L i j
      let pts (p : Raw G k) : V × V := (p.val i, p.val j)
      have parts := card_eq_sum_card_fiberwise (s := A) (t := univ) (f := pts) (by simp)
      have fib (x y : V) : L * (A.filter (fun p ↦ pts p = (x,y))).card ≤
          Fintype.card (Fixed G t x y)^2 * (K*d)^(k-t) := by
        by_cases h : L < Fintype.card (Fixed G t x y)
        · have sub : A.filter (fun p ↦ pts p = (x,y)) ⊆
              univ.filter (fun p : Raw G k ↦ p.val i = x ∧ p.val j = y) := by
            intro p hp
            exact mem_filter.mpr ⟨mem_univ _, Prod.mk.inj (mem_filter.mp hp).2⟩
          have hh := LowSeg.card_raw_segment_ends_le G k (K*d) i j hij hmax x y
          rw [Fintype.card_subtype] at hh
          calc
            _ ≤ Fintype.card (Fixed G t x y) *
                (Fintype.card (Fixed G t x y) * (K*d)^(k-t)) :=
              Nat.mul_le_mul h.le ((card_le_card sub).trans hh)
            _ = _ := by ring
        · have emp : A.filter (fun p ↦ pts p = (x,y)) = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro p hp
            obtain ⟨hpA, hpts⟩ := mem_filter.mp hp
            have hw := (mem_filter.mp hpA).2.2.2
            obtain ⟨hx,hy⟩ := Prod.mk.inj hpts
            exact h (hx ▸ hy ▸ hw)
          simp [emp]
      have ht : t ≤ k := by dsimp [t]; omega
      calc
        L * A.card = ∑ x : V, ∑ y : V, L * (A.filter (fun p ↦ pts p = (x,y))).card := by
          rw [parts, Fintype.sum_prod_type]; simp only [Finset.mul_sum]
        _ ≤ ∑ x : V, ∑ y : V, Fintype.card (Fixed G t x y)^2 * (K*d)^(k-t) :=
          sum_le_sum (fun x _ ↦ sum_le_sum (fun y _ ↦ fib x y))
        _ = (∑ x : V, ∑ y : V, Fintype.card (Fixed G t x y)^2) * (K*d)^(k-t) := by
          simp only [Finset.sum_mul]
        _ ≤ (Fintype.card V * (M*d)^t) * (K*d)^(k-t) := Nat.mul_le_mul_right _ (hmom t hts)
        _ ≤ (Fintype.card V * ((K+M+1)*d)^t) * ((K+M+1)*d)^(k-t) := by
          gcongr <;> omega
        _ = _ := by rw [Nat.mul_assoc, ← pow_add]; simp [Nat.add_sub_of_le ht]
    · have : badAt G s L i j = ∅ := by simp [badAt, ← show t = j.val - i.val by rfl, hts]
      simp [this]
  · have : badAt G s L i j = ∅ := by simp [badAt,hij]
    simp [this]

private theorem global_good (s K M d : ℕ) (hd : 2*(s+2) ≤ d)
    (hmin : ∀v, d ≤ G.degree v) (hmax : ∀v,G.degree v ≤ K*d) (hmom : ∀ j ≤ s,
       ∑ x : V, ∑ y : V, Fintype.card (Fixed G j x y)^2 ≤ Fintype.card V * (M*d)^j) :
    ∃ A : Finset (Raw G (s+2)),
      (∀ p ∈ A, Function.Injective p.val ∧ Light G s (thresh s K M) p.val) ∧
      Fintype.card V * d^(s+2) ≤ 2^(s+3) * A.card := by
  classical
  let k := s+2
  let n := Fintype.card V
  let B := (univ : Finset (Fin (k+1) × Fin (k+1))).biUnion
    (fun ij ↦ badAt G s (thresh s K M) ij.1 ij.2)
  let I := univ.filter (fun p : Raw G k ↦ Function.Injective p.val)
  refine ⟨I \ B, ?_, ?_⟩
  · intro p hp
    obtain ⟨hpI,hpB⟩ := mem_sdiff.mp hp
    refine ⟨(mem_filter.mp hpI).2, ?_⟩
    intro i l h ht hs
    by_contra! hfat
    let i0 : Fin (k+1) := ⟨i, by dsimp [k]; omega⟩
    let j0 : Fin (k+1) := ⟨i+l, by dsimp [k]; omega⟩
    apply hpB
    apply mem_biUnion.mpr ⟨(i0,j0),mem_univ _,?_⟩
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    exact ⟨by change i < i+l; omega, by simpa [i0,j0] using hs, by simpa [i0,j0] using hfat⟩
  · have hd' : d ≤ 2*(d-k) := by dsimp [k]; omega
    have suppl := card_raw_inj_ge G k d hmin
    rw [Fintype.card_subtype] at suppl
    have larger : n * d^k ≤ 2^k * I.card := by
      calc
        _ ≤ n * (2*(d-k))^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd' k)
        _ = 2^k * (n*(d-k)^k) := by rw [mul_pow]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ suppl
    have bad1 : thresh s K M * B.card ≤ (k+1)^2 * (n * ((K+M+1)*d)^k) := by
      calc
        _ ≤ thresh s K M * ∑ ij : Fin (k+1) × Fin (k+1),
            (badAt G s (thresh s K M) ij.1 ij.2).card := Nat.mul_le_mul_left _ card_biUnion_le
        _ = ∑ ij : Fin (k+1) × Fin (k+1), thresh s K M *
            (badAt G s (thresh s K M) ij.1 ij.2).card := Finset.mul_sum ..
        _ ≤ ∑ _ : Fin (k+1) × Fin (k+1), n * ((K+M+1)*d)^k :=
          sum_le_sum (fun ij _ ↦ badAt_bound G ij.1 ij.2 hmax hmom)
        _ = _ := by simp [sq]
    have bad2 : 2^(k+1) * B.card ≤ n * d^k := by
      let c := (k+1)^2*(K+M+1)^k
      apply Nat.le_of_mul_le_mul_left (c := c) _ (by dsimp [c]; positivity)
      calc
        c * (2^(k+1) * B.card) = thresh s K M * B.card := by
          dsimp [c,k,thresh]; ring
        _ ≤ (k+1)^2 * (n * ((K+M+1)*d)^k) := bad1
        _ = _ := by dsimp [c]; rw [mul_pow]; ring
    have hcover : I.card ≤ (I \ B).card + B.card := by
      have eqn := card_sdiff_add_card_inter I B
      have hb : (I ∩ B).card ≤ B.card := card_le_card inter_subset_right
      omega
    have h2 : n*d^k ≤ 2^k*((I \ B).card+B.card) := larger.trans (Nat.mul_le_mul_left _ hcover)
    have h3 : 2^k * B.card * 2 ≤ n*d^k := by simpa [pow_succ, Nat.mul_right_comm] using bad2
    have h4 : n*d^k ≤ 2 * (2^k * (I\B).card) := by rw [Nat.mul_add] at h2; omega
    simpa [k,pow_succ', Nat.mul_assoc] using h4

open scoped Classical in
/-- If all the short walk moments are capped, there is a fixed pair of anchor
vertices with a large supply of injective, light paths between them. -/
theorem good_window [Nonempty V] (s K M d : ℕ) (hd : 2*(s+2) ≤ d)
    (hmin : ∀v, d ≤ G.degree v) (hmax : ∀v,G.degree v ≤ K*d) (hmom : ∀ j ≤ s,
       ∑ x : V, ∑ y : V, Fintype.card (Fixed G j x y)^2 ≤ Fintype.card V * (M*d)^j) :
    ∃ a b : V, ∃ T : Finset (Fixed G (s+2) a b),
      (∀ p ∈ T, Function.Injective p.val) ∧ (∀ p ∈ T, Light G s (thresh s K M) p.val) ∧
      d^(s+2) ≤ 2^(s+3) * Fintype.card V * T.card := by
  classical
  let k := s+2
  obtain ⟨A, hA, hlarge⟩ := global_good G s K M d hd hmin hmax hmom
  let ends (p : Raw G k) : V × V := (p.val 0, p.val (Fin.last k))
  let fiber (z : V × V) := A.filter (fun p ↦ ends p = z)
  obtain ⟨z,_,hmaximal⟩ := (univ : Finset (V × V)).exists_max_image (fun z ↦ (fiber z).card) univ_nonempty
  have bound : A.card ≤ Fintype.card V ^ 2 * (fiber z).card := by
    calc
      _ = ∑ x : V × V, (fiber x).card := card_eq_sum_card_fiberwise (by simp [ends])
      _ ≤ ∑ _ : V × V, (fiber z).card := sum_le_sum hmaximal
      _ = _ := by simp [sq]
  let e : ↥(fiber z) ↪ Fixed G k z.1 z.2 :=
    ⟨fun p ↦ ⟨p.val.val, (Prod.mk.inj (mem_filter.mp p.property).2).1,
       (Prod.mk.inj (mem_filter.mp p.property).2).2, p.val.property⟩,
     by intro p q h; exact Subtype.ext (Subtype.ext (congrArg (fun u : Fixed G k z.1 z.2 ↦ u.1) h))⟩
  let T := univ.map e
  refine ⟨z.1, z.2, T, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨v, _, rfl⟩ := mem_map.mp hp
    exact (hA _ (mem_filter.mp v.property).1).1
  · intro p hp
    obtain ⟨v, _, rfl⟩ := mem_map.mp hp
    exact (hA _ (mem_filter.mp v.property).1).2
  · have ht : T.card = (fiber z).card := by simp [T]
    apply Nat.le_of_mul_le_mul_left (c := Fintype.card V) _ Fintype.card_pos
    calc
      _ ≤ 2^(s+3) * A.card := hlarge
      _ ≤ 2^(s+3) * (Fintype.card V ^ 2 * (fiber z).card) := Nat.mul_le_mul_left _ bound
      _ = _ := by rw [ht]; ring

end Erdos571.Low
