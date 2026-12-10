import Mathlib

namespace Erdos571.Fan

open Finset

variable {V : Type*} [Fintype V]

open scoped Classical in
/-- A bush of height `n` branches to at least `T` neighbors at every step,
with its leaves in `Y`. Different branches need not be disjoint. -/
noncomputable def Bush (G : SimpleGraph V) (T : ℕ) (Y : Finset V) : ℕ → V → Prop
  | 0, x => x ∈ Y
  | n + 1, x => T ≤ (univ.filter fun y => G.Adj x y ∧ Bush G T Y n y).card

@[simp] theorem bush_zero {G : SimpleGraph V} {T : ℕ} {Y : Finset V} {x : V} :
    Bush G T Y 0 x ↔ x ∈ Y := Iff.rfl

open scoped Classical in
@[simp low] theorem bush_succ {G : SimpleGraph V} {T n : ℕ} {Y : Finset V} {x : V} :
    Bush G T Y (n + 1) x ↔ T ≤ (univ.filter fun y => G.Adj x y ∧ Bush G T Y n y).card := Iff.rfl

/-- Prefer the caller's decision procedure for the filter when one is available. -/
@[simp] theorem bush_succ_of_decidable {G : SimpleGraph V} {T n : ℕ} {Y : Finset V} {x : V}
    [DecidablePred fun y => G.Adj x y ∧ Bush G T Y n y] :
    Bush G T Y (n + 1) x ↔ T ≤ (univ.filter fun y => G.Adj x y ∧ Bush G T Y n y).card := by
  rw [Bush]
  congr!

/-- Fewer than `T` forbidden vertices cannot block every bushy child. -/
theorem exists_fresh_child {G : SimpleGraph V} {T n : ℕ} {Y B : Finset V} {x : V}
    (hx : Bush G T Y (n + 1) x) (hB : B.card < T) :
    ∃ z, G.Adj x z ∧ z ∉ B ∧ Bush G T Y n z := by
  classical
  obtain ⟨z, hz, hzB⟩ := exists_mem_notMem_of_card_lt_card (hB.trans_le (bush_succ.mp hx))
  obtain ⟨_, hxz, hchild⟩ := mem_filter.mp hz
  exact ⟨z, hxz, hzB, hchild⟩

open scoped Classical in
/-- Coordinate walks enumerated by prepending the common starting vertex. -/
private noncomputable def coordWalks (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) :
    (n : ℕ) → V → Finset (Fin (n + 1) → V)
  | 0, x => if x ∈ Y then {fun _ => x} else ∅
  | n + 1, x => (G.neighborFinset x).biUnion fun y => (coordWalks G Y n y).image (Fin.cons x)

private lemma mem_coordWalks (G : SimpleGraph V) [DecidableRel G.Adj] {Y : Finset V}
    {n : ℕ} {x : V} (p : Fin (n + 1) → V) (hs : p 0 = x)
    (hw : ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)) (he : p (Fin.last n) ∈ Y) :
    p ∈ coordWalks G Y n x := by
  classical
  induction n generalizing x with
  | zero =>
    have hp : p = fun _ => x := funext fun i => (congrArg p (Fin.fin_one_eq_zero i)).trans hs
    have hx : x ∈ Y := by simpa only [hp] using he
    simp [coordWalks, hp, hx]
  | succ n ih =>
    have hxy : G.Adj x (Fin.tail p 0) := by rw [← hs]; exact hw 0
    refine mem_biUnion.mpr ⟨_, (G.mem_neighborFinset _ _).mpr hxy,
      mem_image.mpr ⟨Fin.tail p, ?_, ?_⟩⟩
    · exact ih (Fin.tail p) rfl (fun i => hw i.succ) he
    · rw [← hs]; exact Fin.cons_self_tail p

private lemma card_coordWalks_succ_le (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V)
    (n : ℕ) (x : V) : (coordWalks G Y (n + 1) x).card ≤
    ∑ y ∈ G.neighborFinset x, (coordWalks G Y n y).card := by
  classical
  exact (card_biUnion_le (s := G.neighborFinset x)
    (t := fun y => (coordWalks G Y n y).image (Fin.cons (α := fun _ => V) x))).trans
    (sum_le_sum fun y _ => card_image_le)

/-- All walks have at most `D` choices at each step. At a non-bushy root fewer than
`T` first children require this full bound; every other child has the smaller bound. -/
private lemma card_coordWalks_bounds (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}
    (hD : G.maxDegree ≤ D) (T : ℕ) (Y : Finset V) (n : ℕ) (x : V) :
    (coordWalks G Y n x).card ≤ D ^ n ∧
    (¬ Bush G T Y n x → (coordWalks G Y n x).card ≤ n * T * D ^ (n - 1)) := by
  classical
  induction n generalizing x with
  | zero => by_cases hx : x ∈ Y <;> simp [coordWalks, hx]
  | succ n ih =>
    let N := G.neighborFinset x
    let W := fun y => (coordWalks G Y n y).card
    have hN : N.card ≤ D := (G.degree_le_maxDegree x).trans hD
    have hsum : (coordWalks G Y (n + 1) x).card ≤ ∑ y ∈ N, W y := card_coordWalks_succ_le ..
    constructor
    · calc
        _ ≤ ∑ y ∈ N, W y := hsum
        _ ≤ ∑ _y ∈ N, D ^ n := sum_le_sum fun y _ => (ih y).1
        _ = N.card * D ^ n := by simp
        _ ≤ D ^ (n + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hN
    · intro hfail
      have heq : N.filter (Bush G T Y n) =
          univ.filter (fun y => G.Adj x y ∧ Bush G T Y n y) := by
        ext y; simp [N]
      have hk : (N.filter (Bush G T Y n)).card ≤ T := by
        rw [heq]
        exact (lt_of_not_ge (fun h => hfail (bush_succ_of_decidable.mpr h))).le
      let small := n * T * D ^ (n - 1)
      have hpart (y : V) : W y ≤ small + (if Bush G T Y n y then D ^ n else 0) := by
        by_cases hy : Bush G T Y n y
        · rw [if_pos hy]; exact (ih y).1.trans (Nat.le_add_left ..)
        · simpa [hy, small, W] using (ih y).2 hy
      calc
        _ ≤ ∑ y ∈ N, W y := hsum
        _ ≤ ∑ y ∈ N, (small + if Bush G T Y n y then D ^ n else 0) :=
          sum_le_sum fun y _ => hpart y
        _ = N.card * small + (N.filter (Bush G T Y n)).card * D ^ n := by
          rw [sum_add_distrib, ← sum_filter]; simp
        _ ≤ D * small + T * D ^ n :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hN) (Nat.mul_le_mul_right _ hk)
        _ = _ := by cases n <;> simp [small, pow_succ]; ring

/-- Many distinct coordinate walks of length `j` from `z` into `Y` force a bush.
Walks may repeat vertices. The estimate works even for `j = 0`. -/
theorem bush_of_many (G : SimpleGraph V) [DecidableRel G.Adj] {j T D : ℕ} {Y : Finset V}
    {z : V} (P : Finset (Fin (j + 1) → V)) (hD : G.maxDegree ≤ D)
    (hstart : ∀ p ∈ P, p 0 = z)
    (hwalk : ∀ p ∈ P, ∀ i : Fin j, G.Adj (p i.castSucc) (p i.succ))
    (hend : ∀ p ∈ P, p (Fin.last j) ∈ Y) (hmany : j * T * D ^ (j - 1) < P.card) :
    Bush G T Y j z := by
  by_contra hf
  have hP : P ⊆ coordWalks G Y j z := fun p hp =>
    mem_coordWalks G p (hstart p hp) (hwalk p hp) (hend p hp)
  exact hmany.not_ge ((card_le_card hP).trans ((card_coordWalks_bounds G hD T Y j z).2 hf))

/-- Grow one injective arm of `h` edges into `Y`. The root may already lie in `B`;
all `h` subsequent vertices (including the endpoint when `h > 0`) avoid `B`. -/
theorem fresh_arm {G : SimpleGraph V} {T h : ℕ} {Y B : Finset V} {x : V}
    (hx : Bush G T Y h x) (hB : B.card + h < T) :
    ∃ p : Fin (h + 1) → V, p 0 = x ∧
      (∀ i : Fin h, G.Adj (p i.castSucc) (p i.succ)) ∧ p (Fin.last h) ∈ Y ∧
      Function.Injective p ∧ ∀ i : Fin h, p i.succ ∉ B := by
  classical
  induction h generalizing x B with
  | zero =>
    refine ⟨fun _ => x, rfl, Fin.elim0, bush_zero.mp hx, ?_, Fin.elim0⟩
    intro i j _
    exact (Fin.fin_one_eq_zero i).trans (Fin.fin_one_eq_zero j).symm
  | succ h ih =>
    have hB' : (insert x B).card + h < T := by have := card_insert_le x B; omega
    obtain ⟨z, hxz, hzB, hz⟩ := exists_fresh_child hx (B := insert x B) (by omega)
    obtain ⟨q, hq0, hw, he, hi, ha⟩ := ih hz hB'
    have hq : ∀ i, q i ∉ insert x B :=
      Fin.forall_fin_succ.mpr ⟨by simpa only [hq0] using hzB, ha⟩
    refine ⟨Fin.cons x q, Fin.cons_zero .., ?_, ?_, ?_, ?_⟩
    · refine Fin.forall_fin_succ.mpr ⟨?_, fun i => ?_⟩
      · simpa [hq0] using hxz
      · simpa only [Fin.castSucc_succ, Fin.cons_succ] using hw i
    · simpa only [Fin.cons_last] using he
    · refine Fin.cons_injective_of_injective ?_ hi
      rintro ⟨i, rfl⟩
      exact hq i (mem_insert_self ..)
    · intro i; rw [Fin.cons_succ]; exact fun hmem => hq i (mem_insert_of_mem hmem)

end Erdos571.Fan
