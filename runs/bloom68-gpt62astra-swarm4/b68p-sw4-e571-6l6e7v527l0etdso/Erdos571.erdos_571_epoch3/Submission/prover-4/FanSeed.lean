import Submission.TwoPinInterface
import Submission.FanRectangle
import Submission.FanBush
import Submission.FanChain

/-! # A bush and a connector rectangle from a rich pivot -/

namespace Erdos571.Fan

open Finset UpperPathCount UpperThetaAssembly

/-- Read a positive-length coordinate path as a list route, with the same interior blocker.
Neither endpoint needs to avoid `B`. -/
theorem hasRoute_of_between {V : Type*} {G : SimpleGraph V} {j : ℕ} {x y : V}
    {p : Fin (j + 1) → V} {B : Finset V} (hj : 0 < j) (hp : Between G x y p)
    (ha : Avoids p B) : HasRoute G j x y B := by
  cases j with
  | zero => omega
  | succ k =>
    let tail := List.ofFn fun i : Fin (k + 1) => p i.succ
    have hfull : x :: tail = List.ofFn p := by rw [List.ofFn_succ, hp.start]
    have htail : tail = (List.ofFn fun i : Fin k => p i.castSucc.succ) ++ [y] := by
      rw [← hp.finish]
      exact List.ofFn_succ_last (f := fun i : Fin (k + 1) => p i.succ)
    refine ⟨tail, hfull ▸ List.nodup_ofFn.mpr hp.isPath.1, ?_, List.length_ofFn, ?_, ?_⟩
    · rw [hfull]
      exact List.isChain_ofFn.mpr fun i hi => hp.isPath.2 ⟨i, by omega⟩
    · simp [htail]
    · intro w hw hwB
      rw [htail, List.dropLast_concat, List.mem_ofFn] at hw
      obtain ⟨i, hi⟩ := hw
      exact ha w hwB ⟨i.castSucc.succ, Fin.succ_ne_zero _,
        fun h => Fin.castSucc_ne_last i (Fin.succ_inj.mp h), hi⟩

/-- The size convention in `Routable` is inclusive, while that in `PairConnector` is strict. -/
theorem pairConnector_of_routable {V : Type*} {G : SimpleGraph V} {j M T : ℕ} {x y : V}
    (hj : 0 < j) (hTM : T ≤ M) (h : Routable G j M x y) : PairConnector G j x y T := by
  intro B hB
  obtain ⟨p, hp, ha⟩ := h B (hB.le.trans hTM)
  exact hasRoute_of_between hj hp ha

/-- Count all simple paths from `x` into `Y` by their final coordinate. Each ample
pair supplies more than `M` paths to its own fiber, without any overlap across fibers. -/
private theorem bush_of_ample {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {j T D M : ℕ} {x : V} {Y : Finset V} (hD : G.maxDegree ≤ D) (hY : Y.Nonempty)
    (hA : ∀ y ∈ Y, Ample G j M x y) (hbound : j * T * D ^ (j - 1) ≤ M * Y.card) :
    Bush G T Y j x := by
  classical
  let P := (pathSet G j).filter fun p => p 0 = x ∧ p (Fin.last j) ∈ Y
  have memP {p : Fin (j + 1) → V} : p ∈ P ↔ IsPath G p ∧ p 0 = x ∧ p (Fin.last j) ∈ Y := by
    simp only [P, mem_filter, mem_pathSet]
  have hmap : Set.MapsTo (fun p : Fin (j + 1) → V => p (Fin.last j)) (P : Set _) Y :=
    fun _ hp => (memP.mp hp).2.2
  have hfiber (y : V) (hy : y ∈ Y) : M < (P.filter fun p => p (Fin.last j) = y).card := by
    obtain ⟨Q, hcard, hQ, _⟩ := hA y hy
    refine hcard.trans_le (card_le_card ?_)
    intro p hp
    have hb := hQ p hp
    exact mem_filter.mpr ⟨memP.mpr ⟨hb.isPath, hb.start, hb.finish ▸ hy⟩, hb.finish⟩
  apply bush_of_many G P hD (fun _ hp => (memP.mp hp).2.1) (fun _ hp => (memP.mp hp).1.2) hmap
  calc
    _ ≤ M * Y.card := hbound
    _ = ∑ _y ∈ Y, M := by simp [Nat.mul_comm]
    _ < ∑ y ∈ Y, (P.filter fun p => p (Fin.last j) = y).card := sum_lt_sum_of_nonempty hY hfiber
    _ = P.card := (card_eq_sum_card_fiberwise hmap).symm

/-- A sufficiently rich pivot yields large pools of mutually connectable pairs and a
height-`j` bush from a neighbor of the pivot into the same terminal pool. -/
theorem seed (K C j u T : ℕ) (hK : 0 < K) (hC : 0 < C) (hj : 2 ≤ j) :
    ∃ M d0 : ℕ, ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {d : ℕ}, d0 ≤ d → G.maxDegree ≤ K * d → Erdos571.TwoPin.Rich G j d C M →
      ∃ (v x0 : V) (X Y : Finset V), x0 ∈ X ∧ (∀ x ∈ X, G.Adj v x) ∧
        u ≤ X.card ∧ u ≤ Y.card ∧ Connector G j X Y T ∧ Bush G T Y j x0 := by
  classical
  obtain ⟨c, r, hc, hrect⟩ := rectangle.{0} (u + 1) C hC
  let M := j * T * K ^ (j - 1) * (C * c)
  refine ⟨M, max (C * r) (C * c * (u + 1)), ?_⟩
  intro V _ _ G _ d hd hD hRich
  obtain ⟨v, X₀, Y₀, hv, hdX, hdY, hrow⟩ := hRich
  have hr : r ≤ X₀.card := Nat.le_of_mul_le_mul_left (((le_max_left ..).trans hd).trans hdX) hC
  obtain ⟨X, Y, hX, _, hXsize, hYsize, hXY⟩ := hrect X₀ Y₀ (Ample G j M) hr hrow
  have hscale : d ^ (j - 1) ≤ C * c * Y.card :=
    hdY.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left C hYsize)
  have hY : u + 1 ≤ Y.card := Nat.le_of_mul_le_mul_left
    (((le_max_right ..).trans hd).trans ((Nat.le_self_pow (by omega) d).trans hscale)) (Nat.mul_pos hC hc)
  obtain ⟨x0, hx0⟩ := card_pos.mp (show 0 < X.card by omega)
  have hTM : T ≤ M := calc
    T ≤ j * T := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ j * T * K ^ (j - 1) := Nat.le_mul_of_pos_right _ (pow_pos hK _)
    _ ≤ M := Nat.le_mul_of_pos_right _ (Nat.mul_pos hC hc)
  refine ⟨v, x0, X, Y, hx0, fun x hx => hv x (hX hx), by omega, by omega,
    fun x hx y hy => pairConnector_of_routable (by omega) hTM (hXY x hx y hy).routable, ?_⟩
  apply bush_of_ample hD (card_pos.mp (by omega)) (hXY x0 hx0)
  calc
    j * T * (K * d) ^ (j - 1) = j * T * K ^ (j - 1) * d ^ (j - 1) := by simp only [mul_pow, mul_assoc]
    _ ≤ j * T * K ^ (j - 1) * (C * c * Y.card) := Nat.mul_le_mul_left _ hscale
    _ = M * Y.card := (Nat.mul_assoc ..).symm

end Erdos571.Fan
