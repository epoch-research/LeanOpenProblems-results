import Mathlib

/-! # Routing a simple chain through two pools of rich pairs -/

namespace Erdos571.Fan

variable {V : Type*}

/-- A simple `n`-edge path from `z` to `y`, with only its interior required to avoid `B`.
The witness lists all vertices after `z`, including `y`. -/
def HasRoute (G : SimpleGraph V) (n : ℕ) (z y : V) (B : Finset V) : Prop :=
  ∃ tail : List V, (z :: tail).Nodup ∧ (z :: tail).IsChain G.Adj ∧
    tail.length = n ∧ tail.getLast? = some y ∧ ∀ w ∈ tail.dropLast, w ∉ B

/-- A pair joined by a `j`-edge route even after blocking fewer than `T` vertices. -/
def PairConnector (G : SimpleGraph V) (j : ℕ) (x y : V) (T : ℕ) : Prop :=
  ∀ B : Finset V, B.card < T → HasRoute G j x y B

/-- Every pair across the two pools is a `PairConnector`. -/
def Connector (G : SimpleGraph V) (j : ℕ) (X Y : Finset V) (T : ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, PairConnector G j x y T

variable {G : SimpleGraph V} {n j T : ℕ} {x z w y : V} {B : Finset V}

/-- Present the tail as its interior followed by the prescribed endpoint. -/
private theorem hasRoute_iff : HasRoute G n z y B ↔ ∃ p : List V,
    ((z :: p) ++ [y]).Nodup ∧ ((z :: p) ++ [y]).IsChain G.Adj ∧
    p.length + 1 = n ∧ ∀ a ∈ p, a ∉ B := by
  constructor
  · rintro ⟨l, hd, hc, hl, he, ha⟩
    obtain ⟨p, rfl⟩ := List.getLast?_eq_some_iff.mp he
    exact ⟨p, hd, hc, by simpa using hl, by simpa using ha⟩
  · rintro ⟨p, hd, hc, hl, ha⟩
    exact ⟨p ++ [y], hd, hc, by simpa using hl, by simp, by simpa using ha⟩

/-- Reversing a simple route preserves its length and its interior blocker. -/
theorem HasRoute.symm (h : HasRoute G n x y B) : HasRoute G n y x B := by
  obtain ⟨p, hd, hc, hl, ha⟩ := hasRoute_iff.mp h
  have hr : ((x :: p) ++ [y]).reverse = (y :: p.reverse) ++ [x] := by simp
  refine hasRoute_iff.mpr ⟨p.reverse, hr ▸ List.nodup_reverse.mpr hd, ?_,
    by simpa using hl, by simpa using ha⟩
  rw [← hr, List.isChain_reverse]
  exact hc.imp fun _ _ e => G.adj_symm e

/-- Richness in an undirected graph is symmetric. -/
theorem PairConnector.symm (h : PairConnector G j x y T) : PairConnector G j y x T :=
  fun B hB => (h B hB).symm

/-- A witnessed connector has positive length under the tail convention. -/
theorem PairConnector.pos (h : PairConnector G j x y T) (hT : 0 < T) : 0 < j := by
  obtain ⟨p, _, _, hl, _⟩ := hasRoute_iff.mp (h ∅ (by simpa using hT))
  omega

/-- Prepend one rich link. Its interior must avoid the suffix tail, not just the junction.
Conversely the suffix's interior already avoids `z`, and `w` is an unblocked junction. -/
private theorem prependLink [DecidableEq V] (hzw : PairConnector G j z w T)
    (hw : w ∉ B) (hzy : z ≠ y) (hs : HasRoute G n w y (insert z B)) (hT : B.card + n < T) :
    HasRoute G (j + n) z y B := by
  obtain ⟨q, hqd, hqc, hql, hqa⟩ := hasRoute_iff.mp hs
  let block := B ∪ (q ++ [y]).toFinset
  have hblock : block.card ≤ B.card + n := (Finset.card_union_le ..).trans <|
    Nat.add_le_add_left ((List.toFinset_card_le _).trans (by simpa using hql.le)) _
  obtain ⟨p, hpd, hpc, hpl, hpa⟩ := hasRoute_iff.mp (hzw block (hblock.trans_lt hT))
  have join : (z :: (p ++ w :: q)) ++ [y] = (z :: p) ++ ((w :: q) ++ [y]) := by
    simp [List.append_assoc]
  refine hasRoute_iff.mpr ⟨p ++ w :: q, ?_, ?_, ?_, ?_⟩
  · rw [join]
    refine hpd.of_append_left.append hqd ?_
    intro a ha has
    rcases List.mem_cons.mp (show a ∈ w :: (q ++ [y]) from has) with rfl | htail
    · exact hpd.disjoint ha (by simp)
    rcases List.mem_cons.mp ha with rfl | hap
    · rcases List.mem_append.mp htail with haq | hay
      · exact hqa _ haq (Finset.mem_insert_self ..)
      · exact hzy (by simpa using hay)
    · exact hpa _ hap (Finset.mem_union_right _ (List.mem_toFinset.mpr htail))
  · rw [join]
    exact (List.isChain_split (c := w) (l₁ := z :: p) (l₂ := q ++ [y])).mpr ⟨hpc, hqc⟩
  · simp only [List.length_append, List.length_cons]
    omega
  · intro a ha
    rcases List.mem_append.mp ha with hap | haw
    · exact fun h => hpa _ hap (Finset.mem_union_left _ h)
    · rcases List.mem_cons.mp haw with rfl | haq
      · exact hw
      · exact fun h => hqa _ haq (Finset.mem_insert_of_mem h)

private theorem freshPivot {S : Finset V} (h : B.card + 1 < S.card) :
    ∃ w ∈ S, w ≠ y ∧ w ∉ B := by
  classical
  obtain ⟨w, hw, hf⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card ((Finset.card_insert_le y B).trans_lt h)
  exact ⟨w, hw, by simpa using hf⟩

/-- Route `c` consecutive rich links to an arbitrary terminal `y`. Only the *junctions*
are drawn from the alternating pools, so their sizes need not grow with `j`.
The terminal need not belong to `Y`: we only use its links from `X` in the last step.
Both endpoints may already belong to `B`. -/
theorem routeChain {c : ℕ} {X Y : Finset V} (hpool : Connector G j X Y T)
    (hend : ∀ x ∈ X, x ≠ y → PairConnector G j x y T) (hc : 0 < c)
    (hX : B.card + c ≤ X.card) (hY : B.card + c ≤ Y.card) (hT : B.card + (c - 1) * j < T)
    (hzOdd : Odd c → z ∈ X) (hzEven : Even c → z ∈ Y) (hzy : z ≠ y) :
    HasRoute G (c * j) z y B := by
  classical
  cases c with
  | zero => omega
  | succ k =>
    clear hc
    induction k generalizing z B with
    | zero => simpa using hend z (hzOdd odd_one) hzy B (by simpa using hT)
    | succ k ih =>
      have nextPivot : ∃ w, (Odd (k + 1) → w ∈ X) ∧ (Even (k + 1) → w ∈ Y) ∧
          w ≠ y ∧ w ∉ B ∧ PairConnector G j z w T := by
        rcases Nat.even_or_odd (k + 1) with he | ho
        · obtain ⟨w, hw, hwy, hwB⟩ :=
            freshPivot (y := y) (by omega : B.card + 1 < Y.card)
          exact ⟨w, fun h => (Nat.not_odd_iff_even.mpr he h).elim, fun _ => hw,
            hwy, hwB, hpool z (hzOdd he.add_one) w hw⟩
        · obtain ⟨w, hw, hwy, hwB⟩ :=
            freshPivot (y := y) (by omega : B.card + 1 < X.card)
          exact ⟨w, fun _ => hw, fun h => (Nat.not_even_iff_odd.mpr ho h).elim,
            hwy, hwB, (hpool w hw z (hzEven ho.add_one)).symm⟩
      obtain ⟨w, ho, he, hwy, hwB, hzw⟩ := nextPivot
      have hcap : B.card + (k + 1) * j < T := by simpa using hT
      have hj := hzw.pos (by omega)
      have hi := Finset.card_insert_le z B
      have hrec : (insert z B).card + k * j < T := by rw [Nat.succ_mul] at hcap; omega
      -- Reserve `z` while building the suffix, then block the completed suffix in `prependLink`.
      have hs : HasRoute G ((k + 1) * j) w y (insert z B) :=
        ih hwy (by omega) (by omega) (by simpa using hrec) ho he
      rw [Nat.succ_mul, Nat.add_comm]
      exact prependLink hzw hwB hzy hs hcap

/-- Specialization when the terminal is itself in the second pool. -/
theorem routeChain_of_mem {c : ℕ} {X Y : Finset V} (hpool : Connector G j X Y T) (hy : y ∈ Y)
    (hc : 0 < c) (hX : B.card + c ≤ X.card) (hY : B.card + c ≤ Y.card)
    (hT : B.card + (c - 1) * j < T) (hzOdd : Odd c → z ∈ X) (hzEven : Even c → z ∈ Y)
    (hzy : z ≠ y) : HasRoute G (c * j) z y B :=
  routeChain hpool (fun x hx _ => hpool x hx y hy) hc hX hY hT hzOdd hzEven hzy

end Erdos571.Fan
