import Submission.FanChain
import Submission.FanBush

/-! # Joining an alternating connector chain to a bush arm -/

namespace Erdos571.Fan

variable {V : Type*} {G : SimpleGraph V}

/-- List a positive-length fresh arm backwards. The leaf and interior avoid `A`;
the root `b`, now the final vertex, need not avoid it. -/
private theorem reverseFreshArm [Fintype V] {T k : ℕ} {Y A : Finset V} {b : V}
    (hb : Bush G T Y (k + 1) b) (hA : A.card + (k + 1) < T) :
    ∃ y ∈ Y, ∃ q : List V, q.length = k ∧ ((y :: q) ++ [b]).Nodup ∧
      ((y :: q) ++ [b]).IsChain G.Adj ∧ ∀ w ∈ y :: q, w ∉ A := by
  obtain ⟨p, h0, hadj, hy, hi, ha⟩ := fresh_arm hb hA
  let y := p (Fin.last (k + 1))
  let tail := List.ofFn fun i : Fin (k + 1) => p i.succ
  let q := List.ofFn fun i : Fin k => p i.castSucc.succ
  have hs : tail = q ++ [y] := List.ofFn_succ_last (f := fun i : Fin (k + 1) => p i.succ)
  have ht : tail.reverse = y :: q.reverse := by simp [hs]
  have hr : (List.ofFn p).reverse = (y :: q.reverse) ++ [b] := by
    rw [List.ofFn_succ, List.reverse_cons, h0, ht]
  refine ⟨y, hy, q.reverse, by simp [q], hr ▸ List.nodup_reverse.mpr (List.nodup_ofFn.mpr hi), ?_, ?_⟩
  · rw [← hr, List.isChain_reverse]
    exact List.isChain_ofFn.mpr fun i h => G.adj_symm (hadj ⟨i, by omega⟩)
  · intro w hw
    rw [← ht, List.mem_reverse, List.mem_ofFn] at hw
    obtain ⟨i, rfl⟩ := hw
    exact ha i

/-- Append an arm at the leaf `y`, listing the leaf just once. Its full label set
blocks the chain's interior; `hz` keeps the chain's start off the arm as well. -/
private theorem appendArm [DecidableEq V] {n : ℕ} {z y b : V} {B : Finset V} {q : List V}
    (hd : ((y :: q) ++ [b]).Nodup) (hw : ((y :: q) ++ [b]).IsChain G.Adj)
    (hz : z ∉ (y :: q) ++ [b]) (hB : ∀ w ∈ y :: q, w ∉ B)
    (hr : HasRoute G n z y (B ∪ ((y :: q) ++ [b]).toFinset)) :
    HasRoute G (n + (q.length + 1)) z b B := by
  obtain ⟨l, hnd, hch, hlen, hend, hf⟩ := hr
  obtain ⟨p, rfl⟩ := List.getLast?_eq_some_iff.mp hend
  rw [List.dropLast_concat] at hf
  have hpre : (z :: p).Nodup := (show ((z :: p) ++ [y]).Nodup from hnd).of_append_left
  have hdis : List.Disjoint (z :: p) ((y :: q) ++ [b]) := by
    intro w hwp hwq
    rcases List.mem_cons.mp hwp with rfl | hi
    · exact hz hwq
    · exact hf w hi (Finset.mem_union_right _ (List.mem_toFinset.mpr hwq))
  have hjoin : z :: ((p ++ (y :: q)) ++ [b]) = (z :: p) ++ ((y :: q) ++ [b]) := by
    simp [List.append_assoc]
  refine ⟨(p ++ (y :: q)) ++ [b], ?_, ?_, ?_, List.getLast?_concat, ?_⟩
  · rw [hjoin]
    exact hpre.append hd hdis
  · rw [hjoin]
    exact (List.isChain_split (c := y) (l₁ := z :: p) (l₂ := q ++ [b])).mpr ⟨hch, hw⟩
  · simp only [List.length_append, List.length_cons] at hlen ⊢
    omega
  · intro w hm
    rw [List.dropLast_concat, List.mem_append] at hm
    exact hm.elim (fun h hwB => hf w h (Finset.mem_union_left _ hwB)) (hB w)

/-- Route `c` connector links from `z` and then follow a reversed `r`-edge bush arm
into `b`. Only the interior of the resulting spoke has to avoid `B`. -/
theorem spoke {V : Type*} [Fintype V] {G : SimpleGraph V} {j c r T : ℕ}
    {X Y B : Finset V} {z b : V} (hc : 0 < c) (hz : z ≠ b)
    (hO : Odd c → z ∈ X) (hE : Even c → z ∈ Y) (hp : Connector G j X Y T)
    (hb : Bush G T Y r b) (hX : B.card + r + c + 4 ≤ X.card)
    (hY : B.card + r + c + 4 ≤ Y.card) (hT : B.card + r + c*j + 4 ≤ T) :
    HasRoute G (c*j+r) z b B := by
  classical
  have hmul : (c - 1) * j ≤ c * j := Nat.mul_le_mul_right j (Nat.sub_le _ _)
  cases r with
  | zero =>
    exact routeChain_of_mem hp (bush_zero.mp hb) hc (by omega) (by omega) (by omega) hO hE hz
  | succ k =>
    let A := insert z (insert b B)
    have hA : A.card ≤ B.card + 2 := calc
      _ ≤ (insert b B).card + 1 := Finset.card_insert_le ..
      _ ≤ _ := Nat.add_le_add_right (Finset.card_insert_le b B) 1
    obtain ⟨y, hy, q, hq, hd, hw, hf⟩ := reverseFreshArm hb (A := A) (by omega)
    let arm := (y :: q) ++ [b]
    let S := B ∪ arm.toFinset
    have hS : S.card ≤ B.card + (k + 1) + 1 := calc
      _ ≤ B.card + arm.toFinset.card := Finset.card_union_le ..
      _ ≤ B.card + arm.length := Nat.add_le_add_left (List.toFinset_card_le _) _
      _ = _ := by simp [arm, hq, Nat.add_assoc]
    have hzq : z ∉ y :: q := fun h => hf z h (Finset.mem_insert_self ..)
    have hzy : z ≠ y := fun h => hzq (List.mem_cons.mpr (.inl h))
    have hzarm : z ∉ arm := fun h => (List.mem_append.mp h).elim hzq (fun e => hz (by simpa using e))
    have hfree (w : V) (hm : w ∈ y :: q) : w ∉ B := fun h =>
      hf w hm (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have hchain : HasRoute G (c * j) z y S :=
      routeChain_of_mem hp hy hc (by omega) (by omega) (by omega) hO hE hzy
    simpa only [hq] using appendArm hd hw hzarm hfree hchain

end Erdos571.Fan
