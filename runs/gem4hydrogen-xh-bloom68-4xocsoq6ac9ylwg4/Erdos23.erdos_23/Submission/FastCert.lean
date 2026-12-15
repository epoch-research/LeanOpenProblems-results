import Submission.FlagSound

/-!
# Fast Kernel Evaluators and Combinatorial Equivalence Bridges

This file provides high-speed `Bool`-dispatch `BTree` evaluators (`btStep`, `btVal`, `btGet4`,
`FVert`, `extStepAux`), `≃g`-invariant `Finset.sum`-based vertex signatures (`simpleSumSig`,
`sortedDegs`), subset & disjoint-pair enumerators (`chooseL`, `chooseDisjPairs`), degree-guided
root witness search (`findRootWitness`), and exact bridges connecting integer-scaled fast
certificate sums to the universal evaluators and soundness theorems in `FlagSound.lean`.
-/

namespace Erdos23

open SimpleGraph Finset

section FastBitTree

@[inline] def btStep {α : Type*} (b : Bool) : BTree α → BTree α
  | .leaf x => .leaf x
  | .node l r => if b then r else l

@[inline] def btVal {α : Type*} : BTree α → α
  | .leaf x => x
  | .node l _ => btVal l

@[inline] def btGet4 {α : Type*} (t : BTree α) (b0 b1 b2 b3 : Bool) : α :=
  btVal (btStep b3 (btStep b2 (btStep b1 (btStep b0 t))))

def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

@[simp] lemma bitsToNat_nil : bitsToNat [] = 0 := rfl

@[simp] lemma bitsToNat_cons (b : Bool) (bs : List Bool) :
    bitsToNat (b :: bs) = (if b then 1 else 0) + 2 * bitsToNat bs := rfl

lemma bitsToNat_append (bs1 bs2 : List Bool) :
    bitsToNat (bs1 ++ bs2) = bitsToNat bs1 + 2 ^ bs1.length * bitsToNat bs2 := by
  induction bs1 with
  | nil => simp
  | cons b bs1 ih =>
    simp only [List.cons_append, List.length_cons, bitsToNat_cons, ih, pow_succ']
    ring

lemma btVal_eq_get0 {α : Type*} (t : BTree α) : btVal t = t.get 0 := by
  induction t with
  | leaf x => rfl
  | node l r ihl _ => simp [btVal, BTree.get, ihl]

lemma btStep_get {α : Type*} (b : Bool) (t : BTree α) (n : ℕ) :
    (btStep b t).get n = t.get ((if b then 1 else 0) + 2 * n) := by
  cases t with
  | leaf x => simp [btStep, BTree.get]
  | node l r =>
    cases b <;> simp only [btStep, BTree.get, Bool.false_eq_true, ↓reduceIte, zero_add]
    · simp [show (2 * n) % 2 = 0 by omega, show (2 * n) / 2 = n by omega]
    · simp [show (1 + 2 * n) % 2 = 1 by omega, show (1 + 2 * n) / 2 = n by omega]

lemma btGet4_eq_get {α : Type*} (t : BTree α) (b0 b1 b2 b3 : Bool) :
    btGet4 t b0 b1 b2 b3 = t.get (bitsToNat [b0, b1, b2, b3]) := by
  unfold btGet4
  rw [btVal_eq_get0, btStep_get, btStep_get, btStep_get, btStep_get]
  simp [bitsToNat, Nat.mul_add]

lemma bits4_eq_val {i : ℕ} (hi : i < 16) :
    bitsToNat [(i % 2 == 1), ((i / 2) % 2 == 1), ((i / 4) % 2 == 1), ((i / 8) % 2 == 1)] = i := by
  interval_cases i <;> decide

structure FVert (N : ℕ) where
  idx : Fin N
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  row : BTree Bool

@[inline] def fvAdj {N : ℕ} (u v : FVert N) : Bool :=
  btGet4 u.row v.b0 v.b1 v.b2 v.b3

def mkFVert {N : ℕ} (G_adj : BTree (BTree Bool)) (i : Fin N) : FVert N :=
  ⟨i, (i.val % 2 == 1), ((i.val / 2) % 2 == 1), ((i.val / 4) % 2 == 1), ((i.val / 8) % 2 == 1),
    G_adj.get i.val⟩

def fverts (N : ℕ) (G_adj : BTree (BTree Bool)) : List (FVert N) :=
  (List.finRange N).map (mkFVert G_adj)

def matValid (N c : ℕ) (G_adj : BTree (BTree Bool)) : Bool :=
  (List.finRange N).all fun i =>
    (List.finRange N).all fun j =>
      (G_adj.get i.val).get j.val == codeAdj c i.val j.val

lemma fverts_length (N : ℕ) (G_adj : BTree (BTree Bool)) :
    (fverts N G_adj).length = N := by
  simp [fverts]

lemma fvAdj_eq_codeAdj {N c : ℕ} (hN : N ≤ 16) {G_adj : BTree (BTree Bool)}
    (hvalid : matValid N c G_adj = true) (u v : FVert N)
    (hu : u ∈ fverts N G_adj) (hv : v ∈ fverts N G_adj) :
    fvAdj u v = codeAdj c u.idx.val v.idx.val := by
  simp only [fverts, List.mem_map, List.mem_finRange, true_and] at hu hv
  rcases hu with ⟨i, rfl⟩
  rcases hv with ⟨j, rfl⟩
  simp only [fvAdj, mkFVert, btGet4_eq_get]
  have hj : j.val < 16 := lt_of_lt_of_le j.isLt hN
  rw [bits4_eq_val hj]
  unfold matValid at hvalid
  simp only [List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies] at hvalid
  exact hvalid i j

def foldStep {α β : Type*} (f : α → Bool) : List α → BTree β → BTree β
  | [], t => t
  | x :: xs, t => foldStep f xs (btStep (f x) t)

lemma foldStep_get {α β : Type*} (f : α → Bool) (xs : List α) (t : BTree β) (n : ℕ) :
    (foldStep f xs t).get n = t.get (bitsToNat (xs.map f) + 2 ^ xs.length * n) := by
  induction xs generalizing t with
  | nil => simp [foldStep, bitsToNat]
  | cons x xs ih =>
    simp only [foldStep, List.map_cons, List.length_cons, bitsToNat_cons]
    rw [ih, btStep_get, pow_succ']
    congr 1
    ring

def extStepAux {N : ℕ} (Φ₀ prev : List (FVert N)) : List (FVert N) → BTree ℕ → BTree ℕ
  | [], t => t
  | a :: rest, t =>
    let t1 := foldStep (fun u => fvAdj u a) Φ₀ t
    let t2 := foldStep (fun u => fvAdj u a) prev t1
    extStepAux Φ₀ (prev ++ [a]) rest t2

def extBitsAux {N : ℕ} (Φ₀ prev : List (FVert N)) : List (FVert N) → List Bool
  | [] => []
  | a :: rest =>
    Φ₀.map (fun u => fvAdj u a) ++ prev.map (fun u => fvAdj u a) ++ extBitsAux Φ₀ (prev ++ [a]) rest

lemma extStepAux_get {N : ℕ} (Φ₀ prev A : List (FVert N)) (t : BTree ℕ) (n : ℕ) :
    (extStepAux Φ₀ prev A t).get n =
      t.get (bitsToNat (extBitsAux Φ₀ prev A) + 2 ^ (extBitsAux Φ₀ prev A).length * n) := by
  induction A generalizing prev t with
  | nil => simp [extStepAux, extBitsAux, bitsToNat]
  | cons a rest ih =>
    simp only [extStepAux, extBitsAux, List.append_assoc, List.length_append, List.length_map]
    rw [ih, foldStep_get, foldStep_get, bitsToNat_append, bitsToNat_append,
      List.length_map, List.length_map]
    congr 1
    rw [pow_add, pow_add]
    ring

lemma extStepAux_val {N : ℕ} (Φ₀ prev A : List (FVert N)) (t : BTree ℕ) :
    btVal (extStepAux Φ₀ prev A t) = t.get (bitsToNat (extBitsAux Φ₀ prev A)) := by
  rw [btVal_eq_get0, extStepAux_get]
  simp

private lemma bitsToNat_map_lt {α : Type*} (f : α → Bool) (xs : List α) :
    bitsToNat (xs.map f) < 2 ^ xs.length := by
  induction xs with
  | nil => simp [bitsToNat]
  | cons x xs ih =>
    simp only [List.map_cons, bitsToNat_cons, List.length_cons, pow_succ']
    split_ifs <;> omega

private lemma tri_div2_step (n : ℕ) : n * (n - 1) / 2 + n = (n + 1) * n / 2 := by
  have he : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact dvd_mul_of_dvd_left ⟨m, by ring⟩ _
    · exact dvd_mul_of_dvd_right ⟨m, by omega⟩ _
  have he2 : 2 ∣ (n + 1) * n := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact dvd_mul_of_dvd_right ⟨m, by ring⟩ _
    · exact dvd_mul_of_dvd_left ⟨m + 1, by omega⟩ _
  have h1 : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' he
  have h2 : 2 * ((n + 1) * n / 2) = (n + 1) * n := Nat.mul_div_cancel' he2
  cases n with
  | zero => simp
  | succ k =>
    have hmul : (k + 1) * k + 2 * (k + 1) = (k + 1 + 1) * (k + 1) := by ring
    change 2 * ((k + 1) * k / 2) = (k + 1) * k at h1
    change 2 * ((k + 1 + 1) * (k + 1) / 2) = (k + 1 + 1) * (k + 1) at h2
    change (k + 1) * k / 2 + (k + 1) = (k + 1 + 1) * (k + 1) / 2
    omega

def codeOfVertListAux {N : ℕ} (adj : FVert N → FVert N → Bool) :
    List (FVert N) → List (FVert N) → ℕ
  | _, [] => 0
  | prev, a :: rest =>
    2 ^ (prev.length * (prev.length - 1) / 2) * bitsToNat (prev.map (fun u => adj u a)) +
      codeOfVertListAux adj (prev ++ [a]) rest

lemma codeOfVertListAux_append {N : ℕ} (adj : FVert N → FVert N → Bool)
    (prev A B : List (FVert N)) :
    codeOfVertListAux adj prev (A ++ B) =
      codeOfVertListAux adj prev A + codeOfVertListAux adj (prev ++ A) B := by
  induction A generalizing prev with
  | nil => simp [codeOfVertListAux]
  | cons a rest ih =>
    simp only [List.cons_append, codeOfVertListAux]
    rw [ih]
    simp [List.append_assoc, Nat.add_assoc]

lemma codeOfVertListAux_eq {N : ℕ} (Φ₀ prev A : List (FVert N)) :
    codeOfVertListAux fvAdj (Φ₀ ++ prev) A =
      2 ^ ((Φ₀.length + prev.length) * (Φ₀.length + prev.length - 1) / 2) *
        bitsToNat (extBitsAux Φ₀ prev A) := by
  induction A generalizing prev with
  | nil => simp [codeOfVertListAux, extBitsAux]
  | cons a rest ih =>
    simp only [codeOfVertListAux, extBitsAux, List.append_assoc, List.length_append, List.map_append,
      bitsToNat_append, List.length_map]
    have hih := ih (prev ++ [a])
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hih
    have hlen : Φ₀.length + (prev.length + 1) = (Φ₀.length + prev.length) + 1 := by omega
    rw [hlen] at hih
    simp only [Nat.add_sub_cancel] at hih
    rw [hih, ← tri_div2_step (Φ₀.length + prev.length), pow_add, mul_add]
    congr 1
    ring

lemma bitsToNat_lt (bs : List Bool) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    simp only [bitsToNat_cons, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

lemma extBitsAux_length_nil {N : ℕ} (Φ₀ : List (FVert N)) :
    (extBitsAux ([] : List (FVert N)) [] Φ₀).length = Φ₀.length * (Φ₀.length - 1) / 2 := by
  have hgen : ∀ prev A : List (FVert N),
      (extBitsAux ([] : List (FVert N)) prev A).length + prev.length * (prev.length - 1) / 2 =
        (prev.length + A.length) * (prev.length + A.length - 1) / 2 := by
    intro prev A
    induction A generalizing prev with
    | nil => simp [extBitsAux]
    | cons a rest ih =>
      simp only [extBitsAux, List.map_nil, List.nil_append, List.length_append, List.length_map,
        List.length_cons]
      have hih := ih (prev ++ [a])
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hih
      have htri := tri_div2_step prev.length
      have heq1 : prev.length + 1 + rest.length = prev.length + (rest.length + 1) := by omega
      rw [heq1] at hih
      have htri2 : (prev.length + 1) * prev.length / 2 =
          (prev.length + 1) * (prev.length + 1 - 1) / 2 := by simp
      omega
  have := hgen [] Φ₀
  simpa using this

lemma codeOfVertListAux_base_lt {N : ℕ} (Φ₀ : List (FVert N)) :
    codeOfVertListAux fvAdj [] Φ₀ < 2 ^ (Φ₀.length * (Φ₀.length - 1) / 2) := by
  have heq := codeOfVertListAux_eq ([] : List (FVert N)) [] Φ₀
  simp only [List.nil_append, List.length_nil, zero_add, zero_mul, Nat.zero_div, pow_zero, one_mul] at heq
  rw [heq, ← extBitsAux_length_nil Φ₀]
  exact bitsToNat_lt _

lemma bitsToNat_map_eq_sum {α : Type*} (f : α → Bool) (xs : List α) :
    bitsToNat (xs.map f) = ∑ i : Fin xs.length, if f xs[i.1] = true then 2 ^ i.1 else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, bitsToNat_cons, ih, Fin.sum_univ_succ, List.length_cons,
      List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, pow_zero, Fin.val_succ,
      pow_succ', ← Finset.mul_sum]
    by_cases hx : f x = true
    · simp only [hx, ↓reduceIte]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    · have hf : f x = false := Bool.eq_false_iff.mpr hx
      simp only [hf, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

lemma codeOfVertListAux_snoc {N : ℕ} (adj : FVert N → FVert N → Bool) (L : List (FVert N)) (v : FVert N) :
    codeOfVertListAux adj [] (L ++ [v]) =
      codeOfVertListAux adj [] L +
        2 ^ (L.length * (L.length - 1) / 2) * bitsToNat (L.map (fun u => adj u v)) := by
  rw [codeOfVertListAux_append]
  simp [codeOfVertListAux]

lemma codeOfVertList_eq_codeOfEmb {N m : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ψ : Fin m ↪ Fin N) (L : List (FVert N)) (hL_len : L.length = m)
    (hL_idx : ∀ i : Fin m, (L[i.1]'(by omega)).idx = ψ i)
    (hL_adj : ∀ u ∈ L, ∀ v ∈ L, fvAdj u v = decide (G.Adj u.idx v.idx)) :
    codeOfVertListAux fvAdj [] L = codeOfEmb G ψ := by
  induction m generalizing L with
  | zero =>
    have hL0 : L = [] := List.length_eq_zero_iff.mp hL_len
    subst hL0
    simp [codeOfVertListAux, codeOfEmb, graphToCode]
  | succ m ih =>
    have hne : L ≠ [] := by intro h; subst h; simp at hL_len
    let L₀ := L.dropLast
    let v := L.getLast hne
    have hL_eq : L = L₀ ++ [v] := (List.dropLast_append_getLast hne).symm
    have hL0_len : L₀.length = m := by
      have : L.length = L₀.length + 1 := by rw [hL_eq]; simp
      omega
    have hv_idx : v.idx = ψ (Fin.last m) := by
      have hv_get : L[m]'(by omega) = v := by
        dsimp [v]; rw [List.getLast_eq_getElem]; congr 1; omega
      rw [← hv_get]; exact hL_idx (Fin.last m)
    have hL0_idx : ∀ i : Fin m, (L₀[i.1]'(by omega)).idx = ψ i.castSucc := by
      intro i
      have hget : L₀[i.1]'(by omega) = L[i.1]'(by omega) := by
        dsimp [L₀]; rw [List.getElem_dropLast]
      rw [hget]; exact hL_idx i.castSucc
    have hL0_adj : ∀ x ∈ L₀, ∀ y ∈ L₀, fvAdj x y = decide (G.Adj x.idx y.idx) :=
      fun x hx y hy => hL_adj x (by rw [hL_eq]; simp [hx]) y (by rw [hL_eq]; simp [hy])
    have ih0 := ih (embTake m (m + 1) (by omega) ψ) L₀ hL0_len hL0_idx hL0_adj
    rw [hL_eq, codeOfVertListAux_snoc, ih0, hL0_len]
    have hv_mem : v ∈ L := by rw [hL_eq]; simp
    have hmap : L₀.map (fun u => fvAdj u v) = L₀.map (fun u => decide (G.Adj u.idx v.idx)) := by
      refine List.map_congr_left fun u hu => ?_
      exact hL_adj u (by rw [hL_eq]; simp [hu]) v hv_mem
    rw [hmap, bitsToNat_map_eq_sum]
    have hlast_sum :
        2 ^ (m * (m - 1) / 2) *
          (∑ i : Fin L₀.length, if decide (G.Adj (L₀[i.1]).idx v.idx) = true then 2 ^ i.1 else 0) =
          ∑ i : Fin (m + 1), if i.1 < m ∧ G.Adj (ψ i) (ψ (Fin.last m)) then 2 ^ pairBit i.1 m else 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.coe_castSucc, Fin.isLt, true_and, Fin.val_last, lt_self_iff_false, false_and,
        ↓reduceIte, add_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_equiv (finCongr hL0_len) (fun _ => by simp) fun i _ => ?_
      have hcs : (finCongr hL0_len i).castSucc = ⟨i.1, by omega⟩ := Fin.ext rfl
      simp only [hcs, decide_eq_true_eq]
      have hidx_eq : (L₀[i.1]'i.isLt).idx = ψ ⟨i.1, by omega⟩ :=
        hL0_idx ⟨i.1, by omega⟩
      have hadj_iff : G.Adj (L₀[i.1]'i.isLt).idx v.idx ↔ G.Adj (ψ ⟨i.1, by omega⟩) (ψ (Fin.last m)) :=
        by rw [hidx_eq, hv_idx]
      have him : i.1 < m := by omega
      by_cases hadj : G.Adj (ψ ⟨i.1, by omega⟩) (ψ (Fin.last m))
      · have h1 : G.Adj (L₀[i.1]'i.isLt).idx v.idx := hadj_iff.mpr hadj
        simp only [h1, ↓reduceIte, hadj, true_and]
        rw [← pow_add]
        rfl
      · have h1 : ¬ G.Adj (L₀[i.1]'i.isLt).idx v.idx := fun h => hadj (hadj_iff.mp h)
        simp [h1, hadj]
    have hsplit_code : codeOfEmb G ψ =
        codeOfEmb G (embTake m (m + 1) (by omega) ψ) +
          ∑ i : Fin (m + 1), if i.1 < m ∧ G.Adj (ψ i) (ψ (Fin.last m)) then 2 ^ pairBit i.1 m else 0 := by
      unfold codeOfEmb graphToCode
      rw [Fin.sum_univ_castSucc]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.sum_univ_castSucc]
      have hnot : ¬ (Fin.last m).val < j.castSucc.val := by
        simp only [Fin.val_last, Fin.val_castSucc]; omega
      simp only [SimpleGraph.comap_adj, hnot, false_and, ↓reduceIte, add_zero]
      rfl
    rw [hsplit_code, hlast_sum]

private lemma joinEmb_lt {k d : ℕ} {V : Type*} [DecidableEq V] (Φ : Fin k ↪ V)
    (η : Fin d ↪ {x : V // x ∉ Finset.univ.image Φ}) (i : Fin (k + d)) (hi : i.1 < k) :
    joinEmb Φ η i = Φ ⟨i.1, hi⟩ := by
  change (if hi' : i.1 < k then Φ ⟨i.1, hi'⟩ else _) = Φ ⟨i.1, hi⟩
  simp [hi]

private lemma joinEmb_ge {k d : ℕ} {V : Type*} [DecidableEq V] (Φ : Fin k ↪ V)
    (η : Fin d ↪ {x : V // x ∉ Finset.univ.image Φ}) (i : Fin (k + d)) (hi : ¬ i.1 < k) :
    joinEmb Φ η i = (η ⟨i.1 - k, by have := i.isLt; omega⟩).1 := by
  change (if hi' : i.1 < k then _ else (η ⟨i.1 - k, _⟩).1) = _
  simp [hi]

lemma extStepAux_eq_codeOfEmb_div {N k r : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (Φ : Fin k ↪ Fin N) (η : Fin r ↪ {x : Fin N // x ∉ Finset.univ.image Φ})
    (Φ₀ A : List (FVert N)) (hΦ_len : Φ₀.length = k) (hA_len : A.length = r)
    (hΦ_idx : ∀ i : Fin k, (Φ₀[i.1]'(by omega)).idx = Φ i)
    (hA_idx : ∀ j : Fin r, (A[j.1]'(by omega)).idx = (η j).1)
    (h_adj : ∀ u ∈ Φ₀ ++ A, ∀ v ∈ Φ₀ ++ A, fvAdj u v = decide (G.Adj u.idx v.idx))
    (T : BTree ℕ) :
    btVal (extStepAux Φ₀ [] A T) =
      T.get (codeOfEmb G (joinEmb Φ η) / 2 ^ (k * (k - 1) / 2)) := by
  rw [extStepAux_val]
  congr 1
  have hL_idx : ∀ i : Fin (k + r), ((Φ₀ ++ A)[i.1]'(by simp; omega)).idx = joinEmb Φ η i := by
    intro i
    by_cases hi : i.1 < k
    · rw [joinEmb_lt Φ η i hi, List.getElem_append_left (by omega)]
      exact hΦ_idx ⟨i.1, hi⟩
    · have hj : i.1 - k < r := by omega
      rw [joinEmb_ge Φ η i hi, List.getElem_append_right (by omega)]
      simpa [hΦ_len] using hA_idx ⟨i.1 - k, hj⟩
  have hcode := codeOfVertList_eq_codeOfEmb G (joinEmb Φ η) (Φ₀ ++ A) (by simp [hΦ_len, hA_len]) hL_idx h_adj
  rw [← hcode, codeOfVertListAux_append, List.nil_append]
  have heq := codeOfVertListAux_eq Φ₀ [] A
  simp only [List.append_nil, List.length_nil, add_zero, hΦ_len] at heq
  rw [heq]
  have hlt := codeOfVertListAux_base_lt Φ₀
  rw [hΦ_len] at hlt
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, zero_add]

end FastBitTree

section SumSigAndRoot

def leSig (a b : ℕ × ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 ≤ b.2.2)))

instance : DecidableRel leSig := fun a b =>
  inferInstanceAs (Decidable (a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 ≤ b.2.2)))))

lemma leSig_total : Std.Total leSig where
  total a b := by
    unfold leSig
    rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases lt_trichotomy a.2.1 b.2.1 with h2 | h2 | h2
      · exact Or.inl (Or.inr ⟨h1, Or.inl h2⟩)
      · rcases le_total a.2.2 b.2.2 with h3 | h3
        · exact Or.inl (Or.inr ⟨h1, Or.inr ⟨h2, h3⟩⟩)
        · exact Or.inr (Or.inr ⟨h1.symm, Or.inr ⟨h2.symm, h3⟩⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, Or.inl h2⟩)
    · exact Or.inr (Or.inl h1)

lemma leSig_trans : IsTrans (ℕ × ℕ × ℕ) leSig where
  trans a b c hab hbc := by
    unfold leSig at hab hbc ⊢
    rcases hab with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩ <;> rcases hbc with g1 | ⟨f1, g2 | ⟨f2, g3⟩⟩
    all_goals omega

lemma leSig_antisymm (a b : ℕ × ℕ × ℕ) (h1 : leSig a b) (h2 : leSig b a) : a = b := by
  unfold leSig at h1 h2
  ext <;> omega

lemma insertionSort_eq_of_perm {α : Type*} (r : α → α → Prop) [DecidableRel r]
    [Std.Total r] [IsTrans α r] (hanti : ∀ a b, r a b → r b a → a = b)
    {l₁ l₂ : List α} (hp : l₁.Perm l₂) :
    List.insertionSort r l₁ = List.insertionSort r l₂ :=
  List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => hanti a b h1 h2)
    (List.pairwise_insertionSort r l₁) (List.pairwise_insertionSort r l₂)
    ((List.perm_insertionSort r l₁).trans (hp.trans (List.perm_insertionSort r l₂).symm))

def degOf {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : ℕ :=
  ∑ v : V, if G.Adj u v then 1 else 0

lemma degOf_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (u : V₁) : degOf G₂ (e u) = degOf G₁ u := by
  unfold degOf
  exact (Fintype.sum_equiv e.toEquiv (fun v => if G₁.Adj u v then 1 else 0)
    (fun v => if G₂.Adj (e u) v then 1 else 0) fun v => by simp [e.map_rel_iff]).symm

private lemma perm_finRange_map_equiv {k : ℕ} (e : Fin k ≃ Fin k) :
    ((List.finRange k).map e).Perm (List.finRange k) := by
  refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange k).map e.injective)
    (List.nodup_finRange k)).2 fun x => ?_
  simp only [List.mem_map, List.mem_finRange, true_and]
  exact ⟨fun _ => trivial, fun _ => ⟨e.symm x, e.apply_symm_apply x⟩⟩

def sortedDegs (k : ℕ) (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] : List ℕ :=
  List.insertionSort (· ≤ ·) ((List.finRange k).map (degOf G))

lemma sortedDegs_iso {k : ℕ} (G₁ G₂ : SimpleGraph (Fin k)) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) : sortedDegs k G₁ = sortedDegs k G₂ := by
  unfold sortedDegs
  refine insertionSort_eq_of_perm (· ≤ ·) (fun a b h1 h2 => le_antisymm h1 h2) ?_
  have h1 : (List.finRange k).map (degOf G₁) = (List.finRange k).map (degOf G₂ ∘ e) :=
    List.map_congr_left fun u _ => (degOf_iso G₁ G₂ e u).symm
  rw [h1, ← List.map_map]
  exact List.Perm.map _ (perm_finRange_map_equiv e.toEquiv)

def vertSig {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    ℕ × ℕ × ℕ :=
  (degOf G u,
   ∑ v : V, if G.Adj u v then 10 ^ degOf G v else 0,
   ∑ w : V, if w ≠ u ∧ ¬ G.Adj u w then (∑ z : V, if G.Adj u z ∧ G.Adj w z then 1 else 0) ^ 3 else 0)

lemma vertSig_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (u : V₁) : vertSig G₂ (e u) = vertSig G₁ u := by
  unfold vertSig
  refine Prod.ext (degOf_iso G₁ G₂ e u) (Prod.ext ?_ ?_)
  · exact (Fintype.sum_equiv e.toEquiv (fun v => if G₁.Adj u v then 10 ^ degOf G₁ v else 0)
      (fun v => if G₂.Adj (e u) v then 10 ^ degOf G₂ v else 0) fun v => by
        simp [e.map_rel_iff, degOf_iso G₁ G₂ e v]).symm
  · refine (Fintype.sum_equiv e.toEquiv
      (fun w => if w ≠ u ∧ ¬ G₁.Adj u w then (∑ z : V₁, if G₁.Adj u z ∧ G₁.Adj w z then 1 else 0) ^ 3 else 0)
      (fun w => if w ≠ e u ∧ ¬ G₂.Adj (e u) w then (∑ z : V₂, if G₂.Adj (e u) z ∧ G₂.Adj w z then 1 else 0) ^ 3 else 0)
      fun w => ?_).symm
    have hcommon : (∑ z : V₁, if G₁.Adj u z ∧ G₁.Adj w z then 1 else 0) =
        ∑ z : V₂, if G₂.Adj (e u) z ∧ G₂.Adj (e w) z then 1 else 0 :=
      Fintype.sum_equiv e.toEquiv _ _ fun z => by simp [e.map_rel_iff]
    simp only [RelIso.coe_fn_toEquiv, e.map_rel_iff, ne_eq, e.injective.eq_iff]
    rw [hcommon]

def simpleSumSig (m : ℕ) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] : List (ℕ × ℕ × ℕ) :=
  List.insertionSort leSig ((List.finRange m).map (vertSig G))

lemma simpleSumSig_iso {m : ℕ} (G₁ G₂ : SimpleGraph (Fin m)) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) : simpleSumSig m G₁ = simpleSumSig m G₂ := by
  letI := leSig_total
  letI := leSig_trans
  unfold simpleSumSig
  refine insertionSort_eq_of_perm leSig leSig_antisymm ?_
  have h1 : (List.finRange m).map (vertSig G₁) = (List.finRange m).map (vertSig G₂ ∘ e) :=
    List.map_congr_left fun u _ => (vertSig_iso G₁ G₂ e u).symm
  rw [h1, ← List.map_map]
  exact List.Perm.map _ (perm_finRange_map_equiv e.toEquiv)

def edgeCountGraph {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] : ℕ :=
  ∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 ∧ G.Adj i j then 1 else 0

lemma edgeCountGraph_iso {k : ℕ} (G₁ G₂ : SimpleGraph (Fin k)) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) : edgeCountGraph G₁ = edgeCountGraph G₂ := by
  have hdouble : ∀ (G : SimpleGraph (Fin k)) [DecidableRel G.Adj],
      2 * edgeCountGraph G = ∑ i : Fin k, degOf G i := by
    intro G _
    unfold edgeCountGraph degOf
    have hsplit : (∑ i : Fin k, ∑ j : Fin k, if G.Adj i j then 1 else 0) =
        (∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 ∧ G.Adj i j then 1 else 0) +
        (∑ i : Fin k, ∑ j : Fin k, if j.1 < i.1 ∧ G.Adj i j then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i.1 < j.1
      · have hji : ¬ j.1 < i.1 := by omega
        by_cases hadj : G.Adj i j <;> simp [hij, hji, hadj]
      · by_cases hji : j.1 < i.1
        · by_cases hadj : G.Adj i j <;> simp [hij, hji, hadj]
        · have heq : i = j := Fin.ext (by omega)
          subst heq
          simp [G.loopless.irrefl]
    have hswap : (∑ i : Fin k, ∑ j : Fin k, if j.1 < i.1 ∧ G.Adj i j then 1 else 0) =
        ∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 ∧ G.Adj i j then 1 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hadj : G.Adj j i
      · have hadj' : G.Adj i j := G.adj_symm hadj
        simp [hadj, hadj']
      · have hadj' : ¬ G.Adj i j := fun h => hadj (G.adj_symm h)
        simp [hadj, hadj']
    omega
  have h1 := hdouble G₁
  have h2 := hdouble G₂
  have hsum_deg : ∑ i : Fin k, degOf G₁ i = ∑ i : Fin k, degOf G₂ i :=
    Fintype.sum_equiv e.toEquiv _ (fun i => degOf G₂ i) fun i => (degOf_iso G₁ G₂ e i).symm
  omega

-- Fast list-based `FVert` equivalents of `degOf`, `sortedDegs`, `simpleSumSig`, `edgeCountGraph`
def fvDeg {N : ℕ} (R : List (FVert N)) (u : FVert N) : ℕ :=
  R.foldl (fun acc v => if fvAdj u v then acc + 1 else acc) 0

def fvSortedDegs {N : ℕ} (R : List (FVert N)) : List ℕ :=
  List.insertionSort (· ≤ ·) (R.map (fvDeg R))

def fvCommon {N : ℕ} (R : List (FVert N)) (u w : FVert N) : ℕ :=
  R.foldl (fun acc z => if fvAdj u z && fvAdj w z then acc + 1 else acc) 0

def fvVertSig {N : ℕ} (R : List (FVert N)) (u : FVert N) : ℕ × ℕ × ℕ :=
  (fvDeg R u,
   R.foldl (fun acc v => if fvAdj u v then acc + 10 ^ fvDeg R v else acc) 0,
   R.foldl (fun acc w => if (u.idx != w.idx) && !(fvAdj u w) then acc + (fvCommon R u w) ^ 3 else acc) 0)

def fvSumSig {N : ℕ} (R : List (FVert N)) : List (ℕ × ℕ × ℕ) :=
  List.insertionSort leSig (R.map (fvVertSig R))

def fvEdgeCount {N : ℕ} : List (FVert N) → ℕ
  | [] => 0
  | x :: xs => (xs.foldl (fun acc y => if fvAdj x y then acc + 1 else acc) 0) + fvEdgeCount xs

private lemma foldl_add_init {α : Type*} (f : α → ℕ) (xs : List α) (init : ℕ) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + f x), ih (f x)]
    omega

private lemma foldl_add_if_init {α : Type*} (p : α → Bool) (f : α → ℕ) (xs : List α) (init : ℕ) :
    xs.foldl (fun acc x => if p x then acc + f x else acc) init =
      init + xs.foldl (fun acc x => if p x then acc + f x else acc) 0 := by
  have h : (fun acc x => if p x then acc + f x else acc) = (fun acc x => acc + if p x then f x else 0) := by
    ext acc x; split_ifs <;> omega
  rw [h]
  exact foldl_add_init (fun x => if p x then f x else 0) xs init

private lemma foldl_add_eq_sum_fin {α : Type*} (f : α → ℕ) (xs : List α) :
    xs.foldl (fun acc x => acc + f x) 0 = ∑ i : Fin xs.length, f xs[i.1] := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_add, Fin.sum_univ_succ, List.length_cons,
      Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [foldl_add_init, ih]

private lemma foldl_if_eq_sum_fin {α : Type*} (p : α → Bool) (f : α → ℕ) (xs : List α) :
    xs.foldl (fun acc x => if p x then acc + f x else acc) 0 =
      ∑ i : Fin xs.length, if p xs[i.1] = true then f xs[i.1] else 0 := by
  have h : (fun acc x => if p x then acc + f x else acc) = (fun acc x => acc + if p x = true then f x else 0) := by
    ext acc x; by_cases hp : p x = true <;> simp [hp]
  rw [h]
  exact foldl_add_eq_sum_fin (fun x => if p x = true then f x else 0) xs

private lemma fvDeg_eq_degOf {N m : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (Φ : Fin m ↪ Fin N) (R : List (FVert N)) (hR_len : R.length = m)
    (hR_idx : ∀ i : Fin m, (R[i.1]'(by omega)).idx = Φ i)
    (hR_adj : ∀ u ∈ R, ∀ v ∈ R, fvAdj u v = decide (G.Adj u.idx v.idx))
    (i : Fin m) :
    fvDeg R (R[i.1]'(by omega)) = degOf (G.comap Φ) i := by
  unfold fvDeg degOf
  have hfold : R.foldl (fun acc v => if fvAdj (R[i.1]'(by omega)) v then acc + 1 else acc) 0 =
      ∑ j : Fin R.length, if fvAdj (R[i.1]'(by omega)) R[j.1] = true then 1 else 0 :=
    foldl_if_eq_sum_fin (fun v => fvAdj (R[i.1]'(by omega)) v) (fun _ => 1) R
  rw [hfold]
  refine (Fintype.sum_equiv (finCongr hR_len) _ _ fun j => ?_)
  have hi_mem : R[i.1]'(by omega) ∈ R := List.getElem_mem _
  have hj_mem : R[j.1]'j.isLt ∈ R := List.getElem_mem _
  rw [hR_adj _ hi_mem _ hj_mem]
  have hi_eq := hR_idx i
  have hj_eq := hR_idx ⟨j.1, by omega⟩
  have hfin : (finCongr hR_len j) = ⟨j.1, by omega⟩ := Fin.ext rfl
  simp only [hfin, SimpleGraph.comap_adj, decide_eq_true_eq]
  rw [hi_eq, hj_eq]

lemma fvSortedDegs_eq_sortedDegs {N m : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (Φ : Fin m ↪ Fin N) (R : List (FVert N)) (hR_len : R.length = m)
    (hR_idx : ∀ i : Fin m, (R[i.1]'(by omega)).idx = Φ i)
    (hR_adj : ∀ u ∈ R, ∀ v ∈ R, fvAdj u v = decide (G.Adj u.idx v.idx)) :
    fvSortedDegs R = sortedDegs m (G.comap Φ) := by
  unfold fvSortedDegs sortedDegs
  congr 1
  refine List.ext_getElem (by simp [hR_len]) fun idx h1 h2 => ?_
  have hidx : idx < m := by simp [hR_len] at h1; exact h1
  simp only [List.getElem_map, List.getElem_finRange]
  exact fvDeg_eq_degOf G Φ R hR_len hR_idx hR_adj ⟨idx, hidx⟩

lemma fvSumSig_eq_simpleSumSig {N m : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (Φ : Fin m ↪ Fin N) (R : List (FVert N)) (hR_len : R.length = m)
    (hR_idx : ∀ i : Fin m, (R[i.1]'(by omega)).idx = Φ i)
    (hR_adj : ∀ u ∈ R, ∀ v ∈ R, fvAdj u v = decide (G.Adj u.idx v.idx)) :
    fvSumSig R = simpleSumSig m (G.comap Φ) := by
  unfold fvSumSig simpleSumSig
  congr 1
  refine List.ext_getElem (by simp [hR_len]) fun idx h1 h2 => ?_
  have hidx : idx < m := by simp [hR_len] at h1; exact h1
  have hidx_R : idx < R.length := by omega
  simp only [List.getElem_map, List.getElem_finRange]
  let i : Fin m := ⟨idx, hidx⟩
  change fvVertSig R (R[idx]'hidx_R) = vertSig (G.comap Φ) i
  unfold fvVertSig vertSig
  simp only [Prod.mk.injEq]
  refine ⟨fvDeg_eq_degOf G Φ R hR_len hR_idx hR_adj i, ?_, ?_⟩
  · rw [foldl_if_eq_sum_fin]
    refine Fintype.sum_equiv (finCongr hR_len) _ _ fun j => ?_
    have hi_mem : R[idx]'hidx_R ∈ R := List.getElem_mem _
    have hj_mem : R[j.1]'j.isLt ∈ R := List.getElem_mem _
    rw [hR_adj _ hi_mem _ hj_mem]
    have hdeg_j := fvDeg_eq_degOf G Φ R hR_len hR_idx hR_adj ⟨j.1, by omega⟩
    have hi_idx := hR_idx i
    have hj_idx := hR_idx ⟨j.1, by omega⟩
    have hfin : (finCongr hR_len j) = ⟨j.1, by omega⟩ := Fin.ext rfl
    simp only [hfin, SimpleGraph.comap_adj, decide_eq_true_eq]
    change (if G.Adj (R[idx]'hidx_R).idx (R[j.1]'j.isLt).idx then
        10 ^ fvDeg R (R[j.1]'(by omega)) else 0) =
      if G.Adj (Φ i) (Φ ⟨j.1, by omega⟩) then 10 ^ degOf (G.comap Φ) ⟨j.1, by omega⟩ else 0
    rw [hdeg_j, hi_idx, hj_idx]
  · rw [foldl_if_eq_sum_fin]
    refine @Fintype.sum_equiv (Fin R.length) (Fin m) ℕ _ _ _ (finCongr hR_len) _ _ fun j => ?_
    have hi_mem : R[idx]'hidx_R ∈ R := List.getElem_mem _
    have hj_mem : R[j.1]'j.isLt ∈ R := List.getElem_mem _
    have hcommon : fvCommon R (R[idx]'hidx_R) (R[j.1]'j.isLt) =
        ∑ z : Fin m, if (G.comap Φ).Adj i z ∧ (G.comap Φ).Adj ⟨j.1, by omega⟩ z then 1 else 0 := by
      unfold fvCommon
      rw [foldl_if_eq_sum_fin]
      refine Fintype.sum_equiv (finCongr hR_len) _ _ fun z => ?_
      have hz_mem : R[z.1]'z.isLt ∈ R := List.getElem_mem _
      rw [hR_adj _ hi_mem _ hz_mem, hR_adj _ hj_mem _ hz_mem]
      have hzi := hR_idx ⟨z.1, by omega⟩
      have hi0 : (R[idx]'hidx_R).idx = Φ i := hR_idx i
      have hj0 : (R[j.1]'j.isLt).idx = Φ ⟨j.1, by omega⟩ := hR_idx ⟨j.1, by omega⟩
      have hfinz : (finCongr hR_len z) = ⟨z.1, by omega⟩ := Fin.ext rfl
      simp only [hfinz, Bool.and_eq_true, decide_eq_true_eq, SimpleGraph.comap_adj]
      change (if G.Adj (R[idx]'hidx_R).idx (R[z.1]'z.isLt).idx ∧ G.Adj (R[j.1]'j.isLt).idx (R[z.1]'z.isLt).idx
          then 1 else 0) = _
      rw [hi0, hj0, hzi]
    rw [hR_adj _ hi_mem _ hj_mem, hcommon]
    have hi0 : (R[idx]'hidx_R).idx = Φ i := hR_idx i
    have hj0 : (R[j.1]'j.isLt).idx = Φ ⟨j.1, by omega⟩ := hR_idx ⟨j.1, by omega⟩
    have hfin : (finCongr hR_len j) = ⟨j.1, by omega⟩ := Fin.ext rfl
    have hne_iff : ((Φ i != Φ ⟨j.1, by omega⟩) = true) ↔ (⟨j.1, by omega⟩ : Fin m) ≠ i := by
      rw [bne_iff_ne, ne_eq, Φ.injective.eq_iff, eq_comm]
    rw [hi0, hj0]
    simp only [hfin, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      SimpleGraph.comap_adj, hne_iff]

-- Backtracking root witness search (`findRootWitness`), purely structural!
def matchPrefix {N : ℕ} (σ_adj : ℕ → ℕ → Bool) (pos : ℕ) (u : FVert N) :
    ℕ → List (FVert N) → Bool
  | _, [] => true
  | p, v :: vs => (fvAdj u v == σ_adj pos p) && matchPrefix σ_adj pos u (p + 1) vs

def tryListCands {N : ℕ} (σ_adj : ℕ → ℕ → Bool) (d_target pos : ℕ) (cur : List (FVert N)) (used : List ℕ)
    (cont : FVert N → ℕ → Option (List (FVert N))) : ℕ → List (FVert N × ℕ) → Option (List (FVert N))
  | _, [] => none
  | ui, (u, du) :: rest =>
    if !used.contains ui && du == d_target && matchPrefix σ_adj pos u 0 cur then
      match cont u ui with
      | some res => some res
      | none => tryListCands σ_adj d_target pos cur used cont (ui + 1) rest
    else
      tryListCands σ_adj d_target pos cur used cont (ui + 1) rest

def dfsRootStep {N : ℕ} (σ_adj : ℕ → ℕ → Bool) (σ_degs : List ℕ) (r_degs : List (FVert N × ℕ)) :
    ℕ → ℕ → List (FVert N) → List ℕ → Option (List (FVert N))
  | 0, _, cur, _ => some cur
  | rem + 1, pos, cur, used =>
    tryListCands σ_adj (σ_degs.getD pos 0) pos cur used
      (fun u ui => dfsRootStep σ_adj σ_degs r_degs rem (pos + 1) (cur ++ [u]) (ui :: used)) 0 r_degs

def findRootWitness {N : ℕ} (k : ℕ) (σ_adj : ℕ → ℕ → Bool)
    (σ_edges : ℕ) (σ_degs σ_degs_sorted : List ℕ) (σ_sig6 : List (ℕ × ℕ × ℕ))
    (R : List (FVert N)) : Option (List (FVert N)) :=
  if k == 0 then some []
  else if fvEdgeCount R != σ_edges then none
  else if fvSortedDegs R != σ_degs_sorted then none
  else if (k == 6) && (fvSumSig R != σ_sig6) then none
  else dfsRootStep σ_adj σ_degs (R.map (fun u => (u, fvDeg R u))) k 0 [] []

lemma fvEdgeCount_eq_edgeCountGraph {N k : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (Φ : Fin k ↪ Fin N) (R : List (FVert N)) (hR_len : R.length = k)
    (hR_idx : ∀ i : Fin k, (R[i.1]'(by omega)).idx = Φ i)
    (hR_adj : ∀ u ∈ R, ∀ v ∈ R, fvAdj u v = decide (G.Adj u.idx v.idx)) :
    fvEdgeCount R = edgeCountGraph (G.comap Φ) := by
  induction k generalizing R with
  | zero =>
    have hR0 : R = [] := List.length_eq_zero_iff.mp hR_len
    subst hR0
    simp [fvEdgeCount, edgeCountGraph]
  | succ k ih =>
    cases R with
    | nil => simp at hR_len
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hR_len
      have hx_mem : x ∈ x :: xs := List.mem_cons_self
      have hxs_adj : ∀ u ∈ xs, ∀ v ∈ xs, fvAdj u v = decide (G.Adj u.idx v.idx) :=
        fun u hu v hv => hR_adj u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)
      let Φ' : Fin k ↪ Fin N := Fin.succEmb k |>.trans Φ
      have hxs_idx : ∀ i : Fin k, (xs[i.1]'(by omega)).idx = Φ' i := fun i =>
        hR_idx i.succ
      have ih_xs := ih Φ' xs hR_len hxs_idx hxs_adj
      unfold fvEdgeCount
      rw [foldl_if_eq_sum_fin, ih_xs]
      unfold edgeCountGraph
      rw [Fin.sum_univ_succ]
      congr 1
      · rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, lt_self_iff_false, false_and, ↓reduceIte, zero_add]
        refine (Fintype.sum_equiv (finCongr hR_len) _ _ fun j => ?_)
        have hj_mem : xs[j.1]'j.isLt ∈ x :: xs := List.mem_cons_of_mem _ (List.getElem_mem _)
        rw [hR_adj x hx_mem _ hj_mem]
        have hx0 : x.idx = Φ 0 := hR_idx 0
        have hj0 : (xs[j.1]'j.isLt).idx = Φ (finCongr hR_len j).succ := hR_idx (finCongr hR_len j).succ
        simp only [SimpleGraph.comap_adj, Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, true_and,
          decide_eq_true_eq]
        rw [hx0, hj0]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_succ]
        have hnot : ¬ i.succ.1 < (0 : Fin (k + 1)).1 := by simp
        simp only [hnot, false_and, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [SimpleGraph.comap_adj, Fin.val_succ, add_lt_add_iff_right, Φ']
        rfl

private lemma matchPrefix_iff {N : ℕ} (σ_adj : ℕ → ℕ → Bool) (pos : ℕ) (u : FVert N)
    (p : ℕ) (xs : List (FVert N)) :
    matchPrefix σ_adj pos u p xs = true ↔
      ∀ i : Fin xs.length, fvAdj u xs[i.1] = σ_adj pos (p + i.1) := by
  induction xs generalizing p with
  | nil => simp [matchPrefix]
  | cons v vs ih =>
    simp only [matchPrefix, Bool.and_eq_true, beq_iff_eq, ih (p + 1)]
    constructor
    · rintro ⟨hv, hvs⟩ i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simpa using hv
      · simp only [List.getElem_cons_succ, Fin.val_succ]
        rw [show p + (j.1 + 1) = p + 1 + j.1 by omega]
        exact hvs j
    · intro h
      refine ⟨?_, fun j => ?_⟩
      · simpa using h ⟨0, by simp⟩
      · have hj := h j.succ
        simp only [List.getElem_cons_succ, Fin.val_succ] at hj
        rw [show p + 1 + j.1 = p + (j.1 + 1) by omega]
        exact hj

private lemma tryListCands_sound {N : ℕ} (σ_adj : ℕ → ℕ → Bool) (d_target pos : ℕ)
    (cur : List (FVert N)) (used : List ℕ)
    (cont : FVert N → ℕ → Option (List (FVert N)))
    (start : ℕ) (rest : List (FVert N × ℕ)) {res : List (FVert N)}
    (h : tryListCands σ_adj d_target pos cur used cont start rest = some res) :
    ∃ (idx : Fin rest.length), (start + idx.1) ∉ used ∧
      (rest[idx.1]).2 = d_target ∧
      matchPrefix σ_adj pos (rest[idx.1]).1 0 cur = true ∧
      cont (rest[idx.1]).1 (start + idx.1) = some res := by
  induction rest generalizing start with
  | nil => simp [tryListCands] at h
  | cons p ps ih =>
    rcases p with ⟨u, du⟩
    simp only [tryListCands] at h
    split_ifs at h with hcond
    · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
      rcases hcond with ⟨⟨hnused, hdu⟩, hmp⟩
      cases hc : cont u start with
      | some res' =>
        rw [hc] at h
        cases h
        exact ⟨⟨0, by simp⟩, by simpa using fun hm => by simp [hm] at hnused, hdu, hmp, hc⟩
      | none =>
        rw [hc] at h
        obtain ⟨j, h1, h2, h3, h4⟩ := ih (start + 1) h
        refine ⟨j.succ, ?_, h2, h3, ?_⟩
        · simp only [Fin.val_succ]
          rw [show start + (j.1 + 1) = start + 1 + j.1 by omega]
          exact h1
        · simp only [List.getElem_cons_succ, Fin.val_succ]
          rw [show start + (j.1 + 1) = start + 1 + j.1 by omega]
          exact h4
    · obtain ⟨j, h1, h2, h3, h4⟩ := ih (start + 1) h
      refine ⟨j.succ, ?_, h2, h3, ?_⟩
      · simp only [Fin.val_succ]
        rw [show start + (j.1 + 1) = start + 1 + j.1 by omega]
        exact h1
      · simp only [List.getElem_cons_succ, Fin.val_succ]
        rw [show start + (j.1 + 1) = start + 1 + j.1 by omega]
        exact h4

private lemma tryListCands_complete {N : ℕ} (σ_adj : ℕ → ℕ → Bool) (d_target pos : ℕ)
    (cur : List (FVert N)) (used : List ℕ)
    (cont : FVert N → ℕ → Option (List (FVert N)))
    (start : ℕ) (rest : List (FVert N × ℕ)) (idx : Fin rest.length)
    (hnused : (start + idx.1) ∉ used)
    (hdu : (rest[idx.1]).2 = d_target)
    (hmp : matchPrefix σ_adj pos (rest[idx.1]).1 0 cur = true)
    (hcont : (cont (rest[idx.1]).1 (start + idx.1)).isSome = true) :
    (tryListCands σ_adj d_target pos cur used cont start rest).isSome = true := by
  induction rest generalizing start with
  | nil => exact Fin.elim0 idx
  | cons p ps ih =>
    rcases p with ⟨u, du⟩
    simp only [tryListCands]
    rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨j, rfl⟩
    · simp only [Fin.val_zero, List.getElem_cons_zero, add_zero] at hnused hdu hmp hcont
      have hcond : (!used.contains start && (du == d_target) && matchPrefix σ_adj pos u 0 cur) = true := by
        simp [hnused, hdu, hmp]
      rw [if_pos hcond]
      cases hc : cont u start with
      | none => simp [hc] at hcont
      | some res => simp
    · simp only [List.getElem_cons_succ, Fin.val_succ] at hnused hdu hmp hcont
      have hnused' : start + 1 + j.1 ∉ used := by
        rw [show start + 1 + j.1 = start + (j.1 + 1) by omega]; exact hnused
      have hcont' : (cont (ps[j.1]).1 (start + 1 + j.1)).isSome = true := by
        rw [show start + 1 + j.1 = start + (j.1 + 1) by omega]; exact hcont
      have ih' := ih (start + 1) j hnused' hdu hmp hcont'
      split_ifs
      · cases hc : cont u start
        · exact ih'
        · simp
      · exact ih'

private lemma dfsRootStep_sound_aux {N : ℕ} (σ_adj : ℕ → ℕ → Bool) (σ_degs : List ℕ)
    (r_degs : List (FVert N × ℕ)) (rem pos : ℕ) (cur : List (FVert N)) (used : List ℕ)
    (idxs0 : List (Fin r_degs.length))
    (hcur_eq : cur = idxs0.map (fun j => (r_degs[j.1]).1))
    (hcur_len : cur.length = pos)
    (hnd0 : idxs0.Nodup)
    (hused0 : ∀ j ∈ idxs0, j.1 ∈ used)
    (hadj0 : ∀ p q (hpq : p < q) (hq : q < pos),
      fvAdj (cur[q]'(by omega)) (cur[p]'(by omega)) = σ_adj q p)
    {res : List (FVert N)}
    (hres : dfsRootStep σ_adj σ_degs r_degs rem pos cur used = some res) :
    ∃ idxs : List (Fin r_degs.length),
      idxs.length = pos + rem ∧ idxs.Nodup ∧
      res = idxs.map (fun j => (r_degs[j.1]).1) ∧
      ∀ p q (hp : p < res.length) (hq : q < res.length), p < q →
        fvAdj res[q] res[p] = σ_adj q p := by
  induction rem generalizing pos cur used idxs0 with
  | zero =>
    simp only [dfsRootStep, Option.some.injEq] at hres
    subst hres
    have hid_len : idxs0.length = pos := by simpa [hcur_eq] using hcur_len
    exact ⟨idxs0, by omega, hnd0, hcur_eq, fun p q _ hq hpq => hadj0 p q hpq (by omega)⟩
  | succ rem ih =>
    simp only [dfsRootStep] at hres
    obtain ⟨j, hj_nused, _, hj_mp, hcont⟩ := tryListCands_sound _ _ _ _ _ _ 0 r_degs hres
    simp only [zero_add] at hj_nused hcont
    have hj_nmem : j ∉ idxs0 := fun hm => hj_nused (hused0 j hm)
    let idxs1 := idxs0 ++ [j]
    have hnd1 : idxs1.Nodup := List.nodup_append.mpr ⟨hnd0, List.nodup_singleton j,
      fun a ha b hb heq => by simp only [List.mem_singleton] at hb; rw [heq, hb] at ha; exact hj_nmem ha⟩
    have hcur1 : cur ++ [(r_degs[j.1]).1] = idxs1.map (fun a => (r_degs[a.1]).1) := by
      simp [idxs1, hcur_eq]
    have hlen1 : (cur ++ [(r_degs[j.1]).1]).length = pos + 1 := by simp [hcur_len]
    have hused1 : ∀ a ∈ idxs1, a.1 ∈ j.1 :: used := by
      intro a ha
      simp only [idxs1, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact List.mem_cons_of_mem _ (hused0 a ha)
      · exact List.mem_cons_self
    have hmp' := (matchPrefix_iff σ_adj pos (r_degs[j.1]).1 0 cur).mp hj_mp
    have hadj1 : ∀ p q (hpq : p < q) (hq : q < pos + 1),
        fvAdj ((cur ++ [(r_degs[j.1]).1])[q]'(by omega))
          ((cur ++ [(r_degs[j.1]).1])[p]'(by omega)) = σ_adj q p := by
      intro p q hpq hq
      have hp_lt : p < cur.length := by omega
      rw [List.getElem_append_left hp_lt]
      by_cases hqp : q < pos
      · have hq_lt : q < cur.length := by omega
        rw [List.getElem_append_left hq_lt]
        exact hadj0 p q hpq hqp
      · have hq_eq : q = pos := by omega
        subst hq_eq
        rw [List.getElem_append_right (by omega)]
        simp only [hcur_len, Nat.sub_self, List.getElem_cons_zero]
        simpa using hmp' ⟨p, hp_lt⟩
    obtain ⟨idxs, hlen, hnd, hres_eq, hadj⟩ :=
      ih (pos + 1) (cur ++ [(r_degs[j.1]).1]) (j.1 :: used) idxs1 hcur1 hlen1 hnd1 hused1 hadj1 hcont
    exact ⟨idxs, by omega, hnd, hres_eq, hadj⟩

private lemma dfsRootStep_complete_aux {N : ℕ} (σ_adj : ℕ → ℕ → Bool) (σ_degs : List ℕ)
    (r_degs : List (FVert N × ℕ)) (rem pos : ℕ) (cur : List (FVert N)) (used : List ℕ)
    (idxs : List (Fin r_degs.length))
    (hid_len : idxs.length = pos + rem)
    (hnd : idxs.Nodup)
    (hcur_len : cur.length = pos)
    (hcur_eq : ∀ p (hp : p < pos), cur[p]'(by omega) = (r_degs[(idxs[p]'(by omega)).1]).1)
    (hnused : ∀ t (ht1 : pos ≤ t) (ht2 : t < pos + rem), (idxs[t]'(by omega)).1 ∉ used)
    (hdeg : ∀ t (ht1 : pos ≤ t) (ht2 : t < pos + rem),
      (r_degs[(idxs[t]'(by omega)).1]).2 = σ_degs.getD t 0)
    (hadj_cur : ∀ t p (ht1 : pos ≤ t) (ht2 : t < pos + rem) (hp : p < pos),
      fvAdj (r_degs[(idxs[t]'(by omega)).1]).1 (cur[p]'(by omega)) = σ_adj t p)
    (hadj_tail : ∀ t₁ t₂ (ht1 : pos ≤ t₁) (ht12 : t₁ < t₂) (ht2 : t₂ < pos + rem),
      fvAdj (r_degs[(idxs[t₂]'(by omega)).1]).1 (r_degs[(idxs[t₁]'(by omega)).1]).1 = σ_adj t₂ t₁) :
    (dfsRootStep σ_adj σ_degs r_degs rem pos cur used).isSome = true := by
  induction rem generalizing pos cur used with
  | zero => simp [dfsRootStep]
  | succ rem ih =>
    simp only [dfsRootStep]
    let j : Fin r_degs.length := idxs[pos]'(by omega)
    refine tryListCands_complete _ _ _ _ _ _ 0 r_degs j
      (by simpa using hnused pos (le_refl _) (by omega))
      (hdeg pos (le_refl _) (by omega)) ?_ ?_
    · rw [matchPrefix_iff]
      intro p
      have hp : p.1 < pos := by omega
      simpa using hadj_cur pos p.1 (le_refl _) (by omega) hp
    · simp only [zero_add]
      refine ih (pos + 1) (cur ++ [(r_degs[j.1]).1]) (j.1 :: used) (by omega)
        (by simp [hcur_len]) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        by_cases hp0 : p < pos
        · rw [List.getElem_append_left (by omega)]
          exact hcur_eq p hp0
        · have hpeq : p = pos := by omega
          subst hpeq
          rw [List.getElem_append_right (by omega)]
          simp [hcur_len, j]
      · intro t ht1 ht2
        simp only [List.mem_cons, not_or]
        refine ⟨?_, hnused t (by omega) (by omega)⟩
        intro heq
        have hj_eq : idxs[t]'(by omega) = idxs[pos]'(by omega) := Fin.ext heq
        have hidx_eq := hnd.getElem_inj_iff.mp hj_eq
        omega
      · intro t ht1 ht2
        exact hdeg t (by omega) (by omega)
      · intro t p ht1 ht2 hp
        by_cases hp0 : p < pos
        · rw [List.getElem_append_left (by omega)]
          exact hadj_cur t p (by omega) (by omega) hp0
        · have hpeq : p = pos := by omega
          have hget : (cur ++ [(r_degs[j.1]).1])[p]'(by simp [hcur_len]; omega) = (r_degs[j.1]).1 := by
            rw [List.getElem_append_right (by omega)]
            simp [hcur_len, hpeq]
          rw [hget, hpeq]
          exact hadj_tail pos t (le_refl _) (by omega) (by omega)
      · intro t₁ t₂ ht1 ht12 ht2
        exact hadj_tail t₁ t₂ (by omega) ht12 (by omega)

lemma findRootWitness_sound {N k cσ : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (σ_adj : ℕ → ℕ → Bool) (σ_edges : ℕ) (σ_degs σ_degs_sorted : List ℕ)
    (σ_sig6 : List (ℕ × ℕ × ℕ)) (R Φ₀ : List (FVert N))
    (hR_len : R.length = k)
    (hR_nd : (R.map FVert.idx).Nodup)
    (hR_adj : ∀ u ∈ R, ∀ v ∈ R, fvAdj u v = decide (G.Adj u.idx v.idx))
    (hσ_adj : ∀ i < k, ∀ j < k, σ_adj i j = codeAdj cσ i j)
    (hres : findRootWitness k σ_adj σ_edges σ_degs σ_degs_sorted σ_sig6 R = some Φ₀) :
    ∃ (hΦ_len : Φ₀.length = k),
      Φ₀.Perm R ∧
      ∃ Φ : Fin k ↪ Fin N,
        (∀ i : Fin k, Φ i = (Φ₀[i.1]'(by omega)).idx) ∧
        G.comap Φ = codeGraph k cσ := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [findRootWitness, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hres
    subst hres
    have hR0 : R = [] := List.length_eq_zero_iff.mp hR_len
    subst hR0
    refine ⟨rfl, List.Perm.refl _, ⟨Fin.elim0, fun i => Fin.elim0 i⟩,
      fun i => Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
  · let r_degs := R.map (fun u => (u, fvDeg R u))
    have hr_len : r_degs.length = k := by simp [r_degs, hR_len]
    simp only [findRootWitness, beq_iff_eq, hk0, ↓reduceIte] at hres
    split_ifs at hres
    obtain ⟨idxs, hid_len, hid_nd, hΦ_eq, hadj⟩ :=
      dfsRootStep_sound_aux σ_adj σ_degs r_degs k 0 [] [] []
        rfl rfl List.nodup_nil (fun _ h => by simp at h) (fun _ _ _ h => by omega) hres
    have hall : ∀ x : Fin r_degs.length, x ∈ idxs := by
      intro x
      have hcard : idxs.toFinset.card = Fintype.card (Fin r_degs.length) := by
        rw [List.toFinset_card_of_nodup hid_nd, Fintype.card_fin]
        omega
      have huniv := Finset.eq_univ_of_card idxs.toFinset hcard
      have hx : x ∈ idxs.toFinset := huniv ▸ Finset.mem_univ x
      exact List.mem_toFinset.mp hx
    have hid_perm : idxs.Perm (List.finRange r_degs.length) :=
      (List.perm_ext_iff_of_nodup hid_nd (List.nodup_finRange _)).2
        fun x => ⟨fun _ => List.mem_finRange x, fun _ => hall x⟩
    have hmap_eq : (List.finRange r_degs.length).map (fun j : Fin r_degs.length => (r_degs[j.1]).1) = R := by
      refine List.ext_getElem (by simp [r_degs]) fun i h1 h2 => ?_
      simp [r_degs]
    have hΦ_perm : Φ₀.Perm R := by
      rw [hΦ_eq, ← hmap_eq]
      exact hid_perm.map _
    have hΦ_len : Φ₀.length = k := by rw [hΦ_perm.length_eq, hR_len]
    have hΦ_nd : (Φ₀.map FVert.idx).Nodup :=
      hR_nd.perm (hΦ_perm.symm.map FVert.idx)
    let Φ : Fin k ↪ Fin N :=
      { toFun := fun i => (Φ₀[i.1]'(by omega)).idx
        inj' := fun i₁ i₂ heq => by
          have heq' : (Φ₀.map FVert.idx)[i₁.1]'(by simp [hΦ_len]) =
              (Φ₀.map FVert.idx)[i₂.1]'(by simp [hΦ_len]) := by
            simpa using heq
          exact Fin.ext (hΦ_nd.getElem_inj_iff.mp heq') }
    refine ⟨hΦ_len, hΦ_perm, Φ, fun _ => rfl, ?_⟩
    ext i j
    rcases lt_trichotomy i.1 j.1 with hij | hij | hij
    · have hadj_ji := hadj i.1 j.1 (by omega) (by omega) hij
      have hi_mem : Φ₀[i.1]'(by omega) ∈ R := hΦ_perm.mem_iff.mp (List.getElem_mem _)
      have hj_mem : Φ₀[j.1]'(by omega) ∈ R := hΦ_perm.mem_iff.mp (List.getElem_mem _)
      rw [hR_adj _ hj_mem _ hi_mem, hσ_adj j.1 j.isLt i.1 i.isLt, codeAdj_symm] at hadj_ji
      change G.Adj (Φ i) (Φ j) ↔ codeAdj cσ i.1 j.1 = true
      rw [G.adj_comm, ← decide_eq_true_eq (p := G.Adj (Φ j) (Φ i))]
      change decide (G.Adj (Φ₀[j.1]'(by omega)).idx (Φ₀[i.1]'(by omega)).idx) = true ↔ _
      rw [hadj_ji]
    · have : i = j := Fin.ext hij
      subst this
      simp
    · have hadj_ij := hadj j.1 i.1 (by omega) (by omega) hij
      have hi_mem : Φ₀[i.1]'(by omega) ∈ R := hΦ_perm.mem_iff.mp (List.getElem_mem _)
      have hj_mem : Φ₀[j.1]'(by omega) ∈ R := hΦ_perm.mem_iff.mp (List.getElem_mem _)
      rw [hR_adj _ hi_mem _ hj_mem, hσ_adj i.1 i.isLt j.1 j.isLt] at hadj_ij
      change G.Adj (Φ i) (Φ j) ↔ codeAdj cσ i.1 j.1 = true
      rw [← decide_eq_true_eq (p := G.Adj (Φ i) (Φ j))]
      change decide (G.Adj (Φ₀[i.1]'(by omega)).idx (Φ₀[j.1]'(by omega)).idx) = true ↔ _
      rw [hadj_ij]

lemma findRootWitness_complete {N k cσ : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (σ_adj : ℕ → ℕ → Bool) (σ_edges : ℕ) (σ_degs σ_degs_sorted : List ℕ)
    (σ_sig6 : List (ℕ × ℕ × ℕ)) (R : List (FVert N))
    (hR_len : R.length = k)
    (hR_nd : (R.map FVert.idx).Nodup)
    (hR_adj : ∀ u ∈ R, ∀ v ∈ R, fvAdj u v = decide (G.Adj u.idx v.idx))
    (hσ_adj : ∀ i < k, ∀ j < k, σ_adj i j = codeAdj cσ i j)
    (hσ_edges : σ_edges = edgeCountGraph (codeGraph k cσ))
    (hσ_degs_sorted : σ_degs_sorted = sortedDegs k (codeGraph k cσ))
    (hσ_degs : ∀ i : Fin k, σ_degs.getD i.1 0 = degOf (codeGraph k cσ) i)
    (hσ_sig6 : k = 6 → σ_sig6 = simpleSumSig k (codeGraph k cσ))
    (Φ : Fin k ↪ Fin N)
    (hΦ_mem : ∀ i : Fin k, Φ i ∈ R.map FVert.idx)
    (hΦ_iso : G.comap Φ = codeGraph k cσ) :
    (findRootWitness k σ_adj σ_edges σ_degs σ_degs_sorted σ_sig6 R).isSome = true := by
  by_cases hk0 : k = 0
  · subst hk0; simp [findRootWitness]
  · let Φ_R : Fin k ↪ Fin N :=
      { toFun := fun i => (R[i.1]'(by omega)).idx
        inj' := fun i₁ i₂ heq => by
          have heq' : (R.map FVert.idx)[i₁.1]'(by simp [hR_len]) =
              (R.map FVert.idx)[i₂.1]'(by simp [hR_len]) := by simpa using heq
          exact Fin.ext (hR_nd.getElem_inj_iff.mp heq') }
    have hΦR_idx : ∀ i : Fin k, (R[i.1]'(by omega)).idx = Φ_R i := fun _ => rfl
    let g : Fin k → Fin k := fun i =>
      ⟨(R.map FVert.idx).idxOf (Φ i), by
        have := List.idxOf_lt_length_iff.mpr (hΦ_mem i)
        simpa [hR_len] using this⟩
    have hg_eq : ∀ i : Fin k, Φ_R (g i) = Φ i := fun i => by
      have hlt : (R.map FVert.idx).idxOf (Φ i) < (R.map FVert.idx).length :=
        List.idxOf_lt_length_iff.mpr (hΦ_mem i)
      have hget := List.getElem_idxOf hlt
      rw [List.getElem_map] at hget
      exact hget
    have hg_inj : Function.Injective g := fun i₁ i₂ heq =>
      Φ.injective (by rw [← hg_eq i₁, ← hg_eq i₂, heq])
    let e_fin : Fin k ≃ Fin k := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    have he_eq : ∀ i : Fin k, Φ_R (e_fin i) = Φ i := hg_eq
    let e : codeGraph k cσ ≃g G.comap Φ_R :=
      ⟨e_fin, fun {a b} => by
        rw [SimpleGraph.comap_adj, he_eq a, he_eq b]
        change (G.comap Φ).Adj a b ↔ _
        rw [hΦ_iso]⟩
    have hedge : fvEdgeCount R = σ_edges := by
      rw [fvEdgeCount_eq_edgeCountGraph G Φ_R R hR_len hΦR_idx hR_adj,
        edgeCountGraph_iso _ _ e.symm, hσ_edges]
    have hdegs : fvSortedDegs R = σ_degs_sorted := by
      rw [fvSortedDegs_eq_sortedDegs G Φ_R R hR_len hΦR_idx hR_adj,
        sortedDegs_iso _ _ e.symm, hσ_degs_sorted]
    have hsig6 : k = 6 → fvSumSig R = σ_sig6 := fun hk6 => by
      rw [fvSumSig_eq_simpleSumSig G Φ_R R hR_len hΦR_idx hR_adj,
        simpleSumSig_iso _ _ e.symm, hσ_sig6 hk6]
    simp only [findRootWitness, beq_iff_eq, hk0, ↓reduceIte, bne_iff_ne, ne_eq, hedge,
      not_true_eq_false, hdegs]
    have hguard6 : ((k == 6) && (fvSumSig R != σ_sig6)) = false := by
      by_cases hk6 : k = 6
      · simp [hk6, hsig6 hk6]
      · simp [hk6]
    rw [if_neg (by simp [hguard6])]
    let r_degs := R.map (fun u => (u, fvDeg R u))
    have hr_len : r_degs.length = k := by simp [r_degs, hR_len]
    let idxs : List (Fin r_degs.length) := (List.finRange k).map (fun i => ⟨(e_fin i).1, by omega⟩)
    have hr_get : ∀ i : ℕ, ∀ (hi : i < k),
        r_degs[(idxs[i]'(by simp [idxs]; exact hi)).1]'(by simp [idxs, hr_len]) =
          (R[(e_fin ⟨i, hi⟩).1]'(by omega), fvDeg R (R[(e_fin ⟨i, hi⟩).1]'(by omega))) := by
      intro i hi
      simp [idxs, r_degs]
    refine dfsRootStep_complete_aux σ_adj σ_degs r_degs k 0 [] [] idxs
      (by simp [idxs])
      (List.Nodup.map (fun i j h => e_fin.injective (Fin.ext (Fin.mk.inj h))) (List.nodup_finRange k))
      rfl (fun p hp => by omega) (fun _ _ _ => by simp) ?_ (fun _ _ _ _ hp => by omega) ?_
    · intro t _ ht2
      have ht2' : t < k := by omega
      rw [hr_get t ht2']
      dsimp only
      rw [fvDeg_eq_degOf G Φ_R R hR_len hΦR_idx hR_adj (e_fin ⟨t, ht2'⟩)]
      change degOf (G.comap Φ_R) (e ⟨t, ht2'⟩) = σ_degs.getD t 0
      rw [degOf_iso _ _ e ⟨t, ht2'⟩, hσ_degs ⟨t, ht2'⟩]
    · intro t₁ t₂ _ ht12 ht2
      have ht2' : t₂ < k := by omega
      have ht1' : t₁ < k := by omega
      rw [hr_get t₂ ht2', hr_get t₁ ht1']
      dsimp only
      have h1_mem : R[(e_fin ⟨t₁, ht1'⟩).1]'(by omega) ∈ R := List.getElem_mem _
      have h2_mem : R[(e_fin ⟨t₂, ht2'⟩).1]'(by omega) ∈ R := List.getElem_mem _
      rw [hR_adj _ h2_mem _ h1_mem]
      have h1_idx : (R[(e_fin ⟨t₁, ht1'⟩).1]'(by omega)).idx = Φ ⟨t₁, ht1'⟩ :=
        he_eq ⟨t₁, ht1'⟩
      have h2_idx : (R[(e_fin ⟨t₂, ht2'⟩).1]'(by omega)).idx = Φ ⟨t₂, ht2'⟩ :=
        he_eq ⟨t₂, ht2'⟩
      rw [h2_idx, h1_idx, hσ_adj t₂ ht2' t₁ ht1']
      have hadj_iff : G.Adj (Φ ⟨t₂, ht2'⟩) (Φ ⟨t₁, ht1'⟩) ↔ (codeGraph k cσ).Adj ⟨t₂, ht2'⟩ ⟨t₁, ht1'⟩ := by
        change (G.comap Φ).Adj ⟨t₂, ht2'⟩ ⟨t₁, ht1'⟩ ↔ _
        rw [hΦ_iso]
      by_cases h : (codeGraph k cσ).Adj ⟨t₂, ht2'⟩ ⟨t₁, ht1'⟩
      · have hg : G.Adj (Φ ⟨t₂, ht2'⟩) (Φ ⟨t₁, ht1'⟩) := hadj_iff.mpr h
        have hc : codeAdj cσ t₂ t₁ = true := h
        simp [hg, hc]
      · have hg : ¬ G.Adj (Φ ⟨t₂, ht2'⟩) (Φ ⟨t₁, ht1'⟩) := fun hg' => h (hadj_iff.mp hg')
        have hc : codeAdj cσ t₂ t₁ = false := Bool.eq_false_iff.mpr h
        simp [hg, hc]

-- Exact degree-guided automorphism search on `Fin k` (`findAuts`)

def matchAutPrefix (σ_adj : ℕ → ℕ → Bool) (pos u : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | p, v :: vs => (σ_adj u v == σ_adj pos p) && matchAutPrefix σ_adj pos u (p + 1) vs

def dfsAutList (k : ℕ) (σ_adj : ℕ → ℕ → Bool) (σ_degs : List ℕ) :
    ℕ → ℕ → List ℕ → List (List ℕ)
  | 0, _, cur => [cur]
  | rem + 1, pos, cur =>
    let dt := σ_degs.getD pos 0
    ((List.range k).filter (fun u =>
      !cur.contains u && (σ_degs.getD u 0 == dt) && matchAutPrefix σ_adj pos u 0 cur)).flatMap
      (fun u => dfsAutList k σ_adj σ_degs rem (pos + 1) (cur ++ [u]))

def findAuts (k : ℕ) (σ_adj : ℕ → ℕ → Bool) (σ_degs : List ℕ) : List (List ℕ) :=
  dfsAutList k σ_adj σ_degs k 0 []

private lemma matchAutPrefix_iff (σ_adj : ℕ → ℕ → Bool) (pos u : ℕ) (p : ℕ) (xs : List ℕ) :
    matchAutPrefix σ_adj pos u p xs = true ↔
      ∀ i : Fin xs.length, σ_adj u xs[i.1] = σ_adj pos (p + i.1) := by
  induction xs generalizing p with
  | nil => simp [matchAutPrefix]
  | cons v vs ih =>
    simp only [matchAutPrefix, Bool.and_eq_true, beq_iff_eq, ih (p + 1)]
    constructor
    · rintro ⟨hv, hvs⟩ i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simpa using hv
      · simp only [List.getElem_cons_succ, Fin.val_succ]
        rw [show p + (j.1 + 1) = p + 1 + j.1 by omega]
        exact hvs j
    · intro h
      refine ⟨?_, fun j => ?_⟩
      · simpa using h ⟨0, by simp⟩
      · have hj := h j.succ
        simp only [List.getElem_cons_succ, Fin.val_succ] at hj
        rw [show p + 1 + j.1 = p + (j.1 + 1) by omega]
        exact hj

private lemma nodup_flatMap_aux {α β : Type*} (l : List α) (f : α → List β)
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → List.Disjoint (f a) (f b)) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.nodup_append]
    rw [List.nodup_cons] at hl
    refine ⟨hf a List.mem_cons_self, ih hl.2 (fun b hb => hf b (List.mem_cons_of_mem _ hb))
      (fun x hx y hy => hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)), ?_⟩
    intro x hfa y hy heq
    subst heq
    rw [List.mem_flatMap] at hy
    rcases hy with ⟨b, hb, hfb⟩
    have hne : a ≠ b := fun heq => hl.1 (heq ▸ hb)
    exact (hdisj a List.mem_cons_self b (List.mem_cons_of_mem _ hb) hne) hfa hfb

private lemma dfsAutList_sound_aux (k : ℕ) (σ_adj : ℕ → ℕ → Bool) (σ_degs : List ℕ)
    (rem pos : ℕ) (cur : List ℕ)
    (hcur_len : cur.length = pos)
    (hcur_nd : cur.Nodup)
    (hcur_lt : ∀ x ∈ cur, x < k)
    (hadj0 : ∀ a b, a < b → b < pos → σ_adj (cur.getD b 0) (cur.getD a 0) = σ_adj b a) :
    (dfsAutList k σ_adj σ_degs rem pos cur).Nodup ∧
      ∀ p ∈ dfsAutList k σ_adj σ_degs rem pos cur,
        p.length = pos + rem ∧ p.Nodup ∧ (∀ x ∈ p, x < k) ∧ p.take pos = cur ∧
        (∀ a b, a < b → b < pos + rem → σ_adj (p.getD b 0) (p.getD a 0) = σ_adj b a) := by
  induction rem generalizing pos cur with
  | zero =>
    simp only [dfsAutList, List.nodup_singleton, List.mem_singleton, true_and]
    rintro p rfl
    refine ⟨hcur_len, hcur_nd, hcur_lt, by simp [hcur_len], hadj0⟩
  | succ rem ih =>
    let dt := σ_degs.getD pos 0
    let cands := (List.range k).filter (fun u =>
      !cur.contains u && (σ_degs.getD u 0 == dt) && matchAutPrefix σ_adj pos u 0 cur)
    have hc_nd : cands.Nodup := List.Nodup.filter _ List.nodup_range
    have hbranch : ∀ u ∈ cands,
        (dfsAutList k σ_adj σ_degs rem (pos + 1) (cur ++ [u])).Nodup ∧
        ∀ p ∈ dfsAutList k σ_adj σ_degs rem (pos + 1) (cur ++ [u]),
          p.length = (pos + 1) + rem ∧ p.Nodup ∧ (∀ x ∈ p, x < k) ∧
          p.take (pos + 1) = cur ++ [u] ∧
          (∀ a b, a < b → b < (pos + 1) + rem → σ_adj (p.getD b 0) (p.getD a 0) = σ_adj b a) := by
      intro u hu
      simp only [cands, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
        beq_iff_eq] at hu
      rcases hu with ⟨hu_k, ⟨hu_nc, _⟩, hu_mp⟩
      have hu_nmem : u ∉ cur := by simpa [List.contains_iff_mem] using hu_nc
      have hnd1 : (cur ++ [u]).Nodup :=
        List.nodup_append.mpr ⟨hcur_nd, List.nodup_singleton u, fun a ha b hb heq => by
          simp only [List.mem_singleton] at hb; subst hb; exact hu_nmem (heq ▸ ha)⟩
      have hlt1 : ∀ x ∈ cur ++ [u], x < k := by
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hcur_lt x hx
        · exact hu_k
      have hmp' := (matchAutPrefix_iff σ_adj pos u 0 cur).mp hu_mp
      have hadj1 : ∀ a b, a < b → b < pos + 1 →
          σ_adj ((cur ++ [u]).getD b 0) ((cur ++ [u]).getD a 0) = σ_adj b a := by
        intro a b hab hb
        have ha_lt : a < cur.length := by omega
        have hga : (cur ++ [u]).getD a 0 = cur.getD a 0 := by
          simp [List.getD, List.getElem?_append_left ha_lt]
        rw [hga]
        by_cases hbp : b < pos
        · have hb_lt : b < cur.length := by omega
          have hgb : (cur ++ [u]).getD b 0 = cur.getD b 0 := by
            simp [List.getD, List.getElem?_append_left hb_lt]
          rw [hgb]
          exact hadj0 a b hab hbp
        · have hbe : b = pos := by omega
          have hgb : (cur ++ [u]).getD b 0 = u := by
            rw [hbe]
            simp [List.getD, hcur_len]
          have ha_eq : cur.getD a 0 = cur[a]'ha_lt := by simp [List.getD, ha_lt]
          rw [hgb, ha_eq, hbe]
          simpa using hmp' ⟨a, ha_lt⟩
      exact ih (pos + 1) (cur ++ [u]) (by simp [hcur_len]) hnd1 hlt1 hadj1
    refine ⟨?_, ?_⟩
    · refine nodup_flatMap_aux cands _ hc_nd (fun u hu => (hbranch u hu).1) ?_
      intro u₁ hu₁ u₂ hu₂ hne p hp₁ hp₂
      have h1 := ((hbranch u₁ hu₁).2 p hp₁).2.2.2.1
      have h2 := ((hbranch u₂ hu₂).2 p hp₂).2.2.2.1
      have heq := h1.symm.trans h2
      simp only [List.append_cancel_left_eq, List.cons.injEq] at heq
      exact hne heq.1
    · intro p hp
      simp only [dfsAutList] at hp
      change p ∈ cands.flatMap (fun u => dfsAutList k σ_adj σ_degs rem (pos + 1) (cur ++ [u])) at hp
      rw [List.mem_flatMap] at hp
      rcases hp with ⟨u, hu, hpu⟩
      obtain ⟨hlen, hnd, hlt, htake, hadj⟩ := (hbranch u hu).2 p hpu
      refine ⟨by omega, hnd, hlt, ?_, fun a b hab hb => hadj a b hab (by omega)⟩
      have htake_pos : (p.take (pos + 1)).take pos = (cur ++ [u]).take pos := congrArg (List.take pos) htake
      rw [List.take_take, Nat.min_eq_left (Nat.le_succ pos)] at htake_pos
      rw [htake_pos, List.take_append_of_le_length (by omega)]
      simp [hcur_len]

private lemma dfsAutList_complete_aux (k : ℕ) (σ_adj : ℕ → ℕ → Bool) (σ_degs : List ℕ)
    (rem pos : ℕ) (cur L : List ℕ)
    (hcur_len : cur.length = pos)
    (hL_len : L.length = pos + rem)
    (hL_nd : L.Nodup)
    (hL_lt : ∀ x ∈ L, x < k)
    (hL_take : L.take pos = cur)
    (hdeg : ∀ t, pos ≤ t → t < pos + rem →
      σ_degs.getD (L.getD t 0) 0 = σ_degs.getD t 0)
    (hadj : ∀ a b, a < b → b < pos + rem → pos ≤ b →
      σ_adj (L.getD b 0) (L.getD a 0) = σ_adj b a) :
    L ∈ dfsAutList k σ_adj σ_degs rem pos cur := by
  induction rem generalizing pos cur with
  | zero =>
    simp only [dfsAutList, List.mem_singleton]
    have htake : L.take L.length = L := List.take_length
    rw [hL_len, Nat.add_zero] at htake
    rw [← htake, hL_take]
  | succ rem ih =>
    let u := L[pos]'(by omega)
    let cands := (List.range k).filter (fun x =>
      !cur.contains x && (σ_degs.getD x 0 == σ_degs.getD pos 0) && matchAutPrefix σ_adj pos x 0 cur)
    have hu_mem : u ∈ cands := by
      simp only [cands, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
        beq_iff_eq]
      refine ⟨hL_lt u (List.getElem_mem _), ⟨⟨?_, ?_⟩, ?_⟩⟩
      · by_contra huc_true
        have huc : u ∈ cur := List.contains_iff_mem.mp (Bool.eq_true_of_not_eq_false huc_true)
        rw [← hL_take] at huc
        obtain ⟨i, hi_len, hi_eq⟩ := List.getElem_of_mem huc
        rw [List.length_take] at hi_len
        rw [List.getElem_take] at hi_eq
        have hi_lt : i < L.length := by omega
        have heq := hL_nd.getElem_inj_iff.mp (hi_eq.trans rfl : L[i]'hi_lt = L[pos]'(by omega))
        omega
      · have hgd : L.getD pos 0 = u := by simp [List.getD, show pos < L.length by omega, u]
        have hdeg0 := hdeg pos (le_refl _) (by omega)
        rw [hgd] at hdeg0
        exact hdeg0
      · rw [matchAutPrefix_iff]
        intro a
        have ha_pos : a.1 < pos := by omega
        have hcur_a : cur[a.1]'a.isLt = L[a.1]'(by omega) := by
          have : cur[a.1]'a.isLt = (L.take pos)[a.1]'(by simp [hL_take]) := by
            simp [hL_take]
          rw [this, List.getElem_take]
        rw [hcur_a]
        have hget : L.getD pos 0 = u := by simp [List.getD, show pos < L.length by omega, u]
        have hgeta : L.getD a.1 0 = L[a.1]'(by omega) := by simp [List.getD, show a.1 < L.length by omega]
        have hadj_ap := hadj a.1 pos ha_pos (by omega) (le_refl _)
        rw [hget, hgeta] at hadj_ap
        simpa using hadj_ap
    simp only [dfsAutList]
    change L ∈ cands.flatMap (fun x => dfsAutList k σ_adj σ_degs rem (pos + 1) (cur ++ [x]))
    rw [List.mem_flatMap]
    refine ⟨u, hu_mem, ih (pos + 1) (cur ++ [u]) (by simp [hcur_len]) (by omega) ?_ ?_ ?_⟩
    · have htake_succ : L.take (pos + 1) = L.take pos ++ [u] := List.take_succ_eq_append_getElem (by omega)
      rw [htake_succ, hL_take]
    · intro t ht1 ht2
      exact hdeg t (by omega) (by omega)
    · intro a b hab hb1 hb2
      exact hadj a b hab (by omega) (by omega)

lemma findAuts_nodup (k : ℕ) (σ_adj : ℕ → ℕ → Bool) (σ_degs : List ℕ) :
    (findAuts k σ_adj σ_degs).Nodup :=
  (dfsAutList_sound_aux k σ_adj σ_degs k 0 [] rfl List.nodup_nil
    (fun _ h => by simp at h) (fun _ _ _ h => by omega)).1

lemma findAuts_sound {k cσ : ℕ} (σ_adj : ℕ → ℕ → Bool) (σ_degs : List ℕ)
    (hσ_adj : ∀ i < k, ∀ j < k, σ_adj i j = codeAdj cσ i j)
    {p : List ℕ} (hp : p ∈ findAuts k σ_adj σ_degs) :
    ∃ (hp_len : p.length = k), p.Nodup ∧ (∀ x ∈ p, x < k) ∧
      ∃ e : codeGraph k cσ ≃g codeGraph k cσ,
        ∀ i : Fin k, (e i).1 = p[i.1]'(by omega) := by
  obtain ⟨hp_len, hp_nd, hp_lt, _, hadj⟩ :=
    (dfsAutList_sound_aux k σ_adj σ_degs k 0 [] rfl List.nodup_nil
      (fun _ h => by simp at h) (fun _ _ _ h => by omega)).2 p hp
  simp only [zero_add] at hp_len hadj
  let f : Fin k → Fin k := fun i => ⟨p[i.1]'(by omega), hp_lt _ (List.getElem_mem _)⟩
  have hf_inj : Function.Injective f := fun i₁ i₂ heq => by
    have hval := hp_nd.getElem_inj_iff.mp (Fin.mk.inj heq)
    exact Fin.ext hval
  let e_fin : Fin k ≃ Fin k := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have he_adj : ∀ i j : Fin k, (codeGraph k cσ).Adj (e_fin i) (e_fin j) ↔ (codeGraph k cσ).Adj i j := by
    intro i j
    change codeAdj cσ (p[i.1]'(by omega)) (p[j.1]'(by omega)) = true ↔ codeAdj cσ i.1 j.1 = true
    have hgi : p.getD i.1 0 = p[i.1]'(by omega) := by simp [List.getD, hp_len, i.isLt]
    have hgj : p.getD j.1 0 = p[j.1]'(by omega) := by simp [List.getD, hp_len, j.isLt]
    rcases lt_trichotomy i.1 j.1 with hij | hij | hij
    · have h1 := hadj i.1 j.1 hij j.isLt
      rw [hgi, hgj, hσ_adj _ (hp_lt _ (List.getElem_mem _)) _ (hp_lt _ (List.getElem_mem _)),
        hσ_adj j.1 j.isLt i.1 i.isLt, codeAdj_symm cσ p[j.1] p[i.1], codeAdj_symm cσ j.1 i.1] at h1
      rw [h1]
    · have : i = j := Fin.ext hij
      subst this
      simp [codeAdj_irrefl]
    · have h1 := hadj j.1 i.1 hij i.isLt
      rw [hgi, hgj, hσ_adj _ (hp_lt _ (List.getElem_mem _)) _ (hp_lt _ (List.getElem_mem _)),
        hσ_adj i.1 i.isLt j.1 j.isLt] at h1
      rw [h1]
  exact ⟨hp_len, hp_nd, hp_lt, ⟨e_fin, fun {i j} => he_adj i j⟩, fun _ => rfl⟩

lemma findAuts_complete {k cσ : ℕ} (σ_adj : ℕ → ℕ → Bool) (σ_degs : List ℕ)
    (hσ_adj : ∀ i < k, ∀ j < k, σ_adj i j = codeAdj cσ i j)
    (hσ_degs : ∀ i : Fin k, σ_degs.getD i.1 0 = degOf (codeGraph k cσ) i)
    (e : codeGraph k cσ ≃g codeGraph k cσ) :
    (List.finRange k).map (fun i => (e i).1) ∈ findAuts k σ_adj σ_degs := by
  let L := (List.finRange k).map (fun i => (e i).1)
  refine dfsAutList_complete_aux k σ_adj σ_degs k 0 [] L rfl (by simp [L]) ?_ ?_ (by simp) ?_ ?_
  · exact List.Nodup.map (fun i j h => e.injective (Fin.ext h)) (List.nodup_finRange k)
  · intro x hx
    simp only [L, List.mem_map, List.mem_finRange, true_and] at hx
    rcases hx with ⟨i, rfl⟩
    exact (e i).isLt
  · intro t _ ht2
    have ht2' : t < k := by omega
    have hL_t : L.getD t 0 = (e ⟨t, ht2'⟩).1 := by simp [List.getD, L, ht2']
    rw [hL_t, hσ_degs (e ⟨t, ht2'⟩), hσ_degs ⟨t, ht2'⟩, degOf_iso _ _ e ⟨t, ht2'⟩]
  · intro a b hab hb _
    have hb' : b < k := by omega
    have ha' : a < k := by omega
    have hL_a : L.getD a 0 = (e ⟨a, ha'⟩).1 := by simp [List.getD, L, ha']
    have hL_b : L.getD b 0 = (e ⟨b, hb'⟩).1 := by simp [List.getD, L, hb']
    rw [hL_b, hL_a, hσ_adj _ (e ⟨b, hb'⟩).isLt _ (e ⟨a, ha'⟩).isLt, hσ_adj b hb' a ha']
    have he_adj := e.map_rel_iff (a := (⟨b, hb'⟩ : Fin k)) (b := (⟨a, ha'⟩ : Fin k))
    change (codeGraph k cσ).Adj (e ⟨b, hb'⟩) (e ⟨a, ha'⟩) ↔ (codeGraph k cσ).Adj ⟨b, hb'⟩ ⟨a, ha'⟩ at he_adj
    by_cases h : (codeGraph k cσ).Adj ⟨b, hb'⟩ ⟨a, ha'⟩
    · have h' := he_adj.mpr h
      change codeAdj cσ (e ⟨b, hb'⟩).1 (e ⟨a, ha'⟩).1 = true at h'
      change codeAdj cσ b a = true at h
      rw [h', h]
    · have h' : ¬ (codeGraph k cσ).Adj (e ⟨b, hb'⟩) (e ⟨a, ha'⟩) := fun h2 => h (he_adj.mp h2)
      have hc1 : codeAdj cσ (e ⟨b, hb'⟩).1 (e ⟨a, ha'⟩).1 = false := Bool.eq_false_iff.mpr h'
      have hc2 : codeAdj cσ b a = false := Bool.eq_false_iff.mpr h
      rw [hc1, hc2]


end SumSigAndRoot

section CombSymm

-- 3.1 Subset enumeration `chooseL` and embedding-sum bijections

def chooseL {α : Type*} : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | r + 1, x :: xs => (chooseL r xs).map (x :: ·) ++ chooseL (r + 1) xs

lemma mem_chooseL_length {α : Type*} {r : ℕ} {xs L : List α} (hL : L ∈ chooseL r xs) :
    L.length = r := by
  induction xs generalizing r L with
  | nil =>
    cases r with
    | zero =>
      simp only [chooseL, List.mem_singleton] at hL
      subst hL; rfl
    | succ r => simp [chooseL] at hL
  | cons x xs ih =>
    cases r with
    | zero =>
      simp only [chooseL, List.mem_singleton] at hL
      subst hL; rfl
    | succ r =>
      simp only [chooseL, List.mem_append, List.mem_map] at hL
      rcases hL with ⟨L', hL', rfl⟩ | hL
      · simp [ih hL']
      · exact ih hL

lemma mem_chooseL_sublist {α : Type*} {r : ℕ} {xs L : List α} (hL : L ∈ chooseL r xs) :
    L.Sublist xs := by
  induction xs generalizing r L with
  | nil =>
    cases r with
    | zero =>
      simp only [chooseL, List.mem_singleton] at hL
      subst hL; exact List.Sublist.refl _
    | succ r => simp [chooseL] at hL
  | cons x xs ih =>
    cases r with
    | zero =>
      simp only [chooseL, List.mem_singleton] at hL
      subst hL; exact List.nil_sublist _
    | succ r =>
      simp only [chooseL, List.mem_append, List.mem_map] at hL
      rcases hL with ⟨L', hL', rfl⟩ | hL
      · exact List.Sublist.cons_cons x (ih hL')
      · exact List.Sublist.cons x (ih hL)

lemma mem_chooseL_subset {α : Type*} {r : ℕ} {xs L : List α} (hL : L ∈ chooseL r xs) :
    L ⊆ xs :=
  (mem_chooseL_sublist hL).subset

lemma mem_chooseL_nodup {α : Type*} {r : ℕ} {xs L : List α} (hnd : xs.Nodup)
    (hL : L ∈ chooseL r xs) : L.Nodup :=
  hnd.sublist (mem_chooseL_sublist hL)

lemma chooseL_map {α β : Type*} (f : α → β) (r : ℕ) (xs : List α) :
    chooseL r (xs.map f) = (chooseL r xs).map (List.map f) := by
  induction xs generalizing r with
  | nil =>
    cases r <;> simp [chooseL]
  | cons x xs ih =>
    cases r with
    | zero => simp [chooseL]
    | succ r =>
      simp only [List.map_cons, chooseL, List.map_append, List.map_map, ih r, ih (r + 1)]
      rfl

lemma chooseL_nodup {α : Type*} {r : ℕ} {xs : List α} (hnd : xs.Nodup) :
    (chooseL r xs).Nodup := by
  induction xs generalizing r with
  | nil =>
    cases r <;> simp [chooseL]
  | cons x xs ih =>
    cases r with
    | zero => simp [chooseL]
    | succ r =>
      simp only [List.nodup_cons] at hnd
      rcases hnd with ⟨hx_nmem, hnd_xs⟩
      simp only [chooseL]
      rw [List.nodup_append]
      refine ⟨(ih hnd_xs).map (fun L₁ L₂ h => List.cons.inj h |>.2), ih hnd_xs, ?_⟩
      intro L₁ hL₁ L₂ hL₂ heq
      simp only [List.mem_map] at hL₁
      rcases hL₁ with ⟨L₁', _, rfl⟩
      have hx_mem : x ∈ x :: L₁' := List.mem_cons_self
      rw [heq] at hx_mem
      exact hx_nmem (mem_chooseL_subset hL₂ hx_mem)

lemma chooseL_toFinset_inj {α : Type*} [DecidableEq α] {r : ℕ} {xs L₁ L₂ : List α}
    (hnd : xs.Nodup) (hL₁ : L₁ ∈ chooseL r xs) (hL₂ : L₂ ∈ chooseL r xs)
    (heq : L₁.toFinset = L₂.toFinset) : L₁ = L₂ := by
  induction xs generalizing r L₁ L₂ with
  | nil =>
    cases r with
    | zero =>
      simp only [chooseL, List.mem_singleton] at hL₁ hL₂
      rw [hL₁, hL₂]
    | succ r => simp [chooseL] at hL₁
  | cons x xs ih =>
    cases r with
    | zero =>
      simp only [chooseL, List.mem_singleton] at hL₁ hL₂
      rw [hL₁, hL₂]
    | succ r =>
      simp only [List.nodup_cons] at hnd
      rcases hnd with ⟨hx_nmem, hnd_xs⟩
      simp only [chooseL, List.mem_append, List.mem_map] at hL₁ hL₂
      rcases hL₁ with ⟨L₁', hL₁', rfl⟩ | hL₁ <;> rcases hL₂ with ⟨L₂', hL₂', rfl⟩ | hL₂
      · have hx1 : x ∉ L₁'.toFinset := by simpa using fun hm => hx_nmem (mem_chooseL_subset hL₁' hm)
        have hx2 : x ∉ L₂'.toFinset := by simpa using fun hm => hx_nmem (mem_chooseL_subset hL₂' hm)
        have hfs : L₁'.toFinset = L₂'.toFinset := by
          have h1 : (x :: L₁').toFinset.erase x = (x :: L₂').toFinset.erase x := congrArg (fun S => S.erase x) heq
          rw [List.toFinset_cons, List.toFinset_cons, Finset.erase_insert hx1, Finset.erase_insert hx2] at h1
          exact h1
        exact congrArg (x :: ·) (ih hnd_xs hL₁' hL₂' hfs)
      · exfalso
        have hx_in : x ∈ L₂.toFinset := by
          rw [← heq]; simp
        exact hx_nmem (mem_chooseL_subset hL₂ (List.mem_toFinset.mp hx_in))
      · exfalso
        have hx_in : x ∈ L₁.toFinset := by
          rw [heq]; simp
        exact hx_nmem (mem_chooseL_subset hL₁ (List.mem_toFinset.mp hx_in))
      · exact ih hnd_xs hL₁ hL₂ heq

lemma exists_mem_chooseL_of_subset {α : Type*} [DecidableEq α] {r : ℕ} {xs : List α}
    (hnd : xs.Nodup) (S : Finset α) (hS_sub : S ⊆ xs.toFinset) (hS_card : S.card = r) :
    ∃ L ∈ chooseL r xs, L.toFinset = S := by
  induction xs generalizing r S with
  | nil =>
    simp only [List.toFinset_nil, Finset.subset_empty] at hS_sub
    subst hS_sub
    simp only [Finset.card_empty] at hS_card
    subst hS_card
    exact ⟨[], by simp [chooseL], rfl⟩
  | cons x xs ih =>
    cases r with
    | zero =>
      have hS0 : S = ∅ := Finset.card_eq_zero.mp hS_card
      subst hS0
      exact ⟨[], by simp [chooseL], rfl⟩
    | succ r =>
      simp only [List.nodup_cons] at hnd
      rcases hnd with ⟨hx_nmem, hnd_xs⟩
      by_cases hxS : x ∈ S
      · have hsub' : S.erase x ⊆ xs.toFinset := by
          intro y hy
          rw [Finset.mem_erase] at hy
          have hy2 := hS_sub hy.2
          simp only [List.toFinset_cons, Finset.mem_insert] at hy2
          rcases hy2 with rfl | hy2
          · exact absurd rfl hy.1
          · exact hy2
        have hcard' : (S.erase x).card = r := by
          rw [Finset.card_erase_of_mem hxS, hS_card]; simp
        obtain ⟨L', hL', hL'_fs⟩ := ih hnd_xs (S.erase x) hsub' hcard'
        refine ⟨x :: L', ?_, ?_⟩
        · simp only [chooseL, List.mem_append, List.mem_map]
          left; exact ⟨L', hL', rfl⟩
        · simp [List.toFinset_cons, hL'_fs, Finset.insert_erase hxS]
      · have hsub' : S ⊆ xs.toFinset := by
          intro y hy
          have hy2 := hS_sub hy
          simp only [List.toFinset_cons, Finset.mem_insert] at hy2
          rcases hy2 with rfl | hy2
          · exact absurd hy hxS
          · exact hy2
        obtain ⟨L, hL, hL_fs⟩ := ih hnd_xs S hsub' hS_card
        refine ⟨L, ?_, hL_fs⟩
        simp only [chooseL, List.mem_append]; right; exact hL

def embOfList {α : Type*} {r : ℕ} (xs L : List α)
    (hL_len : L.length = r) (hL_nd : L.Nodup) (hL_sub : L ⊆ xs) :
    Fin r ↪ {x : α // x ∈ xs} where
  toFun i := ⟨L[i.1]'(by omega), hL_sub (List.getElem_mem _)⟩
  inj' i₁ i₂ heq := Fin.ext (hL_nd.getElem_inj_iff.mp (congrArg Subtype.val heq))

def embOfChooseL {α : Type*} {r : ℕ} (xs : List α) (hnd : xs.Nodup)
    (L : {L : List α // L ∈ chooseL r xs}) : Fin r ↪ {x : α // x ∈ xs} :=
  embOfList xs L.1 (mem_chooseL_length L.2) (mem_chooseL_nodup hnd L.2) (mem_chooseL_subset L.2)

@[simp] lemma embOfList_apply {α : Type*} {r : ℕ} (xs L : List α)
    (hL_len : L.length = r) (hL_nd : L.Nodup) (hL_sub : L ⊆ xs) (i : Fin r) :
    (embOfList xs L hL_len hL_nd hL_sub i).1 = L[i.1]'(by omega) := rfl

lemma embOfChooseL_image {α : Type*} [DecidableEq α] {r : ℕ} (xs : List α) (hnd : xs.Nodup)
    (L : {L : List α // L ∈ chooseL r xs}) :
    Finset.univ.image (fun i => (embOfChooseL xs hnd L i).1) = L.1.toFinset := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, embOfChooseL, embOfList_apply,
    List.mem_toFinset]
  constructor
  · rintro ⟨i, rfl⟩; exact List.getElem_mem _
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨i, by have := mem_chooseL_length L.2; omega⟩, rfl⟩

noncomputable def finEmbEquivChooseL {α : Type*} [DecidableEq α] (r : ℕ) (xs : List α)
    (hnd : xs.Nodup) :
    (Fin r ↪ {x : α // x ∈ xs}) ≃ Σ L : {L : List α // L ∈ chooseL r xs}, Equiv.Perm (Fin r) :=
  { toFun := fun η =>
      let S : Finset α := Finset.univ.image (fun i => (η i).1)
      have hS_sub : S ⊆ xs.toFinset := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
        exact List.mem_toFinset.mpr (η i).2
      have hS_card : S.card = r := by
        rw [Finset.card_image_of_injective _ (fun i j h => η.injective (Subtype.ext h)),
          Finset.card_univ, Fintype.card_fin]
      let ex := exists_mem_chooseL_of_subset hnd S hS_sub hS_card
      let L : {L : List α // L ∈ chooseL r xs} := ⟨Classical.choose ex, (Classical.choose_spec ex).1⟩
      have hL_fs : L.1.toFinset = S := (Classical.choose_spec ex).2
      have hL_len : L.1.length = r := mem_chooseL_length L.2
      have hmem_L : ∀ i : Fin r, (η i).1 ∈ L.1 := fun i => by
        rw [← List.mem_toFinset, hL_fs]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      let g : Fin r → Fin r := fun i =>
        ⟨L.1.idxOf (η i).1, by
          have := List.idxOf_lt_length_iff.mpr (hmem_L i)
          omega⟩
      have hg_get : ∀ i : Fin r, L.1[(g i).1]'(by omega) = (η i).1 := fun i =>
        List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem_L i))
      have hg_inj : Function.Injective g := fun i₁ i₂ heq => by
        have h1 := hg_get i₁
        have h2 := hg_get i₂
        have hv : (g i₁).1 = (g i₂).1 := congrArg Fin.val heq
        have heq_val : (η i₁).1 = (η i₂).1 := by
          calc (η i₁).1 = L.1[(g i₁).1]'(by omega) := h1.symm
            _ = L.1[(g i₂).1]'(by omega) := by congr 1
            _ = (η i₂).1 := h2
        exact η.injective (Subtype.ext heq_val)
      ⟨L, Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)⟩
    invFun := fun ⟨L, τ⟩ => (τ.toEmbedding).trans (embOfChooseL xs hnd L)
    left_inv := fun η => by
      ext i
      dsimp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.ofBijective_apply,
        embOfChooseL, embOfList_apply]
      let S : Finset α := Finset.univ.image (fun i => (η i).1)
      have hS_sub : S ⊆ xs.toFinset := fun y hy => by
        rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        exact List.mem_toFinset.mpr (η j).2
      have hS_card : S.card = r := by
        rw [Finset.card_image_of_injective _ (fun a b h => η.injective (Subtype.ext h)),
          Finset.card_univ, Fintype.card_fin]
      let ex := exists_mem_chooseL_of_subset hnd S hS_sub hS_card
      have hmem : (η i).1 ∈ Classical.choose ex := by
        rw [← List.mem_toFinset, (Classical.choose_spec ex).2]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)
    right_inv := fun ⟨L, τ⟩ => by
      dsimp only
      let η := (τ.toEmbedding).trans (embOfChooseL xs hnd L)
      let S : Finset α := Finset.univ.image (fun i => (η i).1)
      have hS_eq : S = L.1.toFinset := by
        ext x
        simp only [S, η, Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding, embOfChooseL, embOfList_apply, List.mem_toFinset]
        constructor
        · rintro ⟨i, rfl⟩; exact List.getElem_mem _
        · intro hx
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
          have hlen := mem_chooseL_length L.2
          exact ⟨τ.symm ⟨j, by omega⟩, by simp⟩
      have hS_sub : S ⊆ xs.toFinset := fun y hy => by
        rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        exact List.mem_toFinset.mpr (η j).2
      have hS_card : S.card = r := by
        rw [Finset.card_image_of_injective _ (fun a b h => η.injective (Subtype.ext h)),
          Finset.card_univ, Fintype.card_fin]
      let ex := exists_mem_chooseL_of_subset hnd S hS_sub hS_card
      let L' : {L : List α // L ∈ chooseL r xs} := ⟨Classical.choose ex, (Classical.choose_spec ex).1⟩
      have hL'_eq : L' = L := by
        apply Subtype.ext
        exact chooseL_toFinset_inj hnd L'.2 L.2 ((Classical.choose_spec ex).2.trans hS_eq)
      let g : Fin r → Fin r := fun i =>
        ⟨L'.1.idxOf (η i).1, by
          have hmem : (η i).1 ∈ L'.1 := by
            rw [← List.mem_toFinset, (Classical.choose_spec ex).2, hS_eq]
            dsimp only [η, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, embOfChooseL,
              embOfList_apply]
            exact List.mem_toFinset.mpr (List.getElem_mem _)
          have hlt := List.idxOf_lt_length_iff.mpr hmem
          have hlen := mem_chooseL_length L'.2
          omega⟩
      have hg_get : ∀ i : Fin r, L'.1[(g i).1]'(by have := mem_chooseL_length L'.2; omega) = (η i).1 := fun i =>
        List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (by
          rw [← List.mem_toFinset, (Classical.choose_spec ex).2, hS_eq]
          dsimp only [η, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, embOfChooseL, embOfList_apply]
          exact List.mem_toFinset.mpr (List.getElem_mem _)))
      have hg_inj : Function.Injective g := fun i₁ i₂ heq => by
        have h1 := hg_get i₁
        have h2 := hg_get i₂
        have hv : (g i₁).1 = (g i₂).1 := congrArg Fin.val heq
        have heq_val : (η i₁).1 = (η i₂).1 := by
          calc (η i₁).1 = L'.1[(g i₁).1]'(by have := mem_chooseL_length L'.2; omega) := h1.symm
            _ = L'.1[(g i₂).1]'(by have := mem_chooseL_length L'.2; omega) := by congr 1
            _ = (η i₂).1 := h2
        exact η.injective (Subtype.ext heq_val)
      let π := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
      have hτ_eq : π = τ := Equiv.ext fun i => Fin.ext (by
        change (L'.1.idxOf (η i).1) = (τ i).1
        have hL'_val : L'.1 = L.1 := congrArg Subtype.val hL'_eq
        rw [hL'_val]
        dsimp only [η, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, embOfChooseL,
          embOfList_apply]
        have hnd_L := mem_chooseL_nodup hnd L.2
        have hlen := mem_chooseL_length L.2
        exact List.Nodup.idxOf_getElem hnd_L (τ i).1 (by omega))
      change (⟨L', π⟩ : Σ _ : {L : List α // L ∈ chooseL r xs}, Equiv.Perm (Fin r)) = ⟨L, τ⟩
      rw [hτ_eq, hL'_eq] }

lemma list_attach_sum_eq_fintype_sum {β γ : Type*} [DecidableEq β] [AddCommMonoid γ]
    (ls : List β) (hnd : ls.Nodup) (g : {x : β // x ∈ ls} → γ) :
    ∑ x : {x : β // x ∈ ls}, g x = (ls.attach.map g).sum := by
  have huniv : ls.attach.toFinset = (Finset.univ : Finset {x : β // x ∈ ls}) := by
    ext ⟨x, hx⟩; simp
  rw [← huniv, List.sum_toFinset _ (List.nodup_attach.mpr hnd)]

lemma sum_fin_emb_eq_chooseL {α : Type*} [DecidableEq α] (r : ℕ) (xs : List α) (hnd : xs.Nodup)
    (f : (Fin r ↪ {x : α // x ∈ xs}) → ℚ) :
    (∑ η : Fin r ↪ {x : α // x ∈ xs}, f η) =
      ((chooseL r xs).attach.map (fun L =>
        ∑ τ : Equiv.Perm (Fin r), f ((τ.toEmbedding).trans (embOfChooseL xs hnd L)))).sum := by
  rw [Fintype.sum_equiv (finEmbEquivChooseL r xs hnd) f
    (fun ⟨L, τ⟩ => f ((τ.toEmbedding).trans (embOfChooseL xs hnd L))) (fun η => by
      have hinv := (finEmbEquivChooseL r xs hnd).left_inv η
      dsimp only [finEmbEquivChooseL] at hinv ⊢
      exact congrArg f hinv.symm)]
  rw [Fintype.sum_sigma]
  exact list_attach_sum_eq_fintype_sum (chooseL r xs) (chooseL_nodup hnd) _

lemma sum_fin_emb_eq_chooseL_inv {α : Type*} [DecidableEq α] (r : ℕ) (xs : List α) (hnd : xs.Nodup)
    (f : (Fin r ↪ {x : α // x ∈ xs}) → ℚ)
    (hinv : ∀ (τ : Equiv.Perm (Fin r)) (η : Fin r ↪ {x : α // x ∈ xs}),
      f ((τ.toEmbedding).trans η) = f η) :
    (∑ η : Fin r ↪ {x : α // x ∈ xs}, f η) =
      (Nat.factorial r : ℚ) * ((chooseL r xs).attach.map (fun L => f (embOfChooseL xs hnd L))).sum := by
  rw [sum_fin_emb_eq_chooseL r xs hnd f]
  have h1 : ∀ L : {L : List α // L ∈ chooseL r xs},
      (∑ τ : Equiv.Perm (Fin r), f ((τ.toEmbedding).trans (embOfChooseL xs hnd L))) =
        (Nat.factorial r : ℚ) * f (embOfChooseL xs hnd L) := fun L => by
    simp_rw [hinv _ (embOfChooseL xs hnd L), Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
  have hmap : (chooseL r xs).attach.map (fun L =>
      ∑ τ : Equiv.Perm (Fin r), f ((τ.toEmbedding).trans (embOfChooseL xs hnd L))) =
      (chooseL r xs).attach.map (fun L => (Nat.factorial r : ℚ) * f (embOfChooseL xs hnd L)) :=
    List.map_congr_left fun L _ => h1 L
  rw [hmap, List.sum_map_mul_left]

lemma sum_fin_emb_eq_chooseL_list {α : Type*} [DecidableEq α] (r : ℕ) (xs : List α) (hnd : xs.Nodup)
    (f : (Fin r ↪ {x : α // x ∈ xs}) → ℚ)
    (fL : List α → ℚ)
    (hfL : ∀ L : {L : List α // L ∈ chooseL r xs}, f (embOfChooseL xs hnd L) = fL L.1)
    (hinv : ∀ (τ : Equiv.Perm (Fin r)) (η : Fin r ↪ {x : α // x ∈ xs}),
      f ((τ.toEmbedding).trans η) = f η) :
    (∑ η : Fin r ↪ {x : α // x ∈ xs}, f η) =
      (Nat.factorial r : ℚ) * ((chooseL r xs).map fL).sum := by
  rw [sum_fin_emb_eq_chooseL_inv r xs hnd f hinv]
  congr 1
  have hmap : (chooseL r xs).attach.map (fun L => f (embOfChooseL xs hnd L)) =
      (chooseL r xs).attach.map (fun L => fL L.1) :=
    List.map_congr_left fun L _ => hfL L
  rw [hmap]
  simp [List.map_attach_eq_pmap]

-- Disjoint pair equivalence `Fin (r + r) ↪ U`
def embTailR (r : ℕ) {U : Type*} (η : Fin (r + r) ↪ U) : Fin r ↪ U where
  toFun j := η ⟨r + j.1, by omega⟩
  inj' j₁ j₂ h := Fin.ext (by have := Fin.mk.inj (η.injective h); omega)

@[simp] lemma embTailR_apply (r : ℕ) {U : Type*} (η : Fin (r + r) ↪ U) (j : Fin r) :
    embTailR r η j = η ⟨r + j.1, by omega⟩ := rfl

def finEmbSplitPairEquiv (r : ℕ) {U : Type*} [DecidableEq U] :
    (Fin (r + r) ↪ U) ≃
      {p : (Fin r ↪ U) × (Fin r ↪ U) // Disjoint (Finset.univ.image p.1) (Finset.univ.image p.2)} where
  toFun η :=
    ⟨(embTake r (r + r) (by omega) η, embTailR r η), by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j, _, hij⟩
      have := Fin.mk.inj (η.injective hij)
      omega⟩
  invFun p :=
    { toFun := fun i => if hi : i.1 < r then p.1.1 ⟨i.1, hi⟩ else p.1.2 ⟨i.1 - r, by omega⟩
      inj' := fun i₁ i₂ hij => by
        by_cases h1 : i₁.1 < r <;> by_cases h2 : i₂.1 < r
        · simp only [h1, h2, ↓reduceDIte] at hij
          exact Fin.ext (Fin.mk.inj (p.1.1.injective hij))
        · simp only [h1, h2, ↓reduceDIte] at hij
          exfalso
          exact Finset.disjoint_left.mp p.2
            (Finset.mem_image.mpr ⟨⟨i₁.1, h1⟩, Finset.mem_univ _, rfl⟩)
            (Finset.mem_image.mpr ⟨⟨i₂.1 - r, by omega⟩, Finset.mem_univ _, hij.symm⟩)
        · simp only [h1, h2, ↓reduceDIte] at hij
          exfalso
          exact Finset.disjoint_left.mp p.2
            (Finset.mem_image.mpr ⟨⟨i₂.1, h2⟩, Finset.mem_univ _, rfl⟩)
            (Finset.mem_image.mpr ⟨⟨i₁.1 - r, by omega⟩, Finset.mem_univ _, hij⟩)
        · simp only [h1, h2, ↓reduceDIte] at hij
          have := Fin.mk.inj (p.1.2.injective hij)
          exact Fin.ext (by omega) }
  left_inv η := by
    ext i
    by_cases hi : i.1 < r
    · simp [hi]
    · simp [hi, show r + (i.1 - r) = i.1 by omega]
  right_inv p := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · apply Function.Embedding.ext; intro j
      change (if hi : j.1 < r then p.1.1 ⟨j.1, hi⟩ else p.1.2 ⟨j.1 - r, by omega⟩) = p.1.1 j
      simp [j.isLt]
    · apply Function.Embedding.ext; intro j
      change (if hi : r + j.1 < r then p.1.1 ⟨r + j.1, hi⟩ else p.1.2 ⟨(r + j.1) - r, by omega⟩) = p.1.2 j
      have hnot : ¬ (r + j.1 < r) := by omega
      simp [hnot]

lemma list_map_attach_val {β γ : Type*} (l : List β) (f : β → γ) :
    l.attach.map (fun x => f x.1) = l.map f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    congr 1

lemma sum_disj_pairs_eq_chooseL {α : Type*} [DecidableEq α] (r : ℕ) (xs : List α) (hnd : xs.Nodup)
    (g : (Fin r ↪ {x : α // x ∈ xs}) → (Fin r ↪ {x : α // x ∈ xs}) → ℚ)
    (hgL : List α → List α → ℚ)
    (h_eq : ∀ (L₁ : {L : List α // L ∈ chooseL r xs}) (L₂ : {L : List α // L ∈ chooseL r xs}),
      Disjoint L₁.1.toFinset L₂.1.toFinset →
      g (embOfChooseL xs hnd L₁) (embOfChooseL xs hnd L₂) = hgL L₁.1 L₂.1)
    (hinv1 : ∀ (τ : Equiv.Perm (Fin r)) A B, g ((τ.toEmbedding).trans A) B = g A B)
    (hinv2 : ∀ (τ : Equiv.Perm (Fin r)) A B, g A ((τ.toEmbedding).trans B) = g A B) :
    (∑ η : Fin (r + r) ↪ {x : α // x ∈ xs}, g (embTake r (r + r) (by omega) η) (embTailR r η)) =
      ((Nat.factorial r) ^ 2 : ℚ) *
        ((chooseL r xs).map (fun L₁ =>
          ((chooseL r xs).map (fun L₂ =>
            if Disjoint L₁.toFinset L₂.toFinset then hgL L₁ L₂ else 0)).sum)).sum := by
  let U := {x : α // x ∈ xs}
  rw [Fintype.sum_equiv (finEmbSplitPairEquiv r)
    (fun η => g (embTake r (r + r) (by omega) η) (embTailR r η))
    (fun p => g p.1.1 p.1.2) (fun η => rfl)]
  have hsum_sub :
      (∑ p : {p : (Fin r ↪ U) × (Fin r ↪ U) //
          Disjoint (Finset.univ.image p.1) (Finset.univ.image p.2)}, g p.1.1 p.1.2) =
        ∑ A : Fin r ↪ U, ∑ B : Fin r ↪ U,
          if Disjoint (Finset.univ.image A) (Finset.univ.image B) then g A B else 0 := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun p : (Fin r ↪ U) × (Fin r ↪ U) =>
      Disjoint (Finset.univ.image p.1) (Finset.univ.image p.2)) (fun _ => by simp) (fun p => g p.1 p.2),
      Finset.sum_filter, Fintype.sum_prod_type]
  rw [hsum_sub]
  have him_disj : ∀ (A B : Fin r ↪ U),
      Disjoint (Finset.univ.image A) (Finset.univ.image B) ↔
        Disjoint (Finset.univ.image (fun i => (A i).1)) (Finset.univ.image (fun i => (B i).1)) := by
    intro A B
    simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro h x ⟨i, rfl⟩ ⟨j, hj⟩
      exact h ⟨i, rfl⟩ ⟨j, Subtype.ext hj⟩
    · rintro h ⟨x, hx⟩ ⟨i, hi⟩ ⟨j, hj⟩
      exact h ⟨i, congrArg Subtype.val hi⟩ ⟨j, congrArg Subtype.val hj⟩
  have hinner : ∀ A : Fin r ↪ U,
      (∑ B : Fin r ↪ U, if Disjoint (Finset.univ.image A) (Finset.univ.image B) then g A B else 0) =
        (Nat.factorial r : ℚ) * ((chooseL r xs).attach.map (fun L₂ =>
          if Disjoint (Finset.univ.image (fun i => (A i).1)) L₂.1.toFinset then
            g A (embOfChooseL xs hnd L₂) else 0)).sum := by
    intro A
    refine sum_fin_emb_eq_chooseL_inv r xs hnd
      (fun B => if Disjoint (Finset.univ.image A) (Finset.univ.image B) then g A B else 0) ?_ |>.trans ?_
    · intro τ B
      have him : Finset.univ.image ((τ.toEmbedding).trans B) = Finset.univ.image B := by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding]
        exact ⟨fun ⟨i, hi⟩ => ⟨τ i, hi⟩, fun ⟨j, hj⟩ => ⟨τ.symm j, by simpa using hj⟩⟩
      simp only [him, hinv2]
    · congr 1
      refine congrArg List.sum (List.map_congr_left fun L₂ _ => ?_)
      simp only [him_disj A (embOfChooseL xs hnd L₂), embOfChooseL_image xs hnd L₂]
  simp_rw [hinner, ← Finset.mul_sum]
  rw [sq, mul_assoc]
  congr 1
  have houter := sum_fin_emb_eq_chooseL_inv r xs hnd
    (fun A => ((chooseL r xs).attach.map (fun L₂ =>
      if Disjoint (Finset.univ.image (fun i => (A i).1)) L₂.1.toFinset then
        g A (embOfChooseL xs hnd L₂) else 0)).sum) ?_
  · rw [houter]
    have hmap1 : (chooseL r xs).attach.map (fun L₁ =>
        ((chooseL r xs).attach.map (fun L₂ =>
          if Disjoint (Finset.univ.image (fun i => (embOfChooseL xs hnd L₁ i).1)) L₂.1.toFinset then
            g (embOfChooseL xs hnd L₁) (embOfChooseL xs hnd L₂) else 0)).sum) =
        (chooseL r xs).map (fun L₁ =>
          ((chooseL r xs).map (fun L₂ =>
            if Disjoint L₁.toFinset L₂.toFinset then hgL L₁ L₂ else 0)).sum) := by
      have h1 : (chooseL r xs).attach.map (fun L₁ =>
          ((chooseL r xs).attach.map (fun L₂ =>
            if Disjoint (Finset.univ.image (fun i => (embOfChooseL xs hnd L₁ i).1)) L₂.1.toFinset then
              g (embOfChooseL xs hnd L₁) (embOfChooseL xs hnd L₂) else 0)).sum) =
          (chooseL r xs).attach.map (fun L₁ =>
            ((chooseL r xs).map (fun L₂ =>
              if Disjoint L₁.1.toFinset L₂.toFinset then hgL L₁.1 L₂ else 0)).sum) := by
        refine List.map_congr_left fun L₁ _ => congrArg List.sum ?_
        have h2 : (chooseL r xs).attach.map (fun L₂ =>
            if Disjoint (Finset.univ.image (fun i => (embOfChooseL xs hnd L₁ i).1)) L₂.1.toFinset then
              g (embOfChooseL xs hnd L₁) (embOfChooseL xs hnd L₂) else 0) =
            (chooseL r xs).attach.map (fun L₂ =>
              if Disjoint L₁.1.toFinset L₂.1.toFinset then hgL L₁.1 L₂.1 else 0) := by
          refine List.map_congr_left fun L₂ _ => ?_
          simp only [embOfChooseL_image xs hnd L₁]
          by_cases hdisj : Disjoint L₁.1.toFinset L₂.1.toFinset
          · simp [hdisj, h_eq L₁ L₂ hdisj]
          · simp [hdisj]
        rw [h2]
        exact list_map_attach_val (chooseL r xs) (fun L₂ => if Disjoint L₁.1.toFinset L₂.toFinset then hgL L₁.1 L₂ else 0)
      rw [h1]
      exact list_map_attach_val (chooseL r xs) (fun L₁ => ((chooseL r xs).map (fun L₂ => if Disjoint L₁.toFinset L₂.toFinset then hgL L₁ L₂ else 0)).sum)
    rw [hmap1]
  · intro τ A
    have him1 : Finset.univ.image (fun i => (((τ.toEmbedding).trans A) i).1) =
        Finset.univ.image (fun i => (A i).1) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding]
      exact ⟨fun ⟨i, hi⟩ => ⟨τ i, hi⟩, fun ⟨j, hj⟩ => ⟨τ.symm j, by simpa using hj⟩⟩
    congr 1
    refine List.map_congr_left fun L₂ _ => ?_
    simp only [him1, hinv1]

-- Disjoint triple equivalence `Fin (r + r + 2) ↪ U`
def embTail2OfTriple (r : ℕ) {U : Type*} (η : Fin (r + r + 2) ↪ U) : Fin 2 ↪ U where
  toFun j := η ⟨r + r + j.1, by omega⟩
  inj' j₁ j₂ h := Fin.ext (by have := Fin.mk.inj (η.injective h); omega)

@[simp] lemma embTail2OfTriple_apply (r : ℕ) {U : Type*} (η : Fin (r + r + 2) ↪ U) (j : Fin 2) :
    embTail2OfTriple r η j = η ⟨r + r + j.1, by omega⟩ := rfl

def finEmbSplitTripleEquiv (r : ℕ) {U : Type*} [DecidableEq U] :
    (Fin (r + r + 2) ↪ U) ≃
      {p : (Fin (r + r) ↪ U) × (Fin 2 ↪ U) // Disjoint (Finset.univ.image p.1) (Finset.univ.image p.2)} where
  toFun η :=
    ⟨(embTake (r + r) (r + r + 2) (by omega) η, embTail2OfTriple r η), by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j, _, hij⟩
      have := Fin.mk.inj (η.injective hij)
      omega⟩
  invFun p :=
    { toFun := fun i => if hi : i.1 < r + r then p.1.1 ⟨i.1, hi⟩ else p.1.2 ⟨i.1 - (r + r), by omega⟩
      inj' := fun i₁ i₂ hij => by
        by_cases h1 : i₁.1 < r + r <;> by_cases h2 : i₂.1 < r + r
        · simp only [h1, h2, ↓reduceDIte] at hij
          exact Fin.ext (Fin.mk.inj (p.1.1.injective hij))
        · simp only [h1, h2, ↓reduceDIte] at hij
          exfalso
          exact Finset.disjoint_left.mp p.2
            (Finset.mem_image.mpr ⟨⟨i₁.1, h1⟩, Finset.mem_univ _, rfl⟩)
            (Finset.mem_image.mpr ⟨⟨i₂.1 - (r + r), by omega⟩, Finset.mem_univ _, hij.symm⟩)
        · simp only [h1, h2, ↓reduceDIte] at hij
          exfalso
          exact Finset.disjoint_left.mp p.2
            (Finset.mem_image.mpr ⟨⟨i₂.1, h2⟩, Finset.mem_univ _, rfl⟩)
            (Finset.mem_image.mpr ⟨⟨i₁.1 - (r + r), by omega⟩, Finset.mem_univ _, hij⟩)
        · simp only [h1, h2, ↓reduceDIte] at hij
          have := Fin.mk.inj (p.1.2.injective hij)
          exact Fin.ext (by omega) }
  left_inv η := by
    ext i
    by_cases hi : i.1 < r + r
    · simp [hi]
    · simp [hi, show r + r + (i.1 - (r + r)) = i.1 by omega]
  right_inv p := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · apply Function.Embedding.ext; intro j
      change (if hi : j.1 < r + r then p.1.1 ⟨j.1, hi⟩ else p.1.2 ⟨j.1 - (r + r), by omega⟩) = p.1.1 j
      simp [j.isLt]
    · apply Function.Embedding.ext; intro j
      change (if hi : r + r + j.1 < r + r then p.1.1 ⟨r + r + j.1, hi⟩ else p.1.2 ⟨(r + r + j.1) - (r + r), by omega⟩) = p.1.2 j
      have hnot : ¬ (r + r + j.1 < r + r) := by omega
      simp [hnot]

lemma sum_disj_triples_eq_chooseL {α : Type*} [DecidableEq α] (r : ℕ) (xs : List α) (hnd : xs.Nodup)
    (g : (Fin r ↪ {x : α // x ∈ xs}) → (Fin r ↪ {x : α // x ∈ xs}) → ℚ)
    (w : (Fin 2 ↪ {x : α // x ∈ xs}) → ℚ)
    (hgL : List α → List α → ℚ)
    (hwL : List α → ℚ)
    (h_eq : ∀ (L₁ : {L : List α // L ∈ chooseL r xs}) (L₂ : {L : List α // L ∈ chooseL r xs}),
      Disjoint L₁.1.toFinset L₂.1.toFinset →
      g (embOfChooseL xs hnd L₁) (embOfChooseL xs hnd L₂) = hgL L₁.1 L₂.1)
    (hw_eq : ∀ (P : {P : List α // P ∈ chooseL 2 xs}), w (embOfChooseL xs hnd P) = hwL P.1)
    (hinv1 : ∀ (τ : Equiv.Perm (Fin r)) A B, g ((τ.toEmbedding).trans A) B = g A B)
    (hinv2 : ∀ (τ : Equiv.Perm (Fin r)) A B, g A ((τ.toEmbedding).trans B) = g A B)
    (hwinv : ∀ (τ : Equiv.Perm (Fin 2)) P, w ((τ.toEmbedding).trans P) = w P) :
    (∑ η : Fin (r + r + 2) ↪ {x : α // x ∈ xs},
      g (embTake r (r + r) (by omega) (embTake (r + r) (r + r + 2) (by omega) η))
        (embTailR r (embTake (r + r) (r + r + 2) (by omega) η)) *
      w (embTail2OfTriple r η)) =
      (2 * (Nat.factorial r) ^ 2 : ℚ) *
        ((chooseL r xs).map (fun L₁ =>
          ((chooseL r xs).map (fun L₂ =>
            if Disjoint L₁.toFinset L₂.toFinset then
              hgL L₁ L₂ * ((chooseL 2 xs).map (fun P =>
                if Disjoint P.toFinset (L₁.toFinset ∪ L₂.toFinset) then hwL P else 0)).sum
            else 0)).sum)).sum := by
  let U := {x : α // x ∈ xs}
  rw [Fintype.sum_equiv (finEmbSplitTripleEquiv r)
    (fun η => g (embTake r (r + r) (by omega) (embTake (r + r) (r + r + 2) (by omega) η))
        (embTailR r (embTake (r + r) (r + r + 2) (by omega) η)) *
      w (embTail2OfTriple r η))
    (fun p => g (embTake r (r + r) (by omega) p.1.1) (embTailR r p.1.1) * w p.1.2) (fun η => rfl)]
  have hsum_sub :
      (∑ p : {p : (Fin (r + r) ↪ U) × (Fin 2 ↪ U) //
          Disjoint (Finset.univ.image p.1) (Finset.univ.image p.2)},
          g (embTake r (r + r) (by omega) p.1.1) (embTailR r p.1.1) * w p.1.2) =
        ∑ η : Fin (r + r) ↪ U,
          g (embTake r (r + r) (by omega) η) (embTailR r η) *
            ∑ P : Fin 2 ↪ U, if Disjoint (Finset.univ.image η) (Finset.univ.image P) then w P else 0 := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun p : (Fin (r + r) ↪ U) × (Fin 2 ↪ U) =>
      Disjoint (Finset.univ.image p.1) (Finset.univ.image p.2)) (fun _ => by simp)
      (fun p => g (embTake r (r + r) (by omega) p.1) (embTailR r p.1) * w p.2),
      Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    split_ifs <;> ring
  rw [hsum_sub]
  have him_disj2 : ∀ (η : Fin (r + r) ↪ U) (P : Fin 2 ↪ U),
      Disjoint (Finset.univ.image η) (Finset.univ.image P) ↔
        Disjoint (Finset.univ.image (fun i => (P i).1))
          (Finset.univ.image (fun i => (embTake r (r + r) (by omega) η i).1) ∪
           Finset.univ.image (fun i => (embTailR r η i).1)) := by
    intro η P
    have hunion : Finset.univ.image (fun i : Fin (r + r) => (η i).1) =
        Finset.univ.image (fun i => (embTake r (r + r) (by omega) η i).1) ∪
        Finset.univ.image (fun i => (embTailR r η i).1) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, embTake,
        Function.Embedding.coeFn_mk, embTailR_apply]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi : i.1 < r
        · left; exact ⟨⟨i.1, hi⟩, rfl⟩
        · right; refine ⟨⟨i.1 - r, by omega⟩, congrArg (fun j => (η j).1) (Fin.ext (by simp; omega))⟩
      · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
        · exact ⟨⟨i.1, by omega⟩, rfl⟩
        · exact ⟨⟨r + j.1, by omega⟩, rfl⟩
    rw [← hunion, disjoint_comm]
    simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro h x ⟨i, rfl⟩ ⟨j, hj⟩
      exact h ⟨i, rfl⟩ ⟨j, Subtype.ext hj⟩
    · rintro h ⟨x, hx⟩ ⟨i, hi⟩ ⟨j, hj⟩
      exact h ⟨i, congrArg Subtype.val hi⟩ ⟨j, congrArg Subtype.val hj⟩
  have hP_sum : ∀ (η : Fin (r + r) ↪ U),
      (∑ P : Fin 2 ↪ U, if Disjoint (Finset.univ.image η) (Finset.univ.image P) then w P else 0) =
        (2 : ℚ) * ((chooseL 2 xs).map (fun P =>
          if Disjoint P.toFinset
            (Finset.univ.image (fun i => (embTake r (r + r) (by omega) η i).1) ∪
             Finset.univ.image (fun i => (embTailR r η i).1)) then hwL P else 0)).sum := by
    intro η
    let Sη : Finset α := Finset.univ.image (fun i => (embTake r (r + r) (by omega) η i).1) ∪
      Finset.univ.image (fun i => (embTailR r η i).1)
    have h2 := sum_fin_emb_eq_chooseL_inv 2 xs hnd
      (fun P => if Disjoint (Finset.univ.image η) (Finset.univ.image P) then w P else 0) ?_
    · rw [h2, show (Nat.factorial 2 : ℚ) = 2 by norm_num]
      congr 1
      have hmap : (chooseL 2 xs).attach.map (fun P =>
          if Disjoint (Finset.univ.image η) (Finset.univ.image (embOfChooseL xs hnd P)) then
            w (embOfChooseL xs hnd P) else 0) =
          (chooseL 2 xs).attach.map (fun P =>
            if Disjoint P.1.toFinset Sη then hwL P.1 else 0) := by
        refine List.map_congr_left fun P _ => ?_
        simp only [him_disj2 η (embOfChooseL xs hnd P), embOfChooseL_image xs hnd P, hw_eq P]
        rfl
      rw [hmap, list_map_attach_val (chooseL 2 xs) (fun P => if Disjoint P.toFinset Sη then hwL P else 0)]
    · intro τ P
      have him : Finset.univ.image ((τ.toEmbedding).trans P) = Finset.univ.image P := by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding]
        exact ⟨fun ⟨i, hi⟩ => ⟨τ i, hi⟩, fun ⟨j, hj⟩ => ⟨τ.symm j, by simpa using hj⟩⟩
      simp only [him, hwinv]
  simp_rw [hP_sum]
  have hpull : (∑ η : Fin (r + r) ↪ U,
      g (embTake r (r + r) (by omega) η) (embTailR r η) *
        (2 * ((chooseL 2 xs).map (fun P =>
          if Disjoint P.toFinset
            (Finset.univ.image (fun i => (embTake r (r + r) (by omega) η i).1) ∪
             Finset.univ.image (fun i => (embTailR r η i).1)) then hwL P else 0)).sum)) =
      2 * ∑ η : Fin (r + r) ↪ U,
        g (embTake r (r + r) (by omega) η) (embTailR r η) *
          ((chooseL 2 xs).map (fun P =>
            if Disjoint P.toFinset
              (Finset.univ.image (fun i => (embTake r (r + r) (by omega) η i).1) ∪
               Finset.univ.image (fun i => (embTailR r η i).1)) then hwL P else 0)).sum := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => by ring
  rw [hpull]
  have hpairs := sum_disj_pairs_eq_chooseL r xs hnd
    (fun A B => g A B * ((chooseL 2 xs).map (fun P =>
      if Disjoint P.toFinset
        (Finset.univ.image (fun i => (A i).1) ∪ Finset.univ.image (fun i => (B i).1)) then
        hwL P else 0)).sum)
    (fun L₁ L₂ => hgL L₁ L₂ * ((chooseL 2 xs).map (fun P =>
      if Disjoint P.toFinset (L₁.toFinset ∪ L₂.toFinset) then hwL P else 0)).sum)
    (fun L₁ L₂ hdisj => by
      rw [h_eq L₁ L₂ hdisj, embOfChooseL_image, embOfChooseL_image])
    (fun τ A B => by
      have him : Finset.univ.image (fun i => (((τ.toEmbedding).trans A) i).1) =
          Finset.univ.image (fun i => (A i).1) := by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding]
        exact ⟨fun ⟨i, hi⟩ => ⟨τ i, hi⟩, fun ⟨j, hj⟩ => ⟨τ.symm j, by simpa using hj⟩⟩
      rw [hinv1, him])
    (fun τ A B => by
      have him : Finset.univ.image (fun i => (((τ.toEmbedding).trans B) i).1) =
          Finset.univ.image (fun i => (B i).1) := by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding]
        exact ⟨fun ⟨i, hi⟩ => ⟨τ i, hi⟩, fun ⟨j, hj⟩ => ⟨τ.symm j, by simpa using hj⟩⟩
      rw [hinv2, him])
  rw [hpairs, ← mul_assoc]

-- Complementary 2-subset equivalence for `cut_f2` (`xs.length = r + 2`)
lemma sum_chooseL_compl2 {α : Type*} [DecidableEq α] (r : ℕ) (xs : List α) (hnd : xs.Nodup)
    (hxlen : xs.length = r + 2) (F : Finset α → ℚ) :
    ((chooseL r xs).map (fun A => F A.toFinset)).sum =
      ((chooseL 2 xs).map (fun P => F (xs.toFinset \ P.toFinset))).sum := by
  let f1_fs (A : {A : List α // A ∈ chooseL r xs}) :=
    have hA_sub : A.1.toFinset ⊆ xs.toFinset := fun x hx =>
      List.mem_toFinset.mpr (mem_chooseL_subset A.2 (List.mem_toFinset.mp hx))
    have hA_card : A.1.toFinset.card = r := by
      rw [List.toFinset_card_of_nodup (mem_chooseL_nodup hnd A.2), mem_chooseL_length A.2]
    have hS_sub : xs.toFinset \ A.1.toFinset ⊆ xs.toFinset := Finset.sdiff_subset
    have hS_card : (xs.toFinset \ A.1.toFinset).card = 2 := by
      rw [Finset.card_sdiff_of_subset hA_sub, List.toFinset_card_of_nodup hnd, hxlen, hA_card]
      omega
    exists_mem_chooseL_of_subset hnd (xs.toFinset \ A.1.toFinset) hS_sub hS_card
  let f1 : {A : List α // A ∈ chooseL r xs} → {P : List α // P ∈ chooseL 2 xs} := fun A =>
    ⟨Classical.choose (f1_fs A), (Classical.choose_spec (f1_fs A)).1⟩
  let f2_fs (P : {P : List α // P ∈ chooseL 2 xs}) :=
    have hP_sub : P.1.toFinset ⊆ xs.toFinset := fun x hx =>
      List.mem_toFinset.mpr (mem_chooseL_subset P.2 (List.mem_toFinset.mp hx))
    have hP_card : P.1.toFinset.card = 2 := by
      rw [List.toFinset_card_of_nodup (mem_chooseL_nodup hnd P.2), mem_chooseL_length P.2]
    have hS_sub : xs.toFinset \ P.1.toFinset ⊆ xs.toFinset := Finset.sdiff_subset
    have hS_card : (xs.toFinset \ P.1.toFinset).card = r := by
      rw [Finset.card_sdiff_of_subset hP_sub, List.toFinset_card_of_nodup hnd, hxlen, hP_card]
      omega
    exists_mem_chooseL_of_subset hnd (xs.toFinset \ P.1.toFinset) hS_sub hS_card
  let f2 : {P : List α // P ∈ chooseL 2 xs} → {A : List α // A ∈ chooseL r xs} := fun P =>
    ⟨Classical.choose (f2_fs P), (Classical.choose_spec (f2_fs P)).1⟩
  let eqv : {A : List α // A ∈ chooseL r xs} ≃ {P : List α // P ∈ chooseL 2 xs} :=
    { toFun := f1
      invFun := f2
      left_inv := fun A => by
        apply Subtype.ext
        have hA_sub : A.1.toFinset ⊆ xs.toFinset := fun x hx =>
          List.mem_toFinset.mpr (mem_chooseL_subset A.2 (List.mem_toFinset.mp hx))
        have hf1_fs : (f1 A).1.toFinset = xs.toFinset \ A.1.toFinset :=
          (Classical.choose_spec (f1_fs A)).2
        have hf2_fs : (f2 (f1 A)).1.toFinset = xs.toFinset \ (f1 A).1.toFinset :=
          (Classical.choose_spec (f2_fs (f1 A))).2
        rw [hf1_fs, Finset.sdiff_sdiff_eq_self hA_sub] at hf2_fs
        exact chooseL_toFinset_inj hnd (f2 (f1 A)).2 A.2 hf2_fs
      right_inv := fun P => by
        apply Subtype.ext
        have hP_sub : P.1.toFinset ⊆ xs.toFinset := fun x hx =>
          List.mem_toFinset.mpr (mem_chooseL_subset P.2 (List.mem_toFinset.mp hx))
        have hf2_fs : (f2 P).1.toFinset = xs.toFinset \ P.1.toFinset :=
          (Classical.choose_spec (f2_fs P)).2
        have hf1_fs : (f1 (f2 P)).1.toFinset = xs.toFinset \ (f2 P).1.toFinset :=
          (Classical.choose_spec (f1_fs (f2 P))).2
        rw [hf2_fs, Finset.sdiff_sdiff_eq_self hP_sub] at hf1_fs
        exact chooseL_toFinset_inj hnd (f1 (f2 P)).2 P.2 hf1_fs }
  rw [← list_map_attach_val (chooseL r xs) (fun A => F A.toFinset),
    ← list_map_attach_val (chooseL 2 xs) (fun P => F (xs.toFinset \ P.toFinset)),
    ← list_attach_sum_eq_fintype_sum (chooseL r xs) (chooseL_nodup hnd) (fun A => F A.1.toFinset),
    ← list_attach_sum_eq_fintype_sum (chooseL 2 xs) (chooseL_nodup hnd) (fun P => F (xs.toFinset \ P.1.toFinset))]
  refine Fintype.sum_equiv eqv _ _ fun A => ?_
  have hf1_fs : (eqv A).1.toFinset = xs.toFinset \ A.1.toFinset :=
    (Classical.choose_spec (f1_fs A)).2
  have hA_sub : A.1.toFinset ⊆ xs.toFinset := fun x hx =>
    List.mem_toFinset.mpr (mem_chooseL_subset A.2 (List.mem_toFinset.mp hx))
  rw [hf1_fs, Finset.sdiff_sdiff_eq_self hA_sub]

-- 3.2 `vertMask` and `fverts` uniqueness

lemma fverts_idx_eq (N : ℕ) (G_adj : BTree (BTree Bool)) :
    (fverts N G_adj).map FVert.idx = List.finRange N := by
  simp [fverts, mkFVert, List.map_map, Function.comp_def]

lemma fverts_idx_nodup (N : ℕ) (G_adj : BTree (BTree Bool)) :
    ((fverts N G_adj).map FVert.idx).Nodup := by
  rw [fverts_idx_eq]; exact List.nodup_finRange N

def vertMask {N : ℕ} (xs : List (FVert N)) : ℕ :=
  xs.foldl (fun acc u => acc ||| (1 <<< u.idx.1)) 0

private lemma testBit_one_shiftLeft (a b : ℕ) : (1 <<< a).testBit b = decide (a = b) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : a = b
  · subst h; simp
  · by_cases hge : b ≥ a
    · simp only [hge, decide_true, Bool.true_and, h, decide_false, Bool.eq_false_iff]
      intro h1
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h1
      omega
    · simp [hge, h]

lemma vertMask_foldl_testBit {N : ℕ} (acc : ℕ) (xs : List (FVert N)) (k : ℕ) :
    (xs.foldl (fun a u => a ||| (1 <<< u.idx.1)) acc).testBit k =
      (acc.testBit k || decide (∃ u ∈ xs, u.idx.1 = k)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons u xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, testBit_one_shiftLeft, List.mem_cons]
    by_cases hacc : acc.testBit k <;> by_cases huk : u.idx.1 = k <;> by_cases hex : ∃ v ∈ xs, v.idx.1 = k
    all_goals simp_all

lemma vertMask_testBit {N : ℕ} (xs : List (FVert N)) (k : ℕ) :
    (vertMask xs).testBit k = true ↔ ∃ u ∈ xs, u.idx.1 = k := by
  unfold vertMask
  rw [vertMask_foldl_testBit]
  simp

lemma vertMask_land_eq_zero_iff {N : ℕ} (A B : List (FVert N)) :
    (vertMask A &&& vertMask B == 0) = true ↔
      Disjoint (A.map FVert.idx).toFinset (B.map FVert.idx).toFinset := by
  rw [beq_iff_eq, Finset.disjoint_left]
  constructor
  · intro hland i hiA hiB
    simp only [List.mem_toFinset, List.mem_map] at hiA hiB
    rcases hiA with ⟨u, hu, rfl⟩
    rcases hiB with ⟨v, hv, hv_eq⟩
    have hbit : (vertMask A &&& vertMask B).testBit u.idx.1 = false := by rw [hland]; simp
    rw [Nat.testBit_and, Bool.and_eq_false_iff] at hbit
    have hA : (vertMask A).testBit u.idx.1 = true := (vertMask_testBit A u.idx.1).mpr ⟨u, hu, rfl⟩
    have hB : (vertMask B).testBit u.idx.1 = true :=
      (vertMask_testBit B u.idx.1).mpr ⟨v, hv, congrArg Fin.val hv_eq⟩
    rcases hbit with h | h <;> simp_all
  · intro hdisj
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit, Nat.testBit_and, Bool.and_eq_false_iff]
    by_cases hkA : (vertMask A).testBit k = true
    · right
      rw [Bool.eq_false_iff]
      intro hkB
      obtain ⟨u, hu, rfl⟩ := (vertMask_testBit A k).mp hkA
      obtain ⟨v, hv, hv_eq⟩ := (vertMask_testBit B u.idx.1).mp hkB
      exact hdisj (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩))
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, hv, Fin.ext hv_eq⟩))
    · left; exact Bool.eq_false_iff.mpr hkA

-- 3.3 Bit permutations, `S_r` swap induction, `Aut(σ)` generator recipes, `idxTree`

lemma bitsToNat_lt_testBit (bs : List Bool) (t : ℕ) (ht : bs.length ≤ t) :
    (bitsToNat bs).testBit t = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (bitsToNat_lt bs) (Nat.pow_le_pow_right (by omega) ht))

lemma bitsToNat_testBit (bs : List Bool) (t : ℕ) (ht : t < bs.length) :
    (bitsToNat bs).testBit t = bs[t] := by
  induction bs generalizing t with
  | nil => simp at ht
  | cons b bs ih =>
    cases t with
    | zero =>
      simp only [bitsToNat_cons, List.getElem_cons_zero]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      cases b <;> simp
    | succ t =>
      simp only [bitsToNat_cons, List.getElem_cons_succ, List.length_cons] at ht ⊢
      rw [← ih t (by omega), Nat.testBit_succ]
      cases b
      · simp
      · simp [show (1 + 2 * bitsToNat bs) / 2 = bitsToNat bs by omega]

def ebPairs (k : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | r + 1 => ebPairs k r ++ (List.range (k + r)).map (fun i => (i, k + r))

lemma ebPairs_length (k r : ℕ) : (ebPairs k r).length = k * r + r * (r - 1) / 2 := by
  induction r with
  | zero => simp [ebPairs]
  | succ r ih =>
    simp only [ebPairs, List.length_append, List.length_map, List.length_range, ih, Nat.add_sub_cancel]
    have htri := tri_div2_step r
    have heq : k * (r + 1) + (r + 1) * r / 2 = k * r + r * (r - 1) / 2 + (k + r) := by
      have : r * (r - 1) / 2 + r = (r + 1) * r / 2 := htri
      linarith
    rw [heq]

lemma ext_bits_add (k r : ℕ) :
    k * (k - 1) / 2 + (k * r + r * (r - 1) / 2) = (k + r) * (k + r - 1) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [Nat.add_sub_cancel]
    have htri := tri_div2_step r
    have htrik := tri_div2_step (k + r)
    have h1 : k * (r + 1) + (r + 1) * r / 2 = k * r + r * (r - 1) / 2 + (k + r) := by
      linarith
    rw [h1, ← Nat.add_assoc, ih, show k + (r + 1) = k + r + 1 by omega]
    exact htrik

lemma ebPairs_pairBit (k r : ℕ) (t : ℕ) (ht : t < (ebPairs k r).length) :
    let p := (ebPairs k r)[t]
    p.1 < p.2 ∧ k ≤ p.2 ∧ p.2 < k + r ∧
      pairBit p.1 p.2 = k * (k - 1) / 2 + t := by
  induction r generalizing t with
  | zero => simp [ebPairs] at ht
  | succ r ih =>
    simp only [ebPairs] at ht ⊢
    by_cases hlt : t < (ebPairs k r).length
    · rw [List.getElem_append_left hlt]
      obtain ⟨h1, h2, h3, h4⟩ := ih t hlt
      exact ⟨h1, h2, by omega, h4⟩
    · rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_map, List.getElem_range]
      have hlen := ebPairs_length k r
      have hlen_tot : (ebPairs k r ++ (List.range (k + r)).map (fun i => (i, k + r))).length =
          (ebPairs k r).length + (k + r) := by simp
      have htri_k := ext_bits_add k r
      have ht_sub : t - (ebPairs k r).length < k + r := by omega
      refine ⟨ht_sub, by omega, by omega, ?_⟩
      dsimp only [pairBit]
      omega

def permBitMap (k r : ℕ) (p : List ℕ) : List ℕ :=
  (ebPairs k r).map fun (i, j) =>
    let a := p.getD i 0
    let b := p.getD j 0
    pairBit (min a b) (max a b) - (k * (k - 1) / 2)

def applyBitMap (bm : List ℕ) (bs : List Bool) : List Bool :=
  bm.map (fun idx => bs.getD idx false)

def checkTreeLeaves {α : Type*} (pred : List Bool → α → Bool) :
    ℕ → List Bool → BTree α → Bool
  | 0, revBits, t => pred revBits.reverse (btVal t)
  | rem + 1, revBits, t =>
    checkTreeLeaves pred rem (false :: revBits) (btStep false t) &&
    checkTreeLeaves pred rem (true :: revBits) (btStep true t)

lemma checkTreeLeaves_sound_aux {α : Type*} (pred : List Bool → α → Bool)
    (tOrig tCur : BTree α) (rem : ℕ) (revBits : List Bool)
    (ht : ∀ n : ℕ, tCur.get n = tOrig.get (bitsToNat revBits.reverse + 2 ^ revBits.length * n))
    (h : checkTreeLeaves pred rem revBits tCur = true) :
    ∀ tail : List Bool, tail.length = rem →
      pred (revBits.reverse ++ tail) (tOrig.get (bitsToNat (revBits.reverse ++ tail))) = true := by
  induction rem generalizing tCur revBits with
  | zero =>
    intro tail hlen
    have h0 : tail = [] := List.length_eq_zero_iff.mp hlen
    subst h0
    simp only [List.append_nil]
    simp only [checkTreeLeaves] at h
    have hval : btVal tCur = tOrig.get (bitsToNat revBits.reverse) := by
      rw [btVal_eq_get0, ht 0]
      simp
    rwa [← hval]
  | succ rem ih =>
    intro tail hlen
    cases tail with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [checkTreeLeaves, Bool.and_eq_true] at h
      have hstep : ∀ n : ℕ, (btStep b tCur).get n =
          tOrig.get (bitsToNat (b :: revBits).reverse + 2 ^ (b :: revBits).length * n) := by
        intro n
        rw [btStep_get, ht]
        congr 1
        simp only [List.reverse_cons, bitsToNat_append, bitsToNat_cons, bitsToNat_nil,
          mul_zero, add_zero, List.length_reverse, List.length_cons, pow_succ']
        ring
      have ih_b := ih (btStep b tCur) (b :: revBits) hstep (by cases b <;> [exact h.1; exact h.2]) bs hlen
      simpa [List.reverse_cons, List.append_assoc] using ih_b

lemma checkTreeLeaves_sound {α : Type*} (pred : List Bool → α → Bool)
    (t : BTree α) (eb : ℕ)
    (h : checkTreeLeaves pred eb [] t = true) :
    ∀ bs : List Bool, bs.length = eb → pred bs (t.get (bitsToNat bs)) = true := by
  intro bs hbs
  simpa using checkTreeLeaves_sound_aux pred t t eb [] (fun n => by simp) h bs hbs

def liftExtPerm (k r : ℕ) (τ : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (k + r)) where
  toFun i := if hi : i.1 < k then ⟨i.1, by omega⟩ else ⟨k + (τ ⟨i.1 - k, by omega⟩).1, by omega⟩
  invFun i := if hi : i.1 < k then ⟨i.1, by omega⟩ else ⟨k + (τ.symm ⟨i.1 - k, by omega⟩).1, by omega⟩
  left_inv i := by
    by_cases hi : i.1 < k
    · simp [hi]
    · have hk : ¬ k + (τ ⟨i.1 - k, by omega⟩).1 < k := by omega
      simp [hi, hk, show k + (i.1 - k) = i.1 by omega]
  right_inv i := by
    by_cases hi : i.1 < k
    · simp [hi]
    · have hk : ¬ k + (τ.symm ⟨i.1 - k, by omega⟩).1 < k := by omega
      simp [hi, hk, show k + (i.1 - k) = i.1 by omega]

def liftRootPerm (k r : ℕ) (e : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + r)) where
  toFun i := if hi : i.1 < k then ⟨(e ⟨i.1, hi⟩).1, by omega⟩ else i
  invFun i := if hi : i.1 < k then ⟨(e.symm ⟨i.1, hi⟩).1, by omega⟩ else i
  left_inv i := by
    by_cases hi : i.1 < k
    · have he : (e ⟨i.1, hi⟩).1 < k := (e ⟨i.1, hi⟩).isLt
      simp [hi, he]
    · simp [hi]
  right_inv i := by
    by_cases hi : i.1 < k
    · have he : (e.symm ⟨i.1, hi⟩).1 < k := (e.symm ⟨i.1, hi⟩).isLt
      simp [hi, he]
    · simp [hi]

lemma liftExtPerm_mul (k r : ℕ) (τ₁ τ₂ : Equiv.Perm (Fin r)) :
    liftExtPerm k r (τ₁ * τ₂) = liftExtPerm k r τ₁ * liftExtPerm k r τ₂ := by
  ext i
  by_cases hi : i.1 < k
  · simp [liftExtPerm, Equiv.Perm.mul_apply, hi]
  · have h2 : ¬ k + (τ₂ ⟨i.1 - k, by omega⟩).1 < k := by omega
    simp [liftExtPerm, Equiv.Perm.mul_apply, hi, h2]

lemma liftExtPerm_one (k r : ℕ) : liftExtPerm k r 1 = 1 := by
  ext i
  by_cases hi : i.1 < k <;> simp [liftExtPerm, hi]; omega

lemma liftRootPerm_trans (k r : ℕ) (e₁ e₂ : Equiv.Perm (Fin k)) :
    liftRootPerm k r (e₁ * e₂) = liftRootPerm k r e₁ * liftRootPerm k r e₂ := by
  ext i
  by_cases hi : i.1 < k
  · have h2 : (e₂ ⟨i.1, hi⟩).1 < k := (e₂ ⟨i.1, hi⟩).isLt
    simp [liftRootPerm, Equiv.Perm.mul_apply, hi, h2]
  · simp [liftRootPerm, Equiv.Perm.mul_apply, hi]

lemma liftRootPerm_one (k r : ℕ) : liftRootPerm k r 1 = 1 := by
  ext i
  by_cases hi : i.1 < k <;> simp [liftRootPerm, hi]

def extCodeOfGraph (k r : ℕ) (G : SimpleGraph (Fin (k + r))) [DecidableRel G.Adj] : ℕ :=
  graphToCode (k + r) G / 2 ^ (k * (k - 1) / 2)

lemma extCodeOfGraph_congr {k r : ℕ} {G₁ G₂ : SimpleGraph (Fin (k + r))}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) :
    extCodeOfGraph k r G₁ = extCodeOfGraph k r G₂ := by
  subst h
  unfold extCodeOfGraph graphToCode
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases hadj : G₁.Adj i j <;> simp [hadj]

lemma extCodeOfGraph_lt (k r : ℕ) (G : SimpleGraph (Fin (k + r))) [DecidableRel G.Adj] :
    extCodeOfGraph k r G < 2 ^ (k * r + r * (r - 1) / 2) := by
  unfold extCodeOfGraph
  have hlt := graphToCode_lt (k + r) G
  have hexp := ext_bits_add k r
  rw [← hexp, pow_add] at hlt
  exact Nat.div_lt_of_lt_mul (by linarith [hlt])

lemma graphToCode_testBit {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    {i j : Fin m} (hij : i.1 < j.1) :
    (graphToCode m G).testBit (pairBit i.1 j.1) = decide (G.Adj i j) := by
  let S : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1.val < p.2.val)
  have hcode_eq : graphToCode m G =
      ∑ p ∈ S, if decide (G.Adj p.1 p.2) = true then 2 ^ (pairBit p.1.val p.2.val) else 0 := by
    unfold graphToCode
    rw [Finset.sum_comm, ← Finset.sum_product', Finset.sum_filter]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
    by_cases h : a.val < b.val <;> simp [h]
  have hinj : Set.InjOn (fun p : Fin m × Fin m => pairBit p.1.val p.2.val) S := fun p hp q hq heq =>
    pairBit_injOn (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 heq
  have hbit := bit_sum_div_mod S (fun p => pairBit p.1.val p.2.val) hinj
    (fun p => decide (G.Adj p.1 p.2)) (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
  rw [← hcode_eq] at hbit
  rw [Nat.testBit_eq_decide_div_mod_eq]
  cases hadj : decide (G.Adj i j) <;> simp_all

lemma actExtCode_of_bitMap {k r : ℕ} (G : SimpleGraph (Fin (k + r))) [DecidableRel G.Adj]
    (π : Equiv.Perm (Fin (k + r))) (hπ : ∀ i : Fin (k + r), (π i).1 < k ↔ i.1 < k)
    (p : List ℕ) (hp_len : p.length = k + r)
    (hp_eq : ∀ i : Fin (k + r), p.getD i.1 0 = (π i).1)
    (bs : List Bool) (hbs_len : bs.length = k * r + r * (r - 1) / 2)
    (hbs_eq : bitsToNat bs = extCodeOfGraph k r G) :
    bitsToNat (applyBitMap (permBitMap k r p) bs) =
      extCodeOfGraph k r (G.comap π.toEmbedding) := by
  let eb := k * r + r * (r - 1) / 2
  let baseBits := k * (k - 1) / 2
  apply Nat.eq_of_testBit_eq
  intro t
  have hbm_len : (applyBitMap (permBitMap k r p) bs).length = eb := by
    simp [applyBitMap, permBitMap, ebPairs_length, eb]
  by_cases ht : t < eb
  · rw [bitsToNat_testBit _ t (by rw [hbm_len]; exact ht)]
    have h_eb : (extCodeOfGraph k r (G.comap π.toEmbedding)).testBit t =
        (graphToCode (k + r) (G.comap π.toEmbedding)).testBit (t + baseBits) := by
      unfold extCodeOfGraph
      rw [Nat.testBit_div_two_pow]
    have ht_eb : t < (ebPairs k r).length := by rw [ebPairs_length]; exact ht
    obtain ⟨h1, h2, h3, h4⟩ := ebPairs_pairBit k r t ht_eb
    let i : Fin (k + r) := ⟨(ebPairs k r)[t].1, by omega⟩
    let j : Fin (k + r) := ⟨(ebPairs k r)[t].2, h3⟩
    have hpb_eq : pairBit i.1 j.1 = t + baseBits := by dsimp [i, j, baseBits]; omega
    rw [h_eb, ← hpb_eq, graphToCode_testBit (G.comap π.toEmbedding) h1]
    simp only [applyBitMap, permBitMap, List.getElem_map]
    have hpi : p.getD i.1 0 = (π i).1 := hp_eq i
    have hpj : p.getD j.1 0 = (π j).1 := hp_eq j
    change bs.getD (pairBit (min (p.getD i.1 0) (p.getD j.1 0))
        (max (p.getD i.1 0) (p.getD j.1 0)) - baseBits) false =
      decide (G.Adj (π i) (π j))
    rw [hpi, hpj]
    have hne_ij : i.1 ≠ j.1 := Nat.ne_of_lt h1
    have hne : π i ≠ π j := fun heq => hne_ij (congrArg Fin.val (π.injective heq))
    have hge_k : k ≤ max (π i).1 (π j).1 := by
      have hj_ge : ¬ j.1 < k := by dsimp [j]; omega
      have hpj_ge : ¬ (π j).1 < k := by rw [hπ j]; exact hj_ge
      exact le_trans (by omega) (le_max_right _ _)
    let lo : Fin (k + r) := if (π i).1 < (π j).1 then π i else π j
    let hi : Fin (k + r) := if (π i).1 < (π j).1 then π j else π i
    have hlohi_lt : lo.1 < hi.1 := by
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · simp [lo, hi, hlt]
      · simp [lo, hi, show ¬ (π i).1 < (π j).1 by omega, hgt]
    have hlo_eq : lo.1 = min (π i).1 (π j).1 := by
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · simp [lo, hlt, min_eq_left hlt.le]
      · simp [lo, show ¬ (π i).1 < (π j).1 by omega, min_eq_right hgt.le]
    have hhi_eq : hi.1 = max (π i).1 (π j).1 := by
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · simp [hi, hlt, max_eq_right hlt.le]
      · simp [hi, show ¬ (π i).1 < (π j).1 by omega, max_eq_left hgt.le]
    have hpb_ge : baseBits ≤ pairBit lo.1 hi.1 := by
      have hge_hi : k ≤ hi.1 := by rw [hhi_eq]; exact hge_k
      have hmono : k * (k - 1) ≤ hi.1 * (hi.1 - 1) := by
        have : k - 1 ≤ hi.1 - 1 := by omega
        nlinarith
      have := Nat.div_le_div_right hmono (c := 2)
      have := @pairBit_ge lo.1 hi.1
      dsimp [baseBits]
      omega
    have hpb_lt : pairBit lo.1 hi.1 < baseBits + eb := by
      have := pairBit_lt_of_lt hlohi_lt
      have hi_le : hi.1 + 1 ≤ k + r := hi.isLt
      have hmul : hi.1 * (hi.1 + 1) ≤ (k + r) * (k + r - 1) := by
        have : hi.1 ≤ k + r - 1 := by omega
        nlinarith
      have hdiv := Nat.div_le_div_right hmul (c := 2)
      have hexp := ext_bits_add k r
      dsimp [baseBits, eb] at hexp ⊢
      omega
    let idx := pairBit lo.1 hi.1 - baseBits
    have hidx_lt : idx < bs.length := by rw [hbs_len]; omega
    rw [← hlo_eq, ← hhi_eq]
    change bs.getD idx false = decide (G.Adj (π i) (π j))
    rw [show bs.getD idx false = bs[idx]'hidx_lt by simp [List.getD, hidx_lt]]
    rw [← bitsToNat_testBit bs idx hidx_lt, hbs_eq]
    unfold extCodeOfGraph
    rw [Nat.testBit_div_two_pow, show idx + baseBits = pairBit lo.1 hi.1 by omega,
      graphToCode_testBit G hlohi_lt]
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · simp [lo, hi, hlt]
    · simp [lo, hi, show ¬ (π i).1 < (π j).1 by omega, G.adj_comm]
  · rw [bitsToNat_lt_testBit _ t (by rw [hbm_len]; omega)]
    have hge : extCodeOfGraph k r (G.comap π.toEmbedding) < 2 ^ t :=
      lt_of_lt_of_le (extCodeOfGraph_lt k r _) (Nat.pow_le_pow_right (by omega) (by omega))
    exact (Nat.testBit_eq_false_of_lt hge).symm

def swapList (k r a b : ℕ) : List ℕ :=
  (List.range (k + r)).map fun i =>
    if i == k + a then k + b
    else if i == k + b then k + a
    else i

def checkSwapsTree (k r eb : ℕ) (idxTree : BTree ℕ) : Bool :=
  (List.range r).all fun p =>
    (List.range r).all fun q =>
      if p < q then
        let bm := permBitMap k r (swapList k r p q)
        checkTreeLeaves (fun bs val => btVal (foldStep id (applyBitMap bm bs) idxTree) == val) eb [] idxTree
      else true

lemma checkSwapsTree_sound (k r : ℕ) (idxTree : BTree ℕ)
    (h : checkSwapsTree k r (k * r + r * (r - 1) / 2) idxTree = true)
    (G : SimpleGraph (Fin (k + r))) [DecidableRel G.Adj]
    (τ : Equiv.Perm (Fin r)) :
    idxTree.get (extCodeOfGraph k r (G.comap (liftExtPerm k r τ).toEmbedding)) =
      idxTree.get (extCodeOfGraph k r G) := by
  induction τ using Equiv.Perm.swap_induction_on generalizing G with
  | one =>
    rw [liftExtPerm_one]
    exact congrArg idxTree.get (extCodeOfGraph_congr (by ext a b; rfl))
  | swap_mul τ x y hxy ih =>
    let G' := G.comap (liftExtPerm k r (Equiv.swap x y)).toEmbedding
    have hmul : G.comap (liftExtPerm k r (Equiv.swap x y * τ)).toEmbedding =
        G'.comap (liftExtPerm k r τ).toEmbedding := by
      ext a b
      simp [G', liftExtPerm_mul, SimpleGraph.comap_adj, Equiv.Perm.mul_apply]
    rw [extCodeOfGraph_congr hmul, ih G']
    obtain ⟨p, q, hpq, hswap_eq⟩ : ∃ p q : Fin r, p.1 < q.1 ∧ Equiv.swap x y = Equiv.swap p q := by
      rcases Nat.lt_or_gt_of_ne (fun heq => hxy (Fin.ext heq)) with hlt | hgt
      · exact ⟨x, y, hlt, rfl⟩
      · exact ⟨y, x, hgt, Equiv.swap_comm x y⟩
    have hG'_eq : G' = G.comap (liftExtPerm k r (Equiv.swap p q)).toEmbedding := by
      dsimp [G']; rw [hswap_eq]
    rw [extCodeOfGraph_congr hG'_eq]
    unfold checkSwapsTree at h
    simp only [List.all_eq_true, List.mem_range] at h
    have hleaf := h p.1 p.isLt q.1 q.isLt
    simp only [hpq, ↓reduceIte] at hleaf
    let eb := k * r + r * (r - 1) / 2
    let bs := (List.range eb).map (fun t => (extCodeOfGraph k r G).testBit t)
    have hbs_len : bs.length = eb := by simp [bs]
    have hbs_eq : bitsToNat bs = extCodeOfGraph k r G := by
      apply Nat.eq_of_testBit_eq
      intro t
      by_cases ht : t < eb
      · rw [bitsToNat_testBit bs t (by rw [hbs_len]; exact ht)]
        simp [bs, ht]
      · rw [bitsToNat_lt_testBit bs t (by rw [hbs_len]; omega)]
        exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (extCodeOfGraph_lt k r G)
          (Nat.pow_le_pow_right (by omega) (by omega)))).symm
    have hspec := checkTreeLeaves_sound _ idxTree eb hleaf bs hbs_len
    simp only [beq_iff_eq] at hspec
    rw [btVal_eq_get0, foldStep_get, List.map_id] at hspec
    have hbm : bitsToNat (applyBitMap (permBitMap k r (swapList k r p.1 q.1)) bs) =
        extCodeOfGraph k r (G.comap (liftExtPerm k r (Equiv.swap p q)).toEmbedding) := by
      refine actExtCode_of_bitMap G (liftExtPerm k r (Equiv.swap p q)) ?_ (swapList k r p.1 q.1)
        (by simp [swapList]) ?_ bs hbs_len hbs_eq
      · intro i
        by_cases hi : i.1 < k
        · simp [liftExtPerm, hi]
        · have : ¬ k + ((Equiv.swap p q) ⟨i.1 - k, by omega⟩).1 < k := by omega
          simp [liftExtPerm, hi, this]
      · intro i
        simp only [swapList, List.getD, List.length_map, List.length_range, i.isLt, ↓reduceDIte,
          List.getElem_map, List.getElem_range]
        by_cases hi : i.1 < k
        · have hne1 : i.1 ≠ k + p.1 := by omega
          have hne2 : i.1 ≠ k + q.1 := by omega
          simp [liftExtPerm, hi, hne1, hne2]
        · simp only [liftExtPerm, hi, ↓reduceDIte]
          by_cases hip : i.1 = k + p.1
          · have hp_eq : (⟨i.1 - k, by omega⟩ : Fin r) = p := Fin.ext (by dsimp; omega)
            simp [hip, hp_eq, Equiv.swap_apply_left]
          · by_cases hiq : i.1 = k + q.1
            · have hq_eq : (⟨i.1 - k, by omega⟩ : Fin r) = q := Fin.ext (by dsimp; omega)
              have hne_pq : k + q.1 ≠ k + p.1 := by omega
              simp [hiq, hq_eq, hne_pq, Equiv.swap_apply_right]
            · have hne_p : (⟨i.1 - k, by omega⟩ : Fin r) ≠ p :=
                fun h => hip (by have := congrArg Fin.val h; dsimp at this; omega)
              have hne_q : (⟨i.1 - k, by omega⟩ : Fin r) ≠ q :=
                fun h => hiq (by have := congrArg Fin.val h; dsimp at this; omega)
              simp [hip, hiq, Equiv.swap_apply_of_ne_of_ne hne_p hne_q, show k + (i.1 - k) = i.1 by omega]
    rw [hbs_eq, hbm] at hspec
    exact hspec

-- Fast O(log dim) `BTree` lookup for permutation arrays

@[inline] def btGet : ℕ → ℕ → BTree ℕ → ℕ
  | 0, _, t => btVal t
  | d + 1, idx, t => btGet d (idx / 2) (btStep (idx % 2 == 1) t)

mutual
def takeEvens {α : Type*} : List α → List α
  | [] => []
  | x :: xs => x :: takeOdds xs
def takeOdds {α : Type*} : List α → List α
  | [] => []
  | _ :: xs => takeEvens xs
end

lemma takeEvens_odds_getD {α : Type*} (xs : List α) (dflt : α) :
    (∀ j, (takeEvens xs).getD j dflt = xs.getD (2 * j) dflt) ∧
    (∀ j, (takeOdds xs).getD j dflt = xs.getD (2 * j + 1) dflt) := by
  induction xs with
  | nil => simp [takeEvens, takeOdds]
  | cons x xs ih =>
    constructor
    · intro j
      cases j with
      | zero => simp [takeEvens]
      | succ j =>
        simp only [takeEvens, List.getD, List.getElem?_cons_succ]
        have h := ih.2 j
        simp only [List.getD] at h
        rw [h]
        congr 1
    · intro j
      simp only [takeOdds, List.getD, List.getElem?_cons_succ]
      have h := ih.1 j
      simp only [List.getD] at h
      exact h

def btOfList {α : Type*} (dflt : α) : ℕ → List α → BTree α
  | _, [] => .leaf dflt
  | 0, x :: _ => .leaf x
  | d + 1, xs => .node (btOfList dflt d (takeEvens xs)) (btOfList dflt d (takeOdds xs))

lemma btGet_eq_get (d idx : ℕ) (t : BTree ℕ) (hidx : idx < 2 ^ d) :
    btGet d idx t = t.get idx := by
  induction d generalizing idx t with
  | zero =>
    have h0 : idx = 0 := by simp at hidx; exact hidx
    subst h0; exact btVal_eq_get0 t
  | succ d ih =>
    simp only [btGet]
    rw [ih (idx / 2) (btStep (idx % 2 == 1) t) (by rw [pow_succ'] at hidx; omega), btStep_get]
    congr 1
    by_cases hmod : idx % 2 = 1
    · simp [hmod]; omega
    · have h0 : idx % 2 = 0 := by omega
      simp [h0]; omega

lemma btOfList_get {α : Type*} (dflt : α) (d : ℕ) (xs : List α) (i : ℕ) (hi : i < 2 ^ d) :
    (btOfList dflt d xs).get i = xs.getD i dflt := by
  induction d generalizing xs i with
  | zero =>
    have h0 : i = 0 := by simp at hi; exact hi
    subst h0
    cases xs <;> simp [btOfList, BTree.get]
  | succ d ih =>
    cases xs with
    | nil => simp [btOfList, BTree.get]
    | cons x xs =>
      simp only [btOfList, BTree.get]
      split_ifs with hmod
      · rw [ih (takeEvens (x :: xs)) (i / 2) (by rw [pow_succ'] at hi; omega)]
        rw [(takeEvens_odds_getD (x :: xs) dflt).1]
        congr 1
        have : i % 2 = 0 := by simp at hmod; exact hmod
        omega
      · rw [ih (takeOdds (x :: xs)) (i / 2) (by rw [pow_succ'] at hi; omega)]
        rw [(takeEvens_odds_getD (x :: xs) dflt).2]
        congr 1
        have : i % 2 = 1 := by simp at hmod; omega
        omega

-- Root automorphisms via generators + BFS parent chain

def liftRootList (k r : ℕ) (pv : List ℕ) : List ℕ :=
  pv ++ (List.range r).map (fun j => k + j)

def composePermList (n : ℕ) (p1 p2 : List ℕ) : List ℕ :=
  (List.range n).map (fun i => p1.getD (p2.getD i 0) 0)

def checkGenTree (k r eb d_log dim : ℕ) (idxTree : BTree ℕ) (pv pf : List ℕ) : Bool :=
  let bm := permBitMap k r (liftRootList k r pv)
  let pfTree := btOfList dim d_log pf
  checkTreeLeaves (fun bs val =>
    let nextVal := btVal (foldStep id (applyBitMap bm bs) idxTree)
    if val < dim then
      nextVal == btGet d_log val pfTree
    else
      !(nextVal < dim)) eb [] idxTree

def checkAutStepsAux (k dim d_log : ℕ) (gens_pv : List (List ℕ)) (gens_pfTree : List (BTree ℕ))
    (allSteps : List (List ℕ × List ℕ × Option (ℕ × ℕ))) :
    ℕ → List (List ℕ × List ℕ × Option (ℕ × ℕ)) → Bool
  | _, [] => true
  | idx, (pv, pf, step) :: rest =>
    let ok :=
      (pf.length == dim) && (pf.all (· < dim)) &&
      match step with
      | none => (idx == 0) && (pv == List.range k) && (pf == List.range dim)
      | some (p_idx, g_idx) =>
        (p_idx < idx) && (g_idx < gens_pv.length) &&
        match allSteps[p_idx]?, gens_pv[g_idx]?, gens_pfTree[g_idx]? with
        | some (pv_p, pf_p, _), some pv_g, some pfTree_g =>
          (composePermList k pv_p pv_g == pv) &&
          (pf == pf_p.map (fun x => btGet d_log x pfTree_g))
        | _, _, _ => false
    ok && checkAutStepsAux k dim d_log gens_pv gens_pfTree allSteps (idx + 1) rest

def autStepsValid (k r eb d_log dim : ℕ) (σ_adj : ℕ → ℕ → Bool) (σ_degs : List ℕ)
    (idxTree : BTree ℕ) (gens : List (List ℕ × List ℕ))
    (autSteps : List (List ℕ × List ℕ × Option (ℕ × ℕ))) : Bool :=
  (dim ≤ 2 ^ d_log) &&
  gens.all (fun (pv, pf) =>
    (pv ∈ findAuts k σ_adj σ_degs) &&
    (pf.length == dim) && (pf.all (· < dim)) &&
    checkGenTree k r eb d_log dim idxTree pv pf) &&
  (autSteps.map Prod.fst == findAuts k σ_adj σ_degs) &&
  checkAutStepsAux k dim d_log (gens.map Prod.fst)
    (gens.map (fun g => btOfList dim d_log g.2)) autSteps 0 autSteps

lemma checkGenTree_sound {k r cσ eb d_log dim : ℕ}
    (hdim_pow : dim ≤ 2 ^ d_log) (heb : eb = k * r + r * (r - 1) / 2)
    (idxTree : BTree ℕ) (pv pf : List ℕ)
    (hpf_len : pf.length = dim) (hpf_lt : ∀ x ∈ pf, x < dim)
    (e : codeGraph k cσ ≃g codeGraph k cσ)
    (he_len : pv.length = k)
    (he_eq : ∀ i : Fin k, pv.getD i.1 0 = (e i).1)
    (hcheck : checkGenTree k r eb d_log dim idxTree pv pf = true)
    (G : SimpleGraph (Fin (k + r))) [DecidableRel G.Adj] :
    let val := idxTree.get (extCodeOfGraph k r G)
    let val' := idxTree.get (extCodeOfGraph k r (G.comap (liftRootPerm k r e).toEmbedding))
    if val < dim then val' = pf.getD val dim ∧ val' < dim
    else ¬ (val' < dim) := by
  subst heb
  let eb := k * r + r * (r - 1) / 2
  let bs := (List.range eb).map (fun t => (extCodeOfGraph k r G).testBit t)
  have hbs_len : bs.length = eb := by simp [bs]
  have hbs_eq : bitsToNat bs = extCodeOfGraph k r G := by
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht : t < eb
    · rw [bitsToNat_testBit bs t (by rw [hbs_len]; exact ht)]
      simp [bs, ht]
    · rw [bitsToNat_lt_testBit bs t (by rw [hbs_len]; omega)]
      exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (extCodeOfGraph_lt k r G)
        (Nat.pow_le_pow_right (by omega) (by omega)))).symm
  unfold checkGenTree at hcheck
  have hspec := checkTreeLeaves_sound _ idxTree eb hcheck bs hbs_len
  dsimp only at hspec
  rw [btVal_eq_get0, foldStep_get, List.map_id, hbs_eq] at hspec
  have hbm : bitsToNat (applyBitMap (permBitMap k r (liftRootList k r pv)) bs) =
      extCodeOfGraph k r (G.comap (liftRootPerm k r e).toEmbedding) := by
    refine actExtCode_of_bitMap G (liftRootPerm k r e) ?_ (liftRootList k r pv)
      (by simp [liftRootList, he_len]) ?_ bs hbs_len hbs_eq
    · intro i
      by_cases hi : i.1 < k
      · simp [liftRootPerm, hi, (e ⟨i.1, hi⟩).isLt]
      · simp [liftRootPerm, hi]
    · intro i
      by_cases hi : i.1 < k
      · have hlen_lt : i.1 < pv.length := by omega
        rw [liftRootList, List.getD, List.getElem?_append_left hlen_lt]
        have he := he_eq ⟨i.1, hi⟩
        simp only [List.getD] at he
        simp [liftRootPerm, hi, he]
      · have hlen_le : pv.length ≤ i.1 := by omega
        rw [liftRootList, List.getD, List.getElem?_append_right hlen_le]
        have hlt_r : i.1 - pv.length < r := by omega
        simp [liftRootPerm, hi, hlt_r]; omega
  rw [hbm] at hspec
  dsimp only
  by_cases hval : idxTree.get (extCodeOfGraph k r G) < dim
  · simp only [hval, ↓reduceIte, beq_iff_eq] at hspec
    have hpow : idxTree.get (extCodeOfGraph k r G) < 2 ^ d_log := lt_of_lt_of_le hval hdim_pow
    rw [btGet_eq_get d_log _ _ hpow, btOfList_get dim d_log pf _ hpow] at hspec
    have hlt_dim : pf.getD (idxTree.get (extCodeOfGraph k r G)) dim < dim := by
      have hidx_lt : idxTree.get (extCodeOfGraph k r G) < pf.length := by omega
      rw [List.getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
      exact hpf_lt _ (List.getElem_mem hidx_lt)
    simp only [hval, ↓reduceIte]
    exact ⟨hspec, hspec ▸ hlt_dim⟩
  · simp only [hval, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not] at hspec
    simp only [hval, ↓reduceIte]
    exact hspec

lemma checkAutStepsAux_nth {k dim d_log : ℕ} {gens_pv : List (List ℕ)} {gens_pfTree : List (BTree ℕ)}
    {allSteps tail : List (List ℕ × List ℕ × Option (ℕ × ℕ))} {off : ℕ}
    (h : checkAutStepsAux k dim d_log gens_pv gens_pfTree allSteps off tail = true)
    (j : ℕ) (hj : j < tail.length) :
    let (pv, pf, step) := tail[j]
    pf.length = dim ∧ (∀ x ∈ pf, x < dim) ∧
    match step with
    | none => off + j = 0 ∧ pv = List.range k ∧ pf = List.range dim
    | some (p_idx, g_idx) =>
      p_idx < off + j ∧ g_idx < gens_pv.length ∧
      ∃ pv_p pf_p st_p pv_g pfTree_g,
        allSteps[p_idx]? = some (pv_p, pf_p, st_p) ∧
        gens_pv[g_idx]? = some pv_g ∧
        gens_pfTree[g_idx]? = some pfTree_g ∧
        composePermList k pv_p pv_g = pv ∧
        pf = pf_p.map (fun x => btGet d_log x pfTree_g) := by
  induction tail generalizing off j with
  | nil => simp at hj
  | cons hd tl ih =>
    rcases hd with ⟨pv, pf, step⟩
    simp only [checkAutStepsAux, Bool.and_eq_true] at h
    rcases h with ⟨hok, hrest⟩
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
      rcases hok with ⟨⟨hlen, hlt⟩, hstep⟩
      refine ⟨hlen, fun x hx => by simpa using hlt x hx, ?_⟩
      cases step with
      | none =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hstep
        rcases hstep with ⟨⟨h0, hpv⟩, hpf⟩
        exact ⟨by omega, hpv, hpf⟩
      | some pg =>
        rcases pg with ⟨p_idx, g_idx⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
        rcases hstep with ⟨⟨hp_lt, hg_lt⟩, hm⟩
        cases hp : allSteps[p_idx]? with
        | none => simp [hp] at hm
        | some s_p =>
          rcases s_p with ⟨pv_p, pf_p, st_p⟩
          cases hgv : gens_pv[g_idx]? with
          | none => simp [hp, hgv] at hm
          | some pv_g =>
            cases hgt : gens_pfTree[g_idx]? with
            | none => simp [hp, hgv, hgt] at hm
            | some pfTree_g =>
              simp [hp, hgv, hgt] at hm
              exact ⟨hp_lt, hg_lt, pv_p, pf_p, st_p, pv_g, pfTree_g, hp, hgv, hgt, hm.1, hm.2⟩
    | succ j =>
      have hj' : j < tl.length := by simp at hj; omega
      have ihj := ih hrest j hj'
      simp only [List.getElem_cons_succ]
      simpa only [show off + (j + 1) = off + 1 + j by omega] using ihj

lemma autStepsValid_sound {k r cσ eb d_log dim : ℕ}
    (heb : eb = k * r + r * (r - 1) / 2)
    (σ_adj : ℕ → ℕ → Bool) (σ_degs : List ℕ)
    (hσ_adj : ∀ i < k, ∀ j < k, σ_adj i j = codeAdj cσ i j)
    (hσ_degs : ∀ i : Fin k, σ_degs.getD i.1 0 = degOf (codeGraph k cσ) i)
    (idxTree : BTree ℕ) (gens : List (List ℕ × List ℕ))
    (autSteps : List (List ℕ × List ℕ × Option (ℕ × ℕ)))
    (hvalid : autStepsValid k r eb d_log dim σ_adj σ_degs idxTree gens autSteps = true) :
    dim ≤ 2 ^ d_log ∧
    (∀ idx (hidx : idx < autSteps.length),
      let (pv, pf, _) := autSteps[idx]
      pf.length = dim ∧ (∀ x ∈ pf, x < dim) ∧
      ∃ e : codeGraph k cσ ≃g codeGraph k cσ,
        pv.length = k ∧ (∀ i : Fin k, pv.getD i.1 0 = (e i).1) ∧
        ∀ (G : SimpleGraph (Fin (k + r))) [DecidableRel G.Adj],
          idxTree.get (extCodeOfGraph k r G) < dim →
            idxTree.get (extCodeOfGraph k r (G.comap (liftRootPerm k r e).toEmbedding)) =
              pf.getD (idxTree.get (extCodeOfGraph k r G)) dim ∧
            idxTree.get (extCodeOfGraph k r (G.comap (liftRootPerm k r e).toEmbedding)) < dim) ∧
    (∀ e : codeGraph k cσ ≃g codeGraph k cσ,
      ∃ idx, ∃ (_hidx : idx < autSteps.length),
        (autSteps[idx]).1.length = k ∧
        ∀ i : Fin k, (autSteps[idx]).1.getD i.1 0 = (e i).1) := by
  unfold autStepsValid at hvalid
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hvalid
  rcases hvalid with ⟨⟨⟨hpow, hgens⟩, hmap⟩, hsteps⟩
  have hpow' : dim ≤ 2 ^ d_log := by simpa using hpow
  have hgen_spec : ∀ g ∈ gens,
      g.2.length = dim ∧ (∀ x ∈ g.2, x < dim) ∧
      ∃ e : codeGraph k cσ ≃g codeGraph k cσ,
        g.1.length = k ∧ (∀ i : Fin k, g.1.getD i.1 0 = (e i).1) ∧
        ∀ (G : SimpleGraph (Fin (k + r))) [DecidableRel G.Adj],
          idxTree.get (extCodeOfGraph k r G) < dim →
            idxTree.get (extCodeOfGraph k r (G.comap (liftRootPerm k r e).toEmbedding)) =
              g.2.getD (idxTree.get (extCodeOfGraph k r G)) dim ∧
            idxTree.get (extCodeOfGraph k r (G.comap (liftRootPerm k r e).toEmbedding)) < dim := by
    intro ⟨pv, pf⟩ hmem
    have hg := hgens (pv, pf) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hg
    rcases hg with ⟨⟨⟨hpv_aut, hpf_len⟩, hpf_lt⟩, hcheck⟩
    obtain ⟨hpv_len, _, _, e, he_eq⟩ := findAuts_sound σ_adj σ_degs hσ_adj hpv_aut
    have he_gd : ∀ i : Fin k, pv.getD i.1 0 = (e i).1 := fun i => by
      simp [List.getD, hpv_len, i.isLt, he_eq i]
    refine ⟨hpf_len, fun x hx => by simpa using hpf_lt x hx, e, hpv_len, he_gd, ?_⟩
    intro G _ hval
    have hgt := checkGenTree_sound hpow' heb idxTree pv pf hpf_len (fun x hx => by simpa using hpf_lt x hx)
      e hpv_len he_gd hcheck G
    simpa [hval] using hgt
  have hstep_ind : ∀ idx : ℕ, ∀ (hidx : idx < autSteps.length),
      let (pv, pf, _) := autSteps[idx]
      pf.length = dim ∧ (∀ x ∈ pf, x < dim) ∧
      ∃ e : codeGraph k cσ ≃g codeGraph k cσ,
        pv.length = k ∧ (∀ i : Fin k, pv.getD i.1 0 = (e i).1) ∧
        ∀ (G : SimpleGraph (Fin (k + r))) [DecidableRel G.Adj],
          idxTree.get (extCodeOfGraph k r G) < dim →
            idxTree.get (extCodeOfGraph k r (G.comap (liftRootPerm k r e).toEmbedding)) =
              pf.getD (idxTree.get (extCodeOfGraph k r G)) dim ∧
            idxTree.get (extCodeOfGraph k r (G.comap (liftRootPerm k r e).toEmbedding)) < dim := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | h idx ih =>
      intro hidx
      have hrow := checkAutStepsAux_nth hsteps idx hidx
      simp only [zero_add] at hrow
      rcases hrow with ⟨hpf_len, hpf_lt, hcase⟩
      rcases helem : autSteps[idx] with ⟨pv, pf, step⟩
      rw [helem] at hcase hpf_len hpf_lt
      dsimp only at hcase hpf_len hpf_lt
      refine ⟨hpf_len, hpf_lt, ?_⟩
      cases step with
      | none =>
        rcases hcase with ⟨_, rfl, rfl⟩
        refine ⟨RelIso.refl _, by simp, fun i => by simp [List.getD, i.isLt], ?_⟩
        intro G _ hval
        have hcongr := extCodeOfGraph_congr
          (G₁ := G.comap (liftRootPerm k r (RelIso.refl (codeGraph k cσ).Adj)).toEmbedding)
          (G₂ := G) (by ext a b; simp [liftRootPerm])
        rw [hcongr]
        rw [List.getD, List.getElem?_range hval, Option.getD_some]
        exact ⟨rfl, hval⟩
      | some pg =>
        rcases pg with ⟨p_idx, g_idx⟩
        rcases hcase with ⟨hp_lt, hg_lt, pv_p, pf_p, st_p, pv_g, pfTree_g, hp_get, hg_pv, hg_pft, hpv_comp, hpf_map⟩
        have hp_len_lt : p_idx < autSteps.length := lt_trans hp_lt hidx
        have hg_len_lt : g_idx < gens.length := by simpa using hg_lt
        have hp_elem : autSteps[p_idx]'hp_len_lt = (pv_p, pf_p, st_p) := by
          rw [List.getElem?_eq_getElem hp_len_lt] at hp_get
          exact Option.some.inj hp_get
        have hg_mem : gens[g_idx]'hg_len_lt ∈ gens := List.getElem_mem _
        have hg_p1 : (gens[g_idx]'hg_len_lt).1 = pv_g := by
          have := congrArg (List.map Prod.fst) (rfl : gens = gens)
          rw [List.getElem?_map, List.getElem?_eq_getElem hg_len_lt] at hg_pv
          exact Option.some.inj hg_pv
        have hg_pft_eq : btOfList dim d_log (gens[g_idx]'hg_len_lt).2 = pfTree_g := by
          rw [List.getElem?_map, List.getElem?_eq_getElem hg_len_lt] at hg_pft
          exact Option.some.inj hg_pft
        obtain ⟨hpf_p_len, hpf_p_lt, e_p, hpv_p_len, he_p_eq, hG_p⟩ := ih p_idx hp_lt hp_len_lt
        simp only [List.get_eq_getElem, hp_elem] at hpf_p_len hpf_p_lt hpv_p_len he_p_eq hG_p
        obtain ⟨hpf_g_len, hpf_g_lt, e_g, hpv_g_len, he_g_eq, hG_g⟩ := hgen_spec _ hg_mem
        rw [hg_p1] at hpv_g_len he_g_eq
        let e : codeGraph k cσ ≃g codeGraph k cσ := e_g.trans e_p
        refine ⟨e, ?_, ?_, ?_⟩
        · simp [← hpv_comp, composePermList]
        · intro i
          rw [← hpv_comp]
          rw [List.getD, List.getElem?_eq_getElem (by simp [composePermList])]
          simp only [composePermList, List.getElem_map, List.getElem_range, Option.getD_some]
          change pv_p.getD (pv_g.getD i.1 0) 0 = (e i).1
          rw [he_g_eq i, he_p_eq (e_g i)]
          rfl
        · intro G _ hval
          have hG1 := hG_p G hval
          let G₁ := G.comap (liftRootPerm k r e_p).toEmbedding
          have hG2 := hG_g G₁ hG1.2
          have hcom_eq : G.comap (liftRootPerm k r e).toEmbedding =
              G₁.comap (liftRootPerm k r e_g).toEmbedding := by
            ext a b
            have he_perm : (e : Equiv.Perm (Fin k)) = (e_p : Equiv.Perm (Fin k)) * (e_g : Equiv.Perm (Fin k)) := by
              ext x; rfl
            rw [he_perm, liftRootPerm_trans]
            simp [G₁, SimpleGraph.comap_adj, Equiv.Perm.mul_apply]
          rw [extCodeOfGraph_congr hcom_eq]
          have hidx_p_lt : idxTree.get (extCodeOfGraph k r G) < pf_p.length := by omega
          have hval1_lt : idxTree.get (extCodeOfGraph k r G₁) < dim := hG1.2
          have hval1_pow : idxTree.get (extCodeOfGraph k r G₁) < 2 ^ d_log := lt_of_lt_of_le hval1_lt hpow'
          have hpf_get : pf.getD (idxTree.get (extCodeOfGraph k r G)) dim =
              btGet d_log (idxTree.get (extCodeOfGraph k r G₁)) pfTree_g := by
            rw [hpf_map, List.getD, List.getElem?_eq_getElem (by simp; exact hidx_p_lt)]
            simp only [Option.getD_some, List.getElem_map]
            congr 1
            have h1 := hG1.1
            rw [List.getD, List.getElem?_eq_getElem hidx_p_lt, Option.getD_some] at h1
            exact h1.symm
          rw [hpf_get, ← hg_pft_eq, btGet_eq_get d_log _ _ hval1_pow,
            btOfList_get dim d_log (gens[g_idx]'hg_len_lt).2 _ hval1_pow]
          exact hG2
  refine ⟨hpow', hstep_ind, ?_⟩
  intro e
  have hmem := findAuts_complete σ_adj σ_degs hσ_adj hσ_degs e
  rw [← hmap] at hmem
  rw [List.mem_map] at hmem
  rcases hmem with ⟨row, hrow_mem, hrow_eq⟩
  obtain ⟨idx, hidx, hidx_get⟩ := List.getElem_of_mem hrow_mem
  refine ⟨idx, hidx, ?_, ?_⟩
  · rw [hidx_get, hrow_eq]; simp
  · intro i
    rw [hidx_get, hrow_eq]
    simp [List.getD, i.isLt]

def noTriExt (k r cσ : ℕ) (ext : ℕ) : Bool :=
  let c := cσ + 2 ^ (k * (k - 1) / 2) * ext
  let m := k + r
  (List.range m).all fun a =>
    (List.range m).all fun b =>
      (List.range m).all fun d =>
        !(a < b && b < d && k ≤ d && codeAdj c a b && codeAdj c b d && codeAdj c a d)

def checkIdxTreeTF (k r cσ eb dim : ℕ) (idxTree : BTree ℕ) : Bool :=
  checkTreeLeaves (fun bs val =>
    if noTriExt k r cσ (bitsToNat bs) then val < dim else val == dim) eb [] idxTree

lemma exists_pairBit_lt {m t : ℕ} (ht : t < m * (m - 1) / 2) :
    ∃ a b, a < b ∧ b < m ∧ pairBit a b = t := by
  induction m with
  | zero => simp at ht
  | succ m ih =>
    simp only [Nat.add_sub_cancel] at ht
    have htri := tri_div2_step m
    rw [← htri] at ht
    by_cases hlt : t < m * (m - 1) / 2
    · obtain ⟨a, b, hab, hbm, hp⟩ := ih hlt
      exact ⟨a, b, hab, by omega, hp⟩
    · refine ⟨t - m * (m - 1) / 2, m, by omega, by omega, ?_⟩
      dsimp [pairBit]
      omega

lemma graphToCode_split_prefix {k r cσ : ℕ} (hcσ : cσ < 2 ^ (k * (k - 1) / 2))
    (G : SimpleGraph (Fin (k + r))) [DecidableRel G.Adj]
    (hpref : G.comap (embTake k (k + r) (by omega) (Function.Embedding.refl _)) = codeGraph k cσ) :
    graphToCode (k + r) G = cσ + 2 ^ (k * (k - 1) / 2) * extCodeOfGraph k r G := by
  let base := k * (k - 1) / 2
  have hmod : graphToCode (k + r) G % 2 ^ base = cσ := by
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht : t < base
    · rw [Nat.testBit_mod_two_pow, show decide (t < base) = true by simp [ht], Bool.true_and]
      obtain ⟨a, b, hab, hbk, rfl⟩ := exists_pairBit_lt ht
      rw [graphToCode_testBit G (i := ⟨a, by omega⟩) (j := ⟨b, by omega⟩) hab]
      have hadj : decide (G.Adj ⟨a, by omega⟩ ⟨b, by omega⟩) = codeAdj cσ a b := by
        apply Bool.eq_iff_iff.mpr
        have h1 : G.Adj ⟨a, by omega⟩ ⟨b, by omega⟩ ↔ (codeGraph k cσ).Adj ⟨a, by omega⟩ ⟨b, hbk⟩ := by
          rw [← hpref]; rfl
        simp only [decide_eq_true_eq, h1]
        rfl
      rw [hadj, Nat.testBit_eq_decide_div_mod_eq]
      simp only [codeAdj, show a ≠ b by omega, ↓reduceIte, hab]
      apply Bool.eq_iff_iff.mpr
      simp
    · have hge1 : graphToCode (k + r) G % 2 ^ base < 2 ^ t :=
        lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by omega) (by omega))
      have hge2 : cσ < 2 ^ t :=
        lt_of_lt_of_le hcσ (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_eq_false_of_lt hge1, Nat.testBit_eq_false_of_lt hge2]
  have hdiv := Nat.mod_add_div (graphToCode (k + r) G) (2 ^ base)
  rw [hmod] at hdiv
  exact hdiv.symm

lemma checkIdxTreeTF_sound {k r cσ eb dim : ℕ} (hcσ : cσ < 2 ^ (k * (k - 1) / 2))
    (heb : eb = k * r + r * (r - 1) / 2)
    (idxTree : BTree ℕ)
    (hcheck : checkIdxTreeTF k r cσ eb dim idxTree = true)
    (G : SimpleGraph (Fin (k + r))) [DecidableRel G.Adj]
    (hpref : G.comap (embTake k (k + r) (by omega) (Function.Embedding.refl _)) = codeGraph k cσ)
    (htf : G.CliqueFree 3) :
    idxTree.get (extCodeOfGraph k r G) < dim := by
  subst heb
  let eb := k * r + r * (r - 1) / 2
  let bs := (List.range eb).map (fun t => (extCodeOfGraph k r G).testBit t)
  have hbs_len : bs.length = eb := by simp [bs]
  have hbs_eq : bitsToNat bs = extCodeOfGraph k r G := by
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht : t < eb
    · rw [bitsToNat_testBit bs t (by rw [hbs_len]; exact ht)]
      simp [bs, ht]
    · rw [bitsToNat_lt_testBit bs t (by rw [hbs_len]; omega)]
      exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (extCodeOfGraph_lt k r G)
        (Nat.pow_le_pow_right (by omega) (by omega)))).symm
  unfold checkIdxTreeTF at hcheck
  have hspec := checkTreeLeaves_sound _ idxTree eb hcheck bs hbs_len
  rw [hbs_eq] at hspec
  have hno : noTriExt k r cσ (extCodeOfGraph k r G) = true := by
    unfold noTriExt
    rw [← graphToCode_split_prefix hcσ G hpref]
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true']
    intro a ha b hb d hd
    apply Bool.eq_false_iff.mpr
    intro hbad
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad
    rcases hbad with ⟨⟨⟨⟨⟨hab, hbd⟩, hkd⟩, h1⟩, h2⟩, h3⟩
    have hcg := codeGraph_graphToCode (k + r) G
    have hadj1 : G.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by rw [← hcg]; exact h1
    have hadj2 : G.Adj ⟨b, hb⟩ ⟨d, hd⟩ := by rw [← hcg]; exact h2
    have hadj3 : G.Adj ⟨a, ha⟩ ⟨d, hd⟩ := by rw [← hcg]; exact h3
    exact htf {⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩} (by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hne
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact hadj1
        · exact hadj3
        · exact hadj1.symm
        · exact absurd rfl hne
        · exact hadj2
        · exact hadj3.symm
        · exact hadj2.symm
        · exact absurd rfl hne
      · have hne12 : (⟨a, ha⟩ : Fin (k + r)) ≠ ⟨b, hb⟩ := fun h => by have := Fin.mk.inj h; omega
        have hne13 : (⟨a, ha⟩ : Fin (k + r)) ≠ ⟨d, hd⟩ := fun h => by have := Fin.mk.inj h; omega
        have hne23 : (⟨b, hb⟩ : Fin (k + r)) ≠ ⟨d, hd⟩ := fun h => by have := Fin.mk.inj h; omega
        rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
          Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton])
  rw [hno] at hspec
  exact of_decide_eq_true hspec

-- Generalized `k`-flag extension subgraph isomorphism (`findFlagExt`)

private lemma dfsRootStep_take_cur {N : ℕ} (σ_adj : ℕ → ℕ → Bool) (σ_degs : List ℕ)
    (r_degs : List (FVert N × ℕ)) (rem pos : ℕ) (cur : List (FVert N)) (used : List ℕ) (res : List (FVert N))
    (hcur_len : cur.length = pos)
    (hres : dfsRootStep σ_adj σ_degs r_degs rem pos cur used = some res) :
    res.take pos = cur := by
  induction rem generalizing pos cur used with
  | zero =>
    simp only [dfsRootStep, Option.some.injEq] at hres
    subst hres
    simp [hcur_len]
  | succ rem ih =>
    simp only [dfsRootStep] at hres
    obtain ⟨j, _, _, _, hcont⟩ := tryListCands_sound _ _ _ _ _ _ 0 r_degs hres
    simp only [zero_add] at hcont
    have htake := ih (pos + 1) (cur ++ [(r_degs[j.1]).1]) (j.1 :: used) (by simp [hcur_len]) hcont
    have h1 : res.take pos = (res.take (pos + 1)).take pos := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [h1, htake, List.take_left' hcur_len]

def findFlagExt {N : ℕ} (k r : ℕ) (H_adj : ℕ → ℕ → Bool) (H_edges : ℕ)
    (H_degs H_degs_sorted : List ℕ) (Φ₀ A : List (FVert N)) : Bool :=
  let verts := Φ₀ ++ A
  if fvEdgeCount verts != H_edges then false
  else if fvSortedDegs verts != H_degs_sorted then false
  else
    let r_degs := verts.map (fun u => (u, fvDeg verts u))
    (dfsRootStep H_adj H_degs r_degs r k Φ₀ (List.range k)).isSome

lemma joinEmb_comp_liftExtPerm {N k r : ℕ} (Φ : Fin k ↪ Fin N)
    (η : Fin r ↪ {x : Fin N // x ∉ Finset.univ.image Φ}) (τ : Equiv.Perm (Fin r)) :
    (liftExtPerm k r τ).toEmbedding.trans (joinEmb Φ η) =
      joinEmb Φ ((τ.toEmbedding).trans η) := by
  ext i
  by_cases hi : i.1 < k
  · simp [liftExtPerm, hi]
  · simp [liftExtPerm, hi]

lemma findFlagExt_iff {N k r cH : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (H_adj : ℕ → ℕ → Bool) (H_edges : ℕ) (H_degs H_degs_sorted : List ℕ)
    (hH_adj : ∀ i < k + r, ∀ j < k + r, H_adj i j = codeAdj cH i j)
    (hH_edges : H_edges = edgeCountGraph (codeGraph (k + r) cH))
    (hH_degs_sorted : H_degs_sorted = sortedDegs (k + r) (codeGraph (k + r) cH))
    (hH_degs : ∀ i : Fin (k + r), H_degs.getD i.1 0 = degOf (codeGraph (k + r) cH) i)
    (Φ₀ A : List (FVert N))
    (hΦ_len : Φ₀.length = k) (hA_len : A.length = r)
    (hverts_nd : ((Φ₀ ++ A).map FVert.idx).Nodup)
    (hverts_adj : ∀ u ∈ Φ₀ ++ A, ∀ v ∈ Φ₀ ++ A, fvAdj u v = decide (G.Adj u.idx v.idx))
    (Φ : Fin k ↪ Fin N)
    (hΦ_idx : ∀ i : Fin k, Φ i = (Φ₀[i.1]'(by omega)).idx)
    (hΦ_root : ∀ p q (hpq : p < q) (hq : q < k),
      fvAdj (Φ₀[q]'(by omega)) (Φ₀[p]'(by omega)) = codeAdj cH q p)
    (η : Fin r ↪ {x : Fin N // x ∉ Finset.univ.image Φ})
    (hη_idx : ∀ j : Fin r, (η j).1 = (A[j.1]'(by omega)).idx) :
    findFlagExt k r H_adj H_edges H_degs H_degs_sorted Φ₀ A = true ↔
      ∃ τ : Equiv.Perm (Fin r),
        (codeGraph (k + r) (codeOfEmb G (joinEmb Φ η))).comap (liftExtPerm k r τ).toEmbedding =
          codeGraph (k + r) cH := by
  let verts := Φ₀ ++ A
  have hv_len : verts.length = k + r := by simp [verts, hΦ_len, hA_len]
  let Φ_verts : Fin (k + r) ↪ Fin N :=
    { toFun := fun i => (verts[i.1]'(by omega)).idx
      inj' := fun i₁ i₂ heq => by
        have heq' : (verts.map FVert.idx)[i₁.1]'(by simp [hv_len]) =
            (verts.map FVert.idx)[i₂.1]'(by simp [hv_len]) := by simpa using heq
        exact Fin.ext (hverts_nd.getElem_inj_iff.mp heq') }
  have hΦv_idx : ∀ i : Fin (k + r), (verts[i.1]'(by omega)).idx = Φ_verts i := fun _ => rfl
  constructor
  · intro hfe
    unfold findFlagExt at hfe
    dsimp only at hfe
    split_ifs at hfe with h1 h2
    rw [Option.isSome_iff_exists] at hfe
    rcases hfe with ⟨res, hres⟩
    let r_degs := verts.map (fun u => (u, fvDeg verts u))
    have hr_len : r_degs.length = k + r := by simp [r_degs, hv_len]
    let idxs0 : List (Fin r_degs.length) := (List.finRange k).map (fun i => ⟨i.1, by omega⟩)
    have hcur_eq : Φ₀ = idxs0.map (fun j => (r_degs[j.1]).1) := by
      refine List.ext_getElem (by simp [idxs0, hΦ_len]) fun i h1 h2 => ?_
      have hik : i < Φ₀.length := by simpa [hΦ_len] using h1
      simp only [idxs0, r_degs, verts, List.getElem_map, List.getElem_finRange]
      have hlt : i < (Φ₀ ++ A).length := by simp; omega
      change Φ₀[i]'hik = (Φ₀ ++ A)[i]'hlt
      rw [List.getElem_append_left hik]
    have hnd0 : idxs0.Nodup :=
      List.Nodup.map (fun i j h => Fin.ext (Fin.mk.inj h)) (List.nodup_finRange k)
    have hused0 : ∀ j ∈ idxs0, j.1 ∈ List.range k := by
      intro j hj
      simp only [idxs0, List.mem_map, List.mem_finRange, true_and] at hj
      rcases hj with ⟨i, rfl⟩
      simpa using i.isLt
    have hadj0 : ∀ p q (hpq : p < q) (hq : q < k),
        fvAdj (Φ₀[q]'(by omega)) (Φ₀[p]'(by omega)) = H_adj q p := fun p q hpq hq => by
      rw [hΦ_root p q hpq hq, hH_adj q (by omega) p (by omega)]
    obtain ⟨idxs, hid_len, hid_nd, hres_eq, hadj_res⟩ :=
      dfsRootStep_sound_aux H_adj H_degs r_degs r k Φ₀ (List.range k) idxs0
        hcur_eq hΦ_len hnd0 hused0 hadj0 hres
    have htake := dfsRootStep_take_cur H_adj H_degs r_degs r k Φ₀ (List.range k) res hΦ_len hres
    have hall : ∀ x : Fin r_degs.length, x ∈ idxs := fun x => by
      have hcard : idxs.toFinset.card = Fintype.card (Fin r_degs.length) := by
        rw [List.toFinset_card_of_nodup hid_nd, Fintype.card_fin]
        omega
      exact List.mem_toFinset.mp ((Finset.eq_univ_of_card idxs.toFinset hcard) ▸ Finset.mem_univ x)
    have hid_perm : idxs.Perm (List.finRange r_degs.length) :=
      (List.perm_ext_iff_of_nodup hid_nd (List.nodup_finRange _)).2
        fun x => ⟨fun _ => List.mem_finRange x, fun _ => hall x⟩
    have hmap_eq : (List.finRange r_degs.length).map (fun j : Fin r_degs.length => (r_degs[j.1]).1) = verts := by
      refine List.ext_getElem (by simp [r_degs]) fun i h1 h2 => ?_
      simp [r_degs]
    have hres_perm : res.Perm verts := by
      rw [hres_eq, ← hmap_eq]
      exact hid_perm.map _
    have hres_len : res.length = k + r := by rw [hres_perm.length_eq, hv_len]
    have hdrop_perm : (res.drop k).Perm A := by
      have h1 : Φ₀ ++ res.drop k = res := by rw [← htake]; exact List.take_append_drop k res
      have h2 : (Φ₀ ++ res.drop k).Perm (Φ₀ ++ A) := by rw [h1]; exact hres_perm
      exact (List.perm_append_left_iff Φ₀).mp h2
    have hres_idx_drop_perm : ((res.drop k).map FVert.idx).Perm (A.map FVert.idx) :=
      hdrop_perm.map FVert.idx
    have hA_nd : (A.map FVert.idx).Nodup :=
      hverts_nd.sublist ((List.sublist_append_right Φ₀ A).map FVert.idx)
    have hdrop_mem : ∀ j : Fin r, (res[k + j.1]'(by omega)).idx ∈ A.map FVert.idx := fun j => by
      rw [← hres_idx_drop_perm.mem_iff]
      refine List.mem_map.mpr ⟨res[k + j.1]'(by omega), ?_, rfl⟩
      rw [← List.getElem_drop]
      exact List.getElem_mem (by simp [hres_len])
    let g : Fin r → Fin r := fun j =>
      ⟨(A.map FVert.idx).idxOf (res[k + j.1]'(by omega)).idx, by
        have := List.idxOf_lt_length_iff.mpr (hdrop_mem j)
        simpa [hA_len] using this⟩
    have hg_get : ∀ j : Fin r, (A[(g j).1]'(by omega)).idx = (res[k + j.1]'(by omega)).idx := fun j => by
      have hlt : (A.map FVert.idx).idxOf (res[k + j.1]'(by omega)).idx < (A.map FVert.idx).length :=
        List.idxOf_lt_length_iff.mpr (hdrop_mem j)
      have hget := List.getElem_idxOf hlt
      rw [List.getElem_map] at hget
      exact hget
    have hres_nd : (res.map FVert.idx).Nodup := hverts_nd.perm (hres_perm.symm.map FVert.idx)
    have hg_inj : Function.Injective g := fun j₁ j₂ heq => by
      have hidx_eq : (res.map FVert.idx)[k + j₁.1]'(by simp [hres_len]) =
          (res.map FVert.idx)[k + j₂.1]'(by simp [hres_len]) := by
        simp only [List.getElem_map, ← hg_get, heq]
      have hmk := hres_nd.getElem_inj_iff.mp hidx_eq
      exact Fin.ext (by omega)
    let τ : Equiv.Perm (Fin r) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    refine ⟨τ, ?_⟩
    rw [show codeGraph (k + r) (codeOfEmb G (joinEmb Φ η)) = G.comap (joinEmb Φ η) from
      codeGraph_graphToCode (k + r) (G.comap (joinEmb Φ η))]
    have hcomp_emb : (⇑(joinEmb Φ η) ∘ ⇑(liftExtPerm k r τ).toEmbedding) =
        ⇑(joinEmb Φ ((τ.toEmbedding).trans η)) := by
      funext i; exact congrArg (fun f : Fin (k + r) ↪ Fin N => f i) (joinEmb_comp_liftExtPerm Φ η τ)
    rw [SimpleGraph.comap_comap, hcomp_emb]
    have hjoin_eq : ∀ i : Fin (k + r),
        joinEmb Φ ((τ.toEmbedding).trans η) i = (res[i.1]'(by omega)).idx := fun i => by
      by_cases hi : i.1 < k
      · simp only [joinEmb_lt _ _ _ hi, hΦ_idx]
        have hget_take : (res.take k)[i.1]'(by simp [hres_len]; omega) = Φ₀[i.1]'(by omega) := by
          simp only [htake]
        rw [← hget_take, List.getElem_take]
      · simp only [joinEmb_ge _ _ _ hi, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          hη_idx, τ, Equiv.ofBijective_apply, hg_get,
          Nat.add_sub_cancel' (Nat.le_of_not_lt hi)]
    ext a b
    rcases lt_trichotomy a.1 b.1 with hab | hab | hab
    · have hadj_ba := hadj_res a.1 b.1 (by omega) (by omega) hab
      have ha_mem : res[a.1]'(by omega) ∈ verts := hres_perm.mem_iff.mp (List.getElem_mem _)
      have hb_mem : res[b.1]'(by omega) ∈ verts := hres_perm.mem_iff.mp (List.getElem_mem _)
      rw [hverts_adj _ hb_mem _ ha_mem, hH_adj b.1 b.isLt a.1 a.isLt, codeAdj_symm] at hadj_ba
      simp only [SimpleGraph.comap_adj, hjoin_eq a, hjoin_eq b]
      change G.Adj _ _ ↔ codeAdj cH a.1 b.1 = true
      rw [G.adj_comm, ← decide_eq_true_eq (p := G.Adj (res[b.1]'(by omega)).idx (res[a.1]'(by omega)).idx),
        hadj_ba]
    · have : a = b := Fin.ext hab
      subst this; simp
    · have hadj_ab := hadj_res b.1 a.1 (by omega) (by omega) hab
      have ha_mem : res[a.1]'(by omega) ∈ verts := hres_perm.mem_iff.mp (List.getElem_mem _)
      have hb_mem : res[b.1]'(by omega) ∈ verts := hres_perm.mem_iff.mp (List.getElem_mem _)
      rw [hverts_adj _ ha_mem _ hb_mem, hH_adj a.1 a.isLt b.1 b.isLt] at hadj_ab
      simp only [SimpleGraph.comap_adj, hjoin_eq a, hjoin_eq b]
      change G.Adj _ _ ↔ codeAdj cH a.1 b.1 = true
      rw [← decide_eq_true_eq (p := G.Adj (res[a.1]'(by omega)).idx (res[b.1]'(by omega)).idx),
        hadj_ab]
  · rintro ⟨τ, hτ⟩
    rw [show codeGraph (k + r) (codeOfEmb G (joinEmb Φ η)) = G.comap (joinEmb Φ η) from
      codeGraph_graphToCode (k + r) (G.comap (joinEmb Φ η))] at hτ
    have hcomp_emb : (⇑(joinEmb Φ η) ∘ ⇑(liftExtPerm k r τ).toEmbedding) =
        ⇑(joinEmb Φ ((τ.toEmbedding).trans η)) := by
      funext i; exact congrArg (fun f : Fin (k + r) ↪ Fin N => f i) (joinEmb_comp_liftExtPerm Φ η τ)
    rw [SimpleGraph.comap_comap, hcomp_emb] at hτ
    let e_fin : Equiv.Perm (Fin (k + r)) := liftExtPerm k r τ
    have he_eq : ∀ i : Fin (k + r), Φ_verts (e_fin i) = joinEmb Φ ((τ.toEmbedding).trans η) i := by
      intro i
      by_cases hi : i.1 < k
      · have h1 : (e_fin i).1 = i.1 := by simp [e_fin, liftExtPerm, hi]
        have hlt : (e_fin i).1 < Φ₀.length := by omega
        change (verts[(e_fin i).1]'(by omega)).idx = _
        rw [List.getElem_append_left hlt, joinEmb_lt _ _ _ hi, hΦ_idx ⟨i.1, hi⟩]
        simp only [h1]
      · have h1 : (e_fin i).1 = k + (τ ⟨i.1 - k, by omega⟩).1 := by simp [e_fin, liftExtPerm, hi]
        have hge : Φ₀.length ≤ (e_fin i).1 := by omega
        change (verts[(e_fin i).1]'(by omega)).idx = _
        rw [List.getElem_append_right hge, joinEmb_ge _ _ _ hi,
          Function.Embedding.trans_apply, Equiv.coe_toEmbedding, hη_idx]
        congr 1; congr 1
        simp only [h1, hΦ_len, Nat.add_sub_cancel_left]
    let e : codeGraph (k + r) cH ≃g G.comap Φ_verts :=
      ⟨e_fin, fun {a b} => by
        rw [SimpleGraph.comap_adj, he_eq a, he_eq b]
        change (G.comap (joinEmb Φ ((τ.toEmbedding).trans η))).Adj a b ↔ _
        rw [hτ]⟩
    have hedge : fvEdgeCount verts = H_edges := by
      rw [fvEdgeCount_eq_edgeCountGraph G Φ_verts verts hv_len hΦv_idx hverts_adj,
        edgeCountGraph_iso _ _ e.symm, hH_edges]
    have hdegs : fvSortedDegs verts = H_degs_sorted := by
      rw [fvSortedDegs_eq_sortedDegs G Φ_verts verts hv_len hΦv_idx hverts_adj,
        sortedDegs_iso _ _ e.symm, hH_degs_sorted]
    dsimp only [verts] at hedge hdegs
    unfold findFlagExt
    dsimp only
    rw [if_neg (by simp [hedge]), if_neg (by simp [hdegs])]
    let r_degs := verts.map (fun u => (u, fvDeg verts u))
    have hr_len : r_degs.length = k + r := by simp [r_degs, hv_len]
    let idxs : List (Fin r_degs.length) := (List.finRange (k + r)).map (fun i => ⟨(e_fin i).1, by omega⟩)
    have hr_get : ∀ t : ℕ, ∀ (ht : t < k + r),
        r_degs[(idxs[t]'(by simp [idxs]; exact ht)).1]'(by simp [idxs, hr_len]) =
          (verts[(e_fin ⟨t, ht⟩).1]'(by omega), fvDeg verts (verts[(e_fin ⟨t, ht⟩).1]'(by omega))) := by
      intro t ht
      simp [idxs, r_degs]
    refine dfsRootStep_complete_aux H_adj H_degs r_degs r k Φ₀ (List.range k) idxs
      (by simp [idxs])
      (List.Nodup.map (fun i j h => e_fin.injective (Fin.ext (Fin.mk.inj h))) (List.nodup_finRange (k + r)))
      hΦ_len ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [hr_get p (by omega)]
      simp [e_fin, liftExtPerm, hp, verts, List.getElem_append_left (by omega : p < Φ₀.length)]
    · intro t ht1 ht2
      simp only [idxs, List.getElem_map, List.getElem_finRange, List.mem_range, e_fin, liftExtPerm]
      have hnot : ¬ t < k := by omega
      simp [hnot]
    · intro t ht1 ht2
      rw [hr_get t ht2]
      dsimp only
      rw [fvDeg_eq_degOf G Φ_verts verts hv_len hΦv_idx hverts_adj (e_fin ⟨t, ht2⟩)]
      change degOf (G.comap Φ_verts) (e ⟨t, ht2⟩) = H_degs.getD t 0
      rw [degOf_iso _ _ e ⟨t, ht2⟩, hH_degs ⟨t, ht2⟩]
    · intro t p ht1 ht2 hp
      rw [hr_get t ht2]
      dsimp only
      have hpm : Φ₀[p]'(by omega) = verts[p]'(by omega) := by
        simp [verts, List.getElem_append_left (by omega : p < Φ₀.length)]
      have h1_mem : verts[(e_fin ⟨t, ht2⟩).1]'(by omega) ∈ verts := List.getElem_mem _
      have h2_mem : Φ₀[p]'(by omega) ∈ verts := hpm ▸ List.getElem_mem _
      rw [hverts_adj _ h1_mem _ h2_mem]
      have hp_eq : (Φ₀[p]'(by omega)).idx = (verts[(e_fin ⟨p, by omega⟩).1]'(by omega)).idx := by
        simp [e_fin, liftExtPerm, hp, hpm]
      rw [hp_eq, hH_adj t ht2 p (by omega)]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff]
      change (G.comap Φ_verts).Adj (e ⟨t, ht2⟩) (e ⟨p, by omega⟩) ↔ _
      rw [e.map_rel_iff]
      rfl
    · intro t₁ t₂ _ ht12 ht2
      rw [hr_get t₂ ht2, hr_get t₁ (by omega)]
      dsimp only
      have h1_mem : verts[(e_fin ⟨t₂, ht2⟩).1]'(by omega) ∈ verts := List.getElem_mem _
      have h2_mem : verts[(e_fin ⟨t₁, by omega⟩).1]'(by omega) ∈ verts := List.getElem_mem _
      rw [hverts_adj _ h1_mem _ h2_mem, hH_adj t₂ ht2 t₁ (by omega)]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff]
      change (G.comap Φ_verts).Adj (e ⟨t₂, ht2⟩) (e ⟨t₁, by omega⟩) ↔ _
      rw [e.map_rel_iff]
      rfl

end CombSymm

end Erdos23

