import Submission.SafePath

/-! # Padding abundant simple paths and finding a second anchor -/

namespace Erdos571

open Finset SimpleGraph Function

variable {V : Type*} {G : SimpleGraph V}

private lemma safePath_snoc [DecidableEq V] {S : Finset V} {k : ℕ} {x y z : V}
    (hp : SafePath G k x z (insert y S)) (hx : x ≠ y) (hz : z ∉ S) (hzy : G.Adj z y) :
    SafePath G (k+1) x y S := by
  obtain ⟨p, p0, pk, pedge, pinj, pav⟩ := hp
  have hy : y ∉ Set.range p := by
    rintro ⟨i, hi⟩
    by_cases h0 : i = 0
    · exact hx (p0.symm.trans (h0 ▸ hi))
    by_cases he : i = Fin.last k
    · exact hzy.ne (pk.symm.trans (he ▸ hi))
    have hv0 : 0 < i.val := by
      by_contra! hn
      exact h0 <| Fin.ext (by simpa using hn)
    have hve : i.val < k := by
      have hh := i.isLt
      by_contra! hn
      exact he <| Fin.ext (by simpa using (show i.val = k by omega))
    exact pav i hv0 hve (by simp [hi])
  refine ⟨Fin.snoc p y, ?_, by simp, ?_, Fin.snoc_injective_iff.mpr ⟨pinj,hy⟩, ?_⟩
  · simpa only [← Fin.castSucc_zero (n := k+1), Fin.snoc_castSucc] using p0
  · intro i
    cases i using Fin.lastCases with
    | last => simpa [Fin.succ_last, pk] using hzy
    | cast i => simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using pedge i
  · intro i
    cases i using Fin.lastCases with
    | last => simp
    | cast i =>
      simp only [Fin.val_castSucc, Fin.snoc_castSucc]
      intro h0 _
      by_cases he : i = Fin.last k
      · simpa [he, pk] using hz
      · have hlt : i.val < k := by
          have hi := i.isLt
          have hh : i.val ≠ k := fun h => he (Fin.ext h)
          omega
        exact fun hs => pav i h0 hlt (Finset.mem_insert_of_mem hs)

/-- A fresh final step can be attached to a rich path. -/
lemma richPath_step [DecidableEq V] [DecidableRel G.Adj] {k B : ℕ} {x y : V} {A : Finset V}
    (hxy : x ≠ y) (hdeg : B + 1 < (A.filter (G.Adj y)).card)
    (h : ∀ z ∈ A, x ≠ z → RichPath G k x z (B+1)) : RichPath G (k+1) x y B := by
  intro S hS
  have hlt : (insert x S).card < (A.filter (G.Adj y)).card :=
    lt_of_le_of_lt ((Finset.card_insert_le _ _).trans (by omega)) hdeg
  obtain ⟨z, hz, hsv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hzA, hyz⟩ := Finset.mem_filter.mp hz
  have hz0 : x ≠ z := fun he => hsv (he ▸ Finset.mem_insert_self _ _)
  exact safePath_snoc (h z hzA hz0 (insert y S) ((Finset.card_insert_le _ _).trans (by omega)))
    hxy (fun hzS => hsv (Finset.mem_insert_of_mem hzS)) hyz.symm

private def altSide (A B : Finset V) : ℕ → Finset V
  | 0 => A
  | m+1 => altSide B A m

private lemma altSide_flip (A B : Finset V) (m : ℕ) :
    (altSide A B m = A ∧ altSide B A m = B) ∨
    (altSide A B m = B ∧ altSide B A m = A) := by
  induction m with
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | succ m ih =>
    change (altSide B A m = A ∧ altSide A B m = B) ∨
      (altSide B A m = B ∧ altSide A B m = A)
    rcases ih with h | h
    · exact Or.inr h.symm
    · exact Or.inl h.symm

private lemma richPath_alternating [DecidableEq V] [DecidableRel G.Adj]
    (j : ℕ) (A B : Finset V) (M : ℕ) (x : V)
    (hAB : ∀ y ∈ A, M ≤ (B.filter (G.Adj y)).card)
    (hBA : ∀ z ∈ B, M ≤ (A.filter (G.Adj z)).card)
    (hbase : ∀ y ∈ A, x ≠ y → RichPath G j x y M) : ∀ ℓ N : ℕ, N + ℓ + 1 ≤ M →
    ∀ y ∈ altSide A B ℓ, x ≠ y → RichPath G (j+ℓ) x y N := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro N hN y hy hxy
    exact (hbase y hy hxy).mono (by omega)
  | succ ℓ ih =>
    intro N hN y hy hxy
    obtain ha | ha := altSide_flip A B ℓ
    · rw [altSide, ha.2] at hy
      apply richPath_step (A := A) hxy ((show N+1 < M by omega).trans_le (hBA y hy))
      intro z hz hxz
      exact ih (N+1) (by omega) z (ha.1.symm ▸ hz) hxz
    · rw [altSide, ha.2] at hy
      apply richPath_step (A := B) hxy ((show N+1 < M by omega).trans_le (hAB y hy))
      intro z hz hxz
      exact ih (N+1) (by omega) z (ha.1.symm ▸ hz) hxz

/-- Retain the original anchored set and find a new anchor with a right branch set of the same size. -/
lemma anchored_fat_of_core [DecidableEq V] [DecidableRel G.Adj]
    {w : V} {X Y Z : Finset V} {M j k B : ℕ} (hjk : j ≤ k)
    (hlarge : B + k + 2 * X.card + 3 ≤ M)
    (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (hYZ : ∀ y ∈ Y, M ≤ (Z.filter (G.Adj y)).card)
    (hZY : ∀ z ∈ Z, M ≤ (Y.filter (G.Adj z)).card)
    (hbase : ∀ x ∈ X, ∀ y ∈ Y, RichPath G j x y M) :
    ∃ b : V, ∃ U : Finset V, b ≠ w ∧ b ∉ X ∧ U.card = X.card ∧
      w ∉ U ∧ b ∉ U ∧ Disjoint X U ∧ (∀ u ∈ U, G.Adj b u) ∧
      ∀ x ∈ X, ∀ u ∈ U, RichPath G k x u B := by
  classical
  let ℓ := k-j
  let A := altSide Y Z ℓ
  let C := altSide Z Y ℓ
  have hAC : A.Nonempty ∧ C.Nonempty ∧ (∀ y ∈ A, M ≤ (C.filter (G.Adj y)).card) ∧
      (∀ z ∈ C, M ≤ (A.filter (G.Adj z)).card) := by
    rcases altSide_flip Y Z ℓ with h | h
    · simpa only [A,C,h.1,h.2] using ⟨hY,hZ,hYZ,hZY⟩
    · simpa only [A,C,h.1,h.2] using ⟨hZ,hY,hZY,hYZ⟩
  obtain ⟨a, ha⟩ := hAC.1
  have hdeg := (hAC.2.2.1 a ha).trans (Finset.card_filter_le ..)
  obtain ⟨b,hb,hb'⟩ := exists_mem_notMem_of_card_lt_card (show (insert w X).card < C.card by
    have hc := card_insert_le w X; omega)
  have hpool := hAC.2.2.2 _ hb
  let W := insert w (insert b X)
  let pool := (A.filter (G.Adj b)) \ W
  have hp : X.card ≤ pool.card := by
    dsimp only [pool]
    have hs := Finset.le_card_sdiff W (A.filter (G.Adj b))
    have hw : W.card ≤ X.card+2 := (card_insert_le _ _).trans (by have := card_insert_le b X; omega)
    omega
  obtain ⟨U,hU,hcard⟩ := Finset.exists_subset_card_eq hp
  have hU' (u) (hu : u ∈ U) : u ∈ A ∧ G.Adj b u ∧ u ≠ w ∧ u ≠ b ∧ u ∉ X := by
    have hh := mem_sdiff.mp (hU hu)
    simp only [W, mem_insert, not_or] at hh
    exact ⟨(mem_filter.mp hh.1).1, (mem_filter.mp hh.1).2, hh.2⟩
  have hbw := (not_or.mp <| mt mem_insert.mpr hb').1
  have hbX := (not_or.mp <| mt mem_insert.mpr hb').2
  refine ⟨b,U,hbw,hbX,hcard,(fun hu => (hU' _ hu).2.2.1 rfl),
    (fun hu => (hU' _ hu).2.2.2.1 rfl), disjoint_left.mpr ?_, fun u hu => (hU' _ hu).2.1, ?_⟩
  · intro u hx hu
    exact (hU' _ hu).2.2.2.2 hx
  · intro x hx u hu
    have ha : u ∈ altSide Y Z ℓ := (hU' _ hu).1
    have hne : x ≠ u := fun e => (hU' _ hu).2.2.2.2 (e ▸ hx)
    have hh : B + ℓ + 1 ≤ M := by dsimp [ℓ]; omega
    simpa [ℓ, Nat.add_sub_of_le hjk] using
      richPath_alternating j Y Z M x hYZ hZY (fun v hv _ => hbase x hx v hv) ℓ B hh u ha hne

end Erdos571
