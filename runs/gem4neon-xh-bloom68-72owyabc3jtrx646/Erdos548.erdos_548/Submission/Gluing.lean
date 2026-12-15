import Mathlib

/-!
# Universal Sequence Gluing Lemma and Cyclic Arc Properties

This file proves the Universal Sequence Gluing Lemma: for any finite set `s` and any two
predicates `A, B : List α → Prop`, the sum of hitting times of the concatenation predicate
`concatPred A B` over all linear orderings of `s` is at most the sum of hitting times of `A`
plus the sum of hitting times of `B`.

As a corollary, for any distinct vertices `v, u : Fin n` and prefix-monotone predicates `A, B`,
the number of permutations `π : Equiv.Perm (Fin n)` where the open clockwise arc `arc π v u`
fails `concatPred A B` is bounded by the sum of the failure counts for `A` and `B`.
-/

namespace Erdos548

section HitTime

/-- The concatenation of two list predicates: `W` splits as `W₁ ++ W₂` with `A W₁` and `B W₂`. -/
def concatPred {α : Type*} (A B : List α → Prop) (W : List α) : Prop :=
  ∃ W₁ W₂, W = W₁ ++ W₂ ∧ A W₁ ∧ B W₂

/-- A list predicate is prefix-monotone if it is preserved by appending arbitrary suffixes. -/
def PrefixMono {α : Type*} (P : List α → Prop) : Prop :=
  ∀ W₁ W₂, P W₁ → P (W₁ ++ W₂)

lemma PrefixMono.sublist {α : Type*} {P : List α → Prop}
    (h : ∀ W₁ W₂, W₁.Sublist W₂ → P W₁ → P W₂) : PrefixMono P :=
  fun W₁ W₂ hW₁ => h W₁ (W₁ ++ W₂) (List.sublist_append_left W₁ W₂) hW₁

lemma PrefixMono.cons {α : Type*} {P : List α → Prop} (h : PrefixMono P) (x : α) :
    PrefixMono (fun s => P (x :: s)) :=
  fun W₁ W₂ hW₁ => h (x :: W₁) W₂ hW₁

lemma PrefixMono.concat {α : Type*} {A B : List α → Prop} (hB : PrefixMono B) :
    PrefixMono (concatPred A B) := by
  rintro W₁ W₂ ⟨U₁, U₂, rfl, hA, hBU₂⟩
  exact ⟨U₁, U₂ ++ W₂, by simp [List.append_assoc], hA, hB U₂ W₂ hBU₂⟩

/-- Indicator returning `0` if `P` holds and `1` if `¬ P`. Avoids dependent `Decidable` issues. -/
noncomputable def failInd (P : Prop) : ℕ :=
  @ite ℕ P (Classical.propDecidable P) 0 1

@[simp] lemma failInd_of_pos {P : Prop} (h : P) : failInd P = 0 := by
  unfold failInd; exact if_pos h

@[simp] lemma failInd_of_neg {P : Prop} (h : ¬ P) : failInd P = 1 := by
  unfold failInd; exact if_neg h

lemma failInd_le_one (P : Prop) : failInd P ≤ 1 := by
  by_cases h : P <;> simp [h]

lemma failInd_anti {P Q : Prop} (h : P → Q) : failInd Q ≤ failInd P := by
  by_cases hP : P
  · simp [hP, h hP]
  · simp [hP, failInd_le_one]

/-- Recursive hitting time of predicate `P` along prefixes of `l`.
If `P` holds on some prefix `l.take k`, returns the smallest such `k`; otherwise `l.length + 1`. -/
noncomputable def hitTime {α : Type*} (P : List α → Prop) : List α → ℕ
  | [] => failInd (P [])
  | x :: l => @ite ℕ (P []) (Classical.propDecidable (P [])) 0 (1 + hitTime (fun s => P (x :: s)) l)

lemma hitTime_nil {α : Type*} (P : List α → Prop) [Decidable (P [])] :
    hitTime P [] = if P [] then 0 else 1 := by
  by_cases h : P [] <;> simp [hitTime, h]

lemma hitTime_cons {α : Type*} (P : List α → Prop) [Decidable (P [])] (x : α) (l : List α) :
    hitTime P (x :: l) = if P [] then 0 else 1 + hitTime (fun s => P (x :: s)) l := by
  by_cases h : P [] <;> simp [hitTime, h]

lemma hitTime_congr {α : Type*} {P Q : List α → Prop} (h : ∀ s, P s ↔ Q s) :
    ∀ l : List α, hitTime P l = hitTime Q l
  | [] => by
    by_cases h0 : P []
    · simp [hitTime, h0, (h []).mp h0]
    · simp [hitTime, h0, mt (h []).mpr h0]
  | x :: l => by
    by_cases h0 : P []
    · simp [hitTime, h0, (h []).mp h0]
    · have hQ0 : ¬ Q [] := mt (h []).mpr h0
      simp only [hitTime, if_neg h0, if_neg hQ0]
      congr 1
      exact hitTime_congr (fun s => h (x :: s)) l

lemma hitTime_anti {α : Type*} {P Q : List α → Prop} (h : ∀ s, P s → Q s) :
    ∀ l : List α, hitTime Q l ≤ hitTime P l
  | [] => failInd_anti (h [])
  | x :: l => by
    by_cases hP : P []
    · simp [hitTime, hP, h [] hP]
    · by_cases hQ : Q []
      · simp [hitTime, hQ]
      · simp only [hitTime, if_neg hP, if_neg hQ]
        exact Nat.add_le_add_left (hitTime_anti (fun s hs => h (x :: s) hs) l) 1

lemma hitTime_le_snoc {α : Type*} (P : List α → Prop) (x : α) :
    ∀ l : List α, hitTime P l ≤ hitTime P (l ++ [x])
  | [] => by
    by_cases h0 : P []
    · simp [hitTime, h0]
    · simp [hitTime, h0]
  | y :: l => by
    by_cases h0 : P []
    · simp [hitTime, h0]
    · simp only [List.cons_append, hitTime, if_neg h0]
      exact Nat.add_le_add_left (hitTime_le_snoc (fun s => P (y :: s)) x l) 1

lemma concatPred_nil_iff {α : Type*} (A B : List α → Prop) :
    concatPred A B [] ↔ A [] ∧ B [] := by
  constructor
  · rintro ⟨W₁, W₂, h, hA, hB⟩
    rcases List.append_eq_nil_iff.mp h.symm with ⟨rfl, rfl⟩
    exact ⟨hA, hB⟩
  · rintro ⟨hA, hB⟩
    exact ⟨[], [], rfl, hA, hB⟩

lemma concatPred_cons_iff {α : Type*} {A B : List α → Prop} (hA0 : ¬ A []) (x : α) (s : List α) :
    concatPred A B (x :: s) ↔ concatPred (fun t => A (x :: t)) B s := by
  constructor
  · rintro ⟨W₁, W₂, h, hAW₁, hBW₂⟩
    cases W₁ with
    | nil => exact absurd hAW₁ hA0
    | cons y W₁' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨W₁', W₂, rfl, hAW₁, hBW₂⟩
  · rintro ⟨W₁', W₂, rfl, hA, hB⟩
    exact ⟨x :: W₁', W₂, rfl, hA, hB⟩

lemma hitTime_eq_sum_prefix_fail {α : Type*} {P : List α → Prop} (hP : PrefixMono P) :
    ∀ l : List α,
      hitTime P l = ∑ i : Fin (l.length + 1), failInd (P (l.take i.val))
  | [] => by
    simp [hitTime]
  | x :: l => by
    rw [hitTime, List.length_cons, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.take_zero, Fin.val_succ, List.take_succ_cons]
    by_cases h0 : P []
    · simp only [if_pos h0, failInd_of_pos h0, zero_add]
      symm
      apply Finset.sum_eq_zero
      intro i _
      have h1 : P (x :: l.take i.val) := by
        simpa using hP [] (x :: l.take i.val) h0
      simp [h1]
    · simp only [if_neg h0, failInd_of_neg h0]
      congr 1
      exact hitTime_eq_sum_prefix_fail (hP.cons x) l

end HitTime

section UniversalGluing

/-- Convert a bijection `Fin m ≃ s` into the corresponding `List α` of length `m`. -/
def equivToList {α : Type*} {s : Finset α} {m : ℕ} (e : Fin m ≃ s) : List α :=
  (List.finRange m).map (fun i => (e i : α))

/-- Bijection between `Fin (m + 1) ≃ s` and `(x : s) × (Fin m ≃ s.erase x)` splitting at `0`. -/
noncomputable def frontSplitEquiv {α : Type*} [DecidableEq α] (s : Finset α) (m : ℕ) :
    (Fin (m + 1) ≃ s) ≃ (x : s) × (Fin m ≃ (s.erase x.1)) where
  toFun e :=
    ⟨e 0,
      { toFun := fun i =>
          ⟨(e i.succ : α), Finset.mem_erase.mpr
            ⟨fun h => (Fin.succ_ne_zero i) (e.injective (Subtype.ext h)), (e i.succ).2⟩⟩
        invFun := fun y =>
          have hy : e.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩ ≠ 0 := by
            intro h
            have h1 : (⟨y.1, Finset.mem_of_mem_erase y.2⟩ : s) = e 0 :=
              (e.symm_apply_eq).mp h
            exact (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h1)
          (e.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩).pred hy
        left_inv := fun i => by
          apply Fin.succ_injective
          simp
        right_inv := fun y => by
          apply Subtype.ext
          simp [Fin.succ_pred] }⟩
  invFun p :=
    { toFun := Fin.cases p.1 (fun i => ⟨(p.2 i : α), Finset.mem_of_mem_erase (p.2 i).2⟩)
      invFun := fun y =>
        if h : y.1 = p.1.1 then 0
        else (p.2.symm ⟨y.1, Finset.mem_erase.mpr ⟨h, y.2⟩⟩).succ
      left_inv := fun i => by
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j
          have hne : (p.2 j : α) ≠ p.1.1 := (Finset.mem_erase.mp (p.2 j).2).1
          simp [hne]
      right_inv := fun y => by
        by_cases h : y.1 = p.1.1
        · simp [Subtype.ext h]
        · simp [h] }
  left_inv e := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    rcases p with ⟨x, e'⟩
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · simp
    · ext i
      rfl

lemma equivToList_frontSplit_symm {α : Type*} [DecidableEq α] (s : Finset α) (m : ℕ)
    (x : s) (e' : Fin m ≃ s.erase x.1) :
    equivToList ((frontSplitEquiv s m).symm ⟨x, e'⟩) = x.1 :: equivToList e' := by
  simp only [equivToList, List.finRange_succ, List.map_cons, List.map_map]
  rfl

private lemma equiv_heq_of_val_eq {α : Type*} [DecidableEq α] {s : Finset α} {m : ℕ}
    {a b : s} (hab : a = b) (e₁ : Fin m ≃ s.erase a.1) (e₂ : Fin m ≃ s.erase b.1)
    (h : ∀ i, (e₁ i : α) = (e₂ i : α)) : HEq e₁ e₂ := by
  subst hab
  exact heq_of_eq (Equiv.ext fun i => Subtype.ext (h i))

/-- Bijection between `Fin (m + 1) ≃ s` and `(x : s) × (Fin m ≃ s.erase x)` splitting at `Fin.last m`. -/
noncomputable def backSplitEquiv {α : Type*} [DecidableEq α] (s : Finset α) (m : ℕ) :
    (Fin (m + 1) ≃ s) ≃ (x : s) × (Fin m ≃ (s.erase x.1)) where
  toFun e :=
    ⟨e (Fin.last m),
      { toFun := fun i =>
          ⟨(e i.castSucc : α), Finset.mem_erase.mpr
            ⟨fun h => (Fin.castSucc_lt_last i).ne (e.injective (Subtype.ext h)), (e i.castSucc).2⟩⟩
        invFun := fun y =>
          have hy : e.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩ ≠ Fin.last m := by
            intro h
            have h1 : (⟨y.1, Finset.mem_of_mem_erase y.2⟩ : s) = e (Fin.last m) :=
              (e.symm_apply_eq).mp h
            exact (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h1)
          (e.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩).castPred hy
        left_inv := fun i => by
          apply Fin.castSucc_injective
          simp
        right_inv := fun y => by
          apply Subtype.ext
          simp [Fin.castSucc_castPred] }⟩
  invFun p :=
    { toFun := Fin.lastCases p.1 (fun i => ⟨(p.2 i : α), Finset.mem_of_mem_erase (p.2 i).2⟩)
      invFun := fun y =>
        if h : y.1 = p.1.1 then Fin.last m
        else (p.2.symm ⟨y.1, Finset.mem_erase.mpr ⟨h, y.2⟩⟩).castSucc
      left_inv := fun i => by
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j
          have hne : (p.2 j : α) ≠ p.1.1 := (Finset.mem_erase.mp (p.2 j).2).1
          simp [hne]
      right_inv := fun y => by
        by_cases h : y.1 = p.1.1
        · simp [Subtype.ext h]
        · simp [h] }
  left_inv e := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp
  right_inv p := by
    rcases p with ⟨x, e'⟩
    refine Sigma.ext (by simp) (equiv_heq_of_val_eq (by simp) _ _ fun i => ?_)
    simp

lemma list_finRange_succ_last (m : ℕ) :
    List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [Fin.last m] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_finRange]
    by_cases hi : i < m
    · rw [List.getElem_append_left (by simp [hi])]
      simp
    · have him : i = m := by
        simp only [List.length_finRange] at h1
        omega
      subst him
      rw [List.getElem_append_right (by simp)]
      simp [Fin.ext_iff]

lemma equivToList_backSplit_symm {α : Type*} [DecidableEq α] (s : Finset α) (m : ℕ)
    (x : s) (e' : Fin m ≃ s.erase x.1) :
    equivToList ((backSplitEquiv s m).symm ⟨x, e'⟩) = equivToList e' ++ [x.1] := by
  simp only [equivToList, list_finRange_succ_last, List.map_append, List.map_map, List.map_cons,
    List.map_nil]
  congr 1
  · apply List.map_congr_left
    intro i _
    simp [backSplitEquiv]
  · simp [backSplitEquiv]

/-- **Universal Sequence Gluing Lemma**: for any finite set `s` of size `m` and any two list
predicates `A, B : List α → Prop`, the sum of hitting times of `concatPred A B` over all
linear orderings of `s` is bounded by the sum of hitting times of `A` plus that of `B`. -/
theorem sum_hitTime_concat_le {α : Type*} [DecidableEq α] :
    ∀ (m : ℕ) (s : Finset α) (_hs : s.card = m) (A B : List α → Prop),
      ∑ e : Fin m ≃ s, hitTime (concatPred A B) (equivToList e) ≤
        ∑ e : Fin m ≃ s, hitTime A (equivToList e) +
        ∑ e : Fin m ≃ s, hitTime B (equivToList e)
  | 0, s, hs, A, B => by
    classical
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    have hl : equivToList e = [] := by simp [equivToList]
    rw [hl, hitTime, hitTime, hitTime, concatPred_nil_iff]
    by_cases hA : A [] <;> by_cases hB : B [] <;> simp [hA, hB]
  | m + 1, s, hs, A, B => by
    classical
    by_cases hA0 : A []
    · calc
        ∑ e : Fin (m + 1) ≃ s, hitTime (concatPred A B) (equivToList e)
            ≤ ∑ e : Fin (m + 1) ≃ s, hitTime B (equivToList e) := by
              apply Finset.sum_le_sum
              intro e _
              exact hitTime_anti (fun l hB => ⟨[], l, rfl, hA0, hB⟩) _
        _ ≤ _ := Nat.le_add_left _ _
    · by_cases hB0 : B []
      · calc
          ∑ e : Fin (m + 1) ≃ s, hitTime (concatPred A B) (equivToList e)
              ≤ ∑ e : Fin (m + 1) ≃ s, hitTime A (equivToList e) := by
                apply Finset.sum_le_sum
                intro e _
                exact hitTime_anti (fun l hA => ⟨l, [], by simp, hA, hB0⟩) _
          _ ≤ _ := Nat.le_add_right _ _
      · -- Main inductive step: ¬ A [] and ¬ B []
        have hc0 : ¬ concatPred A B [] := by
          rw [concatPred_nil_iff]
          exact fun h => hA0 h.1
        -- Rewrite LHS via frontSplitEquiv
        have hLHS :
            ∑ e : Fin (m + 1) ≃ s, hitTime (concatPred A B) (equivToList e) =
              ∑ x : s, ∑ e' : Fin m ≃ s.erase x.1,
                (1 + hitTime (concatPred (fun t => A (x.1 :: t)) B) (equivToList e')) := by
          rw [← Equiv.sum_comp (frontSplitEquiv s m).symm, Fintype.sum_sigma]
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro e' _
          rw [equivToList_frontSplit_symm, hitTime_cons]
          simp only [hc0, ↓reduceIte]
          congr 1
          exact hitTime_congr (concatPred_cons_iff hA0 x.1) (equivToList e')
        -- Rewrite first RHS term via frontSplitEquiv
        have hRHSA :
            ∑ e : Fin (m + 1) ≃ s, hitTime A (equivToList e) =
              ∑ x : s, ∑ e' : Fin m ≃ s.erase x.1,
                (1 + hitTime (fun t => A (x.1 :: t)) (equivToList e')) := by
          rw [← Equiv.sum_comp (frontSplitEquiv s m).symm, Fintype.sum_sigma]
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro e' _
          rw [equivToList_frontSplit_symm, hitTime_cons]
          simp [hA0]
        -- Rewrite second RHS term via backSplitEquiv and bound from below by snoc monotonicity
        have hRHSB :
            ∑ x : s, ∑ e' : Fin m ≃ s.erase x.1, hitTime B (equivToList e') ≤
              ∑ e : Fin (m + 1) ≃ s, hitTime B (equivToList e) := by
          rw [← Equiv.sum_comp (backSplitEquiv s m).symm, Fintype.sum_sigma]
          apply Finset.sum_le_sum; intro x _
          apply Finset.sum_le_sum; intro e' _
          rw [equivToList_backSplit_symm]
          exact hitTime_le_snoc B x.1 (equivToList e')
        rw [hLHS, hRHSA]
        have hIH :
            ∑ x : s, ∑ e' : Fin m ≃ s.erase x.1,
              (1 + hitTime (concatPred (fun t => A (x.1 :: t)) B) (equivToList e')) ≤
            ∑ x : s, ∑ e' : Fin m ≃ s.erase x.1,
              (1 + hitTime (fun t => A (x.1 :: t)) (equivToList e')) +
            ∑ x : s, ∑ e' : Fin m ≃ s.erase x.1, hitTime B (equivToList e') := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro x _
          have hcard : (s.erase x.1).card = m := by
            rw [Finset.card_erase_of_mem x.2, hs]
            omega
          have hstep := sum_hitTime_concat_le m (s.erase x.1) hcard (fun t => A (x.1 :: t)) B
          simp only [Finset.sum_add_distrib]
          omega
        exact le_trans hIH (Nat.add_le_add_left hRHSB _)

end UniversalGluing

section CyclicArc

/-- Clockwise distance from `v` to `u` in the cyclic ordering induced by `π`. -/
def cwDist {n : ℕ} (π : Equiv.Perm (Fin n)) (v u : Fin n) : ℕ :=
  ((π.symm u).val + n - (π.symm v).val) % n

/-- Open clockwise arc `(v, u)_cw` in the cyclic ordering induced by `π`. -/
def arc {n : ℕ} (π : Equiv.Perm (Fin n)) (v u : Fin n) : List (Fin n) :=
  if hn : 0 < n then
    (List.range (cwDist π v u - 1)).map
      (fun i => π ⟨((π.symm v).val + 1 + i) % n, Nat.mod_lt _ hn⟩)
  else []

lemma cwDist_pos {n : ℕ} (π : Equiv.Perm (Fin n)) {v u : Fin n} (hvu : v ≠ u) :
    0 < cwDist π v u := by
  have hne : (π.symm v).val ≠ (π.symm u).val := fun h =>
    hvu (π.symm.injective (Fin.ext h))
  have hv := (π.symm v).isLt
  have hu := (π.symm u).isLt
  unfold cwDist
  by_cases hlt : (π.symm v).val < (π.symm u).val
  · have h1 : (π.symm u).val + n - (π.symm v).val = n + ((π.symm u).val - (π.symm v).val) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · have h1 : (π.symm u).val + n - (π.symm v).val < n := by omega
    rw [Nat.mod_eq_of_lt h1]
    omega

lemma cwDist_lt {n : ℕ} (π : Equiv.Perm (Fin n)) (v u : Fin n) (hn : 0 < n) :
    cwDist π v u < n :=
  Nat.mod_lt _ hn

lemma add_cwDist_mod {n : ℕ} (π : Equiv.Perm (Fin n)) (v u : Fin n) :
    ((π.symm v).val + cwDist π v u) % n = (π.symm u).val := by
  have hv := (π.symm v).isLt
  have hu := (π.symm u).isLt
  unfold cwDist
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : (π.symm v).val + ((π.symm u).val + n - (π.symm v).val) = (π.symm u).val + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hu]

lemma arc_nodup {n : ℕ} (π : Equiv.Perm (Fin n)) {v u : Fin n} (hvu : v ≠ u) :
    (arc π v u).Nodup := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 v)
  simp only [arc, hn, ↓reduceDIte]
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj heq
  simp only [List.mem_range] at hi hj
  have hfin : (⟨((π.symm v).val + 1 + i) % n, Nat.mod_lt _ hn⟩ : Fin n) =
      ⟨((π.symm v).val + 1 + j) % n, Nat.mod_lt _ hn⟩ := π.injective heq
  have hmod : ((π.symm v).val + 1 + i) % n = ((π.symm v).val + 1 + j) % n :=
    congrArg Fin.val hfin
  have hd : cwDist π v u < n := cwDist_lt π v u hn
  have h1 : i < n := by omega
  have h2 : j < n := by omega
  have hsub : ((π.symm v).val + 1 + i) ≡ ((π.symm v).val + 1 + j) [MOD n] := hmod
  have hmodij : i ≡ j [MOD n] := Nat.ModEq.add_left_cancel' ((π.symm v).val + 1) hsub
  rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmodij
  exact hmodij

lemma left_not_mem_arc {n : ℕ} (π : Equiv.Perm (Fin n)) {v u : Fin n} (hvu : v ≠ u) :
    v ∉ arc π v u := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 v)
  simp only [arc, hn, ↓reduceDIte, List.mem_map, List.mem_range, not_exists, not_and]
  intro i hi heq
  have h1 : ((π.symm v).val + 1 + i) % n = (π.symm v).val := by
    have := congrArg (fun x => (π.symm x).val) heq
    simpa using this
  have h2 : ((π.symm v).val + (1 + i)) ≡ ((π.symm v).val + 0) [MOD n] := by
    rw [Nat.ModEq, ← Nat.add_assoc, h1, Nat.add_zero, Nat.mod_eq_of_lt (π.symm v).isLt]
  have h3 : 1 + i ≡ 0 [MOD n] := Nat.ModEq.add_left_cancel' (π.symm v).val h2
  have hd := cwDist_lt π v u hn
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h3
  omega

lemma right_not_mem_arc {n : ℕ} (π : Equiv.Perm (Fin n)) {v u : Fin n} (hvu : v ≠ u) :
    u ∉ arc π v u := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 v)
  simp only [arc, hn, ↓reduceDIte, List.mem_map, List.mem_range, not_exists, not_and]
  intro i hi heq
  have h1 : ((π.symm v).val + 1 + i) % n = (π.symm u).val := by
    have := congrArg (fun x => (π.symm x).val) heq
    simpa using this
  have h2 : ((π.symm v).val + (1 + i)) ≡ ((π.symm v).val + cwDist π v u) [MOD n] := by
    rw [Nat.ModEq, ← Nat.add_assoc, h1, add_cwDist_mod]
  have h3 : 1 + i ≡ cwDist π v u [MOD n] := Nat.ModEq.add_left_cancel' (π.symm v).val h2
  have hd := cwDist_lt π v u hn
  have hpos := cwDist_pos π hvu
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hd] at h3
  omega

lemma arc_split_of_cwDist_lt {n : ℕ} (π : Equiv.Perm (Fin n)) {v u₁ u₂ : Fin n}
    (h1 : v ≠ u₁) (h2 : v ≠ u₂) (hlt : cwDist π v u₁ < cwDist π v u₂) :
    ∃ rest, arc π v u₂ = arc π v u₁ ++ [u₁] ++ rest := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 v)
  have hp1 := cwDist_pos π h1
  have hp2 := cwDist_pos π h2
  set d1 := cwDist π v u₁ - 1
  set d2 := cwDist π v u₂ - 1
  have hd12 : d1 < d2 := by omega
  have hrange : List.range d2 = List.range d1 ++ [d1] ++ (List.range (d2 - d1 - 1)).map (fun j => d1 + 1 + j) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp only [List.getElem_range]
      by_cases c1 : i < d1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
        simp
      · by_cases c2 : i = d1
        · subst c2
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_range, List.length_singleton, List.getElem_map,
            List.getElem_range]
          omega
  refine ⟨((List.range (d2 - d1 - 1)).map (fun j => d1 + 1 + j)).map
    (fun i => π ⟨((π.symm v).val + 1 + i) % n, Nat.mod_lt _ hn⟩), ?_⟩
  simp only [arc, hn, ↓reduceDIte]
  rw [hrange, List.map_append, List.map_append, List.map_singleton]
  congr 2
  have hu1 : π ⟨((π.symm v).val + 1 + d1) % n, Nat.mod_lt _ hn⟩ = u₁ := by
    have hadd : (π.symm v).val + 1 + d1 = (π.symm v).val + cwDist π v u₁ := by omega
    have hfin : (⟨((π.symm v).val + 1 + d1) % n, Nat.mod_lt _ hn⟩ : Fin n) = π.symm u₁ := by
      apply Fin.ext
      dsimp
      rw [hadd, add_cwDist_mod]
    rw [hfin, Equiv.apply_symm_apply]
  rw [hu1]

lemma cwDist_revPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (v u : Fin n) :
    cwDist (Fin.revPerm.trans π) u v = cwDist π v u := by
  by_cases hn : n = 0
  · subst hn; exact Fin.elim0 v
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  unfold cwDist
  simp only [Equiv.symm_trans_apply, Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]
  have hv := (π.symm v).isLt
  have hu := (π.symm u).isLt
  have h1 : n - ((π.symm v).val + 1) + n - (n - ((π.symm u).val + 1)) =
      (π.symm u).val + n - (π.symm v).val := by omega
  rw [h1]

lemma arc_revPerm {n : ℕ} (π : Equiv.Perm (Fin n)) {v u : Fin n} (hvu : v ≠ u) :
    arc (Fin.revPerm.trans π) u v = (arc π v u).reverse := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 v)
  have hpos := cwDist_pos π hvu
  have hdlt := cwDist_lt π v u hn
  simp only [arc, hn, ↓reduceDIte, cwDist_revPerm]
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_map,
      List.length_range, Equiv.trans_apply, Fin.revPerm_apply]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev, Equiv.symm_trans_apply, Fin.revPerm_symm, Fin.revPerm_apply]
    set p := (π.symm v).val
    set q := (π.symm u).val
    set d := cwDist π v u
    have hp : p < n := (π.symm v).isLt
    have hq : q < n := (π.symm u).isLt
    have hadd : (p + d) % n = q := add_cwDist_mod π v u
    -- Need: n - ((n - (q + 1) + 1 + i) % n + 1) = (p + 1 + (d - 1 - 1 - i)) % n
    have hj : d - 1 - 1 - i < d - 1 := by omega
    have hstep : (n - (q + 1) + 1 + i) % n = (n - q + i) % n := by
      congr 1; omega
    rw [hstep]
    -- Show both sides are congruent mod n and < n
    have hLHS_lt : n - ((n - q + i) % n + 1) < n := by
      have := Nat.mod_lt (n - q + i) hn; omega
    suffices hmod : (n - ((n - q + i) % n + 1)) % n = (p + 1 + (d - 1 - 1 - i)) % n by
      rwa [Nat.mod_eq_of_lt hLHS_lt] at hmod
    -- Verify: ((n - q + i) % n + 1) + (p + 1 + (d - 1 - 1 - i)) ≡ 0 [MOD n]
    have hsum : ((n - q + i) % n + 1) + (p + 1 + (d - 1 - 1 - i)) ≡ 0 [MOD n] := by
      have hA : (n - q + i) % n + 1 + (p + 1 + (d - 1 - 1 - i)) ≡
          (n - q + i) + 1 + (p + 1 + (d - 1 - 1 - i)) [MOD n] := by
        exact (Nat.ModEq.add_right 1 (Nat.mod_modEq _ n)).add_right _
      have hB : (n - q + i) + 1 + (p + 1 + (d - 1 - 1 - i)) = n - q + (p + d) := by omega
      rw [hB] at hA
      have hC : n - q + (p + d) ≡ n - q + q [MOD n] := by
        apply Nat.ModEq.add_left
        rw [Nat.ModEq, hadd, Nat.mod_eq_of_lt hq]
      have hD : n - q + q = n := by omega
      rw [hD] at hC
      exact (hA.trans hC).trans (by rw [Nat.ModEq, Nat.mod_self, Nat.zero_mod])
    have hsublt : (n - q + i) % n + 1 ≤ n := by
      have := Nat.mod_lt (n - q + i) hn; omega
    have hcancel : ((n - q + i) % n + 1) + (n - ((n - q + i) % n + 1)) = n := by omega
    have htarget : ((n - q + i) % n + 1) + (n - ((n - q + i) % n + 1)) ≡
        ((n - q + i) % n + 1) + (p + 1 + (d - 1 - 1 - i)) [MOD n] := by
      rw [hcancel]
      exact (by rw [Nat.ModEq, Nat.mod_self, Nat.zero_mod] : n ≡ 0 [MOD n]).trans hsum.symm
    exact Nat.ModEq.add_left_cancel' _ htarget

private lemma add_mod_sub_cancel {n p i : ℕ} (hp : p < n) (hi : i < n) :
    (p + (i + n - p) % n) % n = i := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h : p + (i + n - p) = i + n := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma mod_add_sub_cancel {n p k : ℕ} (hp : p < n) (hk : k < n) :
    ((p + k) % n + n - p) % n = k := by
  by_cases hlt : p + k < n
  · rw [Nat.mod_eq_of_lt hlt]
    have h : p + k + n - p = k + n := by omega
    rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have h1 : (p + k) % n = p + k - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h : p + k - n + n - p = k := by omega
    rw [h, Nat.mod_eq_of_lt hk]

private lemma card_erase_two_eq {n m : ℕ} {v u : Fin n} (hvu : v ≠ u)
    (hm : ((Finset.univ.erase v).erase u).card = m) : n = m + 2 := by
  have hu : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hvu.symm, Finset.mem_univ u⟩
  rw [Finset.card_erase_of_mem hu, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin] at hm
  have hvlt : 2 ≤ n := by
    by_contra hlt
    push Not at hlt
    have hle : Fintype.card (Fin n) ≤ 1 := by simp; omega
    exact hvu (Fintype.card_le_one_iff.mp hle v u)
  omega

/-- Forward map of `permArcEquiv`, evaluated at an index `idx : Fin n`. -/
private def permArcFwdFun {n m : ℕ} {v u : Fin n} (hn2 : n = m + 2)
    (p : Fin n) (L : Fin (m + 1)) (e : Fin m ≃ ((Finset.univ.erase v).erase u))
    (idx : Fin n) : Fin n :=
  let k := (idx.val + n - p.val) % n
  if _hk0 : k = 0 then v
  else if _hkL : k ≤ L.val then (e ⟨k - 1, by omega⟩).1
  else if _hku : k = L.val + 1 then u
  else (e ⟨k - 2, by have := Nat.mod_lt (idx.val + n - p.val) (by omega : 0 < n); omega⟩).1

private lemma permArcFwdFun_injective {n m : ℕ} {v u : Fin n} (hvu : v ≠ u) (hn2 : n = m + 2)
    (p : Fin n) (L : Fin (m + 1)) (e : Fin m ≃ ((Finset.univ.erase v).erase u)) :
    Function.Injective (permArcFwdFun hn2 p L e) := by
  have hn : 0 < n := by omega
  intro i₁ i₂ hEq
  set k₁ := (i₁.val + n - p.val) % n
  set k₂ := (i₂.val + n - p.val) % n
  have hk1lt : k₁ < n := Nat.mod_lt _ hn
  have hk2lt : k₂ < n := Nat.mod_lt _ hn
  have hk : k₁ = k₂ := by
    dsimp only [permArcFwdFun] at hEq
    split_ifs at hEq with c1 c2 c3 c4 c5 c6 c7 c8 c9
    · omega
    · exfalso
      have hmem := (e ⟨k₂ - 1, by omega⟩).2
      exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hmem)).1 hEq.symm
    · exact absurd hEq hvu
    · exfalso
      have hmem := (e ⟨k₂ - 2, by omega⟩).2
      exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hmem)).1 hEq.symm
    · exfalso
      have hmem := (e ⟨k₁ - 1, by omega⟩).2
      exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hmem)).1 hEq
    · have := congrArg Fin.val (e.injective (Subtype.ext hEq))
      dsimp at this; omega
    · exfalso
      have hmem := (e ⟨k₁ - 1, by omega⟩).2
      exact (Finset.mem_erase.mp hmem).1 hEq
    · have := congrArg Fin.val (e.injective (Subtype.ext hEq))
      dsimp at this; omega
    · exact absurd hEq.symm hvu
    · exfalso
      have hmem := (e ⟨k₂ - 1, by omega⟩).2
      exact (Finset.mem_erase.mp hmem).1 hEq.symm
    · omega
    · exfalso
      have hmem := (e ⟨k₂ - 2, by omega⟩).2
      exact (Finset.mem_erase.mp hmem).1 hEq.symm
    · exfalso
      have hmem := (e ⟨k₁ - 2, by omega⟩).2
      exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hmem)).1 hEq
    · have := congrArg Fin.val (e.injective (Subtype.ext hEq))
      dsimp at this; omega
    · exfalso
      have hmem := (e ⟨k₁ - 2, by omega⟩).2
      exact (Finset.mem_erase.mp hmem).1 hEq
    · have := congrArg Fin.val (e.injective (Subtype.ext hEq))
      dsimp at this; omega
  apply Fin.ext
  rw [← add_mod_sub_cancel p.isLt i₁.isLt, ← add_mod_sub_cancel p.isLt i₂.isLt]
  change (p.val + k₁) % n = (p.val + k₂) % n
  rw [hk]

private noncomputable def permArcFwd {n m : ℕ} {v u : Fin n} (hvu : v ≠ u) (hn2 : n = m + 2)
    (x : Fin n × Fin (m + 1) × (Fin m ≃ ((Finset.univ.erase v).erase u))) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (permArcFwdFun hn2 x.1 x.2.1 x.2.2)
    (Finite.injective_iff_bijective.mp (permArcFwdFun_injective hvu hn2 x.1 x.2.1 x.2.2))

private def permArcBwdFun {n m : ℕ} {v u : Fin n} (hvu : v ≠ u) (hn2 : n = m + 2)
    (π : Equiv.Perm (Fin n)) (j : Fin m) : ((Finset.univ.erase v).erase u) :=
  have hn : 0 < n := by omega
  let p := π.symm v
  let d := cwDist π v u
  have hd_pos : 0 < d := cwDist_pos π hvu
  have hd_lt : d < n := cwDist_lt π v u hn
  let k := if j.val < d - 1 then j.val + 1 else j.val + 2
  have hk_pos : 0 < k := by dsimp [k]; split_ifs <;> omega
  have hk_lt : k < n := by dsimp [k]; split_ifs <;> omega
  have hk_ned : k ≠ d := by dsimp [k]; split_ifs <;> omega
  let w := π ⟨(p.val + k) % n, Nat.mod_lt _ hn⟩
  have hw_nev : w ≠ v := by
    intro hwv
    have hfin : (⟨(p.val + k) % n, Nat.mod_lt _ hn⟩ : Fin n) = p := π.injective (by simpa [w, p])
    have hval : (p.val + k) % n = p.val := congrArg Fin.val hfin
    have hmod : p.val + k ≡ p.val + 0 [MOD n] := by
      rw [Nat.ModEq, hval, Nat.add_zero, Nat.mod_eq_of_lt p.isLt]
    have hcancel := Nat.ModEq.add_left_cancel' p.val hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt hk_lt, Nat.zero_mod] at hcancel
    omega
  have hw_neu : w ≠ u := by
    intro hwu
    have hfin : (⟨(p.val + k) % n, Nat.mod_lt _ hn⟩ : Fin n) = π.symm u :=
      π.injective (by simpa [w])
    have hval : (p.val + k) % n = (π.symm u).val := congrArg Fin.val hfin
    have hmod : p.val + k ≡ p.val + d [MOD n] := by
      rw [Nat.ModEq, hval, add_cwDist_mod]
    have hcancel := Nat.ModEq.add_left_cancel' p.val hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt hk_lt, Nat.mod_eq_of_lt hd_lt] at hcancel
    exact hk_ned hcancel
  ⟨w, Finset.mem_erase.mpr ⟨hw_neu, Finset.mem_erase.mpr ⟨hw_nev, Finset.mem_univ w⟩⟩⟩

private lemma permArcBwdFun_injective {n m : ℕ} {v u : Fin n} (hvu : v ≠ u) (hn2 : n = m + 2)
    (π : Equiv.Perm (Fin n)) :
    Function.Injective (permArcBwdFun hvu hn2 π) := by
  have hn : 0 < n := by omega
  intro j₁ j₂ hEq
  have hval : (permArcBwdFun hvu hn2 π j₁).1 = (permArcBwdFun hvu hn2 π j₂).1 :=
    congrArg Subtype.val hEq
  dsimp only [permArcBwdFun] at hval
  set p := π.symm v
  set d := cwDist π v u
  set k₁ := if j₁.val < d - 1 then j₁.val + 1 else j₁.val + 2
  set k₂ := if j₂.val < d - 1 then j₂.val + 1 else j₂.val + 2
  have hfin := π.injective hval
  have hmod : p.val + k₁ ≡ p.val + k₂ [MOD n] := congrArg Fin.val hfin
  have hk := Nat.ModEq.add_left_cancel' p.val hmod
  have hk1lt : k₁ < n := by dsimp [k₁]; split_ifs <;> omega
  have hk2lt : k₂ < n := by dsimp [k₂]; split_ifs <;> omega
  rw [Nat.ModEq, Nat.mod_eq_of_lt hk1lt, Nat.mod_eq_of_lt hk2lt] at hk
  apply Fin.ext
  dsimp only [k₁, k₂] at hk
  split_ifs at hk <;> omega

private noncomputable def permArcBwd {n m : ℕ} {v u : Fin n} (hvu : v ≠ u)
    (hm : ((Finset.univ.erase v).erase u).card = m) (π : Equiv.Perm (Fin n)) :
    Fin n × Fin (m + 1) × (Fin m ≃ ((Finset.univ.erase v).erase u)) :=
  have hn2 : n = m + 2 := card_erase_two_eq hvu hm
  have hn : 0 < n := by omega
  have hd_lt : cwDist π v u < n := cwDist_lt π v u hn
  have hcard : Fintype.card (Fin m) = Fintype.card ((Finset.univ.erase v).erase u) := by
    rw [Fintype.card_fin, Fintype.card_coe, hm]
  ⟨π.symm v, ⟨cwDist π v u - 1, by omega⟩,
    Equiv.ofBijective (permArcBwdFun hvu hn2 π)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨permArcBwdFun_injective hvu hn2 π, hcard⟩)⟩

private lemma permArcFwd_apply_p {n m : ℕ} {v u : Fin n} (hvu : v ≠ u) (hn2 : n = m + 2)
    (p : Fin n) (L : Fin (m + 1)) (e : Fin m ≃ ((Finset.univ.erase v).erase u)) :
    permArcFwd hvu hn2 ⟨p, L, e⟩ p = v := by
  simp only [permArcFwd, Equiv.ofBijective_apply, permArcFwdFun]
  simp

private lemma permArcFwd_apply_u {n m : ℕ} {v u : Fin n} (hvu : v ≠ u) (hn2 : n = m + 2)
    (p : Fin n) (L : Fin (m + 1)) (e : Fin m ≃ ((Finset.univ.erase v).erase u)) :
    permArcFwd hvu hn2 ⟨p, L, e⟩ ⟨(p.val + (L.val + 1)) % n, Nat.mod_lt _ (by omega)⟩ = u := by
  simp only [permArcFwd, Equiv.ofBijective_apply, permArcFwdFun]
  have hk : ((p.val + (L.val + 1)) % n + n - p.val) % n = L.val + 1 :=
    mod_add_sub_cancel p.isLt (by omega)
  simp only [hk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
  have hnle : ¬ (L.val + 1 ≤ L.val) := by omega
  simp [hnle]

private lemma permArcFwd_cwDist {n m : ℕ} {v u : Fin n} (hvu : v ≠ u) (hn2 : n = m + 2)
    (p : Fin n) (L : Fin (m + 1)) (e : Fin m ≃ ((Finset.univ.erase v).erase u)) :
    cwDist (permArcFwd hvu hn2 ⟨p, L, e⟩) v u = L.val + 1 := by
  have hsymv : (permArcFwd hvu hn2 ⟨p, L, e⟩).symm v = p := by
    apply (permArcFwd hvu hn2 ⟨p, L, e⟩).injective
    rw [Equiv.apply_symm_apply, permArcFwd_apply_p]
  have hsymu : (permArcFwd hvu hn2 ⟨p, L, e⟩).symm u =
      ⟨(p.val + (L.val + 1)) % n, Nat.mod_lt _ (by omega)⟩ := by
    apply (permArcFwd hvu hn2 ⟨p, L, e⟩).injective
    rw [Equiv.apply_symm_apply, permArcFwd_apply_u]
  unfold cwDist
  rw [hsymv, hsymu]
  exact mod_add_sub_cancel p.isLt (by omega)

/-- Given distinct `v, u : Fin n` and `U = (univ.erase v).erase u` with `U.card = m` (so `n = m + 2`),
bijection from `(p : Fin n) × (L : Fin (m + 1)) × (Fin m ≃ U)` to `Equiv.Perm (Fin n)` such that
`arc π v u = (equivToList e).take L.val`. -/
noncomputable def permArcEquiv {n m : ℕ} {v u : Fin n} (hvu : v ≠ u)
    (hm : ((Finset.univ.erase v).erase u).card = m) :
    (Fin n × Fin (m + 1) × (Fin m ≃ ((Finset.univ.erase v).erase u))) ≃ Equiv.Perm (Fin n) where
  toFun := permArcFwd hvu (card_erase_two_eq hvu hm)
  invFun := permArcBwd hvu hm
  left_inv := by
    rintro ⟨p, L, e⟩
    have hn2 : n = m + 2 := card_erase_two_eq hvu hm
    have hsymv : (permArcFwd hvu hn2 ⟨p, L, e⟩).symm v = p := by
      apply (permArcFwd hvu hn2 ⟨p, L, e⟩).injective
      rw [Equiv.apply_symm_apply, permArcFwd_apply_p]
    have hdist : cwDist (permArcFwd hvu hn2 ⟨p, L, e⟩) v u = L.val + 1 :=
      permArcFwd_cwDist hvu hn2 p L e
    apply Prod.ext
    · exact hsymv
    · apply Prod.ext
      · apply Fin.ext
        dsimp only [permArcBwd]
        rw [hdist]; omega
      · apply Equiv.ext
        intro j
        apply Subtype.ext
        simp only [permArcBwd, Equiv.ofBijective_apply]
        dsimp only [permArcBwdFun]
        simp only [hsymv, hdist, Nat.add_sub_cancel]
        set k := if j.val < L.val then j.val + 1 else j.val + 2 with hk_def
        have hklt : k < n := by dsimp [k]; split_ifs <;> omega
        have hkmod : ((p.val + k) % n + n - p.val) % n = k :=
          mod_add_sub_cancel p.isLt hklt
        simp only [permArcFwd, Equiv.ofBijective_apply]
        dsimp only [permArcFwdFun]
        simp only [← hk_def, hkmod]
        by_cases hjL : j.val < L.val
        · have hkval : k = j.val + 1 := if_pos hjL
          have hle : j.val + 1 ≤ L.val := by omega
          simp [hkval, hle]
        · have hkval : k = j.val + 2 := if_neg hjL
          have h1 : ¬ (j.val + 2 ≤ L.val) := by omega
          have h2 : j.val + 1 ≠ L.val := by omega
          simp [hkval, h1, h2]
  right_inv := by
    intro π
    have hn2 : n = m + 2 := card_erase_two_eq hvu hm
    have hn : 0 < n := by omega
    apply Equiv.ext
    intro idx
    simp only [permArcFwd, permArcBwd, Equiv.ofBijective_apply]
    dsimp only [permArcFwdFun]
    set p := π.symm v with hp_def
    set d := cwDist π v u with hd_def
    set k := (idx.val + n - p.val) % n with hk_def
    have hd_pos : 0 < d := cwDist_pos π hvu
    have hd_lt : d < n := cwDist_lt π v u hn
    have hk_lt : k < n := Nat.mod_lt _ hn
    have hidx : (⟨(p.val + k) % n, Nat.mod_lt _ hn⟩ : Fin n) = idx := by
      apply Fin.ext
      exact add_mod_sub_cancel p.isLt idx.isLt
    split_ifs with hk0 hkL hku
    · have hk0' : k = 0 := hk0
      have h1 : idx = p := by
        rw [← hidx, hk0']
        apply Fin.ext; simp [Nat.mod_eq_of_lt p.isLt]
      rw [h1]; simp [p]
    · simp only [Equiv.ofBijective_apply]
      dsimp only [permArcBwdFun]
      have hlt : k - 1 < d - 1 := by omega
      simp only [← hk_def, ← hd_def, hlt, ↓reduceIte]
      have h1 : k - 1 + 1 = k := by omega
      congr 1; apply Fin.ext; dsimp; rw [h1]; exact congrArg Fin.val hidx
    · have h1 : idx = π.symm u := by
        rw [← hidx]
        apply Fin.ext
        have hkd : k = d := by omega
        dsimp; rw [hkd, add_cwDist_mod]
      rw [h1, Equiv.apply_symm_apply]
    · simp only [Equiv.ofBijective_apply]
      dsimp only [permArcBwdFun]
      have hnlt : ¬ (k - 2 < d - 1) := by omega
      simp only [← hk_def, ← hd_def, hnlt, ↓reduceIte]
      have h1 : k - 2 + 2 = k := by omega
      congr 1; apply Fin.ext; dsimp; rw [h1]; exact congrArg Fin.val hidx

lemma arc_permArcEquiv {n m : ℕ} {v u : Fin n} (hvu : v ≠ u)
    (hm : ((Finset.univ.erase v).erase u).card = m)
    (p : Fin n) (L : Fin (m + 1)) (e : Fin m ≃ ((Finset.univ.erase v).erase u)) :
    arc (permArcEquiv hvu hm ⟨p, L, e⟩) v u = (equivToList e).take L.val := by
  have hn2 : n = m + 2 := card_erase_two_eq hvu hm
  have hn : 0 < n := by omega
  set π := permArcEquiv hvu hm ⟨p, L, e⟩
  have hsymv : π.symm v = p := by
    apply π.injective
    rw [Equiv.apply_symm_apply]
    exact (permArcFwd_apply_p hvu hn2 p L e).symm
  have hdist : cwDist π v u = L.val + 1 := permArcFwd_cwDist hvu hn2 p L e
  simp only [arc, hn, ↓reduceDIte, hdist, Nat.add_sub_cancel, hsymv, equivToList]
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_finRange]
    change permArcFwdFun hn2 p L e ⟨(p.val + 1 + i) % n, Nat.mod_lt _ hn⟩ = (e ⟨i, by omega⟩).1
    have hstep : p.val + 1 + i = p.val + (i + 1) := by omega
    have hk : ((p.val + 1 + i) % n + n - p.val) % n = i + 1 := by
      rw [hstep]
      exact mod_add_sub_cancel p.isLt (by omega)
    dsimp only [permArcFwdFun]
    have hle : i + 1 ≤ L.val := by omega
    simp [hk, hle]

/-- **Prefix-Failure Gluing Corollary on `Equiv.Perm (Fin n)`**:
For any distinct `v, u : Fin n` and any prefix-monotone predicates `A, B : List (Fin n) → Prop`,
the failure count of `concatPred A B` on `arc π v u` summed over all `π : Equiv.Perm (Fin n)`
is bounded by the sum of the failure counts for `A` and `B`. -/
theorem sum_perm_concat_fail_le {n : ℕ} {v u : Fin n} (hvu : v ≠ u)
    {A B : List (Fin n) → Prop} (hA : PrefixMono A) (hB : PrefixMono B) :
    ∑ π : Equiv.Perm (Fin n), failInd (concatPred A B (arc π v u)) ≤
      ∑ π : Equiv.Perm (Fin n), failInd (A (arc π v u)) +
      ∑ π : Equiv.Perm (Fin n), failInd (B (arc π v u)) := by
  set U := (Finset.univ.erase v).erase u
  set m := U.card
  let eqv := permArcEquiv hvu (rfl : U.card = m)
  have rewrite_sum : ∀ (P : List (Fin n) → Prop), PrefixMono P →
      ∑ π : Equiv.Perm (Fin n), failInd (P (arc π v u)) =
        ∑ _p : Fin n, ∑ e : Fin m ≃ U, hitTime P (equivToList e) := by
    intro P hP
    rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro p _
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _
    have hlen : (equivToList e).length = m := by simp [equivToList, m]
    rw [hitTime_eq_sum_prefix_fail hP (equivToList e)]
    let castFin : Fin (m + 1) ≃ Fin ((equivToList e).length + 1) := finCongr (by omega)
    rw [← Equiv.sum_comp castFin]
    apply Finset.sum_congr rfl; intro L _
    have harc := arc_permArcEquiv hvu (rfl : U.card = m) p L e
    change failInd (P (arc (eqv (p, L, e)) v u)) = failInd (P ((equivToList e).take (castFin L).val))
    rw [harc]
    simp [castFin]
  rw [rewrite_sum (concatPred A B) hB.concat, rewrite_sum A hA, rewrite_sum B hB]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro _p _
  exact sum_hitTime_concat_le m U rfl A B

end CyclicArc

end Erdos548
