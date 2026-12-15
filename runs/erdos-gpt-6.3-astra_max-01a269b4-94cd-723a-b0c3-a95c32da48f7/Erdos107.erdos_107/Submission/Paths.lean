import Submission.UpperGeo

/-!
# Ordered paths for Erdős 107

In this file lengths of paths are numbers of **edges**. The two colors of turns
need only cover the increasing triples; neither transitivity nor realizability
is needed for the binomial bound.
-/

namespace Erdos107.Paths

open Finset UpperGeo

variable {α : Type*} [LinearOrder α]

/-- A nontrivial increasing path from `i` to `j` in `S`, with `n` edges,
in which every consecutive triple satisfies `R`. -/
def Path (R : α → α → α → Prop) (S : Finset α) (i j : α) (n : ℕ) : Prop :=
  ∃ l : List α, l.length + 1 = n ∧
    (∀ p ∈ i :: (l ++ [j]), p ∈ S) ∧
    (i :: (l ++ [j])).IsChain (· < ·) ∧ Consecutive R (i :: (l ++ [j]))

/-- No path of the given color has more than `a` edges. -/
def Short (R : α → α → α → Prop) (S : Finset α) (a : ℕ) : Prop :=
  ∀ ⦃i j n⦄, Path R S i j n → n ≤ a

/-- A joint restriction for paths of opposite colors with the same endpoints. -/
def Joint (R T : α → α → α → Prop) (S : Finset α) (k : ℕ) : Prop :=
  ∀ ⦃i j n m⦄, Path R S i j n → Path T S i j m → n + m ≤ k

variable {R T : α → α → α → Prop} {S S' : Finset α} {a b i j l : α} {n m k : ℕ}

lemma Path.mono (h : Path R S i j n) (hs : S ⊆ S') : Path R S' i j n := by
  obtain ⟨u, hlen, hu, hinc, hcol⟩ := h
  exact ⟨u, hlen, fun p hp => hs (hu p hp), hinc, hcol⟩

lemma Path.single (hi : i ∈ S) (hj : j ∈ S) (hij : i < j) : Path R S i j 1 := by
  refine ⟨[], rfl, ?_, ?_, trivial⟩ <;> simp [hi, hj, hij]

lemma Path.ends (h : Path R S i j n) : i ∈ S ∧ j ∈ S ∧ i < j := by
  obtain ⟨u, _, hu, hinc, _⟩ := h
  exact ⟨hu i (by simp), hu j (by simp), (List.pairwise_cons.mp hinc.pairwise).1 j (by simp)⟩

lemma Short.mono (h : Short R S n) (hs : S' ⊆ S) : Short R S' n :=
  fun _ _ _ hp => h (hp.mono hs)

lemma Joint.mono (h : Joint R T S n) (hs : S' ⊆ S) : Joint R T S' n :=
  fun _ _ _ _ hp hq => h (hp.mono hs) (hq.mono hs)

lemma Joint.symm (h : Joint R T S n) : Joint T R S n := by
  intro i j a b hp hq
  rw [add_comm]
  exact h hq hp

lemma Joint.short (h : Joint R T S (k + 1)) : Short R S k := by
  intro i j n hp
  obtain ⟨hi, hj, hij⟩ := hp.ends
  exact Nat.le_of_succ_le_succ (h hp (Path.single hi hj hij))

omit [LinearOrder α] in
lemma add_last (u : List α) (h : Consecutive R (u ++ [i, j]))
    (hijl : R i j l) : Consecutive R (u ++ [i, j, l]) := by
  induction u with
  | nil => exact ⟨hijl, trivial⟩
  | cons x u ih =>
    cases u with
    | nil => exact ⟨h.1, ih h.2⟩
    | cons y u => cases u <;> exact ⟨h.1, ih h.2⟩

private lemma last_edge (h : Path R S a j n) :
    ∃ i ∈ S, i < j ∧ ∀ l ∈ S, j < l → R i j l → Path R S a l (n + 1) := by
  obtain ⟨u, rfl, hmem, hinc, hcol⟩ := h
  obtain ⟨v, i, hv⟩ : ∃ v : List α, ∃ i : α, a :: u = v ++ [i] := by
    cases u using List.reverseRecOn with
    | nil => exact ⟨[], a, rfl⟩
    | append_singleton u i _ => exact ⟨a :: u, i, rfl⟩
  have he : a :: (u ++ [j]) = v ++ [i,j] := by
    change (a :: u) ++ [j] = _
    rw [hv, List.append_assoc]
    rfl
  rw [he] at hmem hinc hcol
  refine ⟨i, hmem _ (by simp), ?_, ?_⟩
  · exact (List.isChain_cons_cons.mp (List.isChain_append.mp hinc).2.1).1
  · intro l hl hjl hR
    refine ⟨u ++ [j], by simp, ?_⟩
    have hg : a :: ((u ++ [j]) ++ [l]) = (v ++ [i,j]) ++ [l] := by rw [← he]; rfl
    rw [hg]
    refine ⟨?_, List.isChain_append.mpr ⟨hinc, by simp, ?_⟩, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hmem p hp
      · rwa [List.mem_singleton.mp hp]
    · simp [List.getLast?_append, hjl]
    · rw [List.append_assoc]
      exact add_last v hcol hR

private lemma first_edge (h : Path T S j b m) :
    ∃ l ∈ S, j < l ∧ ∀ i ∈ S, i < j → T i j l → Path T S i b (m + 1) := by
  obtain ⟨u, rfl, hmem, hinc, hcol⟩ := h
  obtain ⟨l, v, hv⟩ : ∃ l : α, ∃ v : List α, u ++ [b] = l :: v := by
    cases u with
    | nil => exact ⟨b, [], rfl⟩
    | cons l u => exact ⟨l, u ++ [b], rfl⟩
  rw [hv] at hmem hinc hcol
  refine ⟨l, hmem _ (by simp), (List.isChain_cons_cons.mp hinc).1, ?_⟩
  intro i hi hij ht
  refine ⟨j :: u, rfl, ?_⟩
  rw [List.cons_append, hv]
  refine ⟨?_, List.isChain_cons_cons.mpr ⟨hij, hinc⟩, ht, hcol⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hi
  · exact hmem p hp

/-- At a junction of oppositely colored paths, one of them can be lengthened. -/
lemma extend (cover : ∀ ⦃i j l⦄, i < j → j < l → R i j l ∨ T i j l)
    (h : Path R S a j n) (g : Path T S j b m) :
    (∃ l, Path R S a l (n + 1)) ∨ (∃ i, Path T S i b (m + 1)) := by
  obtain ⟨i, hi, hij, hu⟩ := last_edge h
  obtain ⟨l, hl, hjl, hv⟩ := first_edge g
  rcases cover hij hjl with hR | hT
  · exact .inl ⟨l, hu l hl hjl hR⟩
  · exact .inr ⟨i, hv i hi hij hT⟩

lemma Short.card_le_one (h : Short R S 0) : S.card ≤ 1 := by
  by_contra! h'
  obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp h'
  rcases hne.lt_or_gt with hij | hji
  · exact absurd (h (Path.single hi hj hij)) (by decide)
  · exact absurd (h (Path.single hj hi hji)) (by decide)

/-- The cups–caps bound. Split off the endpoints of the longest cups.
These endpoints cannot themselves contain a longest cap. -/
theorem binomial (cover : ∀ ⦃i j l⦄, i < j → j < l → R i j l ∨ T i j l)
    (hu : Short R S n) (hd : Short T S m) : S.card ≤ (n + m).choose n := by
  classical
  induction n generalizing S m with
  | zero => simpa using hu.card_le_one
  | succ n ih =>
    induction m generalizing S with
    | zero => simpa using hd.card_le_one
    | succ m ih' =>
      let P (j : α) : Prop := ∃ i, Path R S i j (n + 1)
      have hU : Short R (S.filter fun j => ¬ P j) n := by
        intro i j r h
        have h' := h.mono (filter_subset _ _)
        have h0 := hu h'
        by_contra! h1
        exact (mem_filter.mp h.ends.2.1).2 ⟨i, (show r = n + 1 by omega) ▸ h'⟩
      have hD : Short T (S.filter P) m := by
        intro j b r g
        have g' := g.mono (filter_subset _ _)
        obtain ⟨a, h⟩ := (mem_filter.mp g.ends.1).2
        rcases extend cover h g' with ⟨l, h1⟩ | ⟨i, h2⟩
        · have := hu h1
          omega
        · have := hd h2
          omega
      have u := ih hU (hd.mono (filter_subset _ _))
      have d := ih' (hu.mono (filter_subset _ _)) hD
      have he := card_filter_add_card_filter_not (s := S) P
      rw [Nat.add_succ, Nat.choose_succ_succ, Nat.succ_add]
      rw [Nat.succ_add] at d
      rw [Nat.add_succ] at u
      rw [← he, add_comm]
      exact Nat.add_le_add u d

/-- This strengthens `Joint` by allowing different initial points. -/
def Aligned (R T : α → α → α → Prop) (S : Finset α) (k : ℕ) : Prop :=
  ∀ ⦃a i j n r⦄, Path R S a j n → Path T S i j r → n + r ≤ k

lemma Aligned.joint (h : Aligned R T S k) : Joint R T S k :=
  fun _ _ _ _ u v => h u v

lemma Aligned.mono (h : Aligned R T S k) (hs : S' ⊆ S) : Aligned R T S' k :=
  fun _ _ _ _ _ u v => h (u.mono hs) (v.mono hs)

/-- If paths of opposite colors sharing only their last point already have
combined length at most `m + 1`, the vertices can be counted using a single
row of Pascal's triangle. This version also allows an upper bound on cups. -/
theorem aligned_partial (cover : ∀ ⦃i j l⦄, i < j → j < l → R i j l ∨ T i j l)
    (h : Aligned R T S (m + 1)) (hn : n ≤ m) (hu : Short R S n) :
    S.card ≤ ∑ t ∈ range (n + 1), m.choose t := by
  classical
  induction n generalizing S with
  | zero => simpa using hu.card_le_one
  | succ n ih =>
    let P (j : α) : Prop := ∃ a, Path R S a j (n + 1)
    have hU : Short R (S.filter fun j => ¬ P j) n := by
      intro i j r g
      have g' := g.mono (filter_subset _ _)
      have := hu g'
      by_contra! h1
      exact (mem_filter.mp g.ends.2.1).2 ⟨i, (show r = n + 1 by omega) ▸ g'⟩
    have hD : Short T (S.filter P) (m - (n + 1)) := by
      intro j b r g
      obtain ⟨a, p⟩ := (mem_filter.mp g.ends.1).2
      obtain ⟨a', p'⟩ := (mem_filter.mp g.ends.2.1).2
      rcases extend cover p (g.mono (filter_subset _ _)) with ⟨l, h1⟩ | ⟨i, h2⟩
      · have := hu h1
        omega
      · have := h p' h2
        omega
    have u := ih (h.mono (filter_subset _ _)) (by omega) hU
    have d := binomial cover (hu.mono (filter_subset _ _)) hD
    rw [Nat.add_sub_of_le hn] at d
    rw [sum_range_succ, ← card_filter_add_card_filter_not (s := S) P, add_comm]
    exact Nat.add_le_add u d

theorem aligned_bound (cover : ∀ ⦃i j l⦄, i < j → j < l → R i j l ∨ T i j l)
    (h : Aligned R T S (m + 1)) : S.card ≤ 2 ^ m := by
  have h' := aligned_partial cover h le_rfl h.joint.short
  rwa [Nat.sum_range_choose] at h'

variable {x y : α → ℝ}

/-- If no large polygonal path exists, then the common-endpoint bound holds. -/
lemma joint_of_avoid (h : ¬HasCupCap x y (k + 1)) : Joint (Cup3 x y) (Cap3 x y) S k := by
  intro i j n m hp hq
  obtain ⟨u, rfl, _, hu, hp⟩ := hp
  obtain ⟨v, rfl, _, hv, hq⟩ := hq
  by_contra! hlt
  apply h
  refine ⟨i :: (u ++ [j]), i :: (v ++ [j]), ⟨hu, hp⟩, ⟨hv, hq⟩, ?_, ?_, rfl, ?_, ?_⟩
  · simp
  · simp
  · change ((i :: u) ++ [j]).getLast? = ((i :: v) ++ [j]).getLast?
    rw [List.getLast?_concat, List.getLast?_concat]
  · simp only [List.length_cons, List.length_append]
    omega

/-- The binomial bound applied to planar coordinate sequences. -/
theorem classical_bound (hxy : NoFlat x y) (h : ¬HasCupCap x y (m + 2)) (S : Finset α) :
    S.card ≤ (m + m).choose m := by
  have H : Joint (Cup3 x y) (Cap3 x y) S (m + 1) := joint_of_avoid h
  exact binomial (fun _ _ _ ha hb => hxy.cup_or_cap ha hb) H.short H.symm.short

end Erdos107.Paths
