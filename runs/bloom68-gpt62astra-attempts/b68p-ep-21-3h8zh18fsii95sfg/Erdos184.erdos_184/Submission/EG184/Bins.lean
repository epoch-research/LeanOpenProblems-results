import Submission.EG184.Defs

/-!
# Small hitting bins

Greedily cover the as-yet unhit lists. If every list has at least `d`
available entries among at most `m * d` vertices, then above `m * a` lists
one vertex hits more than `a` of them. We run this at successively smaller
powers of `k`, and repeat the resulting small transversal on fresh vertices
to obtain `exists_hitting_bins`. For `exists_balanced_access`, a second
double count bounds the number of already saturated bin vertices.
-/

namespace EG184

open Finset

variable {V : Type*}

namespace Bins

variable [DecidableEq V]

/-- A high-degree vertex, by double counting the list-entry incidences. -/
private theorem exists_popular {U : Finset V} {L : Finset (Finset V)} {d m a : ℕ}
    (hU : U.card ≤ m * d) (hd : 0 < d) (hs : ∀ l ∈ L, d ≤ (l ∩ U).card)
    (hL : m * a < L.card) : ∃ x ∈ U, a < (L.filter (fun l ↦ x ∈ l)).card := by
  classical
  by_contra! h
  have hc : L.card * d ≤ U.card * a :=
    card_mul_le_card_mul (fun (l : Finset V) x ↦ x ∈ l)
      (fun l hl ↦ by simpa only [bipartiteAbove, filter_mem_eq_inter, inter_comm U] using hs l hl)
      (fun x hx ↦ h x hx)
  exact (Nat.mul_lt_mul_of_pos_right hL hd).not_ge <| calc
    L.card * d ≤ U.card * a := hc
    _ ≤ (m * d) * a := Nat.mul_le_mul_right _ hU
    _ = (m * a) * d := mul_right_comm ..

/-- In `n` steps, reduce to at most `m * a` unhit lists, provided the
initial excess is at most `n * (a+1)`. -/
private theorem trim {U : Finset V} {d m a : ℕ} (hU : U.card ≤ m * d) (hd : 0 < d)
    (n : ℕ) (L : Finset (Finset V)) (hs : ∀ l ∈ L, d ≤ (l ∩ U).card)
    (hL : L.card ≤ m * a + n * (a+1)) :
    ∃ T ⊆ U, T.card ≤ n ∧ (L.filter (Disjoint · T)).card ≤ m * a := by
  classical
  induction n generalizing L with
  | zero => exact ⟨∅, empty_subset _, by simp, by simpa using hL⟩
  | succ n ih =>
    by_cases h : L.card ≤ m * a
    · exact ⟨∅, empty_subset _, by simp, by simpa using h⟩
    obtain ⟨x, hx, hpop⟩ := exists_popular hU hd hs (lt_of_not_ge h)
    let R := L.filter (fun l ↦ x ∉ l)
    have hR : R.card ≤ m * a + n * (a+1) := by
      have hc := L.card_filter_add_card_filter_not (fun l ↦ x ∈ l)
      change (L.filter (fun l ↦ x ∈ l)).card + R.card = L.card at hc
      rw [Nat.succ_mul] at hL
      omega
    obtain ⟨T, hT, hTcard, hTR⟩ := ih R (fun l hl ↦ hs l (mem_filter.mp hl).1) hR
    refine ⟨insert x T, insert_subset hx hT, (card_insert_le ..).trans (Nat.succ_le_succ hTcard), ?_⟩
    simpa only [R, filter_filter, disjoint_insert_right] using hTR

/-- Each reduction in the exponent costs at most `m*k` vertices. At the
bottom scale there are at most `m` lists, so `m` more vertices suffice. -/
private theorem transversal {U : Finset V} {d m : ℕ} (hU : U.card ≤ m * d) (hd : 0 < d)
    (k i : ℕ) (L : Finset (Finset V)) (hs : ∀ l ∈ L, d ≤ (l ∩ U).card)
    (hL : L.card ≤ m * k^i) :
    ∃ T ⊆ U, T.card ≤ m + i * (m*k) ∧ ∀ l ∈ L, ¬ Disjoint l T := by
  classical
  induction i generalizing L with
  | zero =>
    obtain ⟨T, hT, hc, hr⟩ := trim (a := 0) hU hd m L hs (by simpa using hL)
    refine ⟨T, hT, by simpa using hc, ?_⟩
    have hr' : L.filter (Disjoint · T) = ∅ := by simpa using hr
    exact filter_eq_empty_iff.mp hr'
  | succ i ih =>
    have hstart : L.card ≤ m * k^i + (m*k) * (k^i + 1) := calc
      L.card ≤ m * k^(i+1) := hL
      _ = (m*k) * k^i := by rw [pow_succ']; ac_rfl
      _ ≤ _ := by rw [Nat.mul_add, Nat.mul_one]; omega
    obtain ⟨S, hS, hScard, hR⟩ := trim (a := k^i) hU hd (m*k) L hs hstart
    obtain ⟨T, hT, hTcard, hit⟩ := ih (L.filter (Disjoint · S))
      (fun l hl ↦ hs l (mem_filter.mp hl).1) hR
    refine ⟨S ∪ T, union_subset hS hT, ?_, ?_⟩
    · have hc := card_union_le S T
      rw [Nat.succ_mul]; omega
    · intro l hl hdis
      obtain ⟨h₁, h₂⟩ := disjoint_union_right.mp hdis
      exact hit l (mem_filter.mpr ⟨hl, h₁⟩) h₂

/-- Quantify the transversal bound even after forbidding `k^94` vertices. -/
private theorem fresh_transversal [Fintype V] {k : ℕ} (hk : 10000 ≤ k)
    (hN : Fintype.card V ≤ k^100) (L : Finset (Finset V))
    (hL : L.card ≤ 3 * (Fintype.card V)^2 + Fintype.card V + 1)
    (hs : ∀ l ∈ L, k^97 ≤ l.card) (D : Finset V) (hD : D.card ≤ k^94) :
    ∃ T : Finset V, Disjoint D T ∧ T.card ≤ k^6 ∧ ∀ l ∈ L, (l ∩ T).Nonempty := by
  classical
  have hk1 : 1 ≤ k := by omega
  have mono {i j : ℕ} (h : i ≤ j) : k^i ≤ k^j := pow_le_pow_right₀ hk1 h
  let U := univ \ D
  have hU : U.card ≤ k^4 * k^96 := (card_le_univ U).trans <| by rwa [← pow_add]
  have hroom : k^94 + k^96 ≤ k^97 := calc
    _ ≤ 2 * k^96 := by have := mono (by decide : 94 ≤ 96); omega
    _ ≤ k * k^96 := Nat.mul_le_mul_right _ (by omega)
    _ = k^97 := (pow_succ' k 96).symm
  have havail (l : Finset V) (hl : l ∈ L) : k^96 ≤ (l ∩ U).card := by
    have heq : l ∩ U = l \ D := by ext x; simp [U]
    rw [heq]
    have := card_le_card_sdiff_add_card (s := l) (t := D)
    have := hs l hl
    omega
  have hL' : L.card ≤ k^4 * k^200 := calc
    _ ≤ 3 * (Fintype.card V)^2 + Fintype.card V + 1 := hL
    _ ≤ 5 * k^200 := by
      have hn₂ : (Fintype.card V)^2 ≤ k^200 :=
        (Nat.pow_le_pow_left hN 2).trans_eq (pow_mul k 100 2).symm
      have hn := hN.trans (mono (by decide : 100 ≤ 200))
      have h₁ : 1 ≤ k^200 := one_le_pow₀ hk1
      omega
    _ ≤ _ := Nat.mul_le_mul_right _ ((show 5 ≤ k by omega).trans (le_self_pow₀ hk1 (by decide)))
  obtain ⟨T, hT, hc, hit⟩ := transversal hU (by positivity) k 200 L havail hL'
  refine ⟨T, disjoint_left.mpr (fun _ hxD hxT ↦ (mem_sdiff.mp (hT hxT)).2 hxD), ?_,
    fun l hl ↦ not_disjoint_iff_nonempty_inter.mp (hit l hl)⟩
  calc
    T.card ≤ k^4 + 200 * (k^4*k) := hc
    _ ≤ 201 * k^5 := by
      rw [show k^4*k = k^5 from (pow_succ k 4).symm]
      have := mono (by decide : 4 ≤ 5)
      omega
    _ ≤ k * k^5 := Nat.mul_le_mul_right _ (by omega)
    _ = k^6 := (pow_succ' k 5).symm

/-- Choose `r` entries per index, with uniform load at most `cap`. Before
treating the next index, at most `slack` of its entries can be saturated. -/
private theorem balanced_selection {ι : Type*} (I : Finset ι) (M : ι → Finset V)
    {r cap slack : ℕ} (hc : 0 < cap) (hbudget : I.card * r ≤ slack * cap)
    (hs : ∀ i ∈ I, slack + r ≤ (M i).card) :
    ∃ A : ι → Finset V, (∀ i ∈ I, A i ⊆ M i ∧ (A i).card = r) ∧
      (∀ i ∉ I, A i = ∅) ∧ ∀ x, (I.filter (fun i ↦ x ∈ A i)).card ≤ cap := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ ∅, by simp, by simp, by simp⟩
  | insert i I hi ih =>
    have hbudget' := (Nat.mul_le_mul_right r (card_le_card (subset_insert i I))).trans hbudget
    obtain ⟨A, hA, hoff, hload⟩ := ih hbudget' (fun j hj ↦ hs j (mem_insert_of_mem hj))
    let S := (M i).filter (fun x ↦ cap ≤ (I.filter (fun j ↦ x ∈ A j)).card)
    have hdeg (j : ι) : (S.filter (fun x ↦ x ∈ A j)).card ≤ (A j).card :=
      card_le_card (fun _ hx ↦ (mem_filter.mp hx).2)
    have hcount : S.card * cap ≤ I.card * r :=
      card_mul_le_card_mul' (fun j x ↦ x ∈ A j) (fun x hx ↦ (mem_filter.mp hx).2)
        (fun j hj ↦ (hdeg j).trans_eq (hA j hj).2)
    have hS := Nat.le_of_mul_le_mul_right (hcount.trans hbudget') hc
    have hroom : r ≤ ((M i) \ S).card := by
      have := hs i (mem_insert_self ..)
      have := card_le_card_sdiff_add_card (s := M i) (t := S)
      omega
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hroom
    let A' (j : ι) := if j = i then T else A j
    have hself : A' i = T := if_pos rfl
    have hkeep (j : ι) (hj : j ∈ I) : A' j = A j := if_neg (fun (e : j = i) ↦ hi (e ▸ hj))
    refine ⟨A', ?_, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · rw [hself]; exact ⟨hT.trans sdiff_subset, hTc⟩
      · rw [hkeep j hj]; exact hA j hj
    · intro j hj
      simp only [mem_insert, not_or] at hj
      exact (if_neg hj.1).trans (hoff j hj.2)
    · intro x
      have he : I.filter (fun j ↦ x ∈ A' j) = I.filter (fun j ↦ x ∈ A j) :=
        filter_congr (fun j hj ↦ by rw [hkeep j hj])
      rw [filter_insert, he, hself]
      by_cases hx : x ∈ T
      · rw [if_pos hx]
        obtain ⟨hxi, hxS⟩ := mem_sdiff.mp (hT hx)
        have hlt : (I.filter (fun j ↦ x ∈ A j)).card < cap :=
          lt_of_not_ge (fun h ↦ hxS (mem_filter.mpr ⟨hxi, h⟩))
        exact (card_insert_le ..).trans hlt
      · rw [if_neg hx]; exact hload x

end Bins

variable [Fintype V] [DecidableEq V]

/-- Two disjoint bins of total size at most `k^94`, each meeting every
prescribed list in at least `k^80` distinct vertices. -/
theorem exists_hitting_bins {k : ℕ} (hk : 10000 ≤ k) (hN : Fintype.card V ≤ k^100)
    (L : Finset (Finset V)) (hL : L.card ≤ 3 * (Fintype.card V)^2 + Fintype.card V + 1)
    (hs : ∀ l ∈ L, k^97 ≤ l.card) :
    ∃ B0 B1 : Finset V, Disjoint B0 B1 ∧ (B0 ∪ B1).card ≤ k^94 ∧
      ∀ l ∈ L, k^80 ≤ (l ∩ B0).card ∧ k^80 ≤ (l ∩ B1).card := by
  classical
  have h86 : k^80 * k^6 = k^86 := (pow_add k 80 6).symm
  have hbudget : k^86 + k^86 ≤ k^94 := calc
    _ = 2 * k^86 := (two_mul _).symm
    _ ≤ k * k^86 := Nat.mul_le_mul_right _ (by omega)
    _ = k^87 := (pow_succ' k 86).symm
    _ ≤ k^94 := pow_le_pow_right₀ (by omega : 1 ≤ k) (by decide)
  have build_bin (F : Finset V) (hF : F.card ≤ k^86) (n : ℕ) (hn : n ≤ k^80) :
      ∃ B : Finset V, Disjoint F B ∧ B.card ≤ n * k^6 ∧ ∀ l ∈ L, n ≤ (l ∩ B).card := by
    induction n with
    | zero => exact ⟨∅, by simp, by simp, fun _ _ ↦ Nat.zero_le _⟩
    | succ n ih =>
      have hn' := Nat.le_of_succ_le hn
      obtain ⟨B, hFB, hcB, hB⟩ := ih hn'
      have hcB' := hcB.trans ((Nat.mul_le_mul_right _ hn').trans_eq h86)
      obtain ⟨T, hdis, hcT, hT⟩ := Bins.fresh_transversal hk hN L hL hs (F ∪ B)
        ((card_union_le ..).trans ((Nat.add_le_add hF hcB').trans hbudget))
      obtain ⟨hFT, hBT⟩ := disjoint_union_left.mp hdis
      refine ⟨B ∪ T, disjoint_union_right.mpr ⟨hFB, hFT⟩, ?_, ?_⟩
      · rw [Nat.succ_mul]
        exact (card_union_le ..).trans (Nat.add_le_add hcB hcT)
      · intro l hl
        rw [inter_union_distrib_left, card_union_of_disjoint (hBT.mono inter_subset_right inter_subset_right)]
        exact Nat.add_le_add (hB l hl) (hT l hl).card_pos
  obtain ⟨B0, _, hc0, h0⟩ := build_bin ∅ (by simp) (k^80) le_rfl
  rw [h86] at hc0
  obtain ⟨B1, hdis, hc1, h1⟩ := build_bin B0 hc0 (k^80) le_rfl
  rw [h86] at hc1
  exact ⟨B0, B1, hdis, (card_union_le ..).trans ((Nat.add_le_add hc0 hc1).trans hbudget),
    fun l hl ↦ ⟨h0 l hl, h1 l hl⟩⟩

/-- Load-balanced access to two bins. Use the outside vertices as `Y` and
their fixed neighbor lists as `M`. Each eligible vertex-bin pair gets ten
distinct endpoints, ineligible pairs get none, and the load bound counts
vertices using an endpoint in *either* bin. -/
theorem exists_balanced_access {k : ℕ} (hk : 10000 ≤ k) (hN : Fintype.card V ≤ k^100)
    (Y : Finset V) (B : Fin 2 → Finset V) (M : V → Finset V) :
    ∃ A : V → Fin 2 → Finset V, (∀ y j, A y j ⊆ M y ∩ B j) ∧
      (∀ y j, (A y j).card = if y ∈ Y ∧ k^80 ≤ (M y ∩ B j).card then 10 else 0) ∧
      ∀ x : V, (univ.filter (fun y ↦ ∃ j, x ∈ A y j)).card ≤ k^50 := by
  classical
  let C (p : V × Fin 2) := M p.1 ∩ B p.2
  let I := univ.filter (fun p : V × Fin 2 ↦ p.1 ∈ Y ∧ k^80 ≤ (C p).card)
  have hmem (p : V × Fin 2) : p ∈ I ↔ p.1 ∈ Y ∧ k^80 ≤ (C p).card := by simp [I]
  have hI : I.card ≤ 2 * k^100 := calc
    _ ≤ Fintype.card (V × Fin 2) := card_le_univ _
    _ = 2 * Fintype.card V := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hN
  have hbudget : I.card * 10 ≤ (20 * k^50) * k^50 := calc
    _ ≤ (2 * k^100) * 10 := Nat.mul_le_mul_right _ hI
    _ = _ := by rw [mul_assoc 20, ← pow_add]; change 2 * k^100 * 10 = 20 * k^100; omega
  have hk1 : 1 ≤ k := by omega
  have hroom : 20 * k^50 + 10 ≤ k^80 := calc
    _ ≤ 21 * k^50 := by
      have : 10 ≤ k^50 := (show 10 ≤ k by omega).trans (le_self_pow₀ hk1 (by decide))
      omega
    _ ≤ k * k^50 := Nat.mul_le_mul_right _ (by omega)
    _ = k^51 := (pow_succ' k 50).symm
    _ ≤ k^80 := pow_le_pow_right₀ hk1 (by decide)
  obtain ⟨A, hA, hoff, hcap⟩ := Bins.balanced_selection I C (by positivity : 0 < k^50)
    hbudget (fun p hp ↦ hroom.trans ((hmem p).mp hp).2)
  refine ⟨fun y j ↦ A (y, j), ?_, ?_, ?_⟩
  · intro y j
    by_cases hp : (y, j) ∈ I
    · exact (hA _ hp).1
    · simp only [hoff _ hp, empty_subset]
  · intro y j
    by_cases hp : (y, j) ∈ I
    · rw [if_pos ((hmem _).mp hp)]; exact (hA _ hp).2
    · rw [if_neg (fun h ↦ hp ((hmem _).mpr h))]; simp only [hoff _ hp, card_empty]
  · intro x
    have hsub : univ.filter (fun y ↦ ∃ j, x ∈ A (y, j)) ⊆
        (I.filter (fun p ↦ x ∈ A p)).image Prod.fst := by
      intro y hy
      obtain ⟨j, hx⟩ := (mem_filter.mp hy).2
      have hp : (y, j) ∈ I := by
        by_contra hn
        simp only [hoff _ hn, notMem_empty] at hx
      exact mem_image.mpr ⟨(y, j), mem_filter.mpr ⟨hp, hx⟩, rfl⟩
    exact (card_le_card hsub).trans (card_image_le.trans (hcap x))

end EG184
