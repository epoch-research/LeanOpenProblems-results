import Submission.Graph.RichAssemblyModel

/-! Euclidean division supplies the exact-length layout of all replacement
paths.  This file is independent of the host graph and of all density bounds. -/
namespace Erdos571Proof
namespace RichAssembly

open Function Finset SimpleGraph

abbrev Layout (s t q i j : ℕ) := LinkVertex (Scaffold s t q i) (Links s t q) (j - 1)

noncomputable def linkLeft {s t q : ℕ} (i : ℕ) (e : Links s t q) : Scaffold s t q i :=
  endpoint i e.1 e.2.1 e.2.2.castSucc

noncomputable def linkRight {s t q : ℕ} (i : ℕ) (e : Links s t q) : Scaffold s t q i :=
  endpoint i e.1 e.2.1 e.2.2.succ

/-- A vertex of the length-`q*j+i` route, with the final tail read backwards. -/
noncomputable def routePoint {s t q i j : ℕ} (hj : 1 ≤ j) (a : Fin s) (b : Fin t)
    (p : Fin (q * j + i + 1)) : Layout s t q i j :=
  if hp : p.val < q * j then
    if hz : p.val % j = 0 then
      .inl (endpoint i a b ⟨p.val / j, by
        have := (Nat.div_lt_iff_lt_mul (show 0 < j by omega)).2 hp; omega⟩)
    else .inr ((a, b, ⟨p.val / j, (Nat.div_lt_iff_lt_mul (by omega)).2 hp⟩),
      ⟨p.val % j - 1, by have := Nat.mod_lt p.val (show 0 < j by omega); omega⟩)
  else .inl (.second (tailNode i a b ⟨q * j + i - p.val, by have := p.isLt; omega⟩))

lemma routePoint_tail {s t q i j : ℕ} (hj : 1 ≤ j) (a : Fin s) (b : Fin t)
    (p : Fin (q * j + i + 1)) (hp : q * j ≤ p.val) :
    routePoint hj a b p = .inl (.second (tailNode i a b
      ⟨q * j + i - p.val, by have := p.isLt; omega⟩)) := by
  simp only [routePoint, show ¬p.val < q*j by omega, ↓reduceDIte]

lemma routePoint_before {s t q i j : ℕ} (hj : 1 ≤ j) (a : Fin s) (b : Fin t)
    (p : Fin (q * j + i + 1)) (hp : p.val < q * j) :
    routePoint hj a b p =
      if hz : p.val % j = 0 then
        .inl (endpoint i a b ⟨p.val / j, by
          have := (Nat.div_lt_iff_lt_mul (show 0 < j by omega)).2 hp; omega⟩)
      else .inr ((a, b, ⟨p.val / j, (Nat.div_lt_iff_lt_mul (by omega)).2 hp⟩),
        ⟨p.val % j - 1, by have := Nat.mod_lt p.val (show 0 < j by omega); omega⟩) := by
  simp only [routePoint, hp, ↓reduceDIte]

lemma routePoint_zero {s t q i j : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j) (a : Fin s) (b : Fin t) :
    routePoint (q := q) (i := i) hj a b 0 = .inl (firstBranch i a) := by
  have hp : 0 < q*j := Nat.mul_pos (by omega) (by omega)
  simp only [routePoint, Fin.val_zero, hp, ↓reduceDIte, Nat.zero_mod, Nat.zero_div]
  exact congrArg Sum.inl (endpoint_zero hq i a b)

lemma routePoint_last {s t q i j : ℕ} (hj : 1 ≤ j) (a : Fin s) (b : Fin t) :
    routePoint (q := q) hj a b (Fin.last (q*j+i)) = .inl (.second (secondBranch i b)) := by
  rw [routePoint_tail hj a b _ (by simp)]
  simp only [Fin.val_last, Nat.sub_self]
  exact congrArg (Sum.inl ∘ Scaffold.second) (tailNode_zero i a b)

/-- Two nonterminal boundary points can only coincide in the intended common
first branch. All other connector indices remember both original branches. -/
lemma routePoint_eq {s t q i j : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j)
    (a a' : Fin s) (b b' : Fin t) (p u : Fin (q*j+i+1))
    (he : routePoint hj a b p = routePoint hj a' b' u) :
    p = u ∧ (p.val ≠ q*j+i → a = a') ∧ (p.val ≠ 0 → b = b') := by
  have hpbound := p.isLt
  have hubound := u.isLt
  have hpos : 0 < q*j := Nat.mul_pos (by omega) (by omega)
  have hpmod := Nat.mod_lt p.val (show 0 < j by omega)
  have humod := Nat.mod_lt u.val (show 0 < j by omega)
  have hpdiv := Nat.mod_add_div p.val j
  have hudiv := Nat.mod_add_div u.val j
  by_cases hp : p.val < q*j
  · have hpr : p.val / j < q := (Nat.div_lt_iff_lt_mul (by omega)).2 hp
    rw [routePoint_before hj a b p hp] at he
    by_cases hu : u.val < q*j
    · have hur : u.val / j < q := (Nat.div_lt_iff_lt_mul (by omega)).2 hu
      rw [routePoint_before hj a' b' u hu] at he
      split_ifs at he with hpz huz huz
      · obtain ⟨hr, ha, hb⟩ := endpoint_before_eq a a' b b' _ _ hpr hur (Sum.inl.inj he)
        have hrv := congrArg Fin.val hr
        dsimp at hrv
        rw [hrv] at hpdiv
        have hpu : p = u := Fin.ext (by omega)
        refine ⟨hpu, fun _ => ha, ?_⟩
        intro hp0
        exact hb.resolve_left (by
          intro h
          dsimp at h
          rw [← hrv] at hpdiv
          rw [h] at hpdiv
          simp only [mul_zero, add_zero] at hpdiv
          omega)
      · have hh := Sum.inr.inj he
        have ha := congrArg (fun z : Links s t q × Fin (j-1) => z.1.1) hh
        have hb := congrArg (fun z : Links s t q × Fin (j-1) => z.1.2.1) hh
        have hr := congrArg (fun z : Links s t q × Fin (j-1) => z.1.2.2.val) hh
        have hz := congrArg (fun z : Links s t q × Fin (j-1) => z.2.val) hh
        dsimp at hr hz
        rw [hr] at hpdiv
        exact ⟨Fin.ext (by omega), fun _ => ha, fun _ => hb⟩
    · rw [routePoint_tail hj a' b' u (by omega)] at he
      split_ifs at he with hpz
      exact (endpoint_before_ne_second a b _ hpr _ (Sum.inl.inj he)).elim
  · rw [routePoint_tail hj a b p (by omega)] at he
    by_cases hu : u.val < q*j
    · have hur : u.val / j < q := (Nat.div_lt_iff_lt_mul (by omega)).2 hu
      rw [routePoint_before hj a' b' u hu] at he
      split_ifs at he with huz
      exact (endpoint_before_ne_second a' b' _ hur _ (Sum.inl.inj he.symm)).elim
    · rw [routePoint_tail hj a' b' u (by omega)] at he
      obtain ⟨hb, hr, ha⟩ := (tailNode_eq_iff a a' b b' _ _).mp
        (Scaffold.second.inj (Sum.inl.inj he))
      have hrv := congrArg Fin.val hr
      dsimp at hrv
      refine ⟨Fin.ext (by omega), ?_, fun _ => hb⟩
      intro hpk
      exact ha.resolve_left (by intro h; have := congrArg Fin.val h; dsimp at this; omega)

lemma endpoint_ne_hubs {s t q i : ℕ} (hq : 1 ≤ q) (a : Fin s) (b : Fin t)
    (r : Fin (q+1)) : endpoint i a b r ≠ firstHub s t q i ∧
      endpoint i a b r ≠ secondHub s t q i := by
  unfold endpoint firstHub secondHub
  split_ifs <;> simp [tailNode, treeRoot, starLeaf]
  all_goals intro he; cases he

lemma routePoint_ne_hubs {s t q i j : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j)
    (a : Fin s) (b : Fin t) (p : Fin (q*j+i+1)) :
    routePoint hj a b p ≠ .inl (firstHub s t q i) ∧
    routePoint hj a b p ≠ .inl (secondHub s t q i) := by
  by_cases hp : p.val < q*j
  · rw [routePoint_before hj a b p hp]
    split_ifs with hpz
    · have ht := endpoint_ne_hubs (i := i) hq a b
        (⟨p.val / j, by have := (Nat.div_lt_iff_lt_mul (by omega : 0 < j)).2 hp; omega⟩)
      exact ⟨fun he => ht.1 (Sum.inl.inj he), fun he => ht.2 (Sum.inl.inj he)⟩
    · simp
  · rw [routePoint_tail hj a b p (by omega)]
    by_cases hq2 : q%2=0 <;> simp [firstHub, secondHub, tailNode, treeRoot, hq2]
    all_goals intro he; cases he

noncomputable def baseMap (s t q i : ℕ) : (Fin 2 ⊕ (Fin s ⊕ Fin t)) → Scaffold s t q i
  | .inl d => if d = 0 then firstHub s t q i else secondHub s t q i
  | .inr (.inl a) => firstBranch i a
  | .inr (.inr b) => .second (secondBranch i b)

lemma baseMap_injective (s t q i : ℕ) : Injective (baseMap s t q i) := by
  rintro (d | (a | b)) (e | (a' | b')) he
  · have hh : d = e := by
      fin_cases d <;> fin_cases e <;> by_cases hq : q%2=0 <;>
        simp_all [baseMap, firstHub, secondHub, treeRoot]
    exact congrArg Sum.inl hh
  · fin_cases d <;> by_cases hq : q%2=0 <;> simp_all [baseMap, firstHub, firstBranch, secondHub, starLeaf, treeRoot] <;> cases he
  · fin_cases d <;> by_cases hq : q%2=0 <;> simp_all [baseMap, firstHub, secondHub, secondBranch, treeRoot] <;> cases he
  · fin_cases e <;> by_cases hq : q%2=0 <;> simp_all [baseMap, firstHub, firstBranch, secondHub, starLeaf, treeRoot] <;> cases he
  · have hh : a = a' := by
      by_cases hq : q%2=0
      · simpa [baseMap, firstBranch, hq] using he
      · simpa [baseMap, firstBranch, hq] using he
    exact congrArg (Sum.inr ∘ Sum.inl) hh
  · by_cases hq : q%2=0 <;> simp_all [baseMap, firstBranch]
  · fin_cases e <;> by_cases hq : q%2=0 <;> simp_all [baseMap, firstHub, secondHub, secondBranch, treeRoot] <;> cases he
  · by_cases hq : q%2=0 <;> simp_all [baseMap, firstBranch]
  · have hh : b = b' := secondLabel_injective
      (congrArg Prod.fst (Sum.inr.inj (Scaffold.second.inj he)))
    exact congrArg (Sum.inr ∘ Sum.inr) hh

lemma routePoint_ne_base {s t q i j : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j)
    (a : Fin s) (b : Fin t) (p : Fin (q*j+i+1))
    (hp0 : 0 < p.val) (hpk : p.val < q*j+i) (u : Fin 2 ⊕ (Fin s ⊕ Fin t)) :
    routePoint hj a b p ≠ .inl (baseMap s t q i u) := by
  intro he
  cases u with
  | inl d =>
    fin_cases d
    · exact (routePoint_ne_hubs hq hj a b p).1 he
    · exact (routePoint_ne_hubs hq hj a b p).2 he
  | inr u =>
    cases u with
    | inl a' =>
      have hroute : routePoint hj a b p = routePoint hj a' b 0 := by
        rw [routePoint_zero hq hj]
        exact he
      have hh := congrArg Fin.val (routePoint_eq hq hj a a' b b p 0 hroute).1
      simp only [Fin.val_zero] at hh
      omega
    | inr b' =>
      have hroute : routePoint hj a b p = routePoint hj a b' (Fin.last (q*j+i)) := by
        rw [routePoint_last hj]
        exact he
      have hh := congrArg Fin.val (routePoint_eq hq hj a a b b' p _ hroute).1
      simp only [Fin.val_last] at hh
      omega


/-- Every multiple of `j` is the corresponding preassigned boundary. -/
lemma routePoint_boundary {s t q i j : ℕ} (hj : 1 ≤ j) (a : Fin s) (b : Fin t)
    (r : Fin (q+1)) :
    routePoint hj a b (⟨r.val*j, by
      have := Nat.mul_le_mul_right j (show r.val ≤ q by omega); omega⟩ : Fin (q*j+i+1)) =
        .inl (endpoint i a b r) := by
  by_cases hr : r.val < q
  · have hp : r.val*j < q*j := Nat.mul_lt_mul_of_pos_right hr (by omega)
    rw [routePoint_before hj a b _ hp]
    have hdiv : r.val*j/j = r.val := Nat.mul_div_cancel _ (by omega)
    simp only [Nat.mul_mod_left, hdiv, ↓reduceDIte]
  · have hrq : r = Fin.last q := Fin.ext (by have := r.isLt; simp; omega)
    subst r
    rw [routePoint_tail hj a b _ (by simp), endpoint_last]
    congr 3
    apply Fin.ext
    simp

lemma routePoint_inside {s t q i j : ℕ} (hj : 1 ≤ j) (a : Fin s) (b : Fin t)
    (r : Fin q) (z : Fin (j-1)) :
    routePoint hj a b (⟨r.val*j + (z.val+1), by
      have hz : z.val+1 < j := by have := z.isLt; omega
      have hr : (r.val+1)*j ≤ q*j := Nat.mul_le_mul_right j r.isLt
      rw [Nat.add_mul, Nat.one_mul] at hr
      omega⟩ : Fin (q*j+i+1)) = .inr ((a,b,r),z) := by
  have hz : z.val+1 < j := by have := z.isLt; omega
  have hr : (r.val+1)*j ≤ q*j := Nat.mul_le_mul_right j r.isLt
  rw [Nat.add_mul, Nat.one_mul] at hr
  have hp : r.val*j+(z.val+1) < q*j := by omega
  rw [routePoint_before hj a b _ hp]
  have hm : (r.val*j+(z.val+1))%j = z.val+1 := Nat.mul_add_mod_of_lt hz
  have hd : (r.val*j+(z.val+1))/j = r.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hz, Nat.zero_add]
  simp only [hm, hd, Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]

/-- The `r`th private link occupies precisely positions `r*j,...,(r+1)*j`.
This identity also handles the junction with the remainder tail. -/
lemma routePoint_link {s t q i j : ℕ} (hj : 1 ≤ j) (a : Fin s) (b : Fin t)
    (r : Fin q) (z : Fin (j-1+2)) :
    routePoint hj a b (⟨r.val*j+z.val, by
      have hz : z.val ≤ j := by have := z.isLt; omega
      have hr : (r.val+1)*j ≤ q*j := Nat.mul_le_mul_right j r.isLt
      rw [Nat.add_mul, Nat.one_mul] at hr
      omega⟩ : Fin (q*j+i+1)) = linkPoint (linkLeft i) (linkRight i) (a,b,r) z := by
  induction z using Fin.cases with
  | zero =>
    rw [linkPoint_zero]
    simpa only [Fin.val_zero, Nat.add_zero, linkLeft, Fin.val_castSucc] using
      routePoint_boundary (i := i) hj a b r.castSucc
  | succ z =>
    induction z using Fin.lastCases with
    | last =>
      have hz : (Fin.last (j-1)).succ = Fin.last (j-1+1) := Fin.succ_last _
      rw [hz, linkPoint_last]
      have hp : r.val*j + (Fin.last (j-1+1)).val = r.succ.val*j := by
        simp only [Fin.val_last, Fin.val_succ, Nat.add_mul, Nat.one_mul]
        omega
      simpa only [linkRight, hp] using routePoint_boundary (i := i) hj a b r.succ
    | cast z =>
      rw [Fin.succ_castSucc, linkPoint_internal]
      exact routePoint_inside hj a b r z

end RichAssembly
end Erdos571Proof
