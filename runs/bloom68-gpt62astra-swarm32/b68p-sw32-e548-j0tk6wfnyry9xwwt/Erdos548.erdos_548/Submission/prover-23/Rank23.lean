import FormalConjecturesUtil

/-! # Rank-order accounting for extending a rooted tree by one new parent -/

open Finset SimpleGraph
open scoped BigOperators
namespace Erdos548.Rank23

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A rank ordering of the host. -/
abbrev Rank (V : Type*) [Fintype V] := V ≃ Fin (Fintype.card V)

def before (π : Rank V) (u v : V) : Finset V :=
  (Finset.univ.filter (fun x => π x < π v)).erase u

@[simp] theorem mem_before (π : Rank V) (u v x : V) :
    x ∈ before π u v ↔ x ≠ u ∧ π x < π v := by simp [before]

noncomputable def failAt (G : SimpleGraph V) (P : V → Finset V → Prop)
    (π : Rank V) (u v : V) : ℕ := by
  classical exact if G.Adj u v ∧ ¬P u (before π u v) then 1 else 0

noncomputable def mass (G : SimpleGraph V) (P : V → Finset V → Prop) : ℕ :=
  ∑ π : Rank V, ∑ u, ∑ v, failAt G P π u v

private noncomputable def ownFail (G : SimpleGraph V) (P : V → Finset V → Prop)
    (π : Rank V) (x u : V) : ℕ := by
  classical exact if G.Adj x u ∧ ¬P x (before π u x) then 1 else 0

private theorem mass_own (G : SimpleGraph V) (P : V → Finset V → Prop) (x u : V) :
    (∑ π : Rank V, ownFail G P π x u) = ∑ π : Rank V, failAt G P π x u := by
  classical
  let e := (Equiv.swap x u).equivCongr (Equiv.refl (Fin (Fintype.card V)))
  apply Fintype.sum_equiv e _ _
  intro π
  have hb : before π u x = before (e π) x u := by
    ext w
    by_cases hx : w = x
    · subst w; simp
    by_cases hu : w = u
    · subst w; simp
    simp [e, hx, hu, Equiv.swap_apply_of_ne_of_ne hx hu]
  simp [ownFail, failAt, hb]

/-- Sufficient condition for adjoining a new parent to a rooted realization predicate.
`P x S` permits all vertices of the realization except its root in `S`.
To graft a parent at `u`, keep `u` unused by the child copy and insert the child root `x`. -/
def Grafts (G : SimpleGraph V) (P R : V → Finset V → Prop) : Prop :=
  ∀ (u x : V) (S D : Finset V), G.Adj u x → u ∉ S → P x S → x ∈ D → S ⊆ D → R u D

private theorem local_charge (G : SimpleGraph V) {P R : V → Finset V → Prop}
    (hg : Grafts G P R) (π : Rank V) (u : V) :
    (∑ v, failAt G R π u v) ≤ 1 + ∑ x, ownFail G P π x u := by
  classical
  let A : Finset V := univ.filter (fun v => G.Adj u v ∧ ¬R u (before π u v))
  let B : Finset V := univ.filter (fun x => G.Adj x u ∧ ¬P x (before π u x))
  have h₁ : ∑ v, failAt G R π u v = A.card := by simp [A, failAt, sum_boole]
  have h₂ : ∑ x, ownFail G P π x u = B.card := by simp [B, ownFail, sum_boole]
  rw [h₁, h₂]
  have bad {v : V} (hv : v ∈ A \ B) : G.Adj u v ∧ ¬ R u (before π u v) ∧ P v (before π u v) := by
    simp only [mem_sdiff, A, B, mem_filter, mem_univ, true_and, not_and_or, not_not] at hv
    exact ⟨hv.1.1, hv.1.2, hv.2.resolve_left (not_not_intro hv.1.1.symm)⟩
  have ord {v w : V} (hv : v ∈ A \ B) (hw : w ∈ A \ B) : ¬π v < π w := by
    intro hlt
    obtain ⟨hadj, _, hP⟩ := bad hv
    exact (bad hw).2.1 (hg u v (before π u v) _ hadj (by simp) hP
      (mem_before .. |>.mpr ⟨hadj.ne.symm, hlt⟩) (by
        intro y hy
        exact (mem_before ..).mpr ⟨((mem_before ..).mp hy).1, ((mem_before ..).mp hy).2.trans hlt⟩))
  have hcard : (A \ B).card ≤ 1 := card_le_one.mpr (by
    intro v hv w hw
    exact π.injective (le_antisymm (not_lt.mp (ord hw hv)) (not_lt.mp (ord hv hw))))
  have hi : (A ∩ B).card ≤ B.card := card_le_card inter_subset_right
  have hs := card_sdiff_add_card_inter A B
  omega

private lemma triple_swap {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (f : I → J → K → ℕ) : (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ j, ∑ i, f i j k := by
  conv_lhs => rw [sum_comm]; enter [2, j]; rw [sum_comm]
  rw [sum_comm]

/-- The total number of failed requests over all darts and all rank orderings increases by
at most one per vertex per ordering when a new parent is attached. -/
theorem mass_graft (G : SimpleGraph V) (P R : V → Finset V → Prop) (hg : Grafts G P R) :
    mass G R ≤ Fintype.card V * Fintype.card (Rank V) + mass G P := by
  classical
  have h := Finset.sum_le_sum (s := (univ : Finset (Rank V))) (fun π _ =>
    Finset.sum_le_sum (s := (univ : Finset V)) (fun u _ => local_charge G hg π u))
  calc
    mass G R ≤ _ := h
    _ = Fintype.card V * Fintype.card (Rank V) +
          ∑ π : Rank V, ∑ u, ∑ x, ownFail G P π x u := by
      simp [sum_add_distrib, Nat.mul_comm]
    _ = _ := by
      congr 1
      unfold mass
      rw [triple_swap (fun π u x => ownFail G P π x u),
        triple_swap (fun π x u => failAt G P π x u)]
      rw [sum_comm]
      simp only [mass_own]

private def revIdx {n : ℕ} (s : ℕ) (hs : s ≤ n) (i : Fin n) : Fin n :=
  ⟨if i.val < s then s - 1 - i.val else i.val, by split <;> omega⟩

private def revPerm {n : ℕ} (s : ℕ) (hs : s ≤ n) : Equiv.Perm (Fin n) where
  toFun := revIdx s hs
  invFun := revIdx s hs
  left_inv i := by apply Fin.ext; simp only [revIdx]; split_ifs <;> omega
  right_inv i := by apply Fin.ext; simp only [revIdx]; split_ifs <;> omega

private def pref (π : Rank V) (u v : V) (j : ℕ) : Finset V :=
  univ.filter (fun w => w ≠ u ∧ w ≠ v ∧ (π w).val < j)

private theorem before_eq_pref (π : Rank V) (u v : V) :
    before π u v = pref π u v ((π v).val + 1) := by
  ext w; simp only [mem_before, pref, mem_filter, mem_univ, true_and, Fin.lt_def]
  by_cases h : w = v
  · simp [h]
  · have hw := fun heq : (π w).val = (π v).val => h (π.injective (Fin.ext heq))
    constructor
    · exact fun ⟨hu,lt⟩ => ⟨hu,h,by omega⟩
    · exact fun ⟨hu,_,lt⟩ => ⟨hu,lt_of_le_of_ne (Nat.le_of_lt_succ lt) hw⟩

private noncomputable def flipN (R : Finset V → Prop) (u v : V) (π : Rank V) : ℕ := by
  classical
  exact Nat.findGreatest (fun j => ¬R (pref π u v j)) (Fintype.card V)

private lemma flipN_spec (R : Finset V → Prop) (u v : V) (π : Rank V) (t : ℕ) :
    flipN R u v π = t ↔ t ≤ Fintype.card V ∧ (t ≠ 0 → ¬R (pref π u v t)) ∧
      ∀ ⦃j⦄, t < j → j ≤ Fintype.card V → R (pref π u v j) := by
  classical simp only [flipN, Nat.findGreatest_eq_iff, not_not]

private noncomputable def flipRank (R : Finset V → Prop) (u v : V) (π : Rank V) : Rank V :=
  π.trans <| revPerm (flipN R u v π) ((flipN_spec R u v π _).1 rfl).1

private lemma flip_val (R : Finset V → Prop) (u v : V) (π : Rank V) (w : V) :
    ((flipRank R u v π) w).val = if (π w).val < flipN R u v π then
        flipN R u v π - 1 - (π w).val else (π w).val := rfl

private lemma pref_flip_of_le {R : Finset V → Prop} {u v : V} {π : Rank V} {j : ℕ}
    (hj : flipN R u v π ≤ j) : pref (flipRank R u v π) u v j = pref π u v j := by
  ext w
  simp only [pref, mem_filter, mem_univ, true_and]
  rw [flip_val]
  split_ifs with h
  · have h₁ : flipN R u v π - 1 - (π w).val < j := by omega
    simp [h₁, h.trans_le hj]
  · rfl

private lemma flipN_flip (R : Finset V → Prop) (u v : V) (π : Rank V) :
    flipN R u v (flipRank R u v π) = flipN R u v π := by
  apply (flipN_spec ..).2
  obtain ⟨hs₁, hs₂, hs₃⟩ := (flipN_spec R u v π _).1 rfl
  exact ⟨hs₁, by rwa [pref_flip_of_le (le_refl _)], fun {j} hj hn => by
    rw [pref_flip_of_le hj.le]; exact hs₃ hj hn⟩

private lemma flipRank_involutive (R : Finset V → Prop) (u v : V) :
    Function.Involutive (flipRank R u v) := by
  intro π; ext w
  simp only [flip_val, flipN_flip]; split_ifs <;> omega

private noncomputable def flipEquiv (R : Finset V → Prop) (u v : V) : Equiv.Perm (Rank V) where
  toFun := flipRank R u v
  invFun := flipRank R u v
  left_inv := flipRank_involutive R u v
  right_inv := flipRank_involutive R u v

/-- Sufficient gluing law on two branches whose nonroot vertices must be disjoint. -/
def Glues (P Q R : V → Finset V → Prop) : Prop :=
  ∀ u (S A B : Finset V), A ⊆ S → B ⊆ S → Disjoint A B → P u A → Q u B → R u S

private lemma fail_subadd (G : SimpleGraph V) (P Q R : V → Finset V → Prop)
    (hg : Glues P Q R) (π : Rank V) (u v : V) :
    failAt G R π u v ≤ failAt G P π u v + failAt G Q (flipRank (R u) u v π) u v := by
  classical
  by_cases ha : G.Adj u v
  · by_cases hR : R u (before π u v)
    · simp [failAt, hR]
    by_cases hP : P u (before π u v)
    · let s := flipN (R u) u v π
      have hf : ¬R u (pref π u v ((π v).val+1)) := by rwa [← before_eq_pref]
      have hs : (π v).val < s := by
        by_contra! h; exact hf (((flipN_spec (R u) u v π _).1 rfl).2.2 (by omega : s < (π v).val + 1) (π v).isLt)
      have hS : ¬ R u (pref π u v s) := (flipN_spec .. |>.1 rfl).2.1 (by omega : s ≠ 0)
      have hQ : ¬Q u (before (flipRank (R u) u v π) u v) := by
        intro hQ
        apply hS
        apply hg u _ _ _ _ _ _ hP hQ
        · rw [before_eq_pref]; intro w hw
          simp only [pref, mem_filter, mem_univ, true_and] at hw ⊢; exact ⟨hw.1, hw.2.1, lt_of_lt_of_le hw.2.2 hs⟩
        · intro w hw
          simp only [mem_before, Fin.lt_def, flip_val] at hw
          simp only [pref, mem_filter, mem_univ, true_and]
          have hwv : w ≠ v := by intro h; subst w; omega
          change w ≠ u ∧ w ≠ v ∧ _ < s
          change _ ∧ (if _ < s then s-1-_ else _) < if _ < s then s-1-_ else _ at hw
          refine ⟨hw.1, hwv, ?_⟩
          by_contra! hn
          rw [if_neg (not_lt.mpr hn), if_pos hs] at hw
          omega
        · rw [Finset.disjoint_left]; intro w hw hw'
          simp only [mem_before, Fin.lt_def, flip_val] at hw hw'
          change _ ∧ (if _ < s then s-1-_ else _) < if _ < s then s-1-_ else _ at hw'
          split_ifs at hw' <;> omega
      simp [failAt, ha, hR, hQ]
    · simp [failAt, hP, hR, ha]
  · simp [failAt, ha]

/-- Adding two branches at the same root costs no more than the sum of their separate
bad masses. -/
theorem mass_glue (G : SimpleGraph V) (P Q R : V → Finset V → Prop) (hg : Glues P Q R) :
    mass G R ≤ mass G P + mass G Q := by
  unfold mass
  conv_lhs => rw [triple_swap]
  conv_rhs => lhs; rw [triple_swap]
  conv_rhs => rhs; rw [triple_swap]
  rw [←sum_add_distrib]
  apply sum_le_sum; intro v _
  rw [←sum_add_distrib]
  apply sum_le_sum; intro u _
  calc
    _ ≤ _ := sum_le_sum fun π _ => fail_subadd G P Q R hg π u v
    _ = _ := by
      rw [sum_add_distrib]
      congr 1
      exact Fintype.sum_equiv (flipEquiv (R u) u v) _ _ (fun _ => rfl)

end Erdos548.Rank23
