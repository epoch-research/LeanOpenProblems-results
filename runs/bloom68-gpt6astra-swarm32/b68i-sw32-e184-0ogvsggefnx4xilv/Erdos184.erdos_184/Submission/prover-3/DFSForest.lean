import FormalConjecturesUtil

/-!
# Finite search forests without an imperative DFS

The maximum-total-depth construction is adapted from `LongRainbow.RainbowForest`
by prover-18 (shared source f-78), with the unnecessary coloring data removed.
Every finite simple graph has a spanning parent forest in which the endpoints of
an edge are comparable.  Without cycles of length at least `L ≥ 3`, every edge
has ancestor depth gap at most `L - 2`.
-/

namespace DFSPartition

open Function SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- A rooted spanning forest, represented by a parent and a depth. -/
structure ParentForest where
  parent : V → V
  depth : V → ℕ
  root : ∀ v, depth v = 0 → parent v = v
  step : ∀ v, 0 < depth v → depth (parent v) + 1 = depth v
  adj : ∀ v, 0 < depth v → G.Adj v (parent v)

namespace ParentForest

variable {G} (F : ParentForest G)

@[ext] theorem ext {F₁ F₂ : ParentForest G}
    (hp : F₁.parent = F₂.parent) (hd : F₁.depth = F₂.depth) : F₁ = F₂ := by
  cases F₁
  cases F₂
  cases hp
  cases hd
  rfl

def discrete : ParentForest G where
  parent := id
  depth := fun _ => 0
  root := by simp
  step := by simp
  adj := by simp

instance : Nonempty (ParentForest G) := ⟨discrete⟩

lemma depth_parent (v : V) : F.depth (F.parent v) = F.depth v - 1 := by
  by_cases hv : F.depth v = 0
  · rw [F.root v hv, hv]
  · have := F.step v (Nat.pos_of_ne_zero hv)
    omega

lemma depth_iterate (i : ℕ) (v : V) :
    F.depth (F.parent^[i] v) = F.depth v - i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', F.depth_parent, ih]
    omega

lemma iterate_injective (v : V) :
    Function.Injective (fun i : Fin (F.depth v + 1) => F.parent^[i.val] v) := by
  intro i j hij
  have hh := congrArg F.depth hij
  rw [F.depth_iterate, F.depth_iterate] at hh
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  omega

lemma depth_lt_card [Fintype V] (v : V) : F.depth v < Fintype.card V := by
  have := Fintype.card_le_of_injective _ (F.iterate_injective v)
  rw [Fintype.card_fin] at this
  omega

/-- Ancestors include the vertex itself. -/
def Ancestor (a v : V) : Prop := ∃ i : ℕ, F.parent^[i] v = a

@[refl] lemma ancestor_refl (v : V) : F.Ancestor v v := ⟨0, rfl⟩

lemma ancestor_trans {a b v : V} (hab : F.Ancestor a b) (hbv : F.Ancestor b v) :
    F.Ancestor a v := by
  obtain ⟨i, rfl⟩ := hab
  obtain ⟨j, rfl⟩ := hbv
  exact ⟨i + j, Function.iterate_add_apply _ _ _ _⟩

lemma ancestor_depth_le {a v : V} (h : F.Ancestor a v) : F.depth a ≤ F.depth v := by
  obtain ⟨i, rfl⟩ := h
  rw [F.depth_iterate]
  omega

lemma ancestor_eq_of_depth_le {a v : V} (h : F.Ancestor a v)
    (hd : F.depth v ≤ F.depth a) : a = v := by
  obtain ⟨i, hi⟩ := h
  by_cases hv : F.depth v = 0
  · have hp : ∀ n, F.parent^[n] v = v := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, F.root v hv]
    exact hi.symm.trans (hp i)
  · have hh := congrArg F.depth hi
    rw [F.depth_iterate] at hh
    have : i = 0 := by omega
    subst i
    exact hi.symm

lemma ancestor_depth_lt_of_ne {a v : V} (h : F.Ancestor a v) (hne : a ≠ v) :
    F.depth a < F.depth v := by
  by_contra hn
  exact hne (F.ancestor_eq_of_depth_le h (by omega))

lemma ancestor_parent (v : V) : F.Ancestor (F.parent v) v := ⟨1, rfl⟩

lemma ancestor_of_parent {a v : V} (h : F.Ancestor a (F.parent v)) :
    F.Ancestor a v := F.ancestor_trans h (F.ancestor_parent v)

lemma ancestor_parent_of_ne {a v : V} (h : F.Ancestor a v) (hne : v ≠ a) :
    F.Ancestor a (F.parent v) := by
  obtain ⟨i, hi⟩ := h
  cases i with
  | zero => exact (hne hi).elim
  | succ i => exact ⟨i, by simpa only [Function.iterate_succ_apply] using hi⟩

instance [Fintype V] : Finite (ParentForest G) := by
  let encode : ParentForest G → (V → V) × (V → Fin (Fintype.card V)) :=
    fun F => (F.parent, fun v => ⟨F.depth v, F.depth_lt_card v⟩)
  apply Finite.of_injective encode
  intro F₁ F₂ h
  apply ParentForest.ext
  · exact congrArg Prod.fst h
  · funext v
    exact congrArg (fun p => (p.2 v).val) h

def potential [Fintype V] : ℕ := ∑ v, F.depth v

theorem exists_maximal [Fintype V] :
    ∃ F : ParentForest G, ∀ F' : ParentForest G, F'.potential ≤ F.potential :=
  Finite.exists_max (fun F : ParentForest G => F.potential)

noncomputable def reparent (v u : V) (hadj : G.Adj v u)
    (hnot : ¬ F.Ancestor v u) (hdepth : F.depth v ≤ F.depth u) : ParentForest G := by
  classical
  let d := F.depth u + 1 - F.depth v
  have hd : 0 < d := by dsimp [d]; omega
  have oldpos : ∀ w, w ≠ v →
      0 < (if F.Ancestor v w then F.depth w + d else F.depth w) → 0 < F.depth w := by
    intro w hwv hw
    by_cases hs : F.Ancestor v w
    · have := F.ancestor_depth_lt_of_ne hs (Ne.symm hwv)
      omega
    · simpa only [if_neg hs] using hw
  refine {
    parent := fun w => if w = v then u else F.parent w
    depth := fun w => if F.Ancestor v w then F.depth w + d else F.depth w
    root := ?_
    step := ?_
    adj := ?_
  }
  · intro w hw
    by_cases hs : F.Ancestor v w
    · simp only [if_pos hs] at hw
      omega
    · have hwv : w ≠ v := by
        rintro rfl
        exact hs (F.ancestor_refl _)
      simp only [if_neg hs] at hw
      simp only [if_neg hwv]
      exact F.root w hw
  · intro w hw
    by_cases hwv : w = v
    · subst w
      simp only [ite_true, if_pos (F.ancestor_refl v), if_neg hnot]
      dsimp [d]
      omega
    · have hwpos := oldpos w hwv hw
      have hstep := F.step w hwpos
      simp only [if_neg hwv]
      by_cases hs : F.Ancestor v w
      · have hp := F.ancestor_parent_of_ne hs hwv
        simp only [if_pos hs, if_pos hp]
        omega
      · have hp : ¬ F.Ancestor v (F.parent w) := fun h => hs (F.ancestor_of_parent h)
        simp only [if_neg hs, if_neg hp]
        exact hstep
  · intro w hw
    by_cases hwv : w = v
    · subst w
      simpa only [ite_true] using hadj
    · simpa only [if_neg hwv] using F.adj w (oldpos w hwv hw)

lemma potential_lt_reparent [Fintype V] (v u : V) (hadj : G.Adj v u)
    (hnot : ¬ F.Ancestor v u) (hdepth : F.depth v ≤ F.depth u) :
    F.potential < (F.reparent v u hadj hnot hdepth).potential := by
  classical
  unfold potential
  apply Finset.sum_lt_sum
  · intro w _
    change F.depth w ≤ if F.Ancestor v w then
      F.depth w + (F.depth u + 1 - F.depth v) else F.depth w
    split_ifs <;> omega
  · refine ⟨v, Finset.mem_univ v, ?_⟩
    change F.depth v < if F.Ancestor v v then
      F.depth v + (F.depth u + 1 - F.depth v) else F.depth v
    rw [if_pos (F.ancestor_refl v)]
    omega

theorem comparable_of_maximal [Fintype V]
    (hmax : ∀ F' : ParentForest G, F'.potential ≤ F.potential)
    {u v : V} (hadj : G.Adj u v) : F.Ancestor u v ∨ F.Ancestor v u := by
  by_contra hn
  push Not at hn
  by_cases hd : F.depth u ≤ F.depth v
  · exact (not_lt_of_ge (hmax _)) (F.potential_lt_reparent u v hadj hn.1 hd)
  · exact (not_lt_of_ge (hmax _)) (F.potential_lt_reparent v u hadj.symm hn.2 (by omega))

/-- The ordinary DFS ancestor property, obtained by a finite extremal argument. -/
theorem exists_search_forest [Fintype V] :
    ∃ F : ParentForest G, ∀ u v, G.Adj u v → F.Ancestor u v ∨ F.Ancestor v u := by
  obtain ⟨F, hmax⟩ := exists_maximal (G := G)
  exact ⟨F, fun _ _ ha => F.comparable_of_maximal hmax ha⟩

lemma iterate_eq_self_of_depth_zero {v : V} (hv : F.depth v = 0) (i : ℕ) :
    F.parent^[i] v = v := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, F.root v hv]

lemma iterate_stable (v : V) {i : ℕ} (hi : F.depth v ≤ i) :
    F.parent^[i] v = F.parent^[F.depth v] v := by
  calc
    F.parent^[i] v = F.parent^[i - F.depth v] (F.parent^[F.depth v] v) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi]
    _ = F.parent^[F.depth v] v :=
      F.iterate_eq_self_of_depth_zero (by rw [F.depth_iterate, Nat.sub_self]) _

lemma iterate_depth_sub_of_ancestor {a v : V} (h : F.Ancestor a v) :
    F.parent^[F.depth v - F.depth a] v = a := by
  obtain ⟨i, hi⟩ := h
  have hh : F.depth a = F.depth v - i := by rw [← hi, F.depth_iterate]
  by_cases hle : i ≤ F.depth v
  · have he : F.depth v - F.depth a = i := by omega
    rwa [he]
  · have ha : F.depth a = 0 := by omega
    rw [ha, Nat.sub_zero, ← F.iterate_stable v (by omega : F.depth v ≤ i), hi]

/-- Ancestors of a vertex are linearly ordered by depth. -/
lemma ancestor_of_common_descendant {a b x : V}
    (ha : F.Ancestor a x) (hb : F.Ancestor b x) (hd : F.depth a ≤ F.depth b) :
    F.Ancestor a b := by
  refine ⟨F.depth b - F.depth a, ?_⟩
  calc
    F.parent^[F.depth b - F.depth a] b =
        F.parent^[F.depth b - F.depth a] (F.parent^[F.depth x - F.depth b] x) :=
      congrArg (F.parent^[F.depth b - F.depth a])
        (F.iterate_depth_sub_of_ancestor hb).symm
    _ = a := ?_
  rw [← Function.iterate_add_apply]
  have hbx := F.ancestor_depth_le hb
  rw [show F.depth b - F.depth a + (F.depth x - F.depth b) =
    F.depth x - F.depth a by omega]
  exact F.iterate_depth_sub_of_ancestor ha

lemma cycleGraph_adj_rotate {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} :
    (cycleGraph n).Adj i j ↔ i = finRotate n j ∨ j = finRotate n i := by
  match n with
  | 0 | 1 => omega
  | k + 2 =>
    rw [cycleGraph_adj, finRotate_apply, finRotate_apply]
    simp only [sub_eq_iff_eq_add, add_comm]

/-- An ancestor edge of gap at least two closes a simple cycle. -/
theorem exists_cycle_of_ancestor_gap {a v : V} (hadj : G.Adj a v)
    (hanc : F.Ancestor a v) (hgap : 2 ≤ F.depth v - F.depth a) :
    ∃ w : V, ∃ p : G.Walk w w,
      p.IsCycle ∧ p.length = F.depth v - F.depth a + 1 := by
  let d := F.depth v - F.depth a
  have hd : 2 ≤ d := hgap
  have hdv : d ≤ F.depth v := Nat.sub_le _ _
  have hlast : F.parent^[d] v = a := F.iterate_depth_sub_of_ancestor hanc
  let q : Fin (d + 1) → V := fun i => F.parent^[i.val] v
  have hq : Function.Injective q := by
    intro i j hij
    have hh := congrArg F.depth hij
    change F.depth (F.parent^[i.val] v) = F.depth (F.parent^[j.val] v) at hh
    rw [F.depth_iterate, F.depth_iterate] at hh
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hqzero : q 0 = v := rfl
  have hqlast : q (Fin.last d) = a := hlast
  have ha : ∀ i, G.Adj (q i) (q (finRotate (d + 1) i)) := by
    intro i
    by_cases hi : i = Fin.last d
    · subst i
      rw [finRotate_last, hqlast, hqzero]
      exact hadj
    · have hit := Fin.val_lt_last hi
      have hp : 0 < F.depth (q i) := by
        change 0 < F.depth (F.parent^[i.val] v)
        rw [F.depth_iterate]
        omega
      have hn : q (finRotate (d + 1) i) = F.parent (q i) := by
        change F.parent^[(finRotate (d + 1) i).val] v = F.parent (F.parent^[i.val] v)
        rw [coe_finRotate_of_ne_last hi, Function.iterate_succ_apply']
      rw [hn]
      exact F.adj _ hp
  apply (cycleGraph_isContained_iff (by omega : 2 < d + 1)).mp
  refine ⟨⟨{ toFun := q, map_rel' := ?_ }, hq⟩⟩
  intro i j hij
  rcases (cycleGraph_adj_rotate (by omega)).mp hij with h | h
  · rw [h]
    exact (ha j).symm
  · rw [h]
    exact ha i

lemma ancestor_gap_le {L : ℕ} (hL : 3 ≤ L)
    (hno : ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length < L)
    {a v : V} (hadj : G.Adj a v) (hanc : F.Ancestor a v) :
    F.depth v - F.depth a ≤ L - 2 := by
  by_cases hgap : 2 ≤ F.depth v - F.depth a
  · obtain ⟨w, p, hp, hlen⟩ := F.exists_cycle_of_ancestor_gap hadj hanc hgap
    have := hno w p hp
    omega
  · omega

end ParentForest
end DFSPartition
