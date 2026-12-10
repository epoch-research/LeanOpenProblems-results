import FormalConjecturesUtil

/-!
# Globally rainbow rooted forests

Auxiliary results only; this file is independent of the statement of Erdős 184.
A forest is represented by a parent map and a natural-valued depth.  Its
non-root parent edges have pairwise distinct colors, even in different trees.
-/

namespace LongRainbow

open Function

variable {V C : Type*} (G : SimpleGraph V) (c : Sym2 V → C)

/-- A rooted spanning forest whose non-root parent edges are globally rainbow. -/
structure RainbowForest where
  parent : V → V
  depth : V → ℕ
  root : ∀ v, depth v = 0 → parent v = v
  step : ∀ v, 0 < depth v → depth (parent v) + 1 = depth v
  adj : ∀ v, 0 < depth v → G.Adj v (parent v)
  rainbow : ∀ u v, 0 < depth u → 0 < depth v →
    c s(u, parent u) = c s(v, parent v) → u = v

namespace RainbowForest

variable {G c} (F : RainbowForest G c)

@[ext]
theorem ext {F₁ F₂ : RainbowForest G c}
    (hp : F₁.parent = F₂.parent) (hd : F₁.depth = F₂.depth) : F₁ = F₂ := by
  cases F₁
  cases F₂
  cases hp
  cases hd
  rfl

/-- The forest with every vertex a root. -/
def discrete : RainbowForest G c where
  parent := id
  depth := fun _ => 0
  root := by simp
  step := by simp
  adj := by simp
  rainbow := by simp

instance : Nonempty (RainbowForest G c) := ⟨discrete⟩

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

/-- The ancestor relation includes equality. -/
def Ancestor (a v : V) : Prop := ∃ i : ℕ, F.parent^[i] v = a

@[refl]
lemma ancestor_refl (v : V) : F.Ancestor v v := ⟨0, rfl⟩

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
    F.Ancestor a v :=
  F.ancestor_trans h (F.ancestor_parent v)

lemma ancestor_parent_of_ne {a v : V} (h : F.Ancestor a v) (hne : v ≠ a) :
    F.Ancestor a (F.parent v) := by
  obtain ⟨i, hi⟩ := h
  cases i with
  | zero => exact (hne hi).elim
  | succ i => exact ⟨i, by simpa only [Function.iterate_succ_apply] using hi⟩

/-- Each depth is bounded, so there are only finitely many such forests. -/
instance [Fintype V] : Finite (RainbowForest G c) := by
  let encode : RainbowForest G c → (V → V) × (V → Fin (Fintype.card V)) :=
    fun F => (F.parent, fun v => ⟨F.depth v, F.depth_lt_card v⟩)
  apply Finite.of_injective encode
  intro F₁ F₂ h
  apply RainbowForest.ext
  · exact congrArg Prod.fst h
  · funext v
    exact congrArg (fun p => (p.2 v).val) h

/-- Total depth is the potential used for the extremal construction. -/
def potential [Fintype V] : ℕ := ∑ v, F.depth v

/-- A globally rainbow rooted forest maximizing total depth always exists. -/
theorem exists_maximal [Fintype V] :
    ∃ F : RainbowForest G c, ∀ F' : RainbowForest G c, F'.potential ≤ F.potential :=
  Finite.exists_max (fun F : RainbowForest G c => F.potential)

/-- An edge color absent from every non-root parent edge of the forest. -/
def Fresh (e : Sym2 V) : Prop :=
  ∀ w, 0 < F.depth w → c e ≠ c s(w, F.parent w)

/-- Move the entire subtree at `v` under `u`, using a fresh-colored edge.
The depth assumption ensures that every moved vertex strictly increases depth. -/
noncomputable def reparent (v u : V) (hadj : G.Adj v u)
    (hfresh : F.Fresh s(v, u)) (hnot : ¬ F.Ancestor v u)
    (hdepth : F.depth v ≤ F.depth u) : RainbowForest G c := by
  classical
  let d := F.depth u + 1 - F.depth v
  have hd : 0 < d := by dsimp [d]; omega
  have oldpos : ∀ w, w ≠ v →
      0 < (if F.Ancestor v w then F.depth w + d else F.depth w) →
      0 < F.depth w := by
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
    rainbow := ?_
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
  · intro x y hx hy hcol
    by_cases hxv : x = v
    · subst x
      by_cases hyv : y = v
      · exact hyv.symm
      · exfalso
        apply hfresh y (oldpos y hyv hy)
        simpa only [ite_true, if_neg hyv] using hcol
    · by_cases hyv : y = v
      · subst y
        exfalso
        apply hfresh x (oldpos x hxv hx)
        simpa only [ite_true, if_neg hxv] using hcol.symm
      · apply F.rainbow x y (oldpos x hxv hx) (oldpos y hyv hy)
        simpa only [if_neg hxv, if_neg hyv] using hcol

lemma potential_lt_reparent [Fintype V] (v u : V) (hadj : G.Adj v u)
    (hfresh : F.Fresh s(v, u)) (hnot : ¬ F.Ancestor v u)
    (hdepth : F.depth v ≤ F.depth u) :
    F.potential < (F.reparent v u hadj hfresh hnot hdepth).potential := by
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

/-- The key search-certificate property, obtained without an imperative DFS. -/
theorem comparable_of_maximal [Fintype V]
    (hmax : ∀ F' : RainbowForest G c, F'.potential ≤ F.potential)
    {u v : V} (hadj : G.Adj u v) (hfresh : F.Fresh s(u, v)) :
    F.Ancestor u v ∨ F.Ancestor v u := by
  by_contra hn
  push Not at hn
  by_cases hd : F.depth u ≤ F.depth v
  · have hlt := F.potential_lt_reparent u v hadj hfresh hn.1 hd
    exact (not_lt_of_ge (hmax _)) hlt
  · have hfresh' : F.Fresh s(v, u) := by
      simpa only [Sym2.eq_swap] using hfresh
    have hlt := F.potential_lt_reparent v u hadj.symm hfresh' hn.2 (by omega)
    exact (not_lt_of_ge (hmax _)) hlt

/-- A spanning globally rainbow forest with the requisite ancestor property. -/
theorem exists_search_certificate [Fintype V] :
    ∃ F : RainbowForest G c, ∀ u v, G.Adj u v → F.Fresh s(u, v) →
      F.Ancestor u v ∨ F.Ancestor v u := by
  obtain ⟨F, hmax⟩ := exists_maximal (G := G) (c := c)
  exact ⟨F, fun _ _ ha hf => F.comparable_of_maximal hmax ha hf⟩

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

/-- Every ancestor occurs at the index given by the difference of depths. -/
lemma iterate_depth_sub_of_ancestor {a v : V} (h : F.Ancestor a v) :
    F.parent^[F.depth v - F.depth a] v = a := by
  obtain ⟨i, hi⟩ := h
  have hh : F.depth a = F.depth v - i := by
    rw [← hi, F.depth_iterate]
  by_cases hle : i ≤ F.depth v
  · have he : F.depth v - F.depth a = i := by omega
    rwa [he]
  · have ha : F.depth a = 0 := by omega
    rw [ha, Nat.sub_zero, ← F.iterate_stable v (by omega : F.depth v ≤ i), hi]

lemma fresh_ancestor_gap {a v : V} (hadj : G.Adj a v)
    (hfresh : F.Fresh s(a, v)) (hanc : F.Ancestor a v) :
    2 ≤ F.depth v - F.depth a := by
  have hav : a ≠ v := hadj.ne
  have hd := F.ancestor_depth_lt_of_ne hanc hav
  have he := F.iterate_depth_sub_of_ancestor hanc
  by_contra h
  have hgap : F.depth v - F.depth a = 1 := by omega
  rw [hgap] at he
  change F.parent v = a at he
  apply hfresh v (by omega)
  rw [he, Sym2.eq_swap]

end RainbowForest

/-- A rainbow simple cycle, expressed as an injective cyclic vertex map.
Its `n` successive undirected edge colors are also injective. -/
def RainbowCycle (n : ℕ) : Prop :=
  3 ≤ n ∧ ∃ q : Fin n → V, Function.Injective q ∧
    (∀ i, G.Adj (q i) (q (finRotate n i))) ∧
    Function.Injective (fun i => c s(q i, q (finRotate n i)))

namespace RainbowForest

variable {G c} (F : RainbowForest G c)

/-- A fresh edge to an ancestor closes a genuinely simple rainbow cycle. -/
theorem rainbowCycle_of_fresh_ancestor {a v : V} (hadj : G.Adj a v)
    (hfresh : F.Fresh s(a, v)) (hanc : F.Ancestor a v) :
    RainbowCycle G c (F.depth v - F.depth a + 1) := by
  let d := F.depth v - F.depth a
  have hd : 2 ≤ d := F.fresh_ancestor_gap hadj hfresh hanc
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
  have hpos : ∀ i : Fin (d + 1), i ≠ Fin.last d → 0 < F.depth (q i) := by
    intro i hi
    have hit := Fin.val_lt_last hi
    change 0 < F.depth (F.parent^[i.val] v)
    rw [F.depth_iterate]
    omega
  have hnext : ∀ i : Fin (d + 1), i ≠ Fin.last d →
      q (finRotate (d + 1) i) = F.parent (q i) := by
    intro i hi
    change F.parent^[(finRotate (d + 1) i).val] v = F.parent (F.parent^[i.val] v)
    rw [coe_finRotate_of_ne_last hi, Function.iterate_succ_apply']
  refine ⟨by omega, q, hq, ?_, ?_⟩
  · intro i
    by_cases hi : i = Fin.last d
    · subst i
      rw [finRotate_last, hqlast, hqzero]
      exact hadj
    · rw [hnext i hi]
      exact F.adj (q i) (hpos i hi)
  · intro i j hij
    change c s(q i, q (finRotate (d + 1) i)) =
      c s(q j, q (finRotate (d + 1) j)) at hij
    by_cases hi : i = Fin.last d
    · subst i
      by_cases hj : j = Fin.last d
      · exact hj.symm
      · exfalso
        apply hfresh (q j) (hpos j hj)
        simpa only [finRotate_last, hqlast, hqzero, hnext j hj] using hij
    · by_cases hj : j = Fin.last d
      · subst j
        exfalso
        apply hfresh (q i) (hpos i hi)
        simpa only [finRotate_last, hqlast, hqzero, hnext i hi] using hij.symm
      · apply hq
        apply F.rainbow (q i) (q j) (hpos i hi) (hpos j hj)
        simpa only [hnext i hi, hnext j hj] using hij

/-- In the absence of long rainbow cycles, fresh ancestor edges have short gaps. -/
lemma fresh_ancestor_gap_lt {ell : ℕ}
    (hno : ∀ n, ell ≤ n → ¬ RainbowCycle G c n)
    {a v : V} (hadj : G.Adj a v) (hfresh : F.Fresh s(a, v))
    (hanc : F.Ancestor a v) : F.depth v - F.depth a + 1 < ell := by
  by_contra h
  exact hno _ (by omega) (F.rainbowCycle_of_fresh_ancestor hadj hfresh hanc)

/-- The non-root vertices, one for each selected parent edge. -/
noncomputable def nonroots [Fintype V] : Finset V := by
  classical
  exact Finset.univ.filter (fun v => 0 < F.depth v)

@[simp]
lemma mem_nonroots [Fintype V] {v : V} : v ∈ F.nonroots ↔ 0 < F.depth v := by
  classical
  simp [nonroots]

/-- A nonempty finite rooted forest has at least one root.  The bound also
holds when the vertex type is empty, with truncated natural subtraction. -/
lemma card_nonroots_le [Fintype V] : F.nonroots.card ≤ Fintype.card V - 1 := by
  classical
  by_cases hV : Nonempty V
  · obtain ⟨v⟩ := hV
    let r := F.parent^[F.depth v] v
    have hr : F.depth r = 0 := by
      dsimp [r]
      rw [F.depth_iterate, Nat.sub_self]
    have hsub : F.nonroots ⊆ Finset.univ.erase r := by
      intro w hw
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ w⟩
      intro heq
      have hwpos := F.mem_nonroots.mp hw
      rw [heq, hr] at hwpos
      omega
    calc
      F.nonroots.card ≤ (Finset.univ.erase r).card := Finset.card_le_card hsub
      _ = Fintype.card V - 1 := by simp
  · have : IsEmpty V := not_nonempty_iff.mp hV
    simp [nonroots]

open scoped Classical in
/-- Count edges using a search certificate: pay globally for each forest
color, and charge all remaining edges to short ancestor gaps. -/
theorem edge_card_le_certificate [Fintype V] {b ell : ℕ} (hell : 3 ≤ ell)
    (hclass : ∀ a : C, (G.edgeFinset.filter (fun e => c e = a)).card ≤ b)
    (hno : ∀ n, ell ≤ n → ¬ RainbowCycle G c n)
    (hcomp : ∀ u v, G.Adj u v → F.Fresh s(u, v) →
      F.Ancestor u v ∨ F.Ancestor v u) :
    G.edgeFinset.card ≤ (b + ell - 3) * F.nonroots.card := by
  classical
  let B : Finset (Sym2 V) := F.nonroots.biUnion fun v =>
    G.edgeFinset.filter (fun e => c e = c s(v, F.parent v))
  let T : Finset (Sym2 V) :=
    (F.nonroots ×ˢ Finset.range (ell - 3)).image
      (fun (vi : V × ℕ) => s(vi.1, F.parent^[vi.2 + 2] vi.1))
  have hshort : ∀ {a v : V}, G.Adj a v → F.Fresh s(a, v) →
      F.Ancestor a v → s(a, v) ∈ T := by
    intro a v ha hf hanc
    have hg := F.fresh_ancestor_gap ha hf hanc
    have hl := F.fresh_ancestor_gap_lt hno ha hf hanc
    have he := F.iterate_depth_sub_of_ancestor hanc
    have hv : v ∈ F.nonroots := F.mem_nonroots.mpr (by omega)
    apply Finset.mem_image.mpr
    refine ⟨(v, F.depth v - F.depth a - 2), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hv, Finset.mem_range.mpr (by omega)⟩
    · dsimp only
      rw [show F.depth v - F.depth a - 2 + 2 = F.depth v - F.depth a by omega,
        he, Sym2.eq_swap]
  have hcover : G.edgeFinset ⊆ B ∪ T := by
    intro e he
    by_cases hf : F.Fresh e
    · apply Finset.mem_union.mpr
      right
      induction e using Sym2.ind with
      | _ a v =>
        have ha : G.Adj a v := by simpa using he
        rcases hcomp a v ha hf with hav | hva
        · exact hshort ha hf hav
        · have hf' : F.Fresh s(v, a) := by simpa only [Sym2.eq_swap] using hf
          have ht := hshort ha.symm hf' hva
          simpa only [Sym2.eq_swap] using ht
    · apply Finset.mem_union.mpr
      left
      simp only [Fresh, not_forall, Classical.not_not] at hf
      obtain ⟨v, hv, hc⟩ := hf
      exact Finset.mem_biUnion.mpr ⟨v, F.mem_nonroots.mpr hv,
        Finset.mem_filter.mpr ⟨he, hc⟩⟩
  have hB : B.card ≤ b * F.nonroots.card := by
    calc
      B.card ≤ ∑ v ∈ F.nonroots,
          (G.edgeFinset.filter (fun e => c e = c s(v, F.parent v))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ F.nonroots, b := Finset.sum_le_sum (fun v _ => hclass _)
      _ = b * F.nonroots.card := by simp [Nat.mul_comm]
  have hT : T.card ≤ (ell - 3) * F.nonroots.card := by
    calc
      T.card ≤ (F.nonroots ×ˢ Finset.range (ell - 3)).card := Finset.card_image_le
      _ = (ell - 3) * F.nonroots.card := by simp [Nat.mul_comm]
  calc
    G.edgeFinset.card ≤ (B ∪ T).card := Finset.card_le_card hcover
    _ ≤ B.card + T.card := Finset.card_union_le B T
    _ ≤ b * F.nonroots.card + (ell - 3) * F.nonroots.card := Nat.add_le_add hB hT
    _ = (b + ell - 3) * F.nonroots.card := by
      rw [← Nat.add_mul]
      congr 1
      omega

end RainbowForest

open scoped Classical in
/-- A finite simple graph with global color classes of size at most `b` and
no rainbow simple cycle of length at least `ell ≥ 3` has at most
`(b + ell - 3) * (|V| - 1)` edges.  No proper-coloring assumption is needed. -/
theorem edge_card_le_of_no_long_rainbow_cycle [Fintype V] {b ell : ℕ} (hell : 3 ≤ ell)
    (hclass : ∀ a : C, (G.edgeFinset.filter (fun e => c e = a)).card ≤ b)
    (hno : ∀ n, ell ≤ n → ¬ RainbowCycle G c n) :
    G.edgeFinset.card ≤ (b + ell - 3) * (Fintype.card V - 1) := by
  obtain ⟨F, hF⟩ := RainbowForest.exists_search_certificate (G := G) (c := c)
  exact (F.edge_card_le_certificate hell hclass hno hF).trans
    (Nat.mul_le_mul_left _ F.card_nonroots_le)

open scoped Classical in
/-- Contrapositive form: sufficiently many edges force a long rainbow cycle. -/
theorem exists_long_rainbow_cycle [Fintype V] {b ell : ℕ} (hell : 3 ≤ ell)
    (hclass : ∀ a : C, (G.edgeFinset.filter (fun e => c e = a)).card ≤ b)
    (hedges : (b + ell - 3) * (Fintype.card V - 1) < G.edgeFinset.card) :
    ∃ n, ell ≤ n ∧ RainbowCycle G c n := by
  by_contra hn
  push Not at hn
  exact (not_le_of_gt hedges) (edge_card_le_of_no_long_rainbow_cycle G c hell hclass hn)

end LongRainbow
