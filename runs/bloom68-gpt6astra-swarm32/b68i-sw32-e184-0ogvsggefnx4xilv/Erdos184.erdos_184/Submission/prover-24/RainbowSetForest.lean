import Submission.RainbowCycleBridge

/-!
# Globally set-rainbow rooted forests

Auxiliary results only; this file is independent of the statement of Erdős 184.
Each graph edge carries a nonempty finite set of labels, with at most `r`
labels per edge and at most `b` ambient edges using any individual label.
A maximal-total-depth globally set-rainbow parent forest proves the bound
`|E(G)| ≤ (r * b + ell - 3) * (|V| - 1)` when no set-rainbow simple cycle
has length at least `ell ≥ 3`.  No finiteness assumption on the label type
or properness/matching assumption on the labels is used.

The parent-map and maximal-potential argument is adapted from
`Submission.RainbowForest`; that file and its public APIs are unchanged.
-/

namespace LongRainbow

open Function

variable {V C : Type*} (G : SimpleGraph V) (L : Sym2 V → Finset C)

/-- A rooted spanning forest whose distinct non-root parent edges have disjoint label sets. -/
structure SetRainbowForest where
  parent : V → V
  depth : V → ℕ
  root : ∀ v, depth v = 0 → parent v = v
  step : ∀ v, 0 < depth v → depth (parent v) + 1 = depth v
  adj : ∀ v, 0 < depth v → G.Adj v (parent v)
  rainbow : ∀ u v a, 0 < depth u → 0 < depth v →
    a ∈ L s(u, parent u) → a ∈ L s(v, parent v) → u = v

namespace SetRainbowForest

variable {G L} (F : SetRainbowForest G L)

@[ext]
theorem ext {F₁ F₂ : SetRainbowForest G L}
    (hp : F₁.parent = F₂.parent) (hd : F₁.depth = F₂.depth) : F₁ = F₂ := by
  cases F₁
  cases F₂
  cases hp
  cases hd
  rfl

/-- The forest with every vertex a root. -/
def discrete : SetRainbowForest G L where
  parent := id
  depth := fun _ => 0
  root := by simp
  step := by simp
  adj := by simp
  rainbow := by simp

instance : Nonempty (SetRainbowForest G L) := ⟨discrete⟩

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
instance [Fintype V] : Finite (SetRainbowForest G L) := by
  let encode : SetRainbowForest G L → (V → V) × (V → Fin (Fintype.card V)) :=
    fun F => (F.parent, fun v => ⟨F.depth v, F.depth_lt_card v⟩)
  apply Finite.of_injective encode
  intro F₁ F₂ h
  apply SetRainbowForest.ext
  · exact congrArg Prod.fst h
  · funext v
    exact congrArg (fun p => (p.2 v).val) h

/-- Total depth is the potential used for the extremal construction. -/
def potential [Fintype V] : ℕ := ∑ v, F.depth v

/-- A globally set-rainbow rooted forest maximizing total depth always exists. -/
theorem exists_maximal [Fintype V] :
    ∃ F : SetRainbowForest G L, ∀ F' : SetRainbowForest G L, F'.potential ≤ F.potential :=
  Finite.exists_max (fun F : SetRainbowForest G L => F.potential)

/-- An edge whose labels are disjoint from all non-root parent-edge label sets. -/
def Fresh (e : Sym2 V) : Prop :=
  ∀ w, 0 < F.depth w → Disjoint (L e) (L s(w, F.parent w))

/-- Move the entire subtree at `v` under `u`, using a fresh-label edge.
The depth assumption ensures that every moved vertex strictly increases depth. -/
noncomputable def reparent (v u : V) (hadj : G.Adj v u)
    (hfresh : F.Fresh s(v, u)) (hnot : ¬ F.Ancestor v u)
    (hdepth : F.depth v ≤ F.depth u) : SetRainbowForest G L := by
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
  · intro x y a hx hy hax hay
    by_cases hxv : x = v
    · subst x
      by_cases hyv : y = v
      · exact hyv.symm
      · exfalso
        simp only [ite_true, if_neg hyv] at hax hay
        exact Finset.disjoint_left.mp (hfresh y (oldpos y hyv hy)) hax hay
    · by_cases hyv : y = v
      · subst y
        exfalso
        simp only [ite_true, if_neg hxv] at hax hay
        exact Finset.disjoint_left.mp (hfresh x (oldpos x hxv hx)) hay hax
      · apply F.rainbow x y a (oldpos x hxv hx) (oldpos y hyv hy)
        · simpa only [if_neg hxv] using hax
        · simpa only [if_neg hyv] using hay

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
    (hmax : ∀ F' : SetRainbowForest G L, F'.potential ≤ F.potential)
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

/-- A spanning globally set-rainbow forest with the requisite ancestor property. -/
theorem exists_search_certificate [Fintype V] :
    ∃ F : SetRainbowForest G L, ∀ u v, G.Adj u v → F.Fresh s(u, v) →
      F.Ancestor u v ∨ F.Ancestor v u := by
  obtain ⟨F, hmax⟩ := exists_maximal (G := G) (L := L)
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
    (hnonempty : (L s(a, v)).Nonempty) (hfresh : F.Fresh s(a, v)) (hanc : F.Ancestor a v) :
    2 ≤ F.depth v - F.depth a := by
  have hav : a ≠ v := hadj.ne
  have hd := F.ancestor_depth_lt_of_ne hanc hav
  have he := F.iterate_depth_sub_of_ancestor hanc
  by_contra h
  have hgap : F.depth v - F.depth a = 1 := by omega
  rw [hgap] at he
  change F.parent v = a at he
  obtain ⟨x, hx⟩ := hnonempty
  apply Finset.disjoint_left.mp (hfresh v (by omega)) hx
  simpa only [he, Sym2.eq_swap] using hx

end SetRainbowForest

/-- A simple cycle whose successive undirected edges have pairwise disjoint
label sets, expressed by an injective cyclic vertex map. -/
def SetRainbowCycle (n : ℕ) : Prop :=
  3 ≤ n ∧ ∃ q : Fin n → V, Function.Injective q ∧
    (∀ i, G.Adj (q i) (q (finRotate n i))) ∧
    Pairwise (fun i j => Disjoint (L s(q i, q (finRotate n i)))
      (L s(q j, q (finRotate n j))))

namespace SetRainbowForest

variable {G L} (F : SetRainbowForest G L)

/-- A fresh edge to an ancestor closes a genuinely simple set-rainbow cycle. -/
theorem setRainbowCycle_of_fresh_ancestor {a v : V} (hadj : G.Adj a v)
    (hnonempty : (L s(a, v)).Nonempty) (hfresh : F.Fresh s(a, v)) (hanc : F.Ancestor a v) :
    SetRainbowCycle G L (F.depth v - F.depth a + 1) := by
  let d := F.depth v - F.depth a
  have hd : 2 ≤ d := F.fresh_ancestor_gap hadj hnonempty hfresh hanc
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
    change Disjoint (L s(q i, q (finRotate (d + 1) i)))
      (L s(q j, q (finRotate (d + 1) j)))
    by_cases hi : i = Fin.last d
    · subst i
      have hj : j ≠ Fin.last d := Ne.symm hij
      simpa only [finRotate_last, hqlast, hqzero, hnext j hj] using
        hfresh (q j) (hpos j hj)
    · by_cases hj : j = Fin.last d
      · subst j
        simpa only [finRotate_last, hqlast, hqzero, hnext i hi] using
          (hfresh (q i) (hpos i hi)).symm
      · apply Finset.disjoint_left.mpr
        intro x hxi hxj
        apply hij
        apply hq
        apply F.rainbow (q i) (q j) x (hpos i hi) (hpos j hj)
        · simpa only [hnext i hi] using hxi
        · simpa only [hnext j hj] using hxj

/-- In the absence of long set-rainbow cycles, fresh ancestor edges have short gaps. -/
lemma fresh_ancestor_gap_lt {ell : ℕ}
    (hno : ∀ n, ell ≤ n → ¬ SetRainbowCycle G L n)
    {a v : V} (hadj : G.Adj a v) (hnonempty : (L s(a, v)).Nonempty)
    (hfresh : F.Fresh s(a, v))
    (hanc : F.Ancestor a v) : F.depth v - F.depth a + 1 < ell := by
  by_contra h
  exact hno _ (by omega) (F.setRainbowCycle_of_fresh_ancestor hadj hnonempty hfresh hanc)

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
/-- Count edges using a search certificate: charge each forest-edge label
at most `b` ambient edges, and charge all remaining edges to short ancestor gaps. -/
theorem edge_card_le_certificate [Fintype V] {r b ell : ℕ} (hell : 3 ≤ ell)
    (hnonempty : ∀ e ∈ G.edgeFinset, (L e).Nonempty)
    (hsize : ∀ e ∈ G.edgeFinset, (L e).card ≤ r)
    (hclass : ∀ a : C, (G.edgeFinset.filter (fun e => a ∈ L e)).card ≤ b)
    (hno : ∀ n, ell ≤ n → ¬ SetRainbowCycle G L n)
    (hcomp : ∀ u v, G.Adj u v → F.Fresh s(u, v) →
      F.Ancestor u v ∨ F.Ancestor v u) :
    G.edgeFinset.card ≤ (r * b + ell - 3) * F.nonroots.card := by
  classical
  let B : Finset (Sym2 V) := F.nonroots.biUnion fun v =>
    (L s(v, F.parent v)).biUnion fun a =>
      G.edgeFinset.filter (fun e => a ∈ L e)
  let T : Finset (Sym2 V) :=
    (F.nonroots ×ˢ Finset.range (ell - 3)).image
      (fun (vi : V × ℕ) => s(vi.1, F.parent^[vi.2 + 2] vi.1))
  have hshort : ∀ {a v : V}, G.Adj a v → F.Fresh s(a, v) →
      F.Ancestor a v → s(a, v) ∈ T := by
    intro a v ha hf hanc
    have hne : (L s(a, v)).Nonempty := hnonempty _ (by simpa using ha)
    have hg := F.fresh_ancestor_gap ha hne hf hanc
    have hl := F.fresh_ancestor_gap_lt hno ha hne hf hanc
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
      simp only [Fresh, not_forall] at hf
      obtain ⟨v, hv, hc⟩ := hf
      obtain ⟨a, hae, hav⟩ := Finset.not_disjoint_iff.mp hc
      exact Finset.mem_biUnion.mpr ⟨v, F.mem_nonroots.mpr hv,
        Finset.mem_biUnion.mpr ⟨a, hav, Finset.mem_filter.mpr ⟨he, hae⟩⟩⟩
  have hB : B.card ≤ r * b * F.nonroots.card := by
    calc
      B.card ≤ ∑ v ∈ F.nonroots,
          ((L s(v, F.parent v)).biUnion fun a =>
            G.edgeFinset.filter (fun e => a ∈ L e)).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ F.nonroots, r * b := by
        apply Finset.sum_le_sum
        intro v hv
        calc
          ((L s(v, F.parent v)).biUnion fun a =>
              G.edgeFinset.filter (fun e => a ∈ L e)).card
            ≤ ∑ a ∈ L s(v, F.parent v),
                (G.edgeFinset.filter (fun e => a ∈ L e)).card := Finset.card_biUnion_le
          _ ≤ ∑ _a ∈ L s(v, F.parent v), b := Finset.sum_le_sum (fun a _ => hclass a)
          _ = (L s(v, F.parent v)).card * b := by simp
          _ ≤ r * b := Nat.mul_le_mul_right b (hsize _ (by
            simpa using F.adj v (F.mem_nonroots.mp hv)))
      _ = r * b * F.nonroots.card := by simp [Nat.mul_comm]
  have hT : T.card ≤ (ell - 3) * F.nonroots.card := by
    calc
      T.card ≤ (F.nonroots ×ˢ Finset.range (ell - 3)).card := Finset.card_image_le
      _ = (ell - 3) * F.nonroots.card := by simp [Nat.mul_comm]
  calc
    G.edgeFinset.card ≤ (B ∪ T).card := Finset.card_le_card hcover
    _ ≤ B.card + T.card := Finset.card_union_le B T
    _ ≤ r * b * F.nonroots.card + (ell - 3) * F.nonroots.card := Nat.add_le_add hB hT
    _ = (r * b + ell - 3) * F.nonroots.card := by
      rw [← Nat.add_mul]
      congr 1
      omega

end SetRainbowForest

open scoped Classical in
/-- If every edge has a nonempty set of at most `r` labels, each label occurs
on at most `b` ambient edges, and there is no set-rainbow simple cycle of length
at least `ell ≥ 3`, then there are at most `(r * b + ell - 3) * (|V| - 1)` edges.
No properness or matching assumption on the labels is needed. -/
theorem edge_card_le_of_no_long_set_rainbow_cycle [Fintype V] {r b ell : ℕ} (hell : 3 ≤ ell)
    (hnonempty : ∀ e ∈ G.edgeFinset, (L e).Nonempty)
    (hsize : ∀ e ∈ G.edgeFinset, (L e).card ≤ r)
    (hclass : ∀ a : C, (G.edgeFinset.filter (fun e => a ∈ L e)).card ≤ b)
    (hno : ∀ n, ell ≤ n → ¬ SetRainbowCycle G L n) :
    G.edgeFinset.card ≤ (r * b + ell - 3) * (Fintype.card V - 1) := by
  obtain ⟨F, hF⟩ := SetRainbowForest.exists_search_certificate (G := G) (L := L)
  exact (F.edge_card_le_certificate hell hnonempty hsize hclass hno hF).trans
    (Nat.mul_le_mul_left _ F.card_nonroots_le)

open scoped Classical in
/-- Contrapositive form: sufficiently many edges force a long set-rainbow cycle. -/
theorem exists_long_set_rainbow_cycle [Fintype V] {r b ell : ℕ} (hell : 3 ≤ ell)
    (hnonempty : ∀ e ∈ G.edgeFinset, (L e).Nonempty)
    (hsize : ∀ e ∈ G.edgeFinset, (L e).card ≤ r)
    (hclass : ∀ a : C, (G.edgeFinset.filter (fun e => a ∈ L e)).card ≤ b)
    (hedges : (r * b + ell - 3) * (Fintype.card V - 1) < G.edgeFinset.card) :
    ∃ n, ell ≤ n ∧ SetRainbowCycle G L n := by
  by_contra hn
  push Not at hn
  exact (not_le_of_gt hedges) (edge_card_le_of_no_long_set_rainbow_cycle G L hell hnonempty hsize hclass hn)

/-- For a simple cyclic vertex map of length at least three, its undirected
cyclic edges are distinct.  This assertion is independent of any labels. -/
lemma cyclicEdge_injective {n : ℕ} (hn : 3 ≤ n) (q : Fin n → V)
    (hq : Function.Injective q) :
    Function.Injective (fun i => s(q i, q (finRotate n i))) := by
  have : NeZero n := ⟨by omega⟩
  intro i j hij
  rcases Sym2.eq_iff.mp hij with h | h
  · exact hq h.1
  · have hi := hq h.1
    have hj := hq h.2
    rw [finRotate_apply] at hi hj
    have htwo : (1 : Fin n) + 1 = 0 := by
      apply add_left_cancel (a := j)
      calc
        j + (1 + 1) = (j + 1) + 1 := (add_assoc _ _ _).symm
        _ = j := by rw [← hi, hj]
        _ = j + 0 := by simp
    have hv := congrArg Fin.val htwo
    change ((1 % n) + (1 % n)) % n = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
    norm_num [Nat.mod_eq_of_lt (by omega : 2 < n)] at hv

variable {G L} {n : ℕ}

open scoped Classical in
/-- A set-rainbow cyclic map gives a connected 2-regular subgraph with exactly
`n` edges, whose distinct ambient edges have disjoint label sets. -/
theorem SetRainbowCycle.exists_subgraph [Fintype V] (h : SetRainbowCycle G L n) :
    ∃ H : G.Subgraph,
      (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      H.coe.edgeFinset.card = n ∧ H.edgeSet.ncard = n ∧
      H.edgeSet.Pairwise (fun e f => Disjoint (L e) (L f)) := by
  classical
  obtain ⟨hn, q, hq, ha, hc⟩ := h
  let H := cyclicSubgraph hn q ha
  have he := cyclicEdge_injective hn q hq
  have hcard : H.edgeSet.ncard = n := by
    rw [cyclicSubgraph_edgeSet, Set.ncard_range_of_injective he]
    simp
  have hcoe : H.coe.edgeFinset.card = H.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset,
      ← H.image_coe_edgeSet_coe,
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  refine ⟨H, cyclicSubgraph_connected_regular hn q hq ha, hcoe.trans hcard, hcard, ?_⟩
  intro e he f hf hef
  rw [cyclicSubgraph_edgeSet] at he hf
  obtain ⟨i, rfl⟩ := he
  obtain ⟨j, rfl⟩ := hf
  apply hc
  intro hij
  exact hef (congrArg (fun i => s(q i, q (finRotate n i))) hij)

/-- A set-rainbow cyclic map is also a simple cycle in Mathlib's walk convention. -/
theorem SetRainbowCycle.exists_isCycle (h : SetRainbowCycle G L n) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = n := by
  obtain ⟨hn, q, hq, ha, _⟩ := h
  apply (SimpleGraph.cycleGraph_isContained_iff (by omega)).mp
  exact ⟨⟨cyclicHom hn q ha, hq⟩⟩

variable (G L)

open scoped Classical in
/-- Direct subgraph form of the extremal theorem's contrapositive. -/
theorem exists_long_set_rainbow_subgraph [Fintype V] {r b ell : ℕ} (hell : 3 ≤ ell)
    (hnonempty : ∀ e ∈ G.edgeFinset, (L e).Nonempty)
    (hsize : ∀ e ∈ G.edgeFinset, (L e).card ≤ r)
    (hclass : ∀ a : C, (G.edgeFinset.filter (fun e => a ∈ L e)).card ≤ b)
    (hedges : (r * b + ell - 3) * (Fintype.card V - 1) < G.edgeFinset.card) :
    ∃ n, ell ≤ n ∧ ∃ H : G.Subgraph,
      (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      H.coe.edgeFinset.card = n ∧ H.edgeSet.ncard = n ∧
      H.edgeSet.Pairwise (fun e f => Disjoint (L e) (L f)) := by
  obtain ⟨n, hn, hc⟩ :=
    exists_long_set_rainbow_cycle G L hell hnonempty hsize hclass hedges
  exact ⟨n, hn, hc.exists_subgraph⟩

end LongRainbow
