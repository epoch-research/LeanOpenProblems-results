import Submission.Graph.PathCounting

/-!
# Complete trees forced by many paths

Finite, labelled complete trees are represented recursively. Their embeddings
are injective edge-preserving maps (not induced graph embeddings). The constants
`treeSize` and `treePathConstant` are the explicit `N(D,h)` and `C(D,h)` of the
upper-bound specification.
-/

namespace Erdos571Proof

open Finset

variable {V U : Type*}

/-- Vertices of a complete `D`-ary tree of depth `h`. -/
def TreeNode (D : ℕ) : ℕ → Type
  | 0 => Unit
  | h + 1 => Unit ⊕ (Fin D × TreeNode D h)

/-- Leaves, separately indexed so that there are exactly `D^h` of them. -/
def TreeLeaf (D : ℕ) : ℕ → Type
  | 0 => Unit
  | h + 1 => Fin D × TreeLeaf D h

instance treeNodeFintype (D h : ℕ) : Fintype (TreeNode D h) := by
  induction h with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ h ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Unit ⊕ (Fin D × TreeNode D h)))

instance treeLeafFintype (D h : ℕ) : Fintype (TreeLeaf D h) := by
  induction h with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ h ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Fin D × TreeLeaf D h))

/-- The root, including at depth zero. -/
def treeRoot (D : ℕ) : (h : ℕ) → TreeNode D h
  | 0 => ()
  | _ + 1 => Sum.inl ()

/-- Inclusion of leaves into all vertices. -/
def treeLeafNode (D : ℕ) : (h : ℕ) → TreeLeaf D h → TreeNode D h
  | 0, _ => ()
  | h + 1, (i, l) => Sum.inr (i, treeLeafNode D h l)

theorem treeLeafNode_injective (D h : ℕ) : Function.Injective (treeLeafNode D h) := by
  induction h with
  | zero => intro a b _; cases a; cases b; rfl
  | succ h ih =>
    rintro ⟨i, a⟩ ⟨j, b⟩ he
    have hp := Sum.inr.inj he
    exact Prod.ext (congrArg (fun p : Fin D × TreeNode D h => p.1) hp)
      (ih (congrArg (fun p : Fin D × TreeNode D h => p.2) hp))

/-- Directed parent-to-child edges of the complete tree. -/
def TreeChild (D : ℕ) : (h : ℕ) → TreeNode D h → TreeNode D h → Prop
  | 0, _, _ => False
  | h + 1, Sum.inl _, Sum.inr (_, v) => v = treeRoot D h
  | h + 1, Sum.inr (i, u), Sum.inr (j, v) => i = j ∧ TreeChild D h u v
  | _ + 1, _, _ => False

theorem treeChild_irrefl (D h : ℕ) (u : TreeNode D h) : ¬ TreeChild D h u u := by
  induction h with
  | zero => exact not_false
  | succ h ih =>
    cases u with
    | inl u => exact not_false
    | inr u => exact fun hu => ih u.2 hu.2

/-- The actual finite simple graph of the complete tree. -/
def completeTreeGraph (D h : ℕ) : SimpleGraph (TreeNode D h) where
  Adj u v := TreeChild D h u v ∨ TreeChild D h v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u hadj => hadj.elim (treeChild_irrefl D h u) (treeChild_irrefl D h u)⟩

/-- Number of vertices: `1 + D + ... + D^h`. -/
def treeSize (D : ℕ) : ℕ → ℕ
  | 0 => 1
  | h + 1 => 1 + D * treeSize D h

@[simp] theorem treeSize_zero (D : ℕ) : treeSize D 0 = 1 := rfl
@[simp] theorem treeSize_succ (D h : ℕ) : treeSize D (h + 1) = 1 + D * treeSize D h := rfl

theorem treeSize_pos (D h : ℕ) : 0 < treeSize D h := by
  cases h <;> simp [treeSize]

theorem branching_le_treeSize (D : ℕ) {h : ℕ} (hh : 1 ≤ h) : D ≤ treeSize D h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  have hp := treeSize_pos D k
  have hm := Nat.mul_le_mul_left D (show 1 ≤ treeSize D k by omega)
  change D ≤ 1 + D * treeSize D k
  simpa only [Nat.mul_one] using hm.trans (Nat.le_add_left _ 1)

@[simp] theorem card_treeNode (D h : ℕ) : Fintype.card (TreeNode D h) = treeSize D h := by
  induction h with
  | zero =>
    calc
      _ = Fintype.card Unit := Fintype.card_congr (Equiv.refl _ )
      _ = 1 := Fintype.card_unit
  | succ h ih =>
    calc
      _ = Fintype.card (Unit ⊕ (Fin D × TreeNode D h)) := Fintype.card_congr (Equiv.refl _)
      _ = 1 + D * treeSize D h := by rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, ih]

@[simp] theorem card_treeLeaf (D h : ℕ) : Fintype.card (TreeLeaf D h) = D ^ h := by
  induction h with
  | zero =>
    calc
      _ = Fintype.card Unit := Fintype.card_congr (Equiv.refl _)
      _ = D ^ 0 := by rw [Fintype.card_unit, pow_zero]
  | succ h ih =>
    calc
      _ = Fintype.card (Fin D × TreeLeaf D h) := Fintype.card_congr (Equiv.refl _)
      _ = D ^ (h + 1) := by rw [Fintype.card_prod, Fintype.card_fin, ih, pow_succ']

/-- The explicit path-extraction constant. Its value at zero is unused. -/
def treePathConstant (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => D
  | h + 2 => treePathConstant D (h + 1) + (treeSize D (h + 2) + 1) * (h + 1) + D

@[simp] theorem treePathConstant_one (D : ℕ) : treePathConstant D 1 = D := rfl

theorem treePathConstant_succ (D : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    treePathConstant D (h + 1) = treePathConstant D h + (treeSize D (h + 1) + 1) * h + D := by
  cases h with
  | zero => omega
  | succ h => rfl

/-- An explicitly labelled, noninduced embedding of a complete rooted tree. -/
@[ext]
structure TreeEmbedding (G : SimpleGraph V) (D h : ℕ) where
  vertex : TreeNode D h → V
  injective : Function.Injective vertex
  map_child : ∀ {u v}, TreeChild D h u v → G.Adj (vertex u) (vertex v)

namespace TreeEmbedding

variable {G : SimpleGraph V} {D h : ℕ}

instance : CoeFun (TreeEmbedding G D h) (fun _ => TreeNode D h → V) := ⟨TreeEmbedding.vertex⟩

def root (T : TreeEmbedding G D h) : V := T (treeRoot D h)

def LeavesIn (T : TreeEmbedding G D h) (W : Finset V) : Prop :=
  ∀ l : TreeLeaf D h, T (treeLeafNode D h l) ∈ W

def Avoids (T : TreeEmbedding G D h) (Z : Finset V) : Prop := ∀ u, T u ∉ Z

noncomputable def support (T : TreeEmbedding G D h) : Finset V := by
  classical
  exact univ.image T.vertex

@[simp] theorem mem_support (T : TreeEmbedding G D h) (v : V) :
    v ∈ T.support ↔ ∃ u, T u = v := by
  classical
  simp [support]

@[simp] theorem card_support (T : TreeEmbedding G D h) : T.support.card = treeSize D h := by
  classical
  simp [support, card_image_of_injective _ T.injective]

@[simp] theorem root_mem_support (T : TreeEmbedding G D h) : T.root ∈ T.support :=
  (T.mem_support _).mpr ⟨treeRoot D h, rfl⟩

theorem avoids_iff_disjoint (T : TreeEmbedding G D h) (Z : Finset V) :
    T.Avoids Z ↔ Disjoint T.support Z := by
  classical
  simp only [Avoids, Finset.disjoint_left, mem_support]
  aesop

@[simp] theorem avoids_empty (T : TreeEmbedding G D h) : T.Avoids ∅ := by
  simp [Avoids]

@[simp] theorem avoids_union [DecidableEq V] (T : TreeEmbedding G D h) (Z B : Finset V) :
    T.Avoids (Z ∪ B) ↔ T.Avoids Z ∧ T.Avoids B := by
  simp only [Avoids, mem_union, not_or, forall_and]

/-- Connection to Mathlib's ordinary (not induced) graph containment. -/
def toCopy (T : TreeEmbedding G D h) : SimpleGraph.Copy (completeTreeGraph D h) G where
  toHom := ⟨T.vertex, fun {_a _b} huv => huv.elim T.map_child (fun hc => (T.map_child hc).symm)⟩
  injective' := T.injective

/-- A depth-zero tree. -/
def single (z : V) : TreeEmbedding G D 0 where
  vertex := fun _ => z
  injective := fun a b _ => by cases a; cases b; rfl
  map_child := False.elim

@[simp] theorem single_root (z : V) : (single (G := G) (D := D) z).root = z := rfl

/-- Join pairwise vertex-disjoint subtrees to a new root. -/
def join (z : V) (T : Fin D → TreeEmbedding G D h)
    (ha : ∀ i, G.Adj z (T i).root)
    (hz : ∀ i u, T i u ≠ z)
    (hd : ∀ i j, i ≠ j → ∀ u v, T i u ≠ T j v) : TreeEmbedding G D (h + 1) where
  vertex := fun x => match x with
    | Sum.inl _ => z
    | Sum.inr (i, u) => T i u
  injective := by
    intro x y he
    cases x with
    | inl x =>
      cases y with
      | inl y => cases x; cases y; rfl
      | inr y => exact (hz y.1 y.2 he.symm).elim
    | inr x =>
      cases y with
      | inl y => exact (hz x.1 x.2 he).elim
      | inr y =>
        obtain ⟨i, u⟩ := x
        obtain ⟨j, v⟩ := y
        have hij : i = j := by by_contra hn; exact hd i j hn u v he
        subst j
        exact congrArg Sum.inr (Prod.ext rfl ((T i).injective he))
  map_child := by
    intro x y hxy
    cases x with
    | inl x =>
      cases y with
      | inl y => exact hxy.elim
      | inr y =>
        obtain ⟨i, v⟩ := y
        change v = treeRoot D h at hxy
        subst v
        exact ha i
    | inr x =>
      cases y with
      | inl y => exact hxy.elim
      | inr y =>
        obtain ⟨i, u⟩ := x
        obtain ⟨j, v⟩ := y
        obtain ⟨rfl, huv⟩ := hxy
        exact (T i).map_child huv

@[simp] theorem join_root (z : V) (T : Fin D → TreeEmbedding G D h)
    (ha : ∀ i, G.Adj z (T i).root) (hz : ∀ i u, T i u ≠ z)
    (hd : ∀ i j, i ≠ j → ∀ u v, T i u ≠ T j v) :
    (join z T ha hz hd).root = z := rfl

theorem join_leavesIn (z : V) (T : Fin D → TreeEmbedding G D h)
    (ha : ∀ i, G.Adj z (T i).root) (hz : ∀ i u, T i u ≠ z)
    (hd : ∀ i j, i ≠ j → ∀ u v, T i u ≠ T j v)
    {W : Finset V} (hl : ∀ i, (T i).LeavesIn W) :
    (join z T ha hz hd).LeavesIn W := by
  rintro ⟨i, l⟩
  exact hl i l

theorem join_avoids (z : V) (T : Fin D → TreeEmbedding G D h)
    (ha : ∀ i, G.Adj z (T i).root) (hz : ∀ i u, T i u ≠ z)
    (hd : ∀ i j, i ≠ j → ∀ u v, T i u ≠ T j v)
    {Z : Finset V} (hzZ : z ∉ Z) (htZ : ∀ i, (T i).Avoids Z) :
    (join z T ha hz hd).Avoids Z := by
  intro u
  cases u with
  | inl u => exact hzZ
  | inr u => exact htZ u.1 u.2

end TreeEmbedding

/-- Select labelled distinct elements from a finite set. -/
theorem exists_fin_embedding_into {α : Type*} (S : Finset α) {D : ℕ} (h : D ≤ S.card) :
    ∃ q : Fin D ↪ α, ∀ i, q i ∈ S := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin D) ≤ Fintype.card S by simpa using h)
  exact ⟨f.trans ⟨Subtype.val, Subtype.val_injective⟩, fun i => (f i).property⟩


/-- Greedy packing with a fixed budget. Every chosen subtree avoids all other
chosen roots, including those whose subtrees have not yet been selected. -/
theorem pack_tree_branches {G : SimpleGraph V} [DecidableEq V] {D h : ℕ}
    (hsize : D ≤ treeSize D h) (z : V) (q : Fin D ↪ V) (hqz : ∀ i, q i ≠ z)
    (W Z : Finset V)
    (available : ∀ (i : Fin D) (B : Finset V),
      B.card ≤ treeSize D (h + 1) + 1 → q i ∉ B →
      ∃ T : TreeEmbedding G D h, T.root = q i ∧ T.LeavesIn W ∧ T.Avoids (Z ∪ B)) :
    ∃ T : Fin D → TreeEmbedding G D h,
      (∀ i, (T i).root = q i) ∧ (∀ i, (T i).LeavesIn W) ∧
      (∀ i, (T i).Avoids Z) ∧ (∀ i u, T i u ≠ z) ∧
      (∀ i j, i ≠ j → ∀ u v, T i u ≠ T j v) := by
  classical
  have aux : ∀ (n : ℕ) (hn : n ≤ D), ∃ T : Fin n → TreeEmbedding G D h,
      (∀ i, (T i).root = q (Fin.castLE hn i)) ∧
      (∀ i, (T i).LeavesIn W) ∧ (∀ i, (T i).Avoids Z) ∧
      (∀ i u, T i u ≠ z) ∧
      (∀ (i : Fin n) (j : Fin D), j.val ≠ i.val → q j ∉ (T i).support) ∧
      (∀ i j, i ≠ j → ∀ u v, T i u ≠ T j v) := by
    intro n
    induction n with
    | zero =>
      intro hn
      refine ⟨Fin.elim0, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i <;> exact Fin.elim0 i
    | succ n ih =>
      intro hn
      obtain ⟨T, hroot, hleaf, hZ, hz, hother, hdis⟩ := ih (by omega)
      let i : Fin D := ⟨n, by omega⟩
      let R : Finset V := univ.image q
      let used : Finset V := univ.biUnion (fun j : Fin n => (T j).support)
      let B : Finset V := insert z ((R.erase (q i)) ∪ used)
      have hused : used.card ≤ n * treeSize D h := by
        simpa only [card_univ, Fintype.card_fin] using
          card_biUnion_le_card_mul (univ : Finset (Fin n)) (fun j => (T j).support)
            (treeSize D h) (fun j _ => le_of_eq (T j).card_support)
      have hR : R.card = D := by
        simp [R, card_image_of_injective _ q.injective]
      have hB : B.card ≤ treeSize D (h + 1) + 1 := by
        calc
          B.card ≤ (R.erase (q i) ∪ used).card + 1 := card_insert_le _ _
          _ ≤ (R.erase (q i)).card + used.card + 1 := Nat.add_le_add_right (card_union_le _ _) _
          _ ≤ D + n * treeSize D h + 1 := by
            gcongr
            · exact (card_le_card (erase_subset _ _)).trans (le_of_eq hR)
          _ ≤ treeSize D (h + 1) + 1 := by
            rw [treeSize_succ]
            have hm := Nat.mul_le_mul_right (treeSize D h) hn
            nlinarith
      have hiused : q i ∉ used := by
        intro hiu
        obtain ⟨j, _, hj⟩ := mem_biUnion.mp hiu
        exact hother j i (by dsimp [i]; omega) hj
      have hiB : q i ∉ B := by
        simp [B, hqz i, hiused]
      obtain ⟨A, hAr, hAl, hA⟩ := available i B hB hiB
      obtain ⟨hAZ, hAB⟩ := (TreeEmbedding.avoids_union A Z B).mp hA
      have hAz : ∀ u, A u ≠ z := by
        intro u he
        exact hAB u (he ▸ mem_insert_self _ _)
      have hAother : ∀ j : Fin D, j.val ≠ n → q j ∉ A.support := by
        intro j hj hm
        obtain ⟨u, hu⟩ := (A.mem_support _).mp hm
        apply hAB u
        rw [hu]
        apply mem_insert_of_mem
        apply mem_union_left
        apply mem_erase.mpr
        refine ⟨?_, mem_image.mpr ⟨j, mem_univ _, rfl⟩⟩
        intro he
        have hv := congrArg Fin.val (q.injective he)
        exact hj hv
      have hAcross : ∀ (j : Fin n) u v, A u ≠ T j v := by
        intro j u v he
        apply hAB u
        rw [he]
        exact mem_insert_of_mem (mem_union_right _
          (mem_biUnion.mpr ⟨j, mem_univ _, ((T j).mem_support _).mpr ⟨v, rfl⟩⟩))
      refine ⟨Fin.snoc T A, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        cases j using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last]
          exact hAr.trans (congrArg q (Fin.ext rfl))
        | cast j =>
          rw [Fin.snoc_castSucc]
          exact (hroot j).trans (congrArg q (Fin.ext rfl))
      · intro j
        cases j using Fin.lastCases with
        | last => simpa only [Fin.snoc_last] using hAl
        | cast j => simpa only [Fin.snoc_castSucc] using hleaf j
      · intro j
        cases j using Fin.lastCases with
        | last => simpa only [Fin.snoc_last] using hAZ
        | cast j => simpa only [Fin.snoc_castSucc] using hZ j
      · intro j u
        cases j using Fin.lastCases with
        | last => simpa only [Fin.snoc_last] using hAz u
        | cast j => simpa only [Fin.snoc_castSucc] using hz j u
      · intro j k hk
        cases j using Fin.lastCases with
        | last => simpa only [Fin.snoc_last] using hAother k hk
        | cast j => simpa only [Fin.snoc_castSucc] using hother j k hk
      · intro j k hjk u v
        cases j using Fin.lastCases with
        | last =>
          cases k using Fin.lastCases with
          | last => exact (hjk rfl).elim
          | cast k => simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hAcross k u v
        | cast j =>
          cases k using Fin.lastCases with
          | last =>
            simpa only [Fin.snoc_last, Fin.snoc_castSucc] using (hAcross j v u).symm
          | cast k =>
            simpa only [Fin.snoc_castSucc] using hdis j k (fun he => hjk (congrArg Fin.castSucc he)) u v
  obtain ⟨T, hr, hl, hZ, hz, _, hd⟩ := aux D le_rfl
  exact ⟨T, hr, hl, hZ, hz, hd⟩


/-- A finite sum is controlled by its large summands and the cutoff for the
remaining summands. Useful in both extraction inductions. -/
theorem sum_le_card_large_mul_add {α : Type*} (S : Finset α) (f : α → ℕ) (b B : ℕ)
    (hB : ∀ i ∈ S, f i ≤ B) :
    ∑ i ∈ S, f i ≤ (S.filter (fun i => b < f i)).card * B + S.card * b := by
  classical
  rw [← sum_filter_add_sum_filter_not S (fun i => b < f i) f]
  apply Nat.add_le_add
  · simpa only [Nat.nsmul_eq_mul] using sum_le_card_nsmul (S.filter (fun i => b < f i)) f B
      (fun i hi => hB i (mem_filter.mp hi).1)
  · calc
      _ ≤ (S.filter (fun i => ¬ b < f i)).card * b := by
        simpa only [Nat.nsmul_eq_mul] using
          sum_le_card_nsmul (S.filter (fun i => ¬ b < f i)) f b
            (fun i hi => Nat.le_of_not_gt (mem_filter.mp hi).2)
      _ ≤ S.card * b := Nat.mul_le_mul_right _ (card_filter_le _ _)

section PathExtraction

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Positive-depth version with successor indexing. All vertices of the
extracted tree avoid `Z`, so the result works directly in a vertex-deleted host. -/
theorem exists_tree_of_many_paths_succ {D Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ)
    (h : ℕ) (z : V) (W Z : Finset V)
    (hmany : treePathConstant D (h + 1) * Δ ^ h < (paths G (h + 1) z W Z).card) :
    ∃ T : TreeEmbedding G D (h + 1), T.root = z ∧ T.LeavesIn W ∧ T.Avoids Z := by
  classical
  induction h generalizing z W Z with
  | zero =>
    change D * Δ ^ 0 < (paths G 1 z W Z).card at hmany
    have hzZ : z ∉ Z := by
      obtain ⟨p, hp⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hmany)
      obtain ⟨hs, _, hpZ⟩ := (mem_paths G).mp hp
      rw [← hs]
      exact hpZ 0
    let S := (G.neighborFinset z ∩ W) \ Z
    have hc : (paths G 1 z W Z).card ≤ S.card := by
      apply card_le_card_of_injOn Path.finish
      · intro p hp
        obtain ⟨hs, he, hz⟩ := (mem_paths G).mp hp
        change p.finish ∈ S
        simp only [S, mem_sdiff, mem_inter, SimpleGraph.mem_neighborFinset]
        refine ⟨⟨?_, he⟩, hz (Fin.last 1)⟩
        rw [← hs]
        simpa [Path.start, Path.finish] using p.adjacent 0
      · intro p hp q hq he
        have hps := ((mem_paths G).mp hp).1
        have hqs := ((mem_paths G).mp hq).1
        ext i
        fin_cases i
        · exact hps.trans hqs.symm
        · exact he
    have hD : D ≤ S.card := by
      simp only [pow_zero, Nat.mul_one] at hmany
      omega
    obtain ⟨q, hq⟩ := exists_fin_embedding_into S hD
    have hqa : ∀ i, G.Adj z (q i) := by
      intro i
      exact (G.mem_neighborFinset z (q i)).mp (mem_inter.mp (mem_sdiff.mp (hq i)).1).1
    have hqW : ∀ i, q i ∈ W := fun i => (mem_inter.mp (mem_sdiff.mp (hq i)).1).2
    have hqZ : ∀ i, q i ∉ Z := fun i => (mem_sdiff.mp (hq i)).2
    let T : Fin D → TreeEmbedding G D 0 := fun i => TreeEmbedding.single (q i)
    have hz : ∀ i u, T i u ≠ z := fun i _ => (hqa i).ne.symm
    have hd : ∀ i j, i ≠ j → ∀ u v, T i u ≠ T j v := by
      intro i j hij u v he
      exact hij (q.injective he)
    refine ⟨TreeEmbedding.join z T hqa hz hd, rfl,
      TreeEmbedding.join_leavesIn z T hqa hz hd (fun i _ => hqW i),
      TreeEmbedding.join_avoids z T hqa hz hd hzZ (fun i _ => hqZ i)⟩
  | succ h ih =>
    change treePathConstant D (h + 2) * Δ ^ (h + 1) < (paths G (h + 2) z W Z).card at hmany
    have hzZ : z ∉ Z := by
      obtain ⟨p, hp⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hmany)
      obtain ⟨hs, _, hpZ⟩ := (mem_paths G).mp hp
      rw [← hs]
      exact hpZ 0
    let A := treePathConstant D (h + 1) + (treeSize D (h + 2) + 1) * (h + 1)
    let f (b : V) := (paths G (h + 1) b W Z).card
    let R := (G.neighborFinset z).filter (fun b => A * Δ ^ h < f b)
    have hsum : (paths G (h + 2) z W Z).card ≤ ∑ b ∈ G.neighborFinset z, f b := by
      apply card_paths_succ_le_sum_tails G _ (fun b => paths G (h + 1) b W Z)
      · intro p hp
        exact ((mem_paths G).mp hp).1
      · intro p hp
        obtain ⟨_, he, hz⟩ := (mem_paths G).mp hp
        exact (mem_paths G).mpr ⟨rfl, he, p.tail_avoids hz⟩
    have hf : ∀ b, f b ≤ Δ ^ (h + 1) := by
      intro b
      apply card_pathFamily_le G hdeg _ b
      intro p hp
      exact ((mem_paths G).mp hp).1
    have hR : D ≤ R.card := by
      by_contra hn
      have hRD : R.card ≤ D := by omega
      have hb := sum_le_card_large_mul_add (G.neighborFinset z) f (A * Δ ^ h)
        (Δ ^ (h + 1)) (fun b _ => hf b)
      have hsmall : (G.neighborFinset z).card * (A * Δ ^ h) ≤ A * Δ ^ (h + 1) := by
        calc
          _ ≤ Δ * (A * Δ ^ h) := Nat.mul_le_mul_right _ (hdeg z)
          _ = A * Δ ^ (h + 1) := by rw [pow_succ]; ring
      have hbig := Nat.mul_le_mul_right (Δ ^ (h + 1)) hRD
      have hC : treePathConstant D (h + 2) = A + D := rfl
      rw [hC, Nat.add_mul] at hmany
      change _ ≤ R.card * Δ ^ (h + 1) + _ at hb
      omega
    obtain ⟨q, hq⟩ := exists_fin_embedding_into R hR
    have hqa : ∀ i, G.Adj z (q i) := fun i =>
      (G.mem_neighborFinset z (q i)).mp (mem_filter.mp (hq i)).1
    have hqz : ∀ i, q i ≠ z := fun i => (hqa i).ne.symm
    have havail : ∀ (i : Fin D) (B : Finset V),
        B.card ≤ treeSize D ((h + 1) + 1) + 1 → q i ∉ B →
        ∃ T : TreeEmbedding G D (h + 1),
          T.root = q i ∧ T.LeavesIn W ∧ T.Avoids (Z ∪ B) := by
      intro i B hB hiB
      have hrich := (mem_filter.mp (hq i)).2
      have hdel := card_paths_le_delete_add G hdeg (r := h + 1) (q i) W Z B hiB
      have hbudget : B.card * (h + 1) * Δ ^ h ≤
          (treeSize D (h + 2) + 1) * (h + 1) * Δ ^ h := by gcongr
      have hclean : treePathConstant D (h + 1) * Δ ^ h <
          (paths G (h + 1) (q i) W (Z ∪ B)).card := by
        change (treePathConstant D (h + 1) +
          (treeSize D (h + 2) + 1) * (h + 1)) * Δ ^ h <
          (paths G (h + 1) (q i) W Z).card at hrich
        rw [Nat.add_mul] at hrich
        change (paths G (h + 1) (q i) W Z).card ≤
          (paths G (h + 1) (q i) W (Z ∪ B)).card + B.card * (h + 1) * Δ ^ h at hdel
        omega
      exact ih (q i) W (Z ∪ B) hclean
    obtain ⟨T, hr, hl, hZ, hz, hd⟩ := pack_tree_branches
      (branching_le_treeSize D (by omega : 1 ≤ h + 1)) z q hqz W Z havail
    have ha : ∀ i, G.Adj z (T i).root := fun i => (hr i).symm ▸ hqa i
    exact ⟨TreeEmbedding.join z T ha hz hd, rfl,
      TreeEmbedding.join_leavesIn z T ha hz hd hl,
      TreeEmbedding.join_avoids z T ha hz hd hzZ hZ⟩

/-- **Many paths force a complete tree**, with the explicit constant of §2.2.
This is slightly stronger than the stated lemma: no lower bounds on `D` or `Δ`
are needed. The tree's root is `z`, all its leaves lie in `W`, and all its
vertices avoid `Z`. -/
theorem exists_tree_of_many_paths {D Δ h : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ)
    (hh : 1 ≤ h) (z : V) (W Z : Finset V)
    (hmany : treePathConstant D h * Δ ^ (h - 1) < (paths G h z W Z).card) :
    ∃ T : TreeEmbedding G D h, T.root = z ∧ T.LeavesIn W ∧ T.Avoids Z := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  exact exists_tree_of_many_paths_succ G hdeg r z W Z (by simpa using hmany)

end PathExtraction

namespace TreeEmbedding

variable {G : SimpleGraph V} {D h : ℕ}

/-- The subtree below a specified child of the root. -/
def branch (T : TreeEmbedding G D (h + 1)) (i : Fin D) : TreeEmbedding G D h where
  vertex u := T (Sum.inr (i, u))
  injective := by
    intro u v he
    exact congrArg Prod.snd (Sum.inr.inj (T.injective he))
  map_child := fun huv => T.map_child ⟨rfl, huv⟩

@[simp] theorem branch_apply (T : TreeEmbedding G D (h + 1)) (i : Fin D)
    (u : TreeNode D h) : T.branch i u = T (Sum.inr (i, u)) := rfl

theorem root_adj_branch_root (T : TreeEmbedding G D (h + 1)) (i : Fin D) :
    G.Adj T.root (T.branch i).root := T.map_child rfl

theorem branch_support_subset (T : TreeEmbedding G D (h + 1)) (i : Fin D) :
    (T.branch i).support ⊆ T.support := by
  intro v hv
  obtain ⟨u, hu⟩ := ((T.branch i).mem_support _).mp hv
  exact (T.mem_support _).mpr ⟨Sum.inr (i, u), hu⟩

theorem root_not_mem_branch_support (T : TreeEmbedding G D (h + 1)) (i : Fin D) :
    T.root ∉ (T.branch i).support := by
  rintro hm
  obtain ⟨u, hu⟩ := ((T.branch i).mem_support _).mp hm
  have hh := T.injective hu
  change Sum.inr (i, u) = Sum.inl () at hh
  cases hh

theorem branch_support_disjoint (T : TreeEmbedding G D (h + 1))
    {i j : Fin D} (hij : i ≠ j) : Disjoint (T.branch i).support (T.branch j).support := by
  classical
  apply disjoint_left.mpr
  intro v hi hj
  obtain ⟨u, hu⟩ := ((T.branch i).mem_support _).mp hi
  obtain ⟨w, hw⟩ := ((T.branch j).mem_support _).mp hj
  exact hij (congrArg Prod.fst (Sum.inr.inj (T.injective (hu.trans hw.symm))))

/-- Labelled leaves whose images lie in `W`. -/
noncomputable def selectedLeaves (T : TreeEmbedding G D h) (W : Finset V) :
    Finset (TreeLeaf D h) := by
  classical
  exact univ.filter (fun l => T (treeLeafNode D h l) ∈ W)

@[simp] theorem mem_selectedLeaves (T : TreeEmbedding G D h) (W : Finset V)
    (l : TreeLeaf D h) : l ∈ T.selectedLeaves W ↔ T (treeLeafNode D h l) ∈ W := by
  classical
  simp [selectedLeaves]

theorem card_selectedLeaves_le (T : TreeEmbedding G D h) (W : Finset V) :
    (T.selectedLeaves W).card ≤ D ^ h := by
  classical
  unfold selectedLeaves
  exact (card_filter_le _ _).trans (le_of_eq (by simp))

/-- The selected leaf count is the sum of the corresponding child counts. -/
theorem card_selectedLeaves_succ (T : TreeEmbedding G D (h + 1)) (W : Finset V) :
    (T.selectedLeaves W).card = ∑ i : Fin D, ((T.branch i).selectedLeaves W).card := by
  classical
  let e : ↥(T.selectedLeaves W) ≃ Σ i : Fin D, ↥((T.branch i).selectedLeaves W) := {
    toFun := fun l => ⟨l.val.1, ⟨l.val.2, by
      exact ((T.branch l.val.1).mem_selectedLeaves W l.val.2).mpr
        ((T.mem_selectedLeaves W l.val).mp l.property)⟩⟩
    invFun := fun l => ⟨(l.1, l.2.val), by
      exact (T.mem_selectedLeaves W (l.1, l.2.val)).mpr
        (((T.branch l.1).mem_selectedLeaves W l.2.val).mp l.2.property)⟩
    left_inv := by rintro ⟨⟨i, l⟩, hl⟩; rfl
    right_inv := by rintro ⟨i, ⟨l, hl⟩⟩; rfl }
  simpa only [Fintype.card_coe, Fintype.card_sigma] using Fintype.card_congr e

/-- **Dense leaves contain a complete subtree** (§2.3). The subtree has the
same root, every one of its leaves is selected, and every one of its vertices
belongs to the original fixed tree. The formulation also handles depth zero. -/
theorem exists_subtree_of_dense_leaves (T : TreeEmbedding G D h) (m : ℕ) (W : Finset V)
    (hdense : h * (m - 1) * D ^ (h - 1) < (T.selectedLeaves W).card) :
    ∃ S : TreeEmbedding G m h,
      S.root = T.root ∧ S.LeavesIn W ∧ S.support ⊆ T.support := by
  classical
  induction h with
  | zero =>
    obtain ⟨l, hl⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hdense)
    have hW : T.root ∈ W := by
      cases l
      exact (mem_selectedLeaves T W ()).mp hl
    refine ⟨single T.root, rfl, (fun _ => hW), ?_⟩
    intro v hv
    obtain ⟨u, hu⟩ := (mem_support _ _).mp hv
    rw [← hu]
    exact T.root_mem_support
  | succ h ih =>
    let f (i : Fin D) := ((T.branch i).selectedLeaves W).card
    let b := h * (m - 1) * D ^ (h - 1)
    let R : Finset (Fin D) := univ.filter (fun i => b < f i)
    have hR : m ≤ R.card := by
      by_contra hn
      have hm : R.card ≤ m - 1 := by omega
      have hs := sum_le_card_large_mul_add (univ : Finset (Fin D)) f b (D ^ h)
        (fun i _ => (T.branch i).card_selectedLeaves_le W)
      have hm' := Nat.mul_le_mul_right (D ^ h) hm
      have he : (m - 1) * D ^ h + D * b = (h + 1) * (m - 1) * D ^ h := by
        dsimp only [b]
        cases h with
        | zero => simp
        | succ h => simp only [Nat.add_sub_cancel, pow_succ]; ring
      change ∑ i : Fin D, f i ≤ R.card * D ^ h + (univ : Finset (Fin D)).card * b at hs
      rw [card_univ, Fintype.card_fin] at hs
      rw [card_selectedLeaves_succ] at hdense
      change (h + 1) * (m - 1) * D ^ h < ∑ i : Fin D, f i at hdense
      omega
    obtain ⟨q, hq⟩ := exists_fin_embedding_into R hR
    have hex : ∀ i : Fin m, ∃ S : TreeEmbedding G m h,
        S.root = (T.branch (q i)).root ∧ S.LeavesIn W ∧
        S.support ⊆ (T.branch (q i)).support := by
      intro i
      exact ih (T.branch (q i)) (mem_filter.mp (hq i)).2
    choose S hr hl hs using hex
    have ha : ∀ i, G.Adj T.root (S i).root := by
      intro i
      rw [hr i]
      exact T.root_adj_branch_root (q i)
    have hz : ∀ i u, S i u ≠ T.root := by
      intro i u he
      apply T.root_not_mem_branch_support (q i)
      rw [← he]
      exact hs i (((S i).mem_support _).mpr ⟨u, rfl⟩)
    have hd : ∀ i j, i ≠ j → ∀ u v, S i u ≠ S j v := by
      intro i j hij u v he
      apply disjoint_left.mp (T.branch_support_disjoint (fun hh => hij (q.injective hh)))
      · exact hs i (((S i).mem_support _).mpr ⟨u, rfl⟩)
      · rw [he]
        exact hs j (((S j).mem_support _).mpr ⟨v, rfl⟩)
    refine ⟨join T.root S ha hz hd, rfl, join_leavesIn T.root S ha hz hd hl, ?_⟩
    intro v hv
    obtain ⟨u, hu⟩ := (mem_support _ _).mp hv
    rw [← hu]
    cases u with
    | inl u => exact T.root_mem_support
    | inr u =>
      exact T.branch_support_subset (q u.1)
        (hs u.1 (((S u.1).mem_support _).mpr ⟨u.2, rfl⟩))

end TreeEmbedding

namespace FiniteRelation

variable {α β : Type*} (Q : α → β → Prop) [DecidableRel Q]

/-- Double-count a finite relation, without any disjointness requirement on
its two vertex sets. -/
theorem sum_card_rows_eq_sum_card_columns (A : Finset α) (Y : Finset β) :
    ∑ x ∈ A, (Y.filter (Q x)).card = ∑ y ∈ Y, (A.filter (fun x => Q x y)).card := by
  simp_rw [card_filter]
  exact sum_comm

/-- Discarding the summands below a nonnegative cutoff loses at most the
cutoff times the total number of summands. -/
theorem sum_le_large_sum_add (S : Finset α) (f : α → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ∑ i ∈ S, f i ≤ ∑ i ∈ S.filter (fun i => b ≤ f i), f i + (S.card : ℝ) * b := by
  classical
  rw [← sum_filter_add_sum_filter_not S (fun i => b ≤ f i) f]
  apply add_le_add le_rfl
  calc
    _ ≤ ((S.filter (fun i => ¬ b ≤ f i)).card : ℝ) * b := by
      simpa only [nsmul_eq_mul] using
        sum_le_card_nsmul (S.filter (fun i => ¬ b ≤ f i)) f b
          (fun i hi => le_of_lt (lt_of_not_ge (mem_filter.mp hi).2))
    _ ≤ (S.card : ℝ) * b := mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le S _) hb

/-- There are popular columns, and some row still meets a positive proportion
of the original column set among those popular columns. -/
theorem exists_popular_endpoints (A : Finset α) (Y : Finset β) (hA : A.Nonempty)
    {c : ℝ} (hc : 0 ≤ c)
    (hrows : ∀ x ∈ A, c * (Y.card : ℝ) ≤ (Y.filter (Q x)).card) :
    ∃ B : Finset β, B ⊆ Y ∧
      (∀ y ∈ B, c * (A.card : ℝ) / 2 ≤ (A.filter (fun x => Q x y)).card) ∧
      ∃ x ∈ A, c * (Y.card : ℝ) / 2 ≤ (B.filter (Q x)).card := by
  classical
  let f (y : β) : ℝ := (A.filter (fun x => Q x y)).card
  let B := Y.filter (fun y => c * (A.card : ℝ) / 2 ≤ f y)
  have htotal : (A.card : ℝ) * (c * Y.card) ≤ ∑ y ∈ Y, f y := by
    have hs := sum_le_sum hrows
    have he : (∑ x ∈ A, ((Y.filter (Q x)).card : ℝ)) = ∑ y ∈ Y, f y := by
      dsimp only [f]
      exact_mod_cast sum_card_rows_eq_sum_card_columns Q A Y
    simpa only [sum_const, nsmul_eq_mul, he] using hs
  have hsplit := sum_le_large_sum_add Y f (show 0 ≤ c * (A.card : ℝ) / 2 by positivity)
  have he : (∑ x ∈ A, ((B.filter (Q x)).card : ℝ)) = ∑ y ∈ B, f y := by
    dsimp only [f]
    exact_mod_cast sum_card_rows_eq_sum_card_columns Q A B
  have havg : ∑ _x ∈ A, (c * (Y.card : ℝ) / 2) ≤
      ∑ x ∈ A, ((B.filter (Q x)).card : ℝ) := by
    rw [he, sum_const, nsmul_eq_mul]
    change ∑ y ∈ Y, f y ≤ ∑ y ∈ B, f y + _ at hsplit
    nlinarith
  obtain ⟨x, hx, hrow⟩ := exists_le_of_sum_le hA havg
  exact ⟨B, filter_subset _ _, fun y hy => (mem_filter.mp hy).2, x, hx, hrow⟩

/-- Averaging popular columns yields many rows meeting at least a quarter
of the prescribed density. -/
theorem many_rows_of_popular_columns (A : Finset α) (Y : Finset β)
    (hY : 0 < Y.card) {c : ℝ} (hc : 0 ≤ c)
    (hcols : ∀ y ∈ Y, c * (A.card : ℝ) / 2 ≤ (A.filter (fun x => Q x y)).card) :
    c * (A.card : ℝ) / 4 ≤
      (A.filter (fun x => c * (Y.card : ℝ) / 4 ≤ (Y.filter (Q x)).card)).card := by
  classical
  let f (x : α) : ℝ := (Y.filter (Q x)).card
  let B := A.filter (fun x => c * (Y.card : ℝ) / 4 ≤ f x)
  have htotal : (Y.card : ℝ) * (c * A.card / 2) ≤ ∑ x ∈ A, f x := by
    have hs := sum_le_sum hcols
    have he : (∑ x ∈ A, f x) = ∑ y ∈ Y, ((A.filter (fun x => Q x y)).card : ℝ) := by
      dsimp only [f]
      exact_mod_cast sum_card_rows_eq_sum_card_columns Q A Y
    simpa only [sum_const, nsmul_eq_mul, ← he] using hs
  have hsplit := sum_le_large_sum_add A f (show 0 ≤ c * (Y.card : ℝ) / 4 by positivity)
  have hb : ∑ x ∈ B, f x ≤ (B.card : ℝ) * Y.card := by
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul B f (Y.card : ℝ)
      (fun x _ => by dsimp only [f]; exact_mod_cast card_filter_le Y (Q x))
  have hY' : (0 : ℝ) < Y.card := by exact_mod_cast hY
  change c * (A.card : ℝ) / 4 ≤ (B.card : ℝ)
  change ∑ x ∈ A, f x ≤ ∑ x ∈ B, f x + _ at hsplit
  nlinarith

end FiniteRelation

section RelationTree

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : V → V → Prop) [DecidableRel Q]

/-- The first half of relation extraction: find one fixed complete tree all
of whose leaves have many partners in `A`. The path-budget hypothesis is a
simple numerical inequality; no internally disjoint paths are needed. -/
theorem exists_popular_tree {D Δ j h M : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ)
    (hh : 1 ≤ h) (hhj : h ≤ j) (A Y Z : Finset V) (hA : A.Nonempty)
    (hAZ : Disjoint A Z) {c : ℝ} (hc : 0 ≤ c)
    (hrows : ∀ x ∈ A, c * (Y.card : ℝ) ≤ (Y.filter (Q x)).card)
    (hpaths : ∀ x ∈ A, ∀ y ∈ Y, Q x y → M ≤ (paths G j x {y} ∅).card)
    (hbudget : (((Z.card * j + treePathConstant D h) * Δ ^ (j - 1) : ℕ) : ℝ) <
      c * (M : ℝ) * (Y.card : ℝ) / 2) :
    ∃ T : TreeEmbedding G D h, T.LeavesIn Y ∧ T.Avoids Z ∧
      ∀ l : TreeLeaf D h, c * (A.card : ℝ) / 2 ≤
        (A.filter (fun x => Q x (T (treeLeafNode D h l)))).card := by
  classical
  obtain ⟨B, hBY, hpop, x, hx, hrow⟩ :=
    FiniteRelation.exists_popular_endpoints Q A Y hA hc hrows
  have hxZ : x ∉ Z := fun hz => disjoint_left.mp hAZ hx hz
  have hcount : (M : ℝ) * (B.filter (Q x)).card ≤ (paths G j x B ∅).card := by
    exact_mod_cast (mul_card_endpoints_le_card_paths G j M x (B.filter (Q x)) ∅
      (fun y hy => hpaths x hx y (hBY (mem_filter.mp hy).1) (mem_filter.mp hy).2)).trans
        (card_le_card (paths_mono_endpoints G (filter_subset _ _)))
  have hdel := card_paths_le_delete_add G hdeg (r := j) x B ∅ Z hxZ
  simp only [empty_union] at hdel
  have hdel' : ((paths G j x B ∅).card : ℝ) ≤
      (paths G j x B Z).card + ((Z.card * j * Δ ^ (j - 1) : ℕ) : ℝ) := by
    exact_mod_cast hdel
  have hmany : treePathConstant D h * Δ ^ (j - 1) < (paths G j x B Z).card := by
    have hmrow := mul_le_mul_of_nonneg_left hrow (show (0 : ℝ) ≤ M by positivity)
    have hb := hbudget
    push_cast at hb hdel'
    apply (Nat.cast_lt (α := ℝ)).mp
    push_cast
    nlinarith
  have hexp : Δ ^ (j - h) * (treePathConstant D h * Δ ^ (h - 1)) =
      treePathConstant D h * Δ ^ (j - 1) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (Δ ^ (j - h)), Nat.mul_assoc, ← pow_add]
    congr 2
    omega
  have hrich : Δ ^ (j - h) * (treePathConstant D h * Δ ^ (h - 1)) <
      (paths G j x B Z).card := by simpa only [hexp] using hmany
  obtain ⟨P, _, _, hP⟩ := exists_rich_suffix G hdeg hhj x B Z hrich
  obtain ⟨T, _, hTB, hTZ⟩ := exists_tree_of_many_paths G hdeg hh P.finish B Z hP
  exact ⟨T, fun l => hBY (hTB l), hTZ, fun l => hpop _ (hTB l)⟩

end RelationTree

/-- The vertex set of a labelled ordinary graph copy. -/
noncomputable def copySupport {F : SimpleGraph U} {G : SimpleGraph V} [Fintype U]
    (f : SimpleGraph.Copy F G) : Finset V := by
  classical
  exact univ.image f

@[simp] theorem mem_copySupport {F : SimpleGraph U} {G : SimpleGraph V} [Fintype U]
    (f : SimpleGraph.Copy F G) (v : V) : v ∈ copySupport f ↔ ∃ u, f u = v := by
  classical
  simp [copySupport]

@[simp] theorem card_copySupport {F : SimpleGraph U} {G : SimpleGraph V} [Fintype U]
    (f : SimpleGraph.Copy F G) : (copySupport f).card = Fintype.card U := by
  classical
  unfold copySupport
  rw [card_image_of_injective _ (show Function.Injective f from f.injective), card_univ]

/-- Pigeonhole inside one **fixed** finite tree. A prescribed pattern is
supplied as an ordinary copy in the complete `m`-ary tree, with its designated
leaves mapped to depth `h`. There are only `N(D,h)^|U|` possible labelled maps,
independently of the host graph's order or maximum degree. -/
theorem shared_copy_of_popular_tree {G : SimpleGraph V} [Fintype U]
    (F : SimpleGraph U) {D m h : ℕ} (T : TreeEmbedding G D h)
    (model : SimpleGraph.Copy F (completeTreeGraph m h)) (R : Finset U)
    (hmodel : ∀ r ∈ R, ∃ l : TreeLeaf m h, model r = treeLeafNode m h l)
    (Q : V → V → Prop) [DecidableRel Q] (A Y : Finset V)
    (hA : A.Nonempty) {c : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hTY : T.LeavesIn Y)
    (hpop : ∀ l : TreeLeaf D h, c * (A.card : ℝ) / 2 ≤
      (A.filter (fun x => Q x (T (treeLeafNode D h l)))).card)
    (hthreshold : ((h * (m - 1) * D ^ (h - 1) : ℕ) : ℝ) < c * (D ^ h : ℕ) / 4) :
    ∃ (f : SimpleGraph.Copy F G) (A' : Finset V),
      A' ⊆ A ∧ c * (A.card : ℝ) / (4 * (treeSize D h ^ Fintype.card U : ℕ)) ≤ A'.card ∧
      copySupport f ⊆ T.support ∧ (∀ r ∈ R, f r ∈ Y) ∧
      ∀ x ∈ A', ∀ r ∈ R, Q x (f r) := by
  classical
  let L : Finset (TreeLeaf D h) := univ
  let B := A.filter (fun x => c * (D ^ h : ℕ) / 4 ≤
    ((T.selectedLeaves (Y.filter (Q x))).card : ℝ))
  have hrows : ∀ x, (T.selectedLeaves (Y.filter (Q x))).card =
      (L.filter (fun l => Q x (T (treeLeafNode D h l)))).card := by
    intro x
    congr 1
    ext l
    simp [L, hTY l]
  have hB : c * (A.card : ℝ) / 4 ≤ (B.card : ℝ) := by
    have hh := FiniteRelation.many_rows_of_popular_columns
      (fun x l => Q x (T (treeLeafNode D h l))) A L
      (by simpa [L] using pow_pos hD h) hc.le (fun l _ => hpop l)
    simpa only [L, card_univ, card_treeLeaf, ← hrows] using hh
  have hex : ∀ x : B, ∃ f : SimpleGraph.Copy F G,
      copySupport f ⊆ T.support ∧ (∀ r ∈ R, f r ∈ Y) ∧ ∀ r ∈ R, Q x.val (f r) := by
    intro x
    have hsel := (mem_filter.mp x.property).2
    have hdense : h * (m - 1) * D ^ (h - 1) <
        (T.selectedLeaves (Y.filter (Q x.val))).card := by
      exact_mod_cast hthreshold.trans_le hsel
    obtain ⟨S, _, hSl, hSs⟩ := T.exists_subtree_of_dense_leaves m (Y.filter (Q x.val)) hdense
    let f := S.toCopy.comp model
    have hfl : ∀ r ∈ R, f r ∈ Y.filter (Q x.val) := by
      intro r hr
      obtain ⟨l, hl⟩ := hmodel r hr
      change S (model r) ∈ _
      rw [hl]
      exact hSl l
    refine ⟨f, ?_, (fun r hr => (mem_filter.mp (hfl r hr)).1),
      (fun r hr => (mem_filter.mp (hfl r hr)).2)⟩
    intro v hv
    obtain ⟨u, hu⟩ := (mem_copySupport f v).mp hv
    apply hSs
    exact (S.mem_support v).mpr ⟨model u, hu⟩
  choose C hCs hCY hCQ using hex
  let P := treeSize D h ^ Fintype.card U
  have hP : (0 : ℝ) < P := by
    exact_mod_cast pow_pos (treeSize_pos D h) (Fintype.card U)
  let enc (x : B) : U → ↥T.support := fun u =>
    ⟨C x u, hCs x ((mem_copySupport (C x) _).mpr ⟨u, rfl⟩)⟩
  have hcard : Fintype.card (U → ↥T.support) = P := by simp [P]
  have htarget : (univ : Finset (U → ↥T.support)).Nonempty := by
    exact ⟨fun _ => ⟨T.root, T.root_mem_support⟩, mem_univ _⟩
  have havg : (univ : Finset (U → ↥T.support)).card •
      (c * (A.card : ℝ) / (4 * P)) ≤ ((univ : Finset B).card : ℝ) := by
    rw [nsmul_eq_mul, card_univ, card_univ, hcard, Fintype.card_coe]
    calc
      (P : ℝ) * (c * A.card / (4 * P)) = c * A.card / 4 := by field_simp
      _ ≤ _ := hB
  obtain ⟨f, _, hf⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (f := enc) (fun _ _ => mem_univ _) htarget havg
  let S : Finset B := univ.filter (fun x => enc x = f)
  have hSpos : 0 < S.card := by
    have hApos : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
    have hh : (0 : ℝ) < c * A.card / (4 * P) := by positivity
    exact_mod_cast hh.trans_le hf
  obtain ⟨x₀, hx₀⟩ := card_pos.mp hSpos
  let A' := S.image (fun x : B => x.val)
  have hA' : A'.card = S.card := card_image_of_injective _ Subtype.val_injective
  refine ⟨C x₀, A', ?_, ?_, hCs x₀, hCY x₀, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp y.property).1
  · rw [hA']
    exact hf
  · intro x hx r hr
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    have he : enc y = enc x₀ := (mem_filter.mp hy).2.trans (mem_filter.mp hx₀).2.symm
    have he' : C y r = C x₀ r := congrArg Subtype.val (congrFun he r)
    rw [← he']
    exact hCQ y r hr


/-- Quantified relation extraction with transparent numerical budgets.
The input pattern may be any fixed levelled tree for which `model` is supplied.
All restrictions of `X` happen before choosing vertices from the resulting set. -/
theorem extract_relation_pattern [Fintype V] [DecidableEq V] [Fintype U]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph U)
    {D m j h Δ M : ℕ} (model : SimpleGraph.Copy F (completeTreeGraph m h))
    (R : Finset U) (hmodel : ∀ r ∈ R, ∃ l : TreeLeaf m h, model r = treeLeafNode m h l)
    (Q : V → V → Prop) [DecidableRel Q] (X Y Z : Finset V)
    (hdeg : ∀ v, G.degree v ≤ Δ) (hh : 1 ≤ h) (hhj : h ≤ j) (hD : 0 < D)
    {c : ℝ} (hc : 0 < c) (hX : 1 ≤ X.card) (hXZ : 2 * Z.card ≤ X.card)
    (hsize : 16 * (treeSize D h ^ Fintype.card U : ℕ) * (Fintype.card U : ℝ) ≤ c * X.card)
    (hthreshold : ((h * (m - 1) * D ^ (h - 1) : ℕ) : ℝ) < c * (D ^ h : ℕ) / 4)
    (hrows : ∀ x ∈ X, c * (Y.card : ℝ) ≤ (Y.filter (Q x)).card)
    (hpaths : ∀ x ∈ X, ∀ y ∈ Y, Q x y → M ≤ (paths G j x {y} ∅).card)
    (hbudget : (((Z.card * j + treePathConstant D h) * Δ ^ (j - 1) : ℕ) : ℝ) <
      c * (M : ℝ) * (Y.card : ℝ) / 2) :
    ∃ (f : SimpleGraph.Copy F G) (X' : Finset V),
      Disjoint (copySupport f) Z ∧ (∀ r ∈ R, f r ∈ Y) ∧
      X' ⊆ X \ (Z ∪ copySupport f) ∧
      c / (16 * (treeSize D h ^ Fintype.card U : ℕ)) * (X.card : ℝ) ≤ X'.card ∧
      ∀ x ∈ X', ∀ r ∈ R, Q x (f r) := by
  classical
  let A := X \ Z
  have hcard : X.card ≤ A.card + Z.card := card_le_card_sdiff_add_card
  have hA : A.Nonempty := card_pos.mp (by omega)
  have hAX : A ⊆ X := sdiff_subset
  have hAZ : Disjoint A Z := disjoint_left.mpr (fun _ ha hz => (mem_sdiff.mp ha).2 hz)
  have hhalf : (X.card : ℝ) ≤ 2 * A.card := by exact_mod_cast (show X.card ≤ 2 * A.card by omega)
  obtain ⟨T, hTY, hTZ, hpop⟩ := exists_popular_tree G Q hdeg hh hhj A Y Z hA hAZ hc.le
    (fun x hx => hrows x (hAX hx)) (fun x hx => hpaths x (hAX hx)) hbudget
  obtain ⟨f, B, hBA, hB, hfT, hfY, hBQ⟩ := shared_copy_of_popular_tree F T model R hmodel Q A Y
    hA hc hD hTY hpop hthreshold
  let X' := B \ copySupport f
  have hfZ : Disjoint (copySupport f) Z := by
    apply disjoint_left.mpr
    intro v hv hz
    obtain ⟨u, hu⟩ := (T.mem_support v).mp (hfT hv)
    exact hTZ u (hu ▸ hz)
  have hsub : X' ⊆ X \ (Z ∪ copySupport f) := by
    intro x hx
    obtain ⟨hxB, hxf⟩ := mem_sdiff.mp hx
    obtain ⟨hxX, hxZ⟩ := mem_sdiff.mp (hBA hxB)
    exact mem_sdiff.mpr ⟨hxX, fun he => (mem_union.mp he).elim hxZ hxf⟩
  have hdel : (B.card : ℝ) ≤ X'.card + (Fintype.card U : ℝ) := by
    have hb := card_le_card_sdiff_add_card (s := B) (t := copySupport f)
    rw [card_copySupport] at hb
    exact_mod_cast hb
  let P := (treeSize D h ^ Fintype.card U : ℕ)
  have hP : (0 : ℝ) < P := by exact_mod_cast pow_pos (treeSize_pos D h) (Fintype.card U)
  have hlarge : c / (16 * P) * (X.card : ℝ) ≤ X'.card := by
    have hB' : c * (A.card : ℝ) ≤ (4 * P) * B.card := by
      have hh := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * P)).mp hB
      nlinarith
    have hhalf' := mul_le_mul_of_nonneg_left hhalf hc.le
    have hdel' := mul_le_mul_of_nonneg_left hdel (show (0 : ℝ) ≤ 8 * P by positivity)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 16 * P)]
    change 16 * (P : ℝ) * (Fintype.card U : ℝ) ≤ c * X.card at hsize
    nlinarith
  exact ⟨f, X', hfZ, hfY, hsub, hlarge, fun x hx => hBQ x (mem_sdiff.mp hx).1⟩


/-- The branching parameter `D_T` in §2.4. -/
noncomputable def extractionBranching (m h : ℕ) (c : ℝ) : ℕ :=
  max 2 (max m (⌊4 * (h : ℝ) * ((m - 1 : ℕ) : ℝ) / c⌋₊ + 1))

/-- The path multiplicity threshold `M_E(T)` in §2.4. -/
noncomputable def extractionPathThreshold (j K z₀ D h : ℕ) (c₀ c₁ : ℝ) : ℕ :=
  1 + ⌈8 * (K : ℝ) ^ (j - 1) * ((z₀ * j + treePathConstant D h + 1 : ℕ) : ℝ) /
    (c₀ * c₁)⌉₊

/-- The retained proportion `ε_E(T)` in §2.4. -/
noncomputable def extractionProportion (D h v : ℕ) (c : ℝ) : ℝ :=
  c / (16 * ((treeSize D h ^ v : ℕ) : ℝ))

/-- The order threshold `B_E(T)` in §2.4. -/
noncomputable def extractionOrderThreshold (z₀ D h v : ℕ) (c : ℝ) : ℕ :=
  ⌈max (1 : ℝ) (max (2 * (z₀ : ℝ))
    (16 * ((treeSize D h ^ v : ℕ) : ℝ) * (v : ℝ) / c))⌉₊

theorem two_le_extractionBranching (m h : ℕ) (c : ℝ) : 2 ≤ extractionBranching m h c :=
  le_max_left _ _

theorem branching_le_extractionBranching (m h : ℕ) (c : ℝ) : m ≤ extractionBranching m h c :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem extractionProportion_pos (D h v : ℕ) {c : ℝ} (hc : 0 < c) :
    0 < extractionProportion D h v c := by
  unfold extractionProportion
  have hp : (0 : ℝ) < (treeSize D h ^ v : ℕ) := by exact_mod_cast pow_pos (treeSize_pos D h) v
  positivity

/-- The strict floor-plus-one choice really exceeds the dense-leaf cutoff. -/
theorem extractionBranching_leaf_threshold (m : ℕ) {h : ℕ} (hh : 1 ≤ h)
    {c : ℝ} (hc : 0 < c) :
    ((h * (m - 1) * extractionBranching m h c ^ (h - 1) : ℕ) : ℝ) <
      c * (extractionBranching m h c ^ h : ℕ) / 4 := by
  let D := extractionBranching m h c
  have hD : (0 : ℝ) < D := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (two_le_extractionBranching m h c)
  have hn : ⌊4 * (h : ℝ) * ((m - 1 : ℕ) : ℝ) / c⌋₊ + 1 ≤ D :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hratio : 4 * (h : ℝ) * ((m - 1 : ℕ) : ℝ) / c < (D : ℝ) := by
    have he := Nat.lt_floor_add_one (4 * (h : ℝ) * ((m - 1 : ℕ) : ℝ) / c)
    have hn' : (⌊4 * (h : ℝ) * ((m - 1 : ℕ) : ℝ) / c⌋₊ : ℝ) + 1 ≤ D := by
      exact_mod_cast hn
    exact he.trans_le hn'
  have hbase := (div_lt_iff₀ hc).mp hratio
  have hmul := mul_lt_mul_of_pos_right hbase (pow_pos hD (h - 1))
  have hp : (D : ℝ) ^ h = (D : ℝ) ^ (h - 1) * D := by
    rw [← pow_succ]
    congr 1
    omega
  change ((h * (m - 1) * D ^ (h - 1) : ℕ) : ℝ) < c * (D ^ h : ℕ) / 4
  push_cast
  rw [hp]
  nlinarith

/-- The order threshold pays both for the old forbidden set and for the
vertices of the retained pattern. -/
theorem extractionOrderThreshold_bounds {z₀ D h v n z : ℕ} {c : ℝ}
    (hc : 0 < c) (hn : extractionOrderThreshold z₀ D h v c ≤ n) (hz : z ≤ z₀) :
    1 ≤ n ∧ 2 * z ≤ n ∧ 16 * ((treeSize D h ^ v : ℕ) : ℝ) * (v : ℝ) ≤ c * n := by
  unfold extractionOrderThreshold at hn
  have hb : max (1 : ℝ) (max (2 * (z₀ : ℝ))
      (16 * ((treeSize D h ^ v : ℕ) : ℝ) * (v : ℝ) / c)) ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h1 : (1 : ℝ) ≤ n := (le_max_left _ _).trans hb
  have h2 : 2 * (z₀ : ℝ) ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hv : 16 * ((treeSize D h ^ v : ℕ) : ℝ) * (v : ℝ) / c ≤ n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  refine ⟨by exact_mod_cast h1, ?_, ?_⟩
  · have hz' : (z : ℝ) ≤ z₀ := by exact_mod_cast hz
    exact_mod_cast (show 2 * (z : ℝ) ≤ n by linarith)
  · have hh := (div_le_iff₀ hc).mp hv
    simpa only [mul_comm] using hh

/-- The explicit multiplicity threshold pays for deletion and subsequent
suffix localization, using only the upper degree scale `K*d`. -/
theorem extractionPathThreshold_budget {j K z₀ D h d M y z : ℕ}
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hd : 1 ≤ d)
    (hM : extractionPathThreshold j K z₀ D h c₀ c₁ ≤ M)
    (hy : c₀ * (d : ℝ) ^ (j - 1) ≤ y) (hz : z ≤ z₀) :
    (((z * j + treePathConstant D h) * (K * d) ^ (j - 1) : ℕ) : ℝ) <
      c₁ * (M : ℝ) * (y : ℝ) / 2 := by
  let p : ℝ := (K : ℝ) ^ (j - 1)
  let q : ℝ := (d : ℝ) ^ (j - 1)
  let a : ℝ := ((z₀ * j + treePathConstant D h : ℕ) : ℝ)
  have hp : 0 ≤ p := by positivity
  have hq : 0 < q := by
    apply pow_pos
    exact_mod_cast (show 0 < d by omega)
  have ha : 0 ≤ a := by positivity
  have hratio : 8 * p * (a + 1) / (c₀ * c₁) < (M : ℝ) := by
    have hc := Nat.le_ceil (8 * p * (a + 1) / (c₀ * c₁))
    have hM' : 1 + ⌈8 * p * (a + 1) / (c₀ * c₁)⌉₊ ≤ M := by
      simpa only [extractionPathThreshold, p, a, Nat.cast_add, Nat.cast_one] using hM
    have hM'' : (1 : ℝ) + ⌈8 * p * (a + 1) / (c₀ * c₁)⌉₊ ≤ M := by exact_mod_cast hM'
    linarith
  have hmult := (div_lt_iff₀ (mul_pos hc₀ hc₁)).mp hratio
  have hcoeff : a * p < c₁ * (M : ℝ) * c₀ / 2 := by
    nlinarith [mul_nonneg ha hp]
  have hYmul := mul_le_mul_of_nonneg_left hy (show 0 ≤ c₁ * (M : ℝ) / 2 by positivity)
  have hZ : (z * j + treePathConstant D h) * (K * d) ^ (j - 1) ≤
      (z₀ * j + treePathConstant D h) * (K * d) ^ (j - 1) := by gcongr
  calc
    _ ≤ (((z₀ * j + treePathConstant D h) * (K * d) ^ (j - 1) : ℕ) : ℝ) := by exact_mod_cast hZ
    _ = a * p * q := by dsimp [a, p, q]; push_cast; rw [mul_pow]; ring
    _ < (c₁ * (M : ℝ) * c₀ / 2) * q := mul_lt_mul_of_pos_right hcoeff hq
    _ ≤ c₁ * (M : ℝ) * (y : ℝ) / 2 := by dsimp [q]; nlinarith

/-- **The quantified extraction lemma of §2.4**, with exactly its displayed
constants, for any fixed pattern supplied with a level-preserving complete-tree
model. In particular, no disjointness of `X` and `Y`, and no internal-disjointness
of the witnessing paths, is assumed. -/
theorem extract_relation_pattern_explicit [Fintype V] [DecidableEq V] [Fintype U]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph U)
    {m j K z₀ h d M : ℕ} (model : SimpleGraph.Copy F (completeTreeGraph m h))
    (R : Finset U) (hmodel : ∀ r ∈ R, ∃ l : TreeLeaf m h, model r = treeLeafNode m h l)
    (Q : V → V → Prop) [DecidableRel Q] (X Y Z : Finset V)
    (hh : 1 ≤ h) (hhj : h ≤ j) (hd : 1 ≤ d)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hdeg : ∀ v, G.degree v ≤ K * d)
    (hM : extractionPathThreshold j K z₀ (extractionBranching m h c₁) h c₀ c₁ ≤ M)
    (hX : extractionOrderThreshold z₀ (extractionBranching m h c₁) h (Fintype.card U) c₁ ≤ X.card)
    (hY : c₀ * (d : ℝ) ^ (j - 1) ≤ Y.card) (hZ : Z.card ≤ z₀)
    (hrows : ∀ x ∈ X, c₁ * (Y.card : ℝ) ≤ (Y.filter (Q x)).card)
    (hpaths : ∀ x ∈ X, ∀ y ∈ Y, Q x y → M ≤ (paths G j x {y} ∅).card) :
    ∃ (f : SimpleGraph.Copy F G) (X' : Finset V),
      Disjoint (copySupport f) Z ∧ (∀ r ∈ R, f r ∈ Y) ∧
      X' ⊆ X \ (Z ∪ copySupport f) ∧
      extractionProportion (extractionBranching m h c₁) h (Fintype.card U) c₁ *
        (X.card : ℝ) ≤ X'.card ∧
      ∀ x ∈ X', ∀ r ∈ R, Q x (f r) := by
  obtain ⟨hX1, hXZ, hsize⟩ := extractionOrderThreshold_bounds hc₁ hX hZ
  exact extract_relation_pattern G F model R hmodel Q X Y Z hdeg hh hhj
    (lt_of_lt_of_le (by decide : 0 < 2) (two_le_extractionBranching m h c₁)) hc₁ hX1 hXZ hsize
    (extractionBranching_leaf_threshold m hh hc₁) hrows hpaths
    (extractionPathThreshold_budget hc₀ hc₁ hd hM hY hZ)


/-- The recursive vertex budget agrees with the geometric sum in the specification. -/
theorem treeSize_eq_sum (D h : ℕ) : treeSize D h = ∑ i ∈ range (h + 1), D ^ i := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [treeSize_succ, ih, sum_range_succ' (fun i => D ^ i) (h + 1)]
    simp_rw [pow_succ']
    rw [← mul_sum]
    simp [Nat.add_comm]

namespace TreeEmbedding

/-- The canonical complete tree, embedded in itself. -/
def canonical (D h : ℕ) : TreeEmbedding (completeTreeGraph D h) D h where
  vertex := id
  injective := Function.injective_id
  map_child := Or.inl

@[simp] theorem canonical_apply (D h : ℕ) (u : TreeNode D h) : canonical D h u = u := rfl
@[simp] theorem canonical_root (D h : ℕ) : (canonical D h).root = treeRoot D h := rfl

/-- Compose an embedded tree with an ordinary injective graph homomorphism. -/
def map {G : SimpleGraph V} {H : SimpleGraph U} {D h : ℕ}
    (T : TreeEmbedding G D h) (f : SimpleGraph.Copy G H) : TreeEmbedding H D h where
  vertex u := f (T u)
  injective := f.injective.comp T.injective
  map_child := fun hu => f.toHom.map_adj (T.map_child hu)

@[simp] theorem map_root {G : SimpleGraph V} {H : SimpleGraph U} {D h : ℕ}
    (T : TreeEmbedding G D h) (f : SimpleGraph.Copy G H) : (T.map f).root = f T.root := rfl

end TreeEmbedding

/-- A model-level version of the leaf lemma: the extracted subtree really is
a copy *in the complete tree itself*, not merely in an ambient graph on the
same vertex set, and every selected leaf has depth exactly `h`. -/
theorem exists_complete_subtree_of_dense_leaves {D m h : ℕ} (L : Finset (TreeLeaf D h))
    (hdense : h * (m - 1) * D ^ (h - 1) < L.card) :
    ∃ S : TreeEmbedding (completeTreeGraph D h) m h,
      S.root = treeRoot D h ∧
      ∀ l : TreeLeaf m h, ∃ k ∈ L, S (treeLeafNode m h l) = treeLeafNode D h k := by
  classical
  let W := L.image (treeLeafNode D h)
  have he : (TreeEmbedding.canonical D h).selectedLeaves W = L := by
    ext l
    simp only [TreeEmbedding.mem_selectedLeaves, TreeEmbedding.canonical_apply, W, mem_image]
    constructor
    · rintro ⟨k, hk, he⟩
      exact treeLeafNode_injective D h he ▸ hk
    · intro hl
      exact ⟨l, hl, rfl⟩
  obtain ⟨S, hr, hl, _⟩ := (TreeEmbedding.canonical D h).exists_subtree_of_dense_leaves m W
    (by simpa only [he] using hdense)
  refine ⟨S, hr, ?_⟩
  intro l
  obtain ⟨k, hk, he⟩ := mem_image.mp (hl l)
  exact ⟨k, hk, he.symm⟩

end Erdos571Proof
