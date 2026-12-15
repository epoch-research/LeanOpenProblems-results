import Submission.BasicLemmas

/-!
# Greedy Odd-Walk Decomposition of a Finite Graph
-/

open SimpleGraph

namespace Erdos74

universe u
variable {U : Type u}

/-- Prefix union of a sequence of `Finset`s, defined so that `prefixUnion f (j + 1)` is
definitionally `f 0 ∪ prefixUnion (fun i => f (i + 1)) j`. -/
def prefixUnion {α : Type*} [DecidableEq α] (f : ℕ → Finset α) : ℕ → Finset α
  | 0 => ∅
  | j + 1 => f 0 ∪ prefixUnion (fun i => f (i + 1)) j

@[simp]
lemma prefixUnion_zero {α : Type*} [DecidableEq α] (f : ℕ → Finset α) :
    prefixUnion f 0 = ∅ := rfl

lemma prefixUnion_succ_shift {α : Type*} [DecidableEq α] (f : ℕ → Finset α) (j : ℕ) :
    prefixUnion f (j + 1) = f 0 ∪ prefixUnion (fun i => f (i + 1)) j := rfl

lemma prefixUnion_succ {α : Type*} [DecidableEq α] (f : ℕ → Finset α) (j : ℕ) :
    prefixUnion f (j + 1) = prefixUnion f j ∪ f j := by
  induction j generalizing f with
  | zero => simp [prefixUnion]
  | succ j ih =>
    rw [prefixUnion_succ_shift, ih (fun i => f (i + 1)), prefixUnion_succ_shift, Finset.union_assoc]

lemma mem_prefixUnion_of_lt {α : Type*} [DecidableEq α] (f : ℕ → Finset α) {i j : ℕ}
    (hij : i < j) {x : α} (hx : x ∈ f i) : x ∈ prefixUnion f j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [prefixUnion_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
    · exact Finset.mem_union_left _ (ih hlt)
    · exact Finset.mem_union_right _ hx

lemma prefixUnion_mono {α : Type*} [DecidableEq α] (f : ℕ → Finset α) {i j : ℕ} (hij : i ≤ j) :
    prefixUnion f i ⊆ prefixUnion f j := by
  induction hij with
  | refl => exact Finset.Subset.refl _
  | step _ ih =>
    rw [prefixUnion_succ]
    exact subset_trans ih Finset.subset_union_left

/-- A walk in `H'` whose edges are disjoint from `F` and whose vertices lie in `S` lifts to a walk
of the same length in `(onSet H' S).deleteEdges F`. -/
lemma lift_walk_onSet_deleteEdges {H' : SimpleGraph U} {S : Set U} {F : Set (Sym2 U)}
    {a b : U} (p : H'.Walk a b)
    (hV : ∀ x ∈ p.support, x ∈ S)
    (hE : ∀ e ∈ p.edges, e ∉ F) :
    ∃ p' : ((onSet H' S).deleteEdges F).Walk a b, p'.length = p.length := by
  induction p with
  | nil => exact ⟨Walk.nil, rfl⟩
  | @cons u v w hadj p_tail ih =>
    have hu : u ∈ S := hV u (by simp)
    have hv : v ∈ S := hV v (by simp)
    have he : s(u, v) ∉ F := hE s(u, v) (by simp)
    have hadj' : ((onSet H' S).deleteEdges F).Adj u v := by
      rw [deleteEdges_adj, onSet_adj]
      exact ⟨⟨hadj, hu, hv⟩, he⟩
    have hV' : ∀ x ∈ p_tail.support, x ∈ S := fun x hx => hV x (by simp [hx])
    have hE' : ∀ e ∈ p_tail.edges, e ∉ F := fun e he' => hE e (by simp [he'])
    rcases ih hV' hE' with ⟨p'_tail, hp'_len⟩
    exact ⟨Walk.cons hadj' p'_tail, by simp [hp'_len]⟩

/-- Non-dependent data of a greedy odd-walk decomposition of `H`. -/
structure GreedyDecomp [DecidableEq U] (H : SimpleGraph U) where
  r : ℕ
  V : ℕ → Finset U
  E : ℕ → Finset (Sym2 U)
  ℓ : ℕ → ℕ
  h_odd : ∀ i < r, Odd (ℓ i)
  h_pos : ∀ i < r, 1 ≤ ℓ i
  h_V_card : ∀ i < r, (V i).card ≤ 2 * ℓ i
  h_E_edges : ∀ i < r, ∀ e ∈ E i, e ∈ H.edgeSet
  h_E_sub_V : ∀ i < r, ∀ u v, s(u, v) ∈ E i → u ∈ V i ∧ v ∈ V i
  h_E_disj : ∀ i < r, Disjoint (E i) (prefixUnion E i)
  h_hit : ∀ i < r, ∀ F : Finset (Sym2 U),
    ((onSet H (V i : Set U)).deleteEdges (F : Set (Sym2 U))).Colorable 2 → (F ∩ E i).Nonempty
  h_girth : ∀ i < r, ∀ (u : U) (w : (H.deleteEdges (prefixUnion E i : Set (Sym2 U))).Walk u u),
    Odd w.length → ℓ i ≤ w.length
  h_walk : ∀ i < r, ∃ (u : U) (w : (H.deleteEdges (prefixUnion E i : Set (Sym2 U))).Walk u u),
    Odd w.length ∧ w.length = ℓ i
  h_bip : (H.deleteEdges (prefixUnion E r : Set (Sym2 U))).Colorable 2

/-- Every finite graph `H` admits a greedy odd-walk decomposition. -/
lemma exists_greedyDecomp [Fintype U] [DecidableEq U] (H : SimpleGraph U) :
    Nonempty (GreedyDecomp H) := by
  classical
  suffices ∀ (n : ℕ) (H' : SimpleGraph U) [DecidableRel H'.Adj], H' ≤ H → H'.edgeFinset.card ≤ n →
      Nonempty (GreedyDecomp H') by
    exact this H.edgeFinset.card H le_rfl le_rfl
  intro n
  induction n with
  | zero =>
    intro H' _ _ hcard
    have hcol : H'.Colorable 2 := by
      rw [two_colorable_iff_forall_loop_even]
      intro u w
      cases w with
      | nil => simp
      | @cons u v _ hadj _ =>
        have he : s(u, v) ∈ H'.edgeFinset := mem_edgeFinset.mpr hadj
        have hpos : 0 < H'.edgeFinset.card := Finset.card_pos.mpr ⟨s(u, v), he⟩
        omega
    refine ⟨{
      r := 0
      V := fun _ => ∅
      E := fun _ => ∅
      ℓ := fun _ => 0
      h_odd := by intro i hi; omega
      h_pos := by intro i hi; omega
      h_V_card := by intro i hi; omega
      h_E_edges := by intro i hi; omega
      h_E_sub_V := by intro i hi; omega
      h_E_disj := by intro i hi; omega
      h_hit := by intro i hi; omega
      h_girth := by intro i hi; omega
      h_walk := by intro i hi; omega
      h_bip := by simpa [prefixUnion] using hcol
    }⟩
  | succ n ih =>
    intro H' _ hH' hcard
    by_cases hcol : H'.Colorable 2
    · refine ⟨{
        r := 0
        V := fun _ => ∅
        E := fun _ => ∅
        ℓ := fun _ => 0
        h_odd := by intro i hi; omega
        h_pos := by intro i hi; omega
        h_V_card := by intro i hi; omega
        h_E_edges := by intro i hi; omega
        h_E_sub_V := by intro i hi; omega
        h_E_disj := by intro i hi; omega
        h_hit := by intro i hi; omega
        h_girth := by intro i hi; omega
        h_walk := by intro i hi; omega
        h_bip := by simpa [prefixUnion] using hcol
      }⟩
    · rcases exists_min_odd_walk_of_not_colorable_two hcol with ⟨u₀, w₀, hodd₀, hmin₀⟩
      let V₀ : Finset U := w₀.support.toFinset
      let E₀ : Finset (Sym2 U) := w₀.edges.toFinset
      let ℓ₀ : ℕ := w₀.length
      have hpos₀ : 1 ≤ ℓ₀ := by
        rcases hodd₀ with ⟨k, hk⟩
        omega
      have hV₀_card : V₀.card ≤ 2 * ℓ₀ := by
        have h1 : V₀.card ≤ w₀.support.length := List.toFinset_card_le w₀.support
        have h2 : w₀.support.length = ℓ₀ + 1 := Walk.length_support w₀
        omega
      have hE₀_sub_V₀ : ∀ u v, s(u, v) ∈ E₀ → u ∈ V₀ ∧ v ∈ V₀ := by
        intro u v he
        have he' : s(u, v) ∈ w₀.edges := List.mem_toFinset.mp he
        exact ⟨List.mem_toFinset.mpr (Walk.fst_mem_support_of_mem_edges w₀ he'),
               List.mem_toFinset.mpr (Walk.snd_mem_support_of_mem_edges w₀ he')⟩
      have hE₀_sub_H' : ∀ e ∈ E₀, e ∈ H'.edgeSet := by
        intro e he
        exact Walk.edges_subset_edgeSet w₀ (List.mem_toFinset.mp he)
      have h_hit₀ : ∀ F : Finset (Sym2 U),
          ((onSet H' (V₀ : Set U)).deleteEdges (F : Set (Sym2 U))).Colorable 2 →
            (F ∩ E₀).Nonempty := by
        intro F hF_col
        by_contra h_empty
        rw [Finset.not_nonempty_iff_eq_empty] at h_empty
        have hV : ∀ x ∈ w₀.support, x ∈ (V₀ : Set U) :=
          fun x hx => List.mem_toFinset.mpr hx
        have hE : ∀ e ∈ w₀.edges, e ∉ (F : Set (Sym2 U)) := by
          intro e he heF
          have heE₀ : e ∈ E₀ := List.mem_toFinset.mpr he
          have : e ∈ F ∩ E₀ := Finset.mem_inter.mpr ⟨heF, heE₀⟩
          rw [h_empty] at this
          exact Finset.notMem_empty e this
        rcases lift_walk_onSet_deleteEdges w₀ hV hE with ⟨w', hw'_len⟩
        rw [two_colorable_iff_forall_loop_even] at hF_col
        have hev : Even w'.length := hF_col u₀ w'
        rw [hw'_len, ← Nat.not_odd_iff_even] at hev
        exact hev hodd₀
      let H'' := H'.deleteEdges (E₀ : Set (Sym2 U))
      have hcard'' : H''.edgeFinset.card ≤ n := by
        have hlt : H''.edgeFinset.card < H'.edgeFinset.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro e he
            rw [mem_edgeFinset] at he ⊢
            exact edgeSet_mono (deleteEdges_le (E₀ : Set (Sym2 U))) he
          · intro heq
            cases w₀ with
            | nil => simp [ℓ₀] at hpos₀
            | @cons _ v₀ _ hadj _ =>
              have he₀_E₀ : s(u₀, v₀) ∈ E₀ := by simp [E₀]
              have he₀_H' : s(u₀, v₀) ∈ H'.edgeFinset := mem_edgeFinset.mpr hadj
              have he₀_H'' : s(u₀, v₀) ∈ H''.edgeFinset := by rwa [heq]
              change s(u₀, v₀) ∈ (H'.deleteEdges (E₀ : Set (Sym2 U))).edgeFinset at he₀_H''
              rw [mem_edgeFinset, edgeSet_deleteEdges] at he₀_H''
              exact he₀_H''.2 he₀_E₀
        omega
      rcases ih H'' (le_trans (deleteEdges_le (E₀ : Set (Sym2 U))) hH') hcard'' with ⟨D'⟩
      let V : ℕ → Finset U := fun i => Nat.casesOn i V₀ D'.V
      let E : ℕ → Finset (Sym2 U) := fun i => Nat.casesOn i E₀ D'.E
      let ℓ : ℕ → ℕ := fun i => Nat.casesOn i ℓ₀ D'.ℓ
      have h_del_eq : ∀ j : ℕ,
          H'.deleteEdges (prefixUnion E (j + 1) : Set (Sym2 U)) =
            H''.deleteEdges (prefixUnion D'.E j : Set (Sym2 U)) := by
        intro j
        rw [prefixUnion_succ_shift]
        change H'.deleteEdges ↑(E₀ ∪ prefixUnion D'.E j) = _
        rw [Finset.coe_union, ← deleteEdges_deleteEdges]
      refine ⟨{
        r := D'.r + 1
        V := V
        E := E
        ℓ := ℓ
        h_odd := by
          intro i hi
          cases i with
          | zero => exact hodd₀
          | succ i => exact D'.h_odd i (by omega)
        h_pos := by
          intro i hi
          cases i with
          | zero => exact hpos₀
          | succ i => exact D'.h_pos i (by omega)
        h_V_card := by
          intro i hi
          cases i with
          | zero => exact hV₀_card
          | succ i => exact D'.h_V_card i (by omega)
        h_E_edges := by
          intro i hi e he
          cases i with
          | zero => exact hE₀_sub_H' e he
          | succ i =>
            have he'' : e ∈ H''.edgeSet := D'.h_E_edges i (by omega) e he
            exact edgeSet_mono (deleteEdges_le (E₀ : Set (Sym2 U))) he''
        h_E_sub_V := by
          intro i hi
          cases i with
          | zero => exact hE₀_sub_V₀
          | succ i => exact D'.h_E_sub_V i (by omega)
        h_E_disj := by
          intro i hi
          cases i with
          | zero => simp [prefixUnion]
          | succ i =>
            rw [prefixUnion_succ_shift]
            change Disjoint (D'.E i) (E₀ ∪ prefixUnion D'.E i)
            rw [Finset.disjoint_union_right]
            refine ⟨?_, D'.h_E_disj i (by omega)⟩
            rw [Finset.disjoint_left]
            intro e he_i he_0
            have he'' : e ∈ H''.edgeSet := D'.h_E_edges i (by omega) e he_i
            change e ∈ (H'.deleteEdges (E₀ : Set (Sym2 U))).edgeSet at he''
            rw [edgeSet_deleteEdges] at he''
            exact he''.2 he_0
        h_hit := by
          intro i hi F hF_col
          cases i with
          | zero => exact h_hit₀ F hF_col
          | succ i =>
            apply D'.h_hit i (by omega) F
            refine colorable_of_le ?_ hF_col
            intro u v huv
            rw [deleteEdges_adj] at huv ⊢
            exact ⟨onSet_mono_graph (deleteEdges_le (E₀ : Set (Sym2 U))) _ huv.1, huv.2⟩
        h_girth := by
          intro i hi u w hw_odd
          cases i with
          | zero =>
            let w' : H'.Walk u u := w.map (Hom.ofLE (deleteEdges_le _))
            have hw'_len : w'.length = w.length := Walk.length_map _ _
            have hw'_odd : Odd w'.length := by rwa [hw'_len]
            have hle := hmin₀ u w' hw'_odd
            change w₀.length ≤ w.length
            omega
          | succ i =>
            let w' : (H''.deleteEdges (prefixUnion D'.E i : Set (Sym2 U))).Walk u u :=
              w.map (Hom.ofLE (le_of_eq (h_del_eq i)))
            have hw'_len : w'.length = w.length := Walk.length_map _ _
            have hw'_odd : Odd w'.length := by rwa [hw'_len]
            have hle := D'.h_girth i (by omega) u w' hw'_odd
            change D'.ℓ i ≤ w.length
            omega
        h_walk := by
          intro i hi
          cases i with
          | zero =>
            have hle₀ : H' ≤ H'.deleteEdges (prefixUnion E 0 : Set (Sym2 U)) := by
              simp [prefixUnion]
            exact ⟨u₀, w₀.map (Hom.ofLE hle₀), by simpa using hodd₀, by simp [ℓ, ℓ₀]⟩
          | succ i =>
            rcases D'.h_walk i (by omega) with ⟨u, w, hw_odd, hw_len⟩
            exact ⟨u, w.map (Hom.ofLE (le_of_eq (h_del_eq i).symm)),
              by simpa using hw_odd, by simpa [ℓ] using hw_len⟩
        h_bip := by
          rw [h_del_eq D'.r]
          exact D'.h_bip
      }⟩

variable [DecidableEq U] {H : SimpleGraph U}

/-- Prefix vertex union `U_j = ⋃_{i < j} V_i` of a greedy decomposition. -/
def GreedyDecomp.U_set (D : GreedyDecomp H) (j : ℕ) : Finset U :=
  prefixUnion D.V j

/-- Prefix edge union `D_j = ⋃_{i < j} E_i` of a greedy decomposition. -/
def GreedyDecomp.D_set (D : GreedyDecomp H) (j : ℕ) : Finset (Sym2 U) :=
  prefixUnion D.E j

lemma GreedyDecomp.U_set_zero (D : GreedyDecomp H) : D.U_set 0 = ∅ := rfl

lemma GreedyDecomp.U_set_succ (D : GreedyDecomp H) (j : ℕ) :
    D.U_set (j + 1) = D.U_set j ∪ D.V j :=
  prefixUnion_succ D.V j

lemma GreedyDecomp.D_set_zero (D : GreedyDecomp H) : D.D_set 0 = ∅ := rfl

lemma GreedyDecomp.D_set_succ (D : GreedyDecomp H) (j : ℕ) :
    D.D_set (j + 1) = D.D_set j ∪ D.E j :=
  prefixUnion_succ D.E j

lemma GreedyDecomp.U_set_mono (D : GreedyDecomp H) {i j : ℕ} (hij : i ≤ j) :
    D.U_set i ⊆ D.U_set j :=
  prefixUnion_mono D.V hij

/-- The odd walk lengths `D.ℓ` in a greedy decomposition are nondecreasing. -/
lemma GreedyDecomp.ℓ_mono (D : GreedyDecomp H) {i j : ℕ} (hij : i ≤ j) (hj : j < D.r) :
    D.ℓ i ≤ D.ℓ j := by
  rcases D.h_walk j hj with ⟨u, w, hw_odd, hw_len⟩
  have hsub : (prefixUnion D.E i : Set (Sym2 U)) ⊆ (prefixUnion D.E j : Set (Sym2 U)) :=
    Finset.coe_subset.mpr (prefixUnion_mono D.E hij)
  have hle_graph : H.deleteEdges (prefixUnion D.E j : Set (Sym2 U)) ≤
      H.deleteEdges (prefixUnion D.E i : Set (Sym2 U)) :=
    deleteEdges_anti hsub
  let w' := w.map (Hom.ofLE hle_graph)
  have hw'_len : w'.length = D.ℓ j := by simp [w', hw_len]
  have hw'_odd : Odd w'.length := by rwa [Walk.length_map]
  have h_g := D.h_girth i (lt_of_le_of_lt hij hj) u w' hw'_odd
  omega

lemma GreedyDecomp.D_set_sub_U_set (D : GreedyDecomp H) {j : ℕ} (hj : j ≤ D.r) :
    ∀ u v, s(u, v) ∈ D.D_set j → u ∈ D.U_set j ∧ v ∈ D.U_set j := by
  induction j with
  | zero =>
    intro u v he
    exact False.elim (Finset.notMem_empty _ he)
  | succ j ih =>
    intro u v he
    rw [D.D_set_succ] at he
    rw [D.U_set_succ]
    rcases Finset.mem_union.mp he with he_j | he_last
    · rcases ih (by omega) u v he_j with ⟨hu, hv⟩
      exact ⟨Finset.mem_union_left _ hu, Finset.mem_union_left _ hv⟩
    · rcases D.h_E_sub_V j (by omega) u v he_last with ⟨hu, hv⟩
      exact ⟨Finset.mem_union_right _ hu, Finset.mem_union_right _ hv⟩

/-- Bound on `(D.U_set m).card` when the walk lengths `D.ℓ i` for `i < m` are at most `L`. -/
lemma GreedyDecomp.U_set_card_le (D : GreedyDecomp H) {m : ℕ} (hm : m ≤ D.r) (L : ℕ)
    (hL : ∀ i < m, D.ℓ i ≤ L) :
    (D.U_set m).card ≤ 2 * m * L := by
  induction m with
  | zero => simp [GreedyDecomp.U_set]
  | succ m ih =>
    rw [D.U_set_succ]
    have h1 : (D.U_set m ∪ D.V m).card ≤ (D.U_set m).card + (D.V m).card :=
      Finset.card_union_le _ _
    have h2 : (D.U_set m).card ≤ 2 * m * L :=
      ih (by omega) (fun i hi => hL i (by omega))
    have h3 : (D.V m).card ≤ 2 * D.ℓ m := D.h_V_card m (by omega)
    have h4 : D.ℓ m ≤ L := hL m (by omega)
    have h5 : (D.V m).card ≤ 2 * L := le_trans h3 (Nat.mul_le_mul_left 2 h4)
    calc (D.U_set m ∪ D.V m).card
      _ ≤ (D.U_set m).card + (D.V m).card := h1
      _ ≤ 2 * m * L + 2 * L := add_le_add h2 h5
      _ = 2 * (m + 1) * L := by ring

/-- Any edge set `F` whose deletion makes `onSet H (D.U_set m)` 2-colorable has size at least `m`. -/
lemma GreedyDecomp.card_le_of_deleteEdges_colorable_two (D : GreedyDecomp H) {m : ℕ} (hm : m ≤ D.r)
    (F : Finset (Sym2 U))
    (hF : ((onSet H (D.U_set m : Set U)).deleteEdges (F : Set (Sym2 U))).Colorable 2) :
    m ≤ F.card := by
  suffices h_inter : m ≤ (F ∩ D.D_set m).card by
    exact le_trans h_inter (Finset.card_le_card Finset.inter_subset_left)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [D.D_set_succ, Finset.inter_union_distrib_left]
    have h_disj : Disjoint (F ∩ D.D_set m) (F ∩ D.E m) := by
      refine Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right ?_)
      exact (D.h_E_disj m (by omega)).symm
    rw [Finset.card_union_of_disjoint h_disj]
    have hF_m : ((onSet H (D.U_set m : Set U)).deleteEdges (F : Set (Sym2 U))).Colorable 2 := by
      refine colorable_of_le ?_ hF
      intro u v huv
      rw [deleteEdges_adj] at huv ⊢
      refine ⟨onSet_mono H ?_ huv.1, huv.2⟩
      rw [D.U_set_succ, Finset.coe_union]
      exact Set.subset_union_left
    have hF_Vm : ((onSet H (D.V m : Set U)).deleteEdges (F : Set (Sym2 U))).Colorable 2 := by
      refine colorable_of_le ?_ hF
      intro u v huv
      rw [deleteEdges_adj] at huv ⊢
      refine ⟨onSet_mono H ?_ huv.1, huv.2⟩
      rw [D.U_set_succ, Finset.coe_union]
      exact Set.subset_union_right
    have hm_le : m ≤ (F ∩ D.D_set m).card := ih (by omega) hF_m
    have h_nonempty : (F ∩ D.E m).Nonempty := D.h_hit m (by omega) F hF_Vm
    have h_pos : 1 ≤ (F ∩ D.E m).card := Finset.card_pos.mpr h_nonempty
    omega

/-- Outside `D.U_set j`, the induced subgraph of `H` coincides with that of `H.deleteEdges (D.D_set j)`. -/
lemma GreedyDecomp.onSet_eq_onSet_deleteEdges_of_disjoint (D : GreedyDecomp H) {j : ℕ} (hj : j ≤ D.r)
    {W : Set U} (hW : ∀ x ∈ W, x ∉ (D.U_set j : Set U)) :
    onSet H W = onSet (H.deleteEdges (D.D_set j : Set (Sym2 U))) W := by
  ext u v
  simp only [onSet_adj, deleteEdges_adj, Finset.mem_coe]
  constructor
  · rintro ⟨hadj, hu, hv⟩
    refine ⟨⟨hadj, ?_⟩, hu, hv⟩
    intro he
    have hu' : u ∈ D.U_set j := (D.D_set_sub_U_set hj u v he).1
    exact hW u hu hu'
  · rintro ⟨⟨hadj, _⟩, hu, hv⟩
    exact ⟨hadj, hu, hv⟩

/-- Any vertex set disjoint from `D.U_set D.r` induces a 2-colorable subgraph of `H`. -/
lemma GreedyDecomp.outside_all_colorable_two (D : GreedyDecomp H) {W : Set U}
    (hW : ∀ x ∈ W, x ∉ (D.U_set D.r : Set U)) :
    (onSet H W).Colorable 2 := by
  rw [D.onSet_eq_onSet_deleteEdges_of_disjoint le_rfl hW]
  exact colorable_of_le (onSet_le _ _) D.h_bip

omit [DecidableEq U] in
/-- Deleting edges whose endpoints both lie in `U₀` does not change `ballSet` around `U₀`. -/
lemma ballSet_deleteEdges_eq {H' : SimpleGraph U} {U₀ : Set U} {D₀ : Set (Sym2 U)}
    (hD₀ : ∀ x y, s(x, y) ∈ D₀ → x ∈ U₀ ∧ y ∈ U₀) (R : ℕ) :
    ballSet (H'.deleteEdges D₀) U₀ R = ballSet H' U₀ R := by
  ext v
  simp only [ballSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, hu, p, hp⟩
    exact ⟨u, hu, p.map (Hom.ofLE (deleteEdges_le D₀)), by simpa using hp⟩
  · rintro ⟨u, hu, p, hp⟩
    suffices ∀ {v₀ u₀ : U} (p₀ : H'.Walk v₀ u₀), u₀ ∈ U₀ →
        ∃ u' ∈ U₀, ∃ p' : (H'.deleteEdges D₀).Walk v₀ u', p'.length ≤ p₀.length by
      rcases this p.reverse hu with ⟨u', hu', p', hp'⟩
      refine ⟨u', hu', p'.reverse, ?_⟩
      simpa using le_trans hp' (by simpa using hp)
    intro v₀ u₀ p₀
    induction p₀ with
    | nil =>
      intro hu₀
      exact ⟨_, hu₀, Walk.nil, le_rfl⟩
    | @cons a b c hadj p_tail ih =>
      intro hu₀
      by_cases ha : a ∈ U₀
      · exact ⟨a, ha, Walk.nil, Nat.zero_le _⟩
      · rcases ih hu₀ with ⟨u', hu', p'_tail, hp'_len⟩
        have he : s(a, b) ∉ D₀ := fun h_in => ha (hD₀ a b h_in).1
        have hadj' : (H'.deleteEdges D₀).Adj a b := deleteEdges_adj.mpr ⟨hadj, he⟩
        exact ⟨u', hu', Walk.cons hadj' p'_tail, by simp [hp'_len]⟩

/-- Ball Bipartiteness outside `D.U_set j`: if `2 * ((D.U_set j).card * (2 * R + 1)) + 3 ≤ D.ℓ j`,
then any subset `W` of `ballSet H (D.U_set j) R` disjoint from `D.U_set j` is 2-colorable in `H`. -/
lemma GreedyDecomp.ballSet_diff_U_set_colorable_two [Fintype U] (D : GreedyDecomp H)
    {j : ℕ} (hj : j < D.r) {R : ℕ} (hR : 2 * ((D.U_set j).card * (2 * R + 1)) + 3 ≤ D.ℓ j)
    {W : Set U} (hW_ball : W ⊆ ballSet H (D.U_set j : Set U) R)
    (hW_disj : ∀ x ∈ W, x ∉ (D.U_set j : Set U)) :
    (onSet H W).Colorable 2 := by
  rw [D.onSet_eq_onSet_deleteEdges_of_disjoint (le_of_lt hj) hW_disj]
  have hD₀ : ∀ x y, s(x, y) ∈ (D.D_set j : Set (Sym2 U)) →
      x ∈ (D.U_set j : Set U) ∧ y ∈ (D.U_set j : Set U) :=
    fun x y hxy => D.D_set_sub_U_set (le_of_lt hj) x y hxy
  have hball_eq : ballSet (H.deleteEdges (D.D_set j : Set (Sym2 U))) (D.U_set j : Set U) R =
      ballSet H (D.U_set j : Set U) R :=
    ballSet_deleteEdges_eq hD₀ R
  have h_col_ball :
      (onSet (H.deleteEdges (D.D_set j : Set (Sym2 U)))
        (ballSet (H.deleteEdges (D.D_set j : Set (Sym2 U))) (D.U_set j : Set U) R)).Colorable 2 := by
    apply ballSet_colorable_two
    intro u w hw_odd
    exact le_trans hR (D.h_girth j hj u w hw_odd)
  refine colorable_of_le (onSet_mono _ ?_) h_col_ball
  rwa [hball_eq]

end Erdos74
