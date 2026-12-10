import Submission.BipGrid
import Submission.BipHall
import Submission.BipParity

/-!
# Scheduling an even-fiber grid

At each vertex, pair its incident edges consecutively in the order of their opposite
endpoints. Color the edges so each pair has one red and one blue edge. Within each column,
match red edges to blue edges in the next pair, and within each row match blue edges to red
edges in the next pair. Only a wrap from the last pair can contribute a descent.
-/

namespace Erdos184.Bip

variable {I X Y : Type*}

/-- `edge ((x,i),b)` is slot `b` of the `i`-th pair at vertex `x`. -/
private structure Pairs [LT Y] (v : I → X) (w : I → Y) where
  n : X → ℕ
  edge : ((Σ x, Fin (n x)) × Fin 2) ≃ I
  vertex : ∀ t b, v (edge (t, b)) = t.1
  ordered : ∀ x (i j : Fin (n x)) (b c : Fin 2), i < j →
    w (edge (⟨x, i⟩, b)) < w (edge (⟨x, j⟩, c))

private theorem exists_pairs [Fintype I] [DecidableEq X] [LinearOrder Y]
    (v : I → X) (w : I → Y) (inj : ∀ i j, v i = v j → w i = w j → i = j)
    (ev : ∀ x, Even (Fintype.card {i : I // v i = x})) : Nonempty (Pairs v w) := by
  classical
  let F (x : X) := {i : I // v i = x}
  let (x : X) : LinearOrder (F x) := LinearOrder.lift' (fun i : F x => w i.1)
    (fun i j h => Subtype.ext (inj _ _ (i.2.trans j.2.symm) h))
  choose n hn using ev
  let iso (x : X) : Fin (n x * 2) ≃o F x :=
    Fintype.orderIsoFinOfCardEq (F x) (by simpa only [Nat.mul_two] using hn x)
  let E : ((Σ x, Fin (n x)) × Fin 2) ≃ I :=
    (Equiv.sigmaProdDistrib (fun x => Fin (n x)) (Fin 2)).trans
      ((Equiv.sigmaCongrRight fun x => finProdFinEquiv.trans (iso x).toEquiv).trans
        (Equiv.sigmaFiberEquiv v))
  refine ⟨⟨n, E, ?_, ?_⟩⟩
  · intro t b
    exact (iso t.1 (finProdFinEquiv (t.2, b))).2
  · intro x i j b c hij
    change iso x (finProdFinEquiv (i, b)) < iso x (finProdFinEquiv (j, c))
    apply (iso x).strictMono
    change b.val + 2 * i.val < c.val + 2 * j.val
    have h := b.isLt
    have h' : i.val < j.val := hij
    omega

private def Pairs.key [LT Y] {v : I → X} {w : I → Y} (P : Pairs v w) (i : I) :
    Σ x, Fin (P.n x) := (P.edge.symm i).1

private theorem Pairs.two [Fintype I] [DecidableEq X] [LT Y] {v : I → X} {w : I → Y}
    (P : Pairs v w) (t : Σ x, Fin (P.n x)) : (Finset.univ.filter (P.key · = t)).card = 2 := by
  classical
  let f : Fin 2 ↪ I := ⟨fun b => P.edge (t, b), fun _ _ h => congrArg Prod.snd (P.edge.injective h)⟩
  have he : Finset.univ.filter (P.key · = t) = Finset.univ.map f := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hi
      refine ⟨(P.edge.symm i).2, ?_⟩
      change P.edge (t, _) = i
      rw [← hi]
      exact P.edge.apply_symm_apply i
    · rintro ⟨b, rfl⟩
      exact congrArg Prod.fst (P.edge.symm_apply_apply (t, b))
  rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- A transversal, indexed by its pair labels. -/
private theorem transversal_equiv {K : Type*} [DecidableEq K] (key : I → K) (T : Finset I)
    (h : ∀ t, (T.filter (key · = t)).card = 1) :
    ∃ e : T ≃ K, ∀ i : T, e i = key i.1 := by
  classical
  have hu (t : K) := Finset.card_eq_one_iff_existsUnique.mp (h t)
  refine ⟨Equiv.ofBijective (fun i : T => key i.1) ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro i j heq
    apply Subtype.ext
    exact (hu (key i.1)).unique (Finset.mem_filter.mpr ⟨i.2, rfl⟩)
      (Finset.mem_filter.mpr ⟨j.2, heq.symm⟩)
  · intro t
    obtain ⟨i, hi, _⟩ := hu t
    exact ⟨⟨i, (Finset.mem_filter.mp hi).1⟩, (Finset.mem_filter.mp hi).2⟩

private theorem compl_one {K : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
    (key : I → K) (T : Finset I) (h₂ : ∀ t, (Finset.univ.filter (key · = t)).card = 2)
    (h₁ : ∀ t, (T.filter (key · = t)).card = 1) (t : K) :
    (Tᶜ.filter (key · = t)).card = 1 := by
  classical
  have hd : Disjoint (Tᶜ.filter (key · = t)) (T.filter (key · = t)) :=
    Finset.disjoint_filter_filter disjoint_compl_left
  have he := Finset.card_union_of_disjoint hd
  rw [← Finset.filter_union, Finset.union_comm Tᶜ T, Finset.union_compl, h₂, h₁] at he
  omega

/-- When successive blocks are strictly ordered, only the last block can give a descent. -/
private theorem cost_rotate [LinearOrder Y] {n : ℕ} (f g : Fin n → Y)
    (h : ∀ i j, i < j → f i < g j) : (∑ i, stepCost (f i) (g (finRotate n i))) ≤ 1 := by
  cases n with
  | zero => simp
  | succ n =>
    calc
      _ ≤ ∑ i : Fin (n + 1), if i = Fin.last n then 1 else 0 := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i = Fin.last n
        · simp only [if_pos hi, stepCost]
          split <;> decide
        · have hlt := h _ _ ((lt_finRotate_iff_ne_last i).mpr hi)
          simp only [stepCost, if_neg (not_lt_of_gt hlt), if_neg hi, le_refl]
      _ = 1 := by simp

/-- Between two transversals, shift once forward around the blocks of each vertex. -/
private theorem Pairs.next [Fintype X] [DecidableEq X] [LinearOrder Y] {v : I → X} {w : I → Y}
    (P : Pairs v w) (T U : Finset I) (hT : ∀ t, (T.filter (P.key · = t)).card = 1)
    (hU : ∀ t, (U.filter (P.key · = t)).card = 1) :
    ∃ e : T ≃ U, (∀ i : T, v (e i).1 = v i.1) ∧
      (∑ i : T, stepCost (w i.1) (w (e i).1)) ≤ Fintype.card X := by
  classical
  let K := Σ x, Fin (P.n x)
  obtain ⟨a, ha⟩ := transversal_equiv P.key T hT
  obtain ⟨b, hb⟩ := transversal_equiv P.key U hU
  let rot : Equiv.Perm K := Equiv.sigmaCongrRight (fun x => finRotate (P.n x))
  let e : T ≃ U := a.trans (rot.trans b.symm)
  have repr {V : Finset I} (d : V ≃ K) (hd : ∀ i : V, d i = P.key i.1) (k : K) :
      ∃ s : Fin 2, P.edge (k, s) = (d.symm k).1 := by
    refine ⟨(P.edge.symm (d.symm k).1).2, ?_⟩
    have hk := (hd (d.symm k)).symm.trans (d.apply_symm_apply k)
    apply P.edge.symm.injective
    rw [P.edge.symm_apply_apply]
    exact Prod.ext hk.symm rfl
  have vertex {V : Finset I} (d : V ≃ K) (hd : ∀ i : V, d i = P.key i.1) (k : K) :
      v (d.symm k).1 = k.1 := by
    obtain ⟨s, hs⟩ := repr d hd k
    rw [← hs, P.vertex]
  refine ⟨e, ?_, ?_⟩
  · intro i
    change v (b.symm (rot (a i))).1 = v i.1
    rw [vertex b hb]
    exact (vertex a ha (a i)).symm.trans (by rw [a.symm_apply_apply])
  · let cost (k : K) := stepCost (w (a.symm k).1) (w (b.symm (rot k)).1)
    calc
      _ = ∑ k : K, cost k := Fintype.sum_equiv a _ _ (fun i => by simp [cost, e])
      _ = ∑ x, ∑ j : Fin (P.n x), cost ⟨x, j⟩ := Fintype.sum_sigma _
      _ ≤ ∑ _x : X, 1 := by
        apply Finset.sum_le_sum
        intro x _
        apply cost_rotate (fun i => w (a.symm ⟨x, i⟩).1) (fun j => w (b.symm ⟨x, j⟩).1)
        intro i j hij
        obtain ⟨s, hs⟩ := repr a ha ⟨x, i⟩
        obtain ⟨u, hu⟩ := repr b hb ⟨x, j⟩
        rw [← hs, ← hu]
        exact P.ordered x i j s u hij
      _ = _ := by simp

private theorem card_fiber {α : Type*} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    Fintype.card {i : S // p i.1} = (S.filter p).card := by
  rw [Fintype.card_subtype, Finset.univ_eq_attach, Finset.filter_attach, Finset.card_map,
    Finset.card_attach]

private theorem map_transversal {J α β : Type*} [Fintype J] (T : Finset α) (e : J ≃ T)
    (f : α → β) : Finset.univ.val.map (fun j : J => f (e j).1) = T.val.map f := by
  change Finset.univ.val.map ((f ∘ Subtype.val) ∘ e) = _
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv, ← Multiset.map_map,
    Finset.univ_eq_attach, Finset.attach_val, Multiset.attach_map_val]

/-- Schedule an even-fiber grid as red edges and the complementary blue edges between
successive red edges. The total number of descents is at most the number of vertices. -/
theorem grid_schedule {A B : Type*} [Fintype A] [Fintype B] [LinearOrder A] [LinearOrder B]
    (S : Finset (A × B)) (hS : fiberEven S) :
    ∃ (R : Finset (A × B)) (p : Equiv.Perm R), R ⊆ S ∧
      Finset.univ.val.map (fun i : R => ((p i).1.1, i.1.2)) + R.val = S.val ∧
      (∑ i : R, (stepCost i.1.1 (p i).1.1 + stepCost i.1.2 (p i).1.2)) ≤
        Fintype.card A + Fintype.card B := by
  classical
  let a (i : S) := i.1.1
  let b (i : S) := i.1.2
  have inj (i j : S) (ha : a i = a j) (hb : b i = b j) : i = j :=
    Subtype.ext (Prod.ext ha hb)
  obtain ⟨P⟩ := exists_pairs a b inj (fun x =>
    (card_fiber S (fun e => e.1 = x)).symm ▸ hS.1 x)
  obtain ⟨Q⟩ := exists_pairs b a (fun i j hb ha => inj i j ha hb) (fun y =>
    (card_fiber S (fun e => e.2 = y)).symm ▸ hS.2 y)
  obtain ⟨T, hTP, hTQ⟩ := choose_pair_colors P.key Q.key P.two Q.two
  let U := Tᶜ
  obtain ⟨col, hcol, hc⟩ := Q.next T U hTQ (compl_one _ T Q.two hTQ)
  obtain ⟨row, hrow, hr⟩ := P.next U T (compl_one _ T P.two hTP) hTP
  let inc : S ↪ A × B := Function.Embedding.subtype _
  let R := T.map inc
  let r : T ≃ R := Finset.equivMap inc T
  let q : R ≃ U := r.symm.trans col
  let p : Equiv.Perm R := q.trans (row.trans r)
  have hq (i : T) : q (r i) = col i := by simp [q]
  have hp (i : T) : p (r i) = r (row (col i)) := by simp [p, hq]
  have cross (i : R) : ((p i).1.1, i.1.2) = (q i).1.1 := by
    obtain ⟨j, rfl⟩ := r.surjective i
    rw [hp, hq]
    exact Prod.ext (hrow (col j)) (hcol j).symm
  refine ⟨R, p, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he
    exact i.2
  · have hsplit : U.val + T.val = (Finset.univ : Finset S).val := by
      rw [← Finset.disjUnion_val _ _ (show Disjoint U T from disjoint_compl_left),
        Finset.disjUnion_eq_union, Finset.union_comm, Finset.union_compl]
    simp_rw [cross]
    rw [map_transversal U q (fun i : S => i.1)]
    change U.val.map Subtype.val + T.val.map Subtype.val = S.val
    rw [← Multiset.map_add, hsplit, Finset.univ_eq_attach, Finset.attach_val,
      Multiset.attach_map_val]
  · let c (i : T) := stepCost (a i.1) (a (col i).1)
    let d (j : U) := stepCost (b j.1) (b (row j).1)
    calc
      _ = ∑ i : T, (c i + d (col i)) := by
        symm
        apply Fintype.sum_equiv r
        intro i
        rw [hp]
        change c i + d (col i) = stepCost (a i.1) (a (row (col i)).1) +
          stepCost (b i.1) (b (row (col i)).1)
        simp only [c, d, hrow, hcol]
      _ = (∑ i, c i) + ∑ j, d j := by rw [Finset.sum_add_distrib, col.sum_comp d]
      _ ≤ _ := by simpa [Nat.add_comm] using Nat.add_le_add hc hr

end Erdos184.Bip
