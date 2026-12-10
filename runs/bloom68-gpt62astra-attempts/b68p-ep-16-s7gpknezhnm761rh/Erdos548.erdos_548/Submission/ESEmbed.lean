import Submission.ESBranch
import Submission.ESJoinProc
import Submission.ESCell
import Submission.ESRepresent

/-!
# Embedding a finite tree at the strict edge threshold

The mass before extending a pinned root `v` is `degree(v) + 1`. Growing a
branch costs at most one unit per host vertex, summed over all pins: the cost
of the first edge before rerooting. When processes for two branches are
combined, `JoinLaw` retains at least the two masses minus their common root
mass, while enforcing disjointness of all labels in successful histories.
-/

namespace ES
open SimpleGraph

/-- Only the labels in `v :: xs` may be used, and the root has prescribed image. -/
private def Placed {V : Type} (G : SimpleGraph V) (t : Twig) (v : V) (xs : List V) : Prop :=
  ∃ e : t.graph.Copy G, e t.root = v ∧ ∀ i, e i ∈ v :: xs

private theorem placed_one {V : Type} (G : SimpleGraph V) (v : V) : Placed G .one v [] := by
  let f : Twig.one.graph →g G := ⟨fun _ ↦ v, fun h ↦ False.elim h⟩
  exact ⟨f.toCopy (fun _ _ _ ↦ Subsingleton.elim (α := Unit) _ _), rfl, fun _ ↦ List.mem_cons_self⟩

private theorem placed_graft {V : Type} {G : SimpleGraph V} {a b : Twig} {v w : V} {xs ys : List V}
    (ha : Placed G a v xs) (hb : Placed G b w ys) (hvw : G.Adj v w) (hdis : (v :: xs).Disjoint (w :: ys)) :
    Placed G (a.graft b) v (xs ++ w :: ys) := by
  obtain ⟨e,her,he⟩ := ha
  obtain ⟨f,hfr,hf⟩ := hb
  let g : (a.graft b).graph →g G := ⟨Sum.elim e f, by
    rintro (i | j) (i' | j') h
    · exact e.toHom.map_adj h
    · obtain ⟨rfl,rfl⟩ : i = a.root ∧ j' = b.root := h
      change G.Adj (e a.root) (f b.root)
      rwa [her,hfr]
    · obtain ⟨rfl,rfl⟩ : i' = a.root ∧ j = b.root := h
      change G.Adj (f b.root) (e a.root)
      simpa only [her,hfr] using hvw.symm
    · exact f.toHom.map_adj h⟩
  have hinj : Function.Injective (Sum.elim e f) :=
    e.injective.sumElim f.injective (fun i j eq ↦ hdis (he i) (eq ▸ hf j))
  refine ⟨g.toCopy hinj,her,?_⟩
  rintro (i | j)
  · exact List.mem_append_left _ (he i)
  · exact List.mem_append_right (v :: xs) (hf j)

private theorem exists_process {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hj : JoinLaw V) (t : Twig) :
    ∃ d : V → Proc V, (∀ v, Valid t.edges (d v)) ∧ (∀ v, d v [] = budget G v) ∧
      ((∑ v, budget G v) - (t.edges : ℚ) * Fintype.card V ≤ ∑ v, total t.edges (d v)) ∧
      ∀ v (xs : List V), xs.length = t.edges → 0 < d v xs → Placed G t v xs := by
  classical
  induction t with
  | one =>
    refine ⟨fun v _ ↦ budget G v, fun v ↦ ?_,fun _ ↦ rfl, ?_, ?_⟩
    · change 0 ≤ (G.degree v : ℚ) + 1
      positivity
    · simp [Twig.edges,total]
    · intro v xs hx _
      obtain rfl := List.eq_nil_of_length_eq_zero hx
      exact placed_one G v
  | graft a b ia ib =>
    obtain ⟨pa, hva, hra, hma, hsa⟩ := ia
    obtain ⟨pb, hvb, hrb, hmb, hsb⟩ := ib
    obtain ⟨bb, hvbb, hrbb, hmbb, hsbb⟩ := branch G hj b.edges pb hvb hrb
    choose d hdv hdp hdm hds using fun v ↦
      hj a.edges (b.edges + 1) (pa v) (bb v) (hva v) (hvbb v) ((hra v).trans (hrbb v).symm)
    refine ⟨d, hdv, fun v ↦ (hdp v [] (by simp)).trans (hra v), ?_, ?_⟩
    · have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ ↦ hdm v)
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hra] at hsum
      simp only [Twig.edges, Nat.cast_add, Nat.cast_one]
      linarith only [hsum, hma, hmb, hmbb]
    · intro v zs hlen hpos
      let xs := zs.take a.edges
      let rest := zs.drop a.edges
      have eq : xs ++ rest = zs := List.take_append_drop _ _
      change zs.length = a.edges + (b.edges + 1) at hlen
      have hx : xs.length = a.edges := by simp [xs,hlen]
      have hr : rest.length = b.edges+1 := by simp [rest,hlen]
      obtain ⟨hp, hq, hdis⟩ := hds v xs rest hx hr (eq ▸ hpos)
      rw [← eq]
      cases hr' : rest with
      | nil => simp [hr'] at hr
      | cons w ys =>
        rw [hr'] at hq hdis hr
        have hy : ys.length = b.edges := Nat.succ.inj hr
        obtain ⟨hvw,hv,hy'⟩ := hsbb v w ys hy hq
        exact placed_graft (hsa v xs hx hp) (hsb w ys hy hy') hvw
          (List.disjoint_cons_left.mpr ⟨hv,hdis⟩)

private theorem exists_positive {V : Type} [Fintype V] (f : V → ℚ) (h : 0 < ∑ v, f v) :
    ∃ v, 0 < f v := by
  by_contra! hn
  exact h.not_ge (Finset.sum_nonpos (fun v _ ↦ hn v))

private theorem exists_history {V : Type} [Fintype V] (n : ℕ) (a : Proc V) (h : 0 < total n a) :
    ∃ xs : List V, xs.length = n ∧ 0 < a xs := by
  induction n generalizing a with
  | zero => exact ⟨[], rfl, h⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := exists_positive _ h
    obtain ⟨xs,hs,hp⟩ := ih (tail a x) hx
    exact ⟨x::xs,by simp [hs],hp⟩

/-- The strict finite Erdős–Sós inequality, for arbitrary finite vertex types. -/
theorem contained {U V : Type} [Fintype U] [Fintype V] (G : SimpleGraph V) (T : SimpleGraph U)
    (hT : T.IsTree) (h : ((Fintype.card U : ℚ) - 2) * Fintype.card V < 2 * (G.edgeSet.ncard : ℚ)) :
    T.IsContained G := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  obtain ⟨t,e,-⟩ := represent T hT r
  have hcard : Fintype.card U = t.edges + 1 := (Fintype.card_congr e.toEquiv).symm.trans t.card_role
  have hm : 0 < (∑ v, budget G v) - (t.edges : ℚ) * Fintype.card V := by
    rw [hcard] at h
    simp only [Nat.cast_add,Nat.cast_one] at h
    simp only [budget,Finset.sum_add_distrib, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges,
      edgeFinset_card,Set.fintypeCard_eq_ncard,Nat.cast_mul,Nat.cast_ofNat,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_one]
    linarith only [h]
  obtain ⟨d, -, -, hmass, hd⟩ := exists_process G (joinLaw_of_cell (cellLaw V)) t
  obtain ⟨v,hv⟩ := exists_positive _ (hm.trans_le hmass)
  obtain ⟨xs,hx,hpos⟩ := exists_history _ (d v) hv
  obtain ⟨f,-,-⟩ := hd v xs hx hpos
  exact (isContained_congr_left e).mp ⟨f⟩

end ES
