import Submission.AnchorModel
import Submission.PackedShadow
import Submission.CleanFiber

/-! # Realizing a rooted power by a packed family of doubly anchored paths -/

open SimpleGraph Function Finset

namespace Erdos571.ShadowModel

/-- Paths between two disjoint sets, each attached to one of two poles.  Their
interiors are all distinct, including between different path labels. -/
structure Routes {V : Type} (G : SimpleGraph V) (m : ℕ) (J : Type) where
  pole : Bool ↪ V
  part : Bool → Finset V
  disj : Disjoint (part false) (part true)
  pole_out : ∀ b t, pole b ∉ part t
  attach : ∀ b v, v ∈ part b → G.Adj (pole b) v
  route : J → Fin (m+2) → V
  start : ∀ j, route j 0 ∈ part false
  stop : ∀ j, route j (Fin.last (m+1)) ∈ part true
  walk : ∀ j (i : Fin (m+1)), G.Adj (route j i.castSucc) (route j i.succ)
  mid_out : ∀ j (i : Fin m) b, route j i.castSucc.succ ∉ part b
  mid_pole : ∀ j (i : Fin m) b, route j i.castSucc.succ ≠ pole b
  mid_inj : Injective (fun t : J × Fin m => route t.1 t.2.castSucc.succ)

variable {V : Type} {G : SimpleGraph V} {m : ℕ} {J : Type}

@[simp] private theorem rev_middle (i : Fin m) : Fin.rev i.castSucc.succ = i.rev.castSucc.succ := by
  rw [Fin.rev_succ,Fin.rev_castSucc]
  rfl

/-- The same paths with their orientation reversed. -/
def Routes.flip (P : Routes G m J) : Routes G m J where
  pole := ⟨(fun b => P.pole (!b)), by intro a b h; simpa using congrArg Bool.not (P.pole.injective h)⟩
  part := fun b => P.part (!b)
  disj := P.disj.symm
  pole_out _ _ := P.pole_out _ _
  attach _ := P.attach _
  route j i := P.route j i.rev
  start j := by simpa using P.stop j
  stop j := by simpa using P.start j
  walk j i := by rw [Fin.rev_succ,Fin.rev_castSucc]; exact (P.walk j i.rev).symm
  mid_out j i b := by simpa using P.mid_out j i.rev (!b)
  mid_pole j i b := by change _ ≠ P.pole (!b); simpa using P.mid_pole j i.rev (!b)
  mid_inj := by
    rintro ⟨j,i⟩ ⟨j',i'⟩ h
    change P.route j _ = P.route j' _ at h
    simp only [rev_middle] at h
    obtain hh : (j, i.rev) = (j', i'.rev) := P.mid_inj h
    exact Prod.ext (Prod.mk.inj hh).1 (Fin.rev_injective (Prod.mk.inj hh).2)

variable {R U I : Type} (T : SimpleGraph (R ⊕ U)) (c : R ⊕ U → Bool)

/-- Select one path label on each edge of each petal of the old graph, from
the edge lifts supplied by an oriented copy in the shadow graph. -/
theorem model_of_aligned
    (hc : ∀ ⦃x y⦄, T.Adj x y → c x ≠ c y)
    (hr : ∀ a b : R, ¬T.Adj (.inl a) (.inl b))
    (P : Routes G m J) (f : PowV R U I ↪ V)
    (hpart : ∀ v, f v ∈ P.part (c (forgetPetal v)))
    (hedge : ∀ ⦃v w⦄, (rootedPower T I).Adj v w → c (forgetPetal v) = false →
      ∃ j, P.route j 0 = f v ∧ P.route j (Fin.last (m+1)) = f w) :
    Nonempty (Anchor.Model T c m I G) := by
  classical
  let s (p : I × T.edgeSet) := inPetal p.1 (Anchor.src T c p.2)
  let t (p : I × T.edgeSet) := inPetal p.1 (Anchor.dst T c p.2)
  have good (p : I × T.edgeSet) : ∃ j, P.route j 0 = f (s p) ∧
      P.route j (Fin.last (m+1)) = f (t p) := by
    apply hedge
    · exact (petalCopy T p.1).toHom.map_adj (Anchor.adj_src_dst T c p.2)
    · simpa only [s, forgetPetal_inPetal] using (Anchor.color_src_dst T c hc p.2).1
  choose z hz hz' using good
  have hzinj : Injective z := by
    intro p q hpq
    have hs : s p = s q := f.injective <| (hz p).symm.trans <| hpq ▸ hz q
    have ht : t p = t q := f.injective <| (hz' p).symm.trans <| hpq ▸ hz' q
    apply (powerEdgeEmbedding (I := I) T hr).injective
    apply Subtype.ext
    change Sym2.map (inPetal p.1) p.2.val = Sym2.map (inPetal q.1) q.2.val
    rw [←Anchor.mk_src_dst T c p.2, ←Anchor.mk_src_dst T c q.2, Sym2.map_mk, Sym2.map_mk]
    exact congrArg₂ Sym2.mk hs ht
  refine ⟨{
    branch := f
    pole := P.pole
    route := fun i e => P.route (z (i,e))
    start := fun i e => hz (i,e)
    stop := fun i e => hz' (i,e)
    walk := fun i e => P.walk _
    attach := fun i u => P.attach _ _ (hpart (.inr (i,u)))
    pole_branch := ?_
    mid_branch := ?_
    mid_pole := fun i e s b => P.mid_pole _ _ _
    mid_inj := ?_
    }⟩
  · exact fun b v he => P.pole_out b _ (he ▸ hpart v)
  · exact fun i e s v he => P.mid_out (z (i,e)) s _ (he ▸ hpart v)
  · rintro ⟨i,e,s⟩ ⟨j,e',s'⟩ h
    obtain hh : (z (i,e),s) = (z (j,e'),s') := P.mid_inj h
    obtain h₁ := hzinj (congrArg Prod.fst hh)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₁
    exact congrArg (fun s => (i,e,s)) (Prod.mk.inj hh).2

/-- Align the two parts in a dense auxiliary graph, reversing all paths if needed. -/
theorem model_of_dense [Fintype J]
    (hc : ∀ ⦃x y⦄, T.Adj x y → c x ≠ c y)
    (hr : ∀ x y : R, ¬T.Adj (.inl x) (.inl y)) (hconn : (rootedPower T I).Preconnected)
    (P : Routes G m J) (hpair : Injective (fun j => (P.route j 0, P.route j (Fin.last (m+1)))))
    (hm : extremalNumber ((P.part false).card + (P.part true).card) (rootedPower T I) < Fintype.card J) :
    Nonempty (Anchor.Model T c m I G) := by
  classical
  let cp (v : PowV R U I) := c (forgetPetal v)
  have hcp {v w} (h : (rootedPower T I).Adj v w) : cp v ≠ cp w := hc h.1
  obtain ⟨f, s, hf, he⟩ := Shadow.oriented_copy (rootedPower T I) hconn cp (@hcp)
    (P.part false) (P.part true) P.disj (univ : Finset J) (fun j => P.route j 0)
    (fun j => P.route j (Fin.last (m+1))) (fun j _ => P.start j) (fun j _ => P.stop j)
    hpair.injOn (by simpa only [card_univ] using hm)
  cases s with
  | false =>
    refine model_of_aligned T c hc hr P f (fun v => ?_) ?_
    · change f v ∈ P.part (cp v)
      cases hv : cp v <;> simpa [hv] using hf v
    · intro v w hvw hv
      obtain ⟨j, -, hj⟩ := he hvw hv
      exact ⟨j,hj⟩
  | true =>
    refine model_of_aligned T c hc hr P.flip f (fun v => ?_) ?_
    · change f v ∈ P.part (!(cp v))
      cases hv : cp v <;> simpa [hv] using hf v
    · intro v w hvw hv
      change cp v = false at hv
      have hw : cp w = true := by
        cases h : cp w
        · exact False.elim (hcp hvw (hv.trans h.symm))
        · rfl
      obtain ⟨j, -, hj₁,hj₂⟩ := he hvw.symm hw
      exact ⟨j, by simpa [Routes.flip] using hj₂, by simpa [Routes.flip] using hj₁⟩

open Clean6

private def stepIx {m : ℕ} (i : Fin (m+2)) : Fin (((m+1)+2)+1) := ⟨i.val+1,by omega⟩
private theorem step_start (m : ℕ) : stepIx (0 : Fin (m+2)) = leftIx (m+1) := rfl
private theorem step_stop (m : ℕ) : stepIx (Fin.last (m+1)) = rightIx (m+1) := by
  apply Fin.ext
  change m+1+1 = 1+(m+1)
  omega

open scoped Classical in
private theorem mid_mem {m : ℕ} (p : Tup V ((m+1)+2)) (i : Fin m) :
    p (stepIx i.castSucc.succ) ∈ Mid p := by
  apply Finset.mem_image_of_mem
  rw [mem_midIx]
  change 2 ≤ i.val+1+1 ∧ i.val+1+1 ≤ m+1
  omega

private theorem ends_adj (m : ℕ) (G : SimpleGraph V) (a b : V)
    (p : Tup V ((m+1)+2))
    (hwalk : ∀ u : Fin ((m+1)+2), G.Adj (p u.castSucc) (p u.succ))
    (hab : p 0 = a ∧ p (Fin.last ((m+1)+2)) = b) :
    G.Adj a (Left p) ∧ G.Adj b (Right p) := by
  constructor
  · rw [←hab.1]; exact hwalk 0
  · rw [←hab.2]
    have h := (hwalk (Fin.last ((m+1)+1))).symm
    change G.Adj _ (p (rightIx (m+1)))
    suffices e : (Fin.last ((m+1)+1)).castSucc = rightIx (m+1) by
      rw [←e]; exact h
    apply Fin.ext; change m+1+1 = 1+(m+1); omega

open scoped Classical in
/-- The size of the auxiliary vertex set is bounded by the two anchor degrees. -/
theorem packed_size_le {V : Type} [Fintype V] (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) (Q : Finset (Tup V ((m+1)+2)))
    (hwalk : ∀ p ∈ Q, ∀ u : Fin ((m+1)+2), G.Adj (p u.castSucc) (p u.succ))
    (hab : ∀ p ∈ Q, p 0 = a ∧ p (Fin.last ((m+1)+2)) = b) :
    (Q.image Left).card + (Q.image Right).card ≤ G.degree a + G.degree b := by
  apply Nat.add_le_add
  · change _ ≤ (G.neighborFinset a).card
    apply card_le_card
    rintro v hv; obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact (G.mem_neighborFinset _ _).mpr (ends_adj m G a b p (hwalk p hp) (hab p hp)).1
  · change _ ≤ (G.neighborFinset b).card
    apply card_le_card
    rintro v hv; obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact (G.mem_neighborFinset _ _).mpr (ends_adj m G a b p (hwalk p hp) (hab p hp)).2

open scoped Classical in
/-- A large enough packing of clean paths gives the full model for the transformed template. -/
theorem packed_shadow_le (m : ℕ) (G : SimpleGraph V)
    (hc : ∀ ⦃x y⦄, T.Adj x y → c x ≠ c y)
    (hr : ∀ x y : R, ¬T.Adj (.inl x) (.inl y)) (hconn : (rootedPower T I).Preconnected)
    (a b : V) (Q : Finset (Tup V ((m+1)+2)))
    (hwalk : ∀ p ∈ Q, ∀ u : Fin ((m+1)+2), G.Adj (p u.castSucc) (p u.succ))
    (hsimple : ∀ p ∈ Q, Injective p)
    (hab : ∀ p ∈ Q, p 0 = a ∧ p (Fin.last ((m+1)+2)) = b)
    (χ : V → Fin 3) (hχ : ∀ p ∈ Q, χ (Left p) = 0 ∧ χ (Right p) = 1 ∧ ∀ z ∈ Mid p, χ z = 2)
    (hpair : (Q : Set (Tup V ((m+1)+2))).InjOn (fun p => (Left p, Right p)))
    (hmid : (Q : Set (Tup V ((m+1)+2))).Pairwise (fun p q => Disjoint (Mid p) (Mid q)))
    (hno : ¬Nonempty (Anchor.Model T c m I G)) :
    Q.card ≤ extremalNumber ((Q.image Left).card + (Q.image Right).card) (rootedPower T I) := by
  classical
  by_contra! big
  have hQ : Q.Nonempty := card_pos.mp (Nat.zero_le _ |>.trans_lt big)
  let sel {α : Type} (x y : α) (s : Bool) := bif s then y else x
  let part : Bool → Finset V := sel (Q.image Left) (Q.image Right)
  let pole : Bool → V := sel a b
  have hcol : ∀ d z, z ∈ part d → χ z = sel (0 : Fin 3) 1 d := by
    intro d z hz
    cases d <;> obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    · exact (hχ p hp).1
    · exact (hχ p hp).2.1
  have notA (p : Q) (i : Fin (((m+1)+2)+1)) (hi : i.val ≠ 0) : p.val i ≠ a := by
    exact fun h => hi (congrArg Fin.val (hsimple _ p.prop (h.trans (hab _ p.prop).1.symm)))
  have notB (p : Q) (i : Fin (((m+1)+2)+1)) (hi : i.val ≠ (m+1)+2) : p.val i ≠ b := by
    exact fun h => hi (congrArg Fin.val (hsimple _ p.prop (h.trans (hab _ p.prop).2.symm)))
  have hne : a ≠ b := by
    obtain ⟨p,hp⟩ := hQ
    exact (hab p hp).1 ▸ notB ⟨p,hp⟩ 0 (by change 0 ≠ (m+1)+2; omega)
  let pp : Bool ↪ V := ⟨pole, by rintro (_|_) (_|_) h <;> simp_all [pole,sel]⟩
  let γ (p : Q) (i : Fin (m+2)) := p.val (stepIx i)
  have hstart (p : Q) : γ p 0 = Left p.val := rfl
  have hstop (p : Q) : γ p (Fin.last (m+1)) = Right p.val := congrArg p.val (step_stop m)
  let P : Routes G m Q := {
    pole := pp
    part := part
    disj := Finset.disjoint_left.mpr (fun {v} hl hr => by
      have hl' := hcol false _ hl; have hr' := hcol true _ hr
      exact absurd (hl'.symm.trans hr') (by decide))
    pole_out := by
      rintro (_|_) (_|_) h <;> obtain ⟨p,hp,e⟩ := mem_image.mp h
      · exact notA ⟨p,hp⟩ (leftIx _) (by change 1 ≠ 0; decide) e
      · exact notA ⟨p,hp⟩ (rightIx _) (by simp [rightIx]) e
      · exact notB ⟨p,hp⟩ (leftIx _) (by change 1 ≠ (m+1)+2; omega) e
      · exact notB ⟨p,hp⟩ (rightIx _) (by change 1+(m+1) ≠ (m+1)+2; omega) e
    attach := by
      intro d v hv; cases d <;> obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
      · exact (ends_adj m G a b p (hwalk p hp) (hab p hp)).1
      · exact (ends_adj m G a b p (hwalk p hp) (hab p hp)).2
    route := γ
    start := fun p => mem_image_of_mem Left p.prop
    stop := fun p => (hstop p) ▸ mem_image_of_mem Right p.prop
    walk := fun p i => hwalk p p.prop ⟨i.val+1,by omega⟩
    mid_out := by
      intro p i d hm
      have h₂ := (hχ _ p.prop).2.2 _ (mid_mem p.val i)
      have hd := hcol d _ hm
      cases d <;> exact absurd (hd.symm.trans h₂) (by decide)
    mid_pole := by
      intro p i d; cases d
      · exact notA p _ (by change i.val+1+1 ≠ 0; omega)
      · exact notB p _ (by change i.val+1+1 ≠ (m+1)+2; omega)
    mid_inj := by
      rintro ⟨p,i⟩ ⟨q,j⟩ h
      have hpq : p = q := by
        by_contra hn
        have hd := Finset.disjoint_left.mp (hmid p.prop q.prop (fun eq => hn (Subtype.ext eq)))
        have hxy : p.val (stepIx i.castSucc.succ) = q.val (stepIx j.castSucc.succ) := h
        exact hd (mid_mem p.val i) (hxy ▸ mid_mem q.val j)
      subst q
      have hh := congrArg Fin.val (hsimple p.val p.prop h)
      change i.val+1+1 = j.val+1+1 at hh
      have hij : i = j := Fin.ext (by omega)
      exact congrArg _ hij
  }
  apply hno
  apply model_of_dense T c hc hr hconn P
  · intro p q h
    apply Subtype.ext
    apply hpair p.prop q.prop
    change (γ p 0,γ p (Fin.last (m+1))) = (γ q 0,γ q (Fin.last (m+1))) at h
    simpa only [hstart, hstop] using h
  · change extremalNumber ((Q.image Left).card + (Q.image Right).card) (rootedPower T I) < Fintype.card Q
    simpa only [Fintype.card_coe] using big

end Erdos571.ShadowModel
