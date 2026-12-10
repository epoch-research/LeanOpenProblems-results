import Submission.ProjectionSelect

/-! Rigid copies lift to routings; the resulting projection is a small forbidden-copy-free graph. -/

open SimpleGraph Finset

namespace Erdos571.Work.ProjectionAux

/-- A global flip of the two parts acts on a subdivided edge by reversing
all its positions (and its private slots). -/
private def flipSide (b s : Bool) : Bool := if b then !s else s
private def turn {n : ℕ} (b : Bool) (i : Fin n) : Fin n := if b then i.rev else i
private def ends (A : Scheme) (b : Bool) (e : A.E) : A.V × A.V :=
  if b then (A.dst e, A.src e) else (A.src e, A.dst e)

/-- An injection that maps each listed pair to a listed pair, in either
order, gives containment of the associated simple graphs. -/
private theorem listed_mono {V W E D : Type} {s t : E → V} {u v : D → W}
    (f : V ↪ W) (pairs : ∀ e, ∃ d, (u d = f (s e) ∧ v d = f (t e)) ∨
      (u d = f (t e) ∧ v d = f (s e))) : listed s t ⊑ listed u v := by
  refine ⟨{ toHom := ⟨f, ?_⟩, injective' := f.injective }⟩
  rintro a b ⟨hne, e, he⟩
  obtain ⟨d, hd⟩ := pairs e
  refine ⟨fun h => hne (f.injective h), d, ?_⟩
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hd
  · exact hd.symm

/-- A rigid copy lifts through the two-apex augmentation. Rigidity is used
on *all* branch vertices, so that the same permutation works at both apices. -/
theorem lift_copy {J A : Scheme} (rigid : J.Rigid) (m : ℕ) (copy : J.graph ⊑ A.graph) :
    aug J m ⊑ aug A m := by
  obtain ⟨f⟩ := copy
  have ha (e : J.E) : A.graph.Adj (f (J.src e)) (f (J.dst e)) :=
    f.toHom.map_rel (J.graph_adj_src_dst e)
  have proper (e : J.E) : A.side (f (J.src e)) ≠ A.side (f (J.dst e)) := by
    obtain ⟨t, h⟩ := ha e
    rcases h with ⟨hs,hd⟩ | ⟨hs,hd⟩ <;> simp [← hs, ← hd, A.src_side, A.dst_side]
  obtain ⟨b, align⟩ : ∃ b : Bool, ∀ v, A.side (f v) = flipSide b (J.side v) := by
    rcases rigid (fun v => A.side (f v)) proper with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have edge (e : J.E) : ∃ t, ends A b t = (f (J.src e), f (J.dst e)) := by
    obtain ⟨t, h⟩ := ha e
    refine ⟨t, ?_⟩
    rcases h with ⟨hs,hd⟩ | ⟨hs,hd⟩
    · cases b with
      | false => exact Prod.ext hs hd
      | true => simpa [align, flipSide, J.src_side, A.src_side] using congrArg A.side hs
    · cases b with
      | false => simpa [align, flipSide, J.dst_side, A.src_side] using congrArg A.side hs
      | true => exact Prod.ext hd hs
  choose t ht using edge
  have hinj : Function.Injective t := by
    intro e e' h
    have he := (ht e).symm.trans ((congrArg (ends A b) h).trans (ht e'))
    exact J.simple (Prod.ext (f.injective (congrArg Prod.fst he)) (f.injective (congrArg Prod.snd he)))
  have fflip : Function.Injective (flipSide b) := by cases b; exact Function.injective_id; exact Bool.not_injective
  have fturn : Function.Injective (turn (n := m) b) := by cases b; exact Function.injective_id; exact Fin.rev_injective
  let F : AugV J m ↪ AugV A m := ⟨Sum.map (flipSide b) (Sum.map f (Prod.map t (turn b))),
    fflip.sumMap (f.injective.sumMap (hinj.prodMap fturn))⟩
  have hpt (e : J.E) (i : Fin (m+2)) : F (pt J m e i) = pt A m (t e) (turn b i) := by
    refine Fin.cases ?_ (Fin.lastCases ?_ ?_) i
    · change old A m (f (J.src e)) = _
      have hs := congrArg Prod.fst (ht e)
      cases b <;> simpa [turn, ends] using congrArg (old A m) hs.symm
    · rw [show (Fin.last m).succ = Fin.last (m+1) from rfl, pt_last]
      change old A m (f (J.dst e)) = _
      have hd := congrArg Prod.snd (ht e)
      cases b <;> simpa [turn, ends] using congrArg (old A m) hd.symm
    · intro k; rw [pt_mid]
      change mid A m (t e) (turn b k) = _
      cases b <;> simp [turn, Fin.rev_succ, Fin.rev_castSucc, Fin.castSucc_succ]
  apply listed_mono F
  rintro (v | ⟨e,i⟩)
  · exact ⟨.inl (f v), .inl ⟨congrArg (apex A m) (align v), rfl⟩⟩
  · refine ⟨.inr (t e, turn b i), ?_⟩
    simp only [augSrc, augDst, hpt]
    cases b <;> simp [turn, Fin.rev_castSucc, Fin.rev_succ]

variable {W : Type} {m : ℕ}

open Classical in
/-- One side for each set of *used* endpoints. The selected words themselves
index the edges; the packing property makes this an incidence scheme. -/
noncomputable def projected (T : Finset (Long W m)) (pack : Packed T) : Scheme where
  V := (T.image leftV) ⊕ (T.image rightV)
  E := T
  src := fun p => .inl ⟨leftV p.val, mem_image_of_mem _ p.property⟩
  dst := fun p => .inr ⟨rightV p.val, mem_image_of_mem _ p.property⟩
  side := Sum.elim (fun _ => false) (fun _ => true)
  src_side _ := rfl
  dst_side _ := rfl
  simple := by
    intro p q he
    obtain ⟨hs,hd⟩ := Prod.mk.inj he
    exact Subtype.ext (pack _ p.property _ q.property (.inl
      ⟨congrArg Subtype.val (Sum.inl.inj hs), congrArg Subtype.val (Sum.inr.inj hd)⟩))

/-- Every vertex of the segment, including its two ends, is strictly between
the two apices in the original simple path. -/
private theorem seg_away {p : Long W m} (hp : Function.Injective p) (i : Fin (m+2)) :
    seg p i ≠ firstV p ∧ seg p i ≠ lastV p := by
  constructor <;> intro h <;> have he := congrArg Fin.val (hp h)
  · change 1+i.val = 0 at he; omega
  · change 1+i.val = m+3 at he; omega

private theorem end_adj {G : SimpleGraph W} {p : Long W m} (hp : Route G p) :
    G.Adj (firstV p) (leftV p) ∧ G.Adj (lastV p) (rightV p) := by
  refine ⟨hp.2 0, ?_⟩
  have hr := (hp.2 (Fin.last (m+2))).symm
  have he : rightV p = p (Fin.last (m+2)).castSucc :=
    congrArg p (Fin.ext (by change 1+(m+1) = m+2; omega))
  rw [he]; exact hr

/-- The selected segments give a routing of the *whole* projected scheme in
the host. Colors separate the two branch sets from each other and from every
private slot. Simplicity of the original words excludes both apices. -/
private theorem route_projected {G : SimpleGraph W} (z z' : W) (hz : z ≠ z')
    (T : Finset (Long W m)) (pack : Packed T) (c : W → Fin 3) (fits : ∀ p ∈ T, Fits c p)
    (routes : ∀ p ∈ T, Route G p ∧ firstV p = z ∧ lastV p = z') :
    aug (projected T pack) m ⊑ G := by
  classical
  let A := projected T pack
  let ap (b : Bool) := if b then z' else z
  let ov : A.V → W := Sum.elim Subtype.val Subtype.val
  let priv (t : A.E × Fin m) := internalV t.1.val t.2
  have away (p) (hp : p ∈ T) (i : Fin (m+2)) : seg p i ≠ z ∧ seg p i ≠ z' := by
    obtain ⟨hr,hf,hl⟩ := routes p hp
    rw [← hf, ← hl]; exact seg_away hr.1 i
  have left (u : T.image leftV) : c u.val = 0 ∧ u.val ≠ z ∧ u.val ≠ z' ∧ G.Adj z u.val := by
    obtain ⟨p,hp,hu⟩ := mem_image.mp u.property
    rw [← hu]
    obtain ⟨hr,hf,_⟩ := routes p hp
    exact ⟨(fits p hp).left, (away p hp 0).1, (away p hp 0).2, hf ▸ (end_adj hr).1⟩
  have right (w : T.image rightV) : c w.val = 1 ∧ w.val ≠ z ∧ w.val ≠ z' ∧ G.Adj z' w.val := by
    obtain ⟨p,hp,hw⟩ := mem_image.mp w.property
    rw [← hw]
    obtain ⟨hr,_,hl⟩ := routes p hp
    exact ⟨(fits p hp).right, (away p hp (Fin.last _)).1, (away p hp (Fin.last _)).2, hl ▸ (end_adj hr).2⟩
  have hc (t : A.E × Fin m) : c (priv t) = 2 := (fits _ t.1.property).internal t.2
  have hinj_ap : Function.Injective ap := by
    intro u v eq; cases u <;> cases v <;> first | rfl | exact (hz eq).elim | exact (hz eq.symm).elim
  have hinj_ov : Function.Injective ov := by
    apply Function.Injective.sumElim Subtype.val_injective Subtype.val_injective
    intro u w eq
    have he : (0 : Fin 3) = 1 := (left u).1.symm.trans ((congrArg c eq).trans (right w).1)
    exact (by decide : (0 : Fin 3) ≠ 1) he
  have hinj_priv : Function.Injective priv := by
    rintro ⟨⟨p,hp⟩,i⟩ ⟨⟨q,hq⟩,j⟩ eq
    obtain rfl := pack p hp q hq (.inr ⟨i,j,eq⟩)
    have he := congrArg Fin.val ((seg_route (routes p hp).1).1 eq)
    exact Prod.ext rfl (Fin.ext (by simpa using he))
  have ov_priv (v : A.V) (t : A.E × Fin m) : ov v ≠ priv t := by
    intro eq
    have he := (congrArg c eq).trans (hc t)
    rcases v with u | w
    · exact (by decide : (0 : Fin 3) ≠ 2) ((left u).1.symm.trans he)
    · exact (by decide : (1 : Fin 3) ≠ 2) ((right w).1.symm.trans he)
  let F : AugV A m ↪ W := ⟨Sum.elim ap (Sum.elim ov priv), by
    apply hinj_ap.sumElim (hinj_ov.sumElim hinj_priv ov_priv)
    rintro b ((u | w) | ⟨p,i⟩)
    · cases b
      · exact (left u).2.1.symm
      · exact (left u).2.2.1.symm
    · cases b
      · exact (right w).2.1.symm
      · exact (right w).2.2.1.symm
    · cases b
      · exact (away _ p.property i.castSucc.succ).1.symm
      · exact (away _ p.property i.castSucc.succ).2.symm⟩
  have hpt (p : A.E) (i : Fin (m+2)) : F (pt A m p i) = seg p.val i := by
    refine Fin.cases ?_ (Fin.lastCases ?_ ?_) i
    · rfl
    · rw [show (Fin.last m).succ = Fin.last (m+1) from rfl, pt_last]; rfl
    · intro k; rw [pt_mid]; rfl
  apply aug_contained_of_routing A F
  · rintro (u | w)
    · exact (left u).2.2.2
    · exact (right w).2.2.2
  · intro p i
    rw [hpt,hpt]
    exact (seg_route (routes p.val p.property).1).2 i

/-- A distinct scheme edge yields a distinct unordered graph edge, since
its two endpoints are in specified, opposite parts. -/
private theorem scheme_edges (A : Scheme) [DecidableRel A.graph.Adj] :
    Fintype.card A.E ≤ A.graph.edgeFinset.card := by
  classical
  let edge (e : A.E) : A.graph.edgeSet := ⟨s(A.src e, A.dst e), A.graph_adj_src_dst e⟩
  rw [edgeFinset_card]
  apply Fintype.card_le_of_injective edge
  intro e e' h
  have he : s(A.src e, A.dst e) = s(A.src e', A.dst e') := congrArg Subtype.val h
  rcases Sym2.eq_iff.mp he with ⟨hs,hd⟩ | ⟨hs,_⟩
  · exact A.simple (Prod.ext hs hd)
  · simpa [A.src_side, A.dst_side] using congrArg A.side hs

/-- The simple graph of representatives is `J`-free and has at most `2D`
vertices. Thus its edge count is subject to the *original* extremal bound. -/
theorem projected_bound {J : Scheme} (rigid : J.Rigid) [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D) (free : (aug J m).Free G)
    (z z' : W) (hz : z ≠ z') (T : Finset (Long W m)) (pack : Packed T)
    (c : W → Fin 3) (fits : ∀ p ∈ T, Fits c p)
    (routes : ∀ p ∈ T, Route G p ∧ firstV p = z ∧ lastV p = z') :
    ∃ N ≤ 2*D, T.card ≤ extremalNumber N J.graph := by
  classical
  let A := projected T pack
  have hfree : J.graph.Free A.graph := fun copy => free
    ((lift_copy rigid m copy).trans (route_projected z z' hz T pack c fits routes))
  have hL : T.image leftV ⊆ G.neighborFinset z := by
    intro u hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    obtain ⟨hr,hf,_⟩ := routes p hp
    exact (G.mem_neighborFinset ..).mpr (hf ▸ (end_adj hr).1)
  have hR : T.image rightV ⊆ G.neighborFinset z' := by
    intro w hw
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨hr,_,hl⟩ := routes p hp
    exact (G.mem_neighborFinset ..).mpr (hl ▸ (end_adj hr).2)
  refine ⟨Fintype.card A.V, ?_, ?_⟩
  · change Fintype.card ((T.image leftV) ⊕ (T.image rightV)) ≤ _
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, two_mul]
    exact Nat.add_le_add ((card_le_card hL).trans (hD z)) ((card_le_card hR).trans (hD z'))
  · calc
      T.card = Fintype.card A.E := (Fintype.card_coe T).symm
      _ ≤ A.graph.edgeFinset.card := scheme_edges A
      _ ≤ _ := card_edgeFinset_le_extremalNumber hfree

end Erdos571.Work.ProjectionAux
