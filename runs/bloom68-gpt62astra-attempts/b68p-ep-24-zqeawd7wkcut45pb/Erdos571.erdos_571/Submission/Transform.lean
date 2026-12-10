import Submission.Interfaces

/-! # The rooted two-anchor transformation

Subdivide each old edge with `k` private vertices, and attach an anchor to
all old nonroots of each original side. Both anchors are roots, including
one whose set of incident edges in the transformed pattern might be empty.
-/

namespace E571
noncomputable section
namespace Transform

variable {R U V E W : Type} {k : ℕ}

private abbrev Vert (R U E : Type) (k : ℕ) := (Bool ⊕ R) ⊕ (U ⊕ E × Fin k)
private abbrev Edge (U E : Type) (k : ℕ) := (E × Fin (k+1)) ⊕ U

/-- Repartition the slots in the full `J` into roots and nonroots. -/
private def pack : JV (R ⊕ U) E k ≃ Vert R U E k where
  toFun
    | .inl a => .inl (.inl a)
    | .inr (.inl (.inl r)) => .inl (.inr r)
    | .inr (.inl (.inr u)) => .inr (.inl u)
    | .inr (.inr z) => .inr (.inr z)
  invFun
    | .inl (.inl a) => .inl a
    | .inl (.inr r) => .inr (.inl (.inl r))
    | .inr (.inl u) => .inr (.inl (.inr u))
    | .inr (.inr z) => .inr (.inr z)
  left_inv := by rintro (a | ((r | u) | z)) <;> rfl
  right_inv := by rintro ((a | r) | (u | z)) <;> rfl

private def branchLevel (k : ℕ) (s : Bool) : ℕ := if s then k+1 else 0

/-- Levels increase along each path; the special level `k+2` puts all
anchor edges in increasing order when traversed *towards* the anchor. -/
private def level (Q : Pat V E) (k : ℕ) : JV V E k → ℕ
  | .inl _ => k+2
  | .inr (.inl v) => branchLevel k (Q.side v)
  | .inr (.inr (_,i)) => i.val+1

private def side (Q : Pat V E) (k : ℕ) : JV V E k → Bool
  | .inl a => !(branchLevel k a).bodd
  | .inr (.inl v) => (branchLevel k (Q.side v)).bodd
  | .inr (.inr (_,i)) => (i.val+1).bodd

private theorem along (Q : Pat V E) (k : ℕ) (e : E) (i : Fin (k+2)) :
    level Q k (Q.jPath k e i) = i.val ∧ side Q k (Q.jPath k e i) = i.val.bodd := by
  cases i using Fin.cases with
  | zero => simp [Pat.jPath, chain, level, side, branchLevel, Q.sl]
  | succ i =>
    cases i using Fin.lastCases with
    | last => simp [Pat.jPath, chain, level, side, branchLevel, Q.sr]
    | cast i => simp only [Pat.jPath, chain, Fin.cons_succ, Fin.snoc_castSucc]; exact ⟨rfl,rfl⟩

/-- First record the endpoints in increasing level order, not yet in
bipartition order. There are no anchor edges to old roots here. -/
private def ends (P : Root R U E) (k : ℕ) : Edge U E k → JV (R ⊕ U) E k × JV (R ⊕ U) E k
  | .inl (e,i) => (P.toPat.jPath k e i.castSucc, P.toPat.jPath k e i.succ)
  | .inr u => (.inr (.inl (.inr u)), .inl (P.side (.inr u)))

private theorem ends_lt (P : Root R U E) (k : ℕ) (d : Edge U E k) :
    level P.toPat k (ends P k d).1 < level P.toPat k (ends P k d).2 := by
  rcases d with (⟨e,i⟩ | u)
  · simp only [ends, (along _ _ _ _).1]; exact Nat.lt_succ_self _
  · change branchLevel k _ < k+2
    cases P.side (.inr u) <;> simp [branchLevel]

private theorem ends_color (P : Root R U E) (k : ℕ) (d : Edge U E k) :
    side P.toPat k (ends P k d).2 = !(side P.toPat k (ends P k d).1) := by
  rcases d with (⟨e,i⟩ | u)
  · simp only [ends, (along _ _ _ _).2]; exact Nat.bodd_succ _
  · rfl

/-- With a fixed segment number, an interior endpoint identifies the old
edge. The only exception is the unsubdivided path, when both old endpoints
together identify the edge. -/
private theorem segment_inj (Q : Pat V E) (k : ℕ) (i : Fin (k+1)) {e f : E}
    (hl : Q.jPath k e i.castSucc = Q.jPath k f i.castSucc)
    (hr : Q.jPath k e i.succ = Q.jPath k f i.succ) : e = f := by
  cases i using Fin.cases with
  | zero =>
    cases k with
    | zero =>
      apply Q.uniq; apply Prod.ext
      · simpa only [Pat.jPath, chain, Fin.castSucc_zero, Fin.cons_zero, Sum.inr.injEq,
          Sum.inl.injEq] using hl
      · change Q.jPath 0 e (Fin.last 1) = Q.jPath 0 f (Fin.last 1) at hr
        simpa only [Pat.jPath, chain, Fin.cons_last, Fin.snoc_last, Sum.inr.injEq,
          Sum.inl.injEq] using hr
    | succ n =>
      change Q.jPath (n+1) e (0 : Fin (n+1)).castSucc.succ =
        Q.jPath (n+1) f (0 : Fin (n+1)).castSucc.succ at hr
      simpa only [Pat.jPath, chain, Fin.cons_succ, Fin.snoc_castSucc, Sum.inr.injEq,
        Prod.mk.injEq, and_true] using hr
  | succ j =>
    simpa only [← Fin.succ_castSucc, Pat.jPath, chain, Fin.cons_succ, Fin.snoc_castSucc,
      Sum.inr.injEq, Prod.mk.injEq, and_true] using hl

private theorem ends_inj (P : Root R U E) (k : ℕ) : Function.Injective (ends P k) := by
  rintro (⟨e,i⟩ | u) (⟨f,j⟩ | v) he
  · have hl := congrArg Prod.fst he
    have hr := congrArg Prod.snd he
    obtain rfl : i = j := Fin.ext (by
      simpa only [ends, (along _ _ _ _).1, Fin.val_castSucc] using congrArg (level P.toPat k) hl)
    obtain rfl := segment_inj P.toPat k i hl hr
    rfl
  · have h := congrArg (fun p => level P.toPat k (Prod.snd p)) he
    change level P.toPat k (P.toPat.jPath k e i.succ) = k+2 at h
    rw [(along _ _ _ _).1, Fin.val_succ] at h
    omega
  · have h := congrArg (fun p => level P.toPat k (Prod.snd p)) he
    change k+2 = level P.toPat k (P.toPat.jPath k f j.succ) at h
    rw [(along _ _ _ _).1, Fin.val_succ] at h
    omega
  · exact congrArg Sum.inr (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj (congrArg Prod.fst he))))

private def Private (x : Vert R U E k) : Prop := ∃ z, x = .inr z

private theorem ends_private (P : Root R U E) (k : ℕ) (d : Edge U E k) :
    Private (pack (ends P k d).1) ∨ Private (pack (ends P k d).2) := by
  rcases d with (⟨e,i⟩ | u)
  · cases i using Fin.cases with
    | zero =>
      cases k with
      | zero =>
        rcases P.privEnd e with ⟨u,hu⟩ | ⟨u,hu⟩
        · left; refine ⟨.inl u, ?_⟩
          change pack (.inr (.inl (P.l e))) = _
          rw [hu]; rfl
        · right; refine ⟨.inl u, ?_⟩
          change pack (.inr (.inl (P.r e))) = _
          rw [hu]; rfl
      | succ n =>
        right; refine ⟨.inr (e,0), ?_⟩
        change pack (P.toPat.jPath (n+1) e (0 : Fin (n+1)).castSucc.succ) = _
        rw [Pat.jPath, chain, Fin.cons_succ, Fin.snoc_castSucc]; rfl
    | succ j =>
      left; refine ⟨.inr (e,j), ?_⟩
      change pack (P.toPat.jPath k e j.succ.castSucc) = _
      rw [← Fin.succ_castSucc, Pat.jPath, chain, Fin.cons_succ, Fin.snoc_castSucc]; rfl
  · exact Or.inl ⟨.inl u, rfl⟩

private def orient {X : Type} (s : X → Bool) (p : X × X) := if s p.1 then p.swap else p

private theorem orient_sides {X : Type} (s : X → Bool) (p : X × X) (h : s p.2 = !(s p.1)) :
    s (orient s p).1 = false ∧ s (orient s p).2 = true := by
  cases hs : s p.1 <;> simp [orient, hs, h]

private theorem orient_inj {X : Type} (s : X → Bool) (l : X → ℕ) {p q : X × X}
    (hp : l p.1 < l p.2) (hq : l q.1 < l q.2) (he : orient s p = orient s q) : p = q := by
  let recover (v : X × X) := if l v.1 < l v.2 then v else v.swap
  have undo (v : X × X) (hv : l v.1 < l v.2) : recover (orient s v) = v := by
    cases hs : s v.1 <;> simp [recover, orient, hs, hv, Nat.not_lt_of_ge hv.le]
  exact (undo p hp).symm.trans ((congrArg recover he).trans (undo q hq))

private def ordered (P : Root R U E) (k : ℕ) (d : Edge U E k) :=
  orient (side P.toPat k) (ends P k d)

end Transform

open Transform in
/-- The rooted transformation with `k` private internal vertices per old edge.
The left and right endpoints of each new edge are in false/true order. -/
def Root.transform {R U E : Type} (P : Root R U E) (k : ℕ) :
    Root (Bool ⊕ R) (U ⊕ E × Fin k) ((E × Fin (k+1)) ⊕ U) where
  l d := pack (ordered P k d).1
  r d := pack (ordered P k d).2
  side x := side P.toPat k (pack.symm x)
  sl d := by rw [Equiv.symm_apply_apply]; exact (orient_sides _ _ (ends_color P k d)).1
  sr d := by rw [Equiv.symm_apply_apply]; exact (orient_sides _ _ (ends_color P k d)).2
  uniq := by
    intro d d' he
    apply ends_inj P k
    apply orient_inj _ _ (ends_lt P k d) (ends_lt P k d')
    exact Prod.ext (pack.injective (congrArg Prod.fst he)) (pack.injective (congrArg Prod.snd he))
  privEnd d := by
    have h := ends_private P k d
    cases hs : side P.toPat k (ends P k d).1
    · simpa only [Private, ordered, orient, hs, Bool.false_eq_true, if_false] using h
    · simpa only [Private, ordered, orient, hs, if_true, Prod.fst_swap, Prod.snd_swap] using h.symm

namespace Transform

/-- Number of nonroots after the transformation. -/
theorem card_nonroots (U E : Type) [Fintype U] [Fintype E] (k : ℕ) :
    Fintype.card (U ⊕ E × Fin k) = Fintype.card U + k * Fintype.card E := by
  simp [Nat.mul_comm]

/-- Number of edges after the transformation. -/
theorem card_edges (U E : Type) [Fintype U] [Fintype E] (k : ℕ) :
    Fintype.card ((E × Fin (k+1)) ⊕ U) = Fintype.card U + (k+1) * Fintype.card E := by
  simp [Nat.add_comm, Nat.mul_comm]

variable {R U V E W : Type} {k h n : ℕ} {G : SimpleGraph W} {c : W → Bool}

private def shade (b s : Bool) : Bool := if s then !b else b

private theorem shade_not (b s : Bool) : shade b (!s) = !(shade b s) := by
  cases s <;> cases b <;> rfl

private theorem path_color {p : Seq W n} (hc : Proper G c)
    (hs : ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)) (b : Bool) (h₀ : c (p 0) = b)
    (i : Fin (n+1)) : c (p i) = shade b i.val.bodd := by
  induction i using Fin.induction with
  | zero => simpa [shade] using h₀
  | succ i ih =>
    rw [Bool.eq_not_of_ne (hc (hs i)).symm, ih, Fin.val_castSucc, Fin.val_succ,
      Nat.bodd_succ, shade_not]

/-- Properness in the *full* `J` fixes the colors up to one flip. The left
anchor fixes the start of every chain. Following just one chain to its end
also fixes the right anchor, even if it will lose all of its edges. -/
private theorem witness_colors (Q : Pat V E) (e₀ : E) (f : JV V E k ↪ W) (hc : Proper G c)
    (ha : ∀ v, G.Adj (f (.inl (Q.side v))) (f (.inr (.inl v))))
    (hs : ∀ e (i : Fin (k+1)), G.Adj (f (Q.jPath k e i.castSucc)) (f (Q.jPath k e i.succ))) :
    ∃ b : Bool, ∀ x, c (f x) = shade b (side Q k x) := by
  let b := !(c (f (.inl false)))
  have branch (v : V) : c (f (.inr (.inl v))) = !(c (f (.inl (Q.side v)))) :=
    Bool.eq_not_of_ne (hc (ha v)).symm
  have atPos (e : E) (i : Fin (k+2)) : c (f (Q.jPath k e i)) = shade b i.val.bodd :=
    path_color (p := f ∘ Q.jPath k e) hc (hs e) b (by
      simpa only [Function.comp_apply, Pat.jPath, chain, Fin.cons_zero, b, Q.sl] using
        branch (Q.l e)) i
  have lastColor : c (f (.inr (.inl (Q.r e₀)))) = shade b (k+1).bodd := by
    simpa only [Pat.jPath, chain, Fin.cons_last, Fin.snoc_last, Fin.val_last] using
      atPos e₀ (Fin.last (k+1))
  have anchor (a : Bool) : c (f (.inl a)) = shade b (!(branchLevel k a).bodd) := by
    cases a with
    | false => simp [branchLevel, shade, b]
    | true =>
      have h := Bool.eq_not_of_ne (hc (ha (Q.r e₀)))
      rw [Q.sr, lastColor] at h
      exact h.trans (shade_not b (k+1).bodd).symm
  refine ⟨b, ?_⟩
  rintro (a | (v | ⟨e,i⟩))
  · exact anchor a
  · change _ = shade b (branchLevel k (Q.side v)).bodd
    rw [branch, anchor, shade_not, Bool.not_not]
  · simpa only [Pat.jPath, chain, Fin.cons_succ, Fin.snoc_castSucc, Fin.val_succ,
      Fin.val_castSucc, side] using atPos e i.castSucc.succ

private abbrev PowerV (R U : Type) (h : ℕ) := R ⊕ Fin h × U

/-- Match the power's vertex slots with those of the full `J` of the old
power. Anchors and old roots are shared; both kinds of private slot carry
the copy number. -/
private def slots : PowerV (Bool ⊕ R) (U ⊕ E × Fin k) h ≃ JV (PowerV R U h) (Fin h × E) k where
  toFun
    | .inl (.inl a) => .inl a
    | .inl (.inr r) => .inr (.inl (.inl r))
    | .inr (t, .inl u) => .inr (.inl (.inr (t,u)))
    | .inr (t, .inr (e,i)) => .inr (.inr ((t,e),i))
  invFun
    | .inl a => .inl (.inl a)
    | .inr (.inl (.inl r)) => .inl (.inr r)
    | .inr (.inl (.inr (t,u))) => .inr (t, .inl u)
    | .inr (.inr ((t,e),i)) => .inr (t, .inr (e,i))
  left_inv := by rintro ((a | r) | ⟨t,(u | ⟨e,i⟩)⟩) <;> rfl
  right_inv := by rintro (a | ((r | ⟨t,u⟩) | ⟨⟨t,e⟩,i⟩)) <;> rfl

private def inCopy (t : Fin h) : JV (R ⊕ U) E k → JV (PowerV R U h) (Fin h × E) k
  | .inl a => .inl a
  | .inr (.inl v) => .inr (.inl (powMap t v))
  | .inr (.inr (e,i)) => .inr (.inr ((t,e),i))

private theorem slots_copy (t : Fin h) (x : JV (R ⊕ U) E k) :
    slots (powMap t (pack x)) = inCopy t x := by
  rcases x with (a | ((r | u) | ⟨e,i⟩)) <;> rfl

private theorem copy_path (P : Root R U E) (t : Fin h) (e : E) :
    inCopy t ∘ P.toPat.jPath k e = (P.power h).jPath k (t,e) := by
  unfold Pat.jPath chain
  rw [Fin.comp_cons, Fin.comp_snoc]; rfl

private theorem slots_side (P : Root R U E) (x : PowerV (Bool ⊕ R) (U ⊕ E × Fin k) h) :
    side (P.power h) k (slots x) = ((P.transform k).power h).side x := by
  rcases x with ((a | r) | ⟨t,(u | ⟨e,i⟩)⟩) <;> rfl

private theorem orient_adj {X : Type} (f : X → W) (s : X → Bool) (p : X × X)
    (hp : G.Adj (f p.1) (f p.2)) : G.Adj (f (orient s p).1) (f (orient s p).2) := by
  cases hs : s p.1 with
  | false => simpa only [orient, hs, Bool.false_eq_true, if_false] using hp
  | true => simpa only [orient, hs, if_true, Prod.fst_swap, Prod.snd_swap] using hp.symm

end Transform

open Transform in
/-- Restrict a full anchored witness to an occurrence of the transformed
power. A positive power of a pattern with an edge has both old sides
represented in the full witness. -/
theorem Root.transform_occ {R U E W : Type} [Nonempty E] (P : Root R U E) (k h : ℕ)
    (hh : 1 ≤ h) {G : SimpleGraph W} {c : W → Bool} (hJ : (P.power h).JFound k G)
    (hc : Proper G c) : ((P.transform k).power h).Occ G c := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  obtain ⟨f,ha,hs⟩ := hJ
  obtain ⟨b,hcol⟩ := witness_colors (P.power h) (⟨0,hh⟩,e₀) f hc ha hs
  refine ⟨slots.toEmbedding.trans f, b, ?_, ?_⟩
  · intro x
    change c (f (slots x)) = shade b (((P.transform k).power h).side x)
    rw [← slots_side]; exact hcol _
  · rintro ⟨t,d⟩
    change G.Adj (f (slots (powMap t (pack (ordered P k d).1))))
      (f (slots (powMap t (pack (ordered P k d).2))))
    rw [slots_copy, slots_copy]
    apply orient_adj (f ∘ inCopy t) (side P.toPat k) (ends P k d)
    rcases d with (⟨e,i⟩ | u)
    · change G.Adj (f ((inCopy t ∘ P.toPat.jPath k e) i.castSucc))
        (f ((inCopy t ∘ P.toPat.jPath k e) i.succ))
      rw [copy_path]; exact hs _ _
    · exact (ha (.inr (t,u))).symm

/-- An upper bound for the full anchored replacement bounds every positive
transformed power with the same exponent and the same constant. -/
theorem Root.transform_upper {R U E : Type} [Nonempty E] (P : Root R U E) (k h : ℕ)
    (hh : 1 ≤ h) {η : ℝ} (hJ : UpperJ (P.power h) k η) :
    ((P.transform k).power h).Upper (1+η) := by
  obtain ⟨C,hC,hbound⟩ := hJ
  refine ⟨C,hC,?_⟩
  intro W inst G c hc hfree
  exact hbound W G c hc (fun hj => hfree (P.transform_occ k h hh hj hc))

end
end E571
