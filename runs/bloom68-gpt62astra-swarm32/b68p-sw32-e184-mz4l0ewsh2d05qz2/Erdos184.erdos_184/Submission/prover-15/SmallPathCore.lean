import Submission.NestedPath

/-! # The triangular bipartite lift and nested path decomposition -/
noncomputable section
namespace Erdos184Aux.PathAux
open SimpleGraph Finset
open scoped Classical
variable {V : Type*}

private def triLift (G : SimpleGraph V) (r : V → ℕ) : SimpleGraph (Bool × V) where
  Adj x y := G.Adj x.2 y.2 ∧
    (x.1 = false ∧ y.1 = true ∧ r x.2 < r y.2 ∨ x.1 = true ∧ y.1 = false ∧ r y.2 < r x.2)
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨hx,hy,hh⟩ | ⟨hx,hy,hh⟩
    · exact .inr ⟨hy,hx,hh⟩
    · exact .inl ⟨hy,hx,hh⟩⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x.2 h.1⟩

private lemma tri_uniform {G : SimpleGraph V} {r : V → ℕ} {a b c d : Bool × V}
    (ha : (triLift G r).Adj a b) (hc : (triLift G r).Adj c d) (hac : a.2 = c.2) (hbd : b.2 = d.2) :
    a = c ∧ b = d := by
  have : a.1 = c.1 ∧ b.1 = d.1 := by
    have h₁ := ha.2
    have h₂ := hc.2
    rw [hac,hbd] at h₁
    rcases h₁ with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> rcases h₂ with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> grind
  exact ⟨Prod.ext this.1 hac, Prod.ext this.2 hbd⟩

private theorem tri_inj (G : SimpleGraph V) (r : V → ℕ) :
    Set.InjOn (Sym2.map Prod.snd) (triLift G r).edgeSet := by
  intro e he f hf h
  induction e using Sym2.ind with | h a b => ?_
  induction f using Sym2.ind with | h c d => ?_
  rcases Sym2.eq_iff.mp h with ⟨hac,hbd⟩ | ⟨had,hbc⟩
  · exact Sym2.eq_iff.mpr <| .inl (tri_uniform he hf hac hbd)
  · exact Sym2.eq_iff.mpr <| .inr (tri_uniform he (show (triLift G r).Adj c d from hf).symm had hbc)

private theorem exists_lift_edge (G : SimpleGraph V) (r : V → ℕ) (hr : Function.Injective r)
    (e : Sym2 V) (he : e ∈ G.edgeSet) :
    ∃ e' ∈ (triLift G r).edgeSet, Sym2.map Prod.snd e' = e := by
  induction e using Sym2.ind with | h a b => ?_
  have hab : G.Adj a b := he
  rcases lt_or_gt_of_ne (fun h ↦ hab.ne (hr h)) with h|h
  · exact ⟨s((false,a),(true,b)), ⟨hab, .inl ⟨rfl,rfl,h⟩⟩, rfl⟩
  · exact ⟨s((true,a),(false,b)), ⟨hab,.inr ⟨rfl,rfl,h⟩⟩, rfl⟩

private def code (r : V → ℕ) (n : ℕ) (x : Bool × V) := (if x.1 then n else 0) + r x.2
private def localR (r : V → ℕ) (n : ℕ) (x z : Bool × V) :=
  if x.1 then code r n z else 2 * n - code r n z

private theorem code_inj (r : V → ℕ) (n : ℕ) (hr : Function.Injective r) (hn : ∀ v, r v < n) :
    Function.Injective (code r n) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  have ha := hn a
  have hb := hn b
  cases x <;> cases y
  · exact Prod.ext rfl <| hr <| by simpa [code] using h
  · simp [code] at h; omega
  · simp [code] at h; omega
  · exact Prod.ext rfl <| hr <| by simpa [code] using h

private theorem local_inj (r : V → ℕ) (n : ℕ) (hr : Function.Injective r) (hn : ∀ v, r v < n)
    (x : Bool × V) : Function.Injective (localR r n x) := by
  intro z w h
  apply code_inj _ _ hr hn
  cases hx : x.1 <;> simp only [localR, hx, Bool.false_eq_true, ↓reduceIte] at h
  · have hz := hn z.2
    have hw := hn w.2
    simp only [code] at h ⊢
    split_ifs at * <;> omega
  · exact h

private theorem nested_step {G : SimpleGraph V} {n : ℕ} {r : V → ℕ} (hn : ∀ v, r v < n)
    {x y z : Bool × V} (hxy : (triLift G r).Adj x y) (hyz : (triLift G r).Adj y z)
    (hlt : localR r n y x < localR r n y z) :
    r x.2 < r z.2 ∧ r z.2 < r y.2 ∨ r y.2 < r z.2 ∧ r z.2 < r x.2 := by
  have hrx := hn x.2
  have hrz := hn z.2
  rcases hxy.2 with ⟨hx, hy, hxy'⟩ | ⟨hx, hy, hxy'⟩ <;>
    rcases hyz.2 with ⟨hy', hz, hyz'⟩ | ⟨hy', hz, hyz'⟩
  · simp_all
  · left
    exact ⟨by simpa [localR, code, hy, hx, hz] using hlt, hyz'⟩
  · right
    simp only [localR, code, hy, hx, hz, Bool.false_eq_true, ↓reduceIte] at hlt
    exact ⟨hyz', by omega⟩
  · simp_all

/-- Using an even-degree deletion and a permutation of bounded-descent flows on
the triangular lift, project its nested path decomposition back to the graph. -/
theorem paths_of_winding [Fintype V] (G : SimpleGraph V)
    (even_cut : ∀ L : SimpleGraph (Bool × V), ∃ B ⊆ L.edgeFinset,
       B.card ≤ Fintype.card (Bool × V) ∧ ∀ x, Even ((L.deleteEdges B).degree x))
    (wind : ∀ (K : SimpleGraph (Bool × V)), (∀ x, Even (K.degree x)) →
     ∀ (rank : (Bool × V) → (Bool × V) → ℕ), (∀ x, Function.Injective (rank x)) →
     ∃ (a b : K.edgeSet → (Bool × V)) (σ : Equiv.Perm K.edgeSet),
       (∀ e : K.edgeSet, s(a e, b e) = e.1) ∧ (∀ e, b e = a (σ e)) ∧
       Set.InjOn b {e | rank (b e) (b (σ e)) ≤ rank (b e) (a e)}) :
    ∃ (k : ℕ) (a b : Fin k → V) (p : ∀ i, G.Walk (a i) (b i)),
      k ≤ 2 * Fintype.card V ∧ (∀ i, (p i).IsPath) ∧
      (∀ v, (univ.filter (fun i ↦ a i = v)).card + (univ.filter (fun i ↦ b i = v)).card ≤ 4) ∧
      Pairwise (fun i j ↦ Disjoint (p i).edgeSet (p j).edgeSet) ∧
      (G.edgeSet \ ⋃ i, (p i).edgeSet).ncard ≤ 2 * Fintype.card V := by
  classical
  let r (v : V) := ((Fintype.equivFin V) v).val
  have hr : Function.Injective r := Fin.val_injective.comp (Fintype.equivFin V).injective
  let n := Fintype.card V
  have hn (v : V) : r v < n := ((Fintype.equivFin V) v).isLt
  let L := triLift G r
  obtain ⟨B, _, hcard, heven⟩ := even_cut L
  let K := L.deleteEdges B
  obtain ⟨a, b, σ, he, hco, hlocal⟩ := wind K (fun v ↦ by convert heven v using 2) (localR r n) (local_inj r n hr hn)
  have hmem (e : K.edgeSet) : e.val ∈ L.edgeSet := SimpleGraph.edgeSet_mono (L.deleteEdges_le B) e.property
  have hadj (e : K.edgeSet) : L.Adj (a e) (b e) := L.mem_edgeSet.mp (he e ▸ hmem e)
  let D : Nest.Data K.edgeSet G := {
    a := fun e ↦ (a e).2
    b := fun e ↦ (b e).2
    next := σ
    linked := fun e ↦ congrArg Prod.snd (hco e)
    adjacent := fun e ↦ (hadj e).1
    distinct := by
      intro e f h
      apply Subtype.ext
      apply tri_inj G r (hmem e) (hmem f)
      rw [← he e, ← he f]
      exact h
    rank := r
    bound := n
    bounded := fun v ↦ (hn v).le }
  have hmap (e : K.edgeSet) : D.edge e = Sym2.map Prod.snd e.val := by rw [← he e]; rfl
  have bad (e : K.edgeSet) (h : ¬D.Good e) : localR r n (b e) (b (σ e)) ≤ localR r n (b e) (a e) := by
    apply le_of_not_gt
    intro hh
    apply h
    exact nested_step hn (hadj e) ((hco e).symm ▸ hadj (σ e)) hh
  have cap (v : V) : (univ.filter (fun e ↦ D.b e = v ∧ ¬D.Good e)).card ≤ 2 := by
    rw [← Fintype.card_bool, ← card_univ]
    apply card_le_card_of_injOn (fun e ↦ (b e).1) (fun _ _ ↦ mem_univ _)
    intro e he' f hf' hh
    obtain ⟨hev, heb⟩ := (mem_filter.mp he').2
    obtain ⟨hfv, hfb⟩ := (mem_filter.mp hf').2
    exact hlocal (bad e heb) (bad f hfb) (Prod.ext hh (hev.trans hfv.symm))
  obtain ⟨k, aa, bb, p, hk, hp, hc, hd, hU⟩ := D.partition 2 cap
  refine ⟨k, aa, bb, p, hk, hp, hc, hd, ?_⟩
  rw [hU]
  have hss : G.edgeSet \ Set.range D.edge ⊆ (Sym2.map Prod.snd) '' (B : Set (Sym2 (Bool × V))) := by
    rintro e ⟨hg, hn⟩
    obtain ⟨f, hf, hfe⟩ := exists_lift_edge G r hr e hg
    by_cases hb : f ∈ B
    · exact ⟨f, hb, hfe⟩
    · exfalso
      apply hn
      have hfk : f ∈ K.edgeSet := by rw [L.edgeSet_deleteEdges]; exact ⟨hf,hb⟩
      exact ⟨⟨f,hfk⟩, (hmap _).trans hfe⟩
  calc
    _ ≤ _ := Set.ncard_le_ncard hss
    _ ≤ _ := Set.ncard_image_le
    _ = B.card := Set.ncard_coe_finset _
    _ ≤ Fintype.card (Bool × V) := hcard
    _ = 2 * Fintype.card V := by simp

end Erdos184Aux.PathAux
