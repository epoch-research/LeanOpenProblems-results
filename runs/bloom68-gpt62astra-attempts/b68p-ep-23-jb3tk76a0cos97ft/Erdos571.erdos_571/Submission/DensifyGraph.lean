import Submission.Erdos571CleanReindex

/-!
# The two graphs in densification

`cone F c` is the full two-anchor extension `F(1)`: each anchor is joined
to one entire colour class, and the anchors are adjacent. `stepGraph G R c`
is its rooted version with all edges between roots removed. We keep only
anchors that meet a nonroot, so connectivity is preserved even if every
nonroot has the same colour. Clean powers of this latter graph embed into
the full two-anchor extension of the *old power*.
-/

namespace E571.Densify
open SimpleGraph Finset Erdos571Clean
noncomputable section

variable {V : Type*}

/-- A Boolean bipartition, without imposing an orientation on copies. -/
def Proper (F : SimpleGraph V) (c : V → Bool) : Prop := ∀ ⦃v w⦄, F.Adj v w → c v ≠ c w

theorem exists_proper {F : SimpleGraph V} (h : F.IsBipartite) : ∃ c, Proper F c := by
  obtain ⟨f⟩ := h
  exact ⟨finTwoEquiv ∘ f, fun _ _ ha he => f.valid ha (finTwoEquiv.injective he)⟩

theorem Proper.bipartite {F : SimpleGraph V} {c : V → Bool} (h : Proper F c) : F.IsBipartite := by
  simpa using (Coloring.mk c (fun ha => h ha) : F.Coloring Bool).colorable

/-- An anchor named `s` is joined to colour `s` (and is itself on side `!s`). -/
def cone (F : SimpleGraph V) (c : V → Bool) : SimpleGraph (V ⊕ Bool) where
  Adj
    | .inl v, .inl w => F.Adj v w
    | .inl v, .inr s | .inr s, .inl v => c v = s
    | .inr s, .inr t => s ≠ t
  symm := ⟨by rintro (v|s) (w|t) h; exacts [h.symm,h,h,Ne.symm h]⟩
  loopless := ⟨by rintro (v|s); exacts [F.loopless.irrefl _,fun h => h rfl]⟩

/-- The bipartition extends across the two new vertices. -/
theorem cone_proper {F : SimpleGraph V} {c : V → Bool} (hp : Proper F c) :
    Proper (cone F c) (Sum.elim c (!·)) := by
  rintro (v|s) (w|t) h
  · exact hp h
  · change c v ≠ !t; change c v = t at h; rw [h]; cases t <;> decide
  · change (!s) ≠ c w; change c w = s at h; rw [h]; cases s <;> decide
  · change s ≠ t at h; change (!s) ≠ (!t); simpa using h

theorem cone_connected (F : SimpleGraph V) (c : V → Bool) : (cone F c).Connected := by
  have both (s : Bool) : (cone F c).Reachable (.inr false) (.inr s) := by
    cases s
    · exact Reachable.refl _
    · exact Adj.reachable (G := cone F c) (by decide : false ≠ true)
  have all (z : V ⊕ Bool) : (cone F c).Reachable (.inr false) z := by
    cases z with
    | inl v => exact (both (c v)).trans (Adj.reachable (G := cone F c) (u := .inr (c v)) (v := .inl v) rfl)
    | inr s => exact both s
  exact (connected_iff_exists_forall_reachable _).mpr ⟨_,all⟩

/-- Which of the new root names actually support an edge after deletion? -/
abbrev Cap (R : Finset V) (c : V → Bool) := {s : Bool // ∃ v, v ∉ R ∧ c v = s}

noncomputable instance (R : Finset V) (c : V → Bool) : Fintype (Cap R c) := Fintype.ofFinite _

/-- The eligible rooted extension. In particular, no edge joins a pair of new roots. -/
def stepGraph (G : SimpleGraph V) (R : Finset V) (c : V → Bool) : SimpleGraph (V ⊕ Cap R c) where
  Adj
    | .inl v, .inl w => G.Adj v w
    | .inl v, .inr s | .inr s, .inl v => v ∉ R ∧ c v = s.val
    | .inr _, .inr _ => False
  symm := ⟨by rintro (v|s) (w|t) h; exacts [h.symm,h,h,h]⟩
  loopless := ⟨by rintro (v|s); exacts [G.loopless.irrefl _,id]⟩

open scoped Classical in
def stepRoots (R : Finset V) (c : V → Bool) : Finset (V ⊕ Cap R c) := R.disjSum univ

private def oldCopy (G : SimpleGraph V) (R : Finset V) (c : V → Bool) : G.Copy (stepGraph G R c) where
  toHom := ⟨Sum.inl,fun h => h⟩
  injective' := Sum.inl_injective

theorem step_connected {G : SimpleGraph V} (R : Finset V) (c : V → Bool) (h : G.Connected) :
    (stepGraph G R c).Connected := by
  let v₀ := h.nonempty.some
  have reach (z : V ⊕ Cap R c) : (stepGraph G R c).Reachable (.inl v₀) z := by
    cases z with
    | inl v => exact (h.preconnected v₀ v).map (oldCopy G R c).toHom
    | inr s =>
      obtain ⟨v,hv,hc⟩ := s.property
      exact ((h.preconnected v₀ v).map (oldCopy G R c).toHom).trans
        (Adj.reachable (G := stepGraph G R c) (u := .inl v) (v := .inr s) ⟨hv,hc⟩)
  exact (connected_iff_exists_forall_reachable _).mpr ⟨_,reach⟩

theorem step_bipartite {G : SimpleGraph V} (R : Finset V) {c : V → Bool} (hp : Proper G c) :
    (stepGraph G R c).IsBipartite := by
  apply Proper.bipartite (c := Sum.elim c (fun s => !s.val))
  rintro (v|s) (w|t) h
  · exact hp h
  · change c v ≠ !t.val; rw [h.2]; cases t.val <;> decide
  · change (!s.val) ≠ c w; rw [h.2]; cases s.val <;> decide
  · exact h.elim

theorem step_independent {G : SimpleGraph V} {R : Finset V} (c : V → Bool) (hi : G.IsIndepSet R) :
    (stepGraph G R c).IsIndepSet (stepRoots R c) := by
  rintro (v|s) hv (w|t) hw hne h
  · exact hi (inl_mem_disjSum.mp hv) (inl_mem_disjSum.mp hw) (fun he => hne (congrArg Sum.inl he)) h
  · exact h.1 (inl_mem_disjSum.mp hv)
  · exact h.1 (inl_mem_disjSum.mp hw)
  · exact h

theorem step_roots_nonempty {R : Finset V} (c : V → Bool) (h : R.Nonempty) : (stepRoots R c).Nonempty :=
  let ⟨v,hv⟩ := h; ⟨.inl v,inl_mem_disjSum.mpr hv⟩

open scoped Classical in
theorem step_nonroot_count [Fintype V] (R : Finset V) (c : V → Bool) :
    Fintype.card (V ⊕ Cap R c) - #(stepRoots R c) = Fintype.card V - #R := by
  simp only [stepRoots, card_disjSum, card_univ, Fintype.card_sum]
  convert! Nat.add_sub_add_right (Fintype.card V) (Fintype.card (Cap R c)) (#R) using 1

private def newName (R : Finset V) (c : V → Bool) (v : {v // v ∉ R}) : Cap R c :=
  ⟨c v, v,v.property,rfl⟩

private def edgeCode (G : SimpleGraph V) (R : Finset V) (c : V → Bool) :
    G.edgeSet ⊕ {v // v ∉ R} → (stepGraph G R c).edgeSet
  | .inl e => (oldCopy G R c).mapEdgeSet e
  | .inr v => ⟨s(Sum.inl v.val, Sum.inr (newName R c v)), v.property, rfl⟩

private theorem edgeCode_bijective (G : SimpleGraph V) (R : Finset V) (c : V → Bool) :
    Function.Bijective (edgeCode G R c) := by
  have sep (e : G.edgeSet) (v : {v // v ∉ R}) : edgeCode G R c (.inl e) ≠ edgeCode G R c (.inr v) := by
    rcases e with ⟨z,hz⟩
    induction z using Sym2.ind with
    | _ x y =>
      intro he
      have h := congrArg Subtype.val he
      change s(Sum.inl x, Sum.inl y) = s(Sum.inl v.val, Sum.inr (newName R c v)) at h
      simp at h
  constructor
  · rintro (e|v) (f|w) h
    · exact congrArg Sum.inl ((oldCopy G R c).mapEdgeSet.injective h)
    · exact (sep _ _ h).elim
    · exact (sep _ _ h.symm).elim
    · apply congrArg Sum.inr; apply Subtype.ext
      have he := congrArg Subtype.val h
      change s(Sum.inl v.val, Sum.inr (newName R c v)) = s(Sum.inl w.val, Sum.inr (newName R c w)) at he
      exact (by simpa [Sym2.eq_iff] using he : v.val = w.val ∧ _) |>.1
  · rintro ⟨z,hz⟩
    induction z using Sym2.ind with
    | _ x y =>
      rcases x with v|s <;> rcases y with w|t
      · exact ⟨.inl ⟨s(v,w),hz⟩,rfl⟩
      · change v ∉ R ∧ c v = t.val at hz
        exact ⟨.inr ⟨v,hz.1⟩,Subtype.ext (congrArg (fun s' => s(Sum.inl v, Sum.inr s')) (Subtype.ext hz.2))⟩
      · change w ∉ R ∧ c w = s.val at hz
        exact ⟨.inr ⟨w,hz.1⟩,Subtype.ext ((congrArg (fun s' => s(Sum.inl w, Sum.inr s')) (Subtype.ext hz.2)).trans Sym2.eq_swap)⟩
      · exact False.elim hz

open scoped Classical in
/-- Exactly one extra edge for each nonroot, with no extra root-root edge. -/
theorem step_edge_count [Fintype V] (G : SimpleGraph V) (R : Finset V) (c : V → Bool) :
    #(stepGraph G R c).edgeFinset = (Fintype.card V - #R) + #G.edgeFinset := by
  have h := Fintype.card_congr (Equiv.ofBijective _ (edgeCode_bijective G R c))
  rw [Fintype.card_sum, G.card_edgeSet, Fintype.card_subtype_compl (· ∈ R), Fintype.card_coe,
    (stepGraph G R c).card_edgeSet, add_comm] at h
  exact h.symm

private def oldNonroot (R : Finset V) (c : V → Bool) :
    {z // z ∉ stepRoots R c} → {v // v ∉ R}
  | ⟨.inl v,h⟩ => ⟨v, fun hv => h (inl_mem_disjSum.mpr hv)⟩
  | ⟨.inr s,h⟩ => (h (inr_mem_disjSum.mpr (mem_univ s))).elim

private def powerMap (R : Finset V) (c : V → Bool) {t : ℕ} :
    RootPowerVertex (stepRoots R c) t → RootPowerVertex R t ⊕ Bool
  | .inl ⟨.inl v,h⟩ => .inl (.inl ⟨v, inl_mem_disjSum.mp h⟩)
  | .inl ⟨.inr s,_⟩ => .inr s.val
  | .inr (i,v) => .inl (.inr (i, oldNonroot R c v))

private lemma powerMap_injective (R : Finset V) (c : V → Bool) (t : ℕ) :
    Function.Injective (powerMap R c (t := t)) := by
  rintro (⟨(v|s),h⟩ | ⟨i,⟨(v|s),h⟩⟩) (⟨(w|q),h'⟩ | ⟨j,⟨(w|q),h'⟩⟩) he <;>
    first
    | exact (h (inr_mem_disjSum.mpr (mem_univ _))).elim
    | exact (h' (inr_mem_disjSum.mpr (mem_univ _))).elim
    | simp_all [powerMap,oldNonroot,Subtype.ext_iff]

private lemma powerMap_slice_left (R : Finset V) (c : V → Bool) {t : ℕ} (i : Fin t) (v : V) :
    powerMap R c (rootSlice (stepRoots R c) i (.inl v)) = .inl (rootSlice R i v) := by
  classical
  by_cases hv : v ∈ R <;> simp [stepRoots, rootSlice, hv, powerMap, oldNonroot]

private lemma powerMap_slice_right (R : Finset V) (c : V → Bool) {t : ℕ} (i : Fin t) (s : Cap R c) :
    powerMap R c (rootSlice (stepRoots R c) i (.inr s)) = .inr s.val := by
  classical
  simp [stepRoots, rootSlice, powerMap]

/-- For each fixed power, the **same two** anchor names suffice for all slices. -/
theorem step_power_contained (G : SimpleGraph V) (R : Finset V) (c : V → Bool) (t : ℕ) :
    cleanPower (stepGraph G R c) (stepRoots R c) t ⊑ cone (cleanPower G R t) (c ∘ rootForget) := by
  refine ⟨⟨⟨powerMap R c,?_⟩,powerMap_injective R c t⟩⟩
  rintro _ _ ⟨i,(v|s),(w|q),h,rfl,rfl⟩ <;>
    simp only [powerMap_slice_left,powerMap_slice_right]
  · exact ⟨i,v,w,h,rfl,rfl⟩
  · exact (congrArg c (rootForget_slice R i v)).trans h.2
  · exact (congrArg c (rootForget_slice R i w)).trans h.2
  · exact False.elim h

/-- The colouring of the old graph is a proper colouring on every power. -/
theorem proper_power {G : SimpleGraph V} {c : V → Bool} (hp : Proper G c) (R : Finset V) (t : ℕ) :
    Proper (cleanPower G R t) (c ∘ rootForget) := by
  rintro _ _ ⟨i,v,w,h,rfl,rfl⟩
  simpa only [Function.comp_apply,rootForget_slice] using hp h

theorem connected_power {G : SimpleGraph V} {R : Finset V} (hc : G.Connected) (hr : R.Nonempty)
    {t : ℕ} (ht : 0 < t) : (cleanPower G R t).Connected := by
  obtain ⟨r,hr⟩ := hr
  let f (i : Fin t) : G →g cleanPower G R t := ⟨rootSlice R i, fun {v w} h => ⟨i,v,w,h,rfl,rfl⟩⟩
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨.inl ⟨r,hr⟩,?_⟩
  have mapped (i : Fin t) (w : V) : (cleanPower G R t).Reachable (rootSlice R i r) (rootSlice R i w) := (hc r w).map (f i)
  rintro (⟨w,hw⟩ | ⟨i,⟨w,hw⟩⟩)
  · simpa [rootSlice,hr,hw] using mapped ⟨0,ht⟩ w
  · simpa [rootSlice,hr,hw] using mapped i w

end
end E571.Densify
