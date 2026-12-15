import Mathlib

/-!
## Prescribing an edge in a copy

Fix an edge of a pattern P. Except for at most `2^(2*r+2) ex(n,P)` host edges,
we can place the fixed edge on the host edge with a prescribed orientation,
even if an adversary then rules out `r` vertices away from it. The orientation
is chosen before these vertices are known. The estimate holds in every host.
-/

open SimpleGraph Finset

namespace Erdos713

variable {V W : Type*} {P : SimpleGraph W} {G : SimpleGraph V}
    {x y : W} {u v : V} {z : Sym2 V} {r : ℕ}

/-- An oriented edge supporting a copy even after avoiding any `r` other vertices. -/
def Along (P : SimpleGraph W) (x y : W) (G : SimpleGraph V) (u v : V) (r : ℕ) :=
  ∀ S : Finset V, S.card ≤ r → u ∉ S → v ∉ S →
    ∃ f : P.Copy G, f x = u ∧ f y = v ∧ ∀ i, f i ∉ S

/-- One of the two orientations works. -/
def Usable (P : SimpleGraph W) (x y : W) (G : SimpleGraph V) (z : Sym2 V) (r : ℕ) :=
  ∃ u v, s(u,v) = z ∧ Along P x y G u v r

lemma usable_iff : Usable P x y G s(u,v) r ↔ Along P x y G u v r ∨ Along P x y G v u r := by
  constructor
  · rintro ⟨a,b,h,ha⟩
    rcases Sym2.eq_iff.mp h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact Or.inl ha
    · exact Or.inr ha
  · rintro (h | h)
    · exact ⟨_,_,rfl,h⟩
    · exact ⟨_,_,Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩),h⟩

variable [DecidableEq V]

private lemma blocked (h : ¬ Usable P x y G z r) :
    ∃ A : Finset V, A.card ≤ 2*r ∧ Disjoint z.toFinset A ∧
      ∀ f : P.Copy G, s(f x,f y) = z → ∃ i, f i ∈ A := by
  induction z using Sym2.inductionOn with
  | _ a b =>
    rw [usable_iff, not_or, Along, Along] at h
    push Not at h
    obtain ⟨⟨S,hs,ha,hb,h⟩,T,ht,hb',ha',h'⟩ := h
    refine ⟨S ∪ T, (card_union_le ..).trans (by omega), disjoint_left.mpr ?_, ?_⟩
    · intro t ht
      rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp ht) with rfl|rfl
      · exact notMem_union.mpr ⟨ha,ha'⟩
      · exact notMem_union.mpr ⟨hb,hb'⟩
    · intro f hf
      rcases Sym2.eq_iff.mp hf with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · obtain ⟨i,hi⟩ := h f h₁ h₂
        exact ⟨i,mem_union_left _ hi⟩
      · obtain ⟨i,hi⟩ := h' f h₁ h₂
        exact ⟨i,mem_union_right _ hi⟩

variable [Fintype V] [Fintype W]

/-- Isolated vertices can be placed away from a forbidden set. -/
lemma avoid_isolates (f : P.Copy G) (B : Finset V)
    (hn : Fintype.card W + B.card ≤ Fintype.card V)
    (ha : ∀ w ∈ P.support, f w ∉ B) :
    ∃ g : P.Copy G, (∀ w ∈ P.support, g w = f w) ∧ ∀ w, g w ∉ B := by
  classical
  let T (w : W) : Finset V := if w ∈ P.support then {f w} else univ \ B
  have ht (S : Finset W) : S.card ≤ (S.biUnion T).card := by
    by_cases h : ∀ w ∈ S, w ∈ P.support
    · rw [← card_image_of_injective _ f.injective]
      apply card_le_card
      intro v hv
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
      exact mem_biUnion.mpr ⟨w,hw,by simp [T,h w hw]⟩
    · push Not at h
      obtain ⟨w,hw,h⟩ := h
      apply le_trans _ (card_le_card (subset_biUnion_of_mem T hw))
      rw [show T w = univ \ B from if_neg h, card_sdiff_of_subset (subset_univ _), card_univ]
      have := card_le_univ S
      omega
  obtain ⟨g,hg,hg'⟩ := (all_card_le_biUnion_card_iff_exists_injective T).mp ht
  have he (w) (hw : w ∈ P.support) : g w = f w := by simpa [T,hw] using hg' w
  have hm : ∀ {i j}, P.Adj i j → G.Adj (g i) (g j) := by
    intro i j hij
    rw [he i (P.mem_support.mpr ⟨_,hij⟩),he j (P.mem_support.mpr ⟨_,hij.symm⟩)]
    exact f.toHom.map_adj hij
  refine ⟨⟨⟨g,hm⟩,hg⟩,he,fun w => ?_⟩
  change g w ∉ B
  by_cases hw : w ∈ P.support
  · exact (he w hw).symm ▸ ha w hw
  · simpa [T,hw] using hg' w

variable [DecidableRel G.Adj]

private lemma lift_away (D : Finset (Sym2 V)) (hD : D ⊆ G.edgeFinset)
    (f : P.Copy (fromEdgeSet ↑D)) (B : Finset V)
    (hn : Fintype.card W + B.card ≤ Fintype.card V)
    (ha : ∀ e ∈ D, Disjoint e.toFinset B) :
    ∃ g : P.Copy G, (∀ w ∈ P.support, g w = f w) ∧ ∀ w, g w ∉ B := by
  have hs : fromEdgeSet ↑D ≤ G := by
    intro a b hab
    exact mem_edgeFinset.mp (hD ((fromEdgeSet_adj _).mp hab).1)
  apply avoid_isolates ((Copy.ofLE _ _ hs).comp f) B hn
  intro w hw
  obtain ⟨i,hi⟩ := P.mem_support.mp hw
  have hd : s(f w,f i) ∈ D := ((fromEdgeSet_adj _).mp (f.toHom.map_adj hi)).1
  exact disjoint_left.mp (ha _ hd) (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))

open scoped Classical in
noncomputable def unfit (P : SimpleGraph W) (x y : W) (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) :=
  G.edgeFinset.filter fun z => ¬ Usable P x y G z r

omit [DecidableEq V] [Fintype W] in
lemma not_unfit (hz : z ∈ G.edgeFinset) (hu : z ∉ unfit P x y G r) : Usable P x y G z r := by
  classical
  by_contra h
  exact hu (mem_filter.mpr ⟨hz,h⟩)

/-- Rooted extension estimate. Select a random subset of the host; keep edges with
both ends selected but neither of the associated obstruction lists met. -/
theorem unfit_bound (hxy : P.Adj x y) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : Fintype.card W + 2*r ≤ Fintype.card V) :
    (unfit P x y G r).card ≤ 2^(2*r+2) * extremalNumber (Fintype.card V) P := by
  classical
  let E := unfit P x y G r
  have h (z : Sym2 V) : ∃ A : Finset V, A.card ≤ 2*r ∧ Disjoint z.toFinset A ∧
      (z ∈ E → ∀ f : P.Copy G, s(f x, f y) = z → ∃ i, f i ∈ A) := by
    by_cases hz : z ∈ E
    · obtain ⟨A,ha,hd,hh⟩ := blocked (mem_filter.mp hz).2
      exact ⟨A,ha,hd,fun _ => hh⟩
    · exact ⟨∅,by simp,by simp,fun he => (hz he).elim⟩
  choose B hb hd hr using h
  let R (z : Sym2 V) (S : Finset V) := z.toFinset ⊆ S ∧ Disjoint S (B z)
  let T := (univ : Finset V).powerset
  let n := Fintype.card V
  have hu (S : Finset V) : (E.bipartiteBelow R S).card ≤ extremalNumber n P := by
    let D := E.bipartiteBelow R S
    have hD : D ⊆ G.edgeFinset := fun z hz =>
      (mem_filter.mp ((mem_bipartiteBelow R).mp hz).1).1
    let J := fromEdgeSet (D : Set (Sym2 V))
    have hf : P.Free J := by
      rintro ⟨f⟩
      let e := s(f x, f y)
      have he : e ∈ D := ((fromEdgeSet_adj _).mp (f.toHom.map_adj hxy)).1
      obtain ⟨he',_,hd'⟩ := (mem_bipartiteBelow R).mp he
      have ha (z : Sym2 V) (hz : z ∈ D) : Disjoint z.toFinset (B e) :=
        Disjoint.mono_left ((mem_bipartiteBelow R).mp hz).2.1 hd'
      obtain ⟨g,hg,hg'⟩ := lift_away D hD f (B e)
        ((Nat.add_le_add_left (hb e) _).trans hn) ha
      have hx := hg x (P.mem_support.mpr ⟨_,hxy⟩)
      have hy := hg y (P.mem_support.mpr ⟨_,hxy.symm⟩)
      obtain ⟨i,hi⟩ := hr e he' g (by rw [hx,hy])
      exact hg' i hi
    suffices D ⊆ J.edgeFinset by
      apply (card_le_card this).trans
      convert! card_edgeFinset_le_extremalNumber hf using 3
    intro z hz
    rw [mem_edgeFinset, show J = fromEdgeSet ↑D from rfl, edgeSet_fromEdgeSet]
    exact ⟨hz,not_isDiag_of_mem_edgeFinset (hD hz)⟩
  have hl (z : Sym2 V) (hz : z ∈ E) :
      2^(n - (2*r+2)) ≤ (T.bipartiteAbove R z).card := by
    let A := univ \ (z.toFinset ∪ B z)
    have hA : n - (2*r+2) ≤ A.card := by
      have h₁ := z.card_toFinset_of_not_isDiag
        (not_isDiag_of_mem_edgeFinset (G := G) (mem_filter.mp hz).1)
      have := card_union_le z.toFinset (B z)
      unfold A n
      rw [card_sdiff_of_subset (subset_univ _),card_univ]
      have := hb z
      omega
    have hs (U : Finset V) (hu : U ∈ A.powerset) : Disjoint U (z.toFinset ∪ B z) :=
      disjoint_left.mpr fun _ ha => (mem_sdiff.mp (mem_powerset.mp hu ha)).2
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) hA).trans
    rw [← card_powerset]
    apply card_le_card_of_injOn (fun U => U ∪ z.toFinset)
    · intro U hU
      refine (mem_bipartiteAbove R).mpr ⟨mem_powerset.mpr (subset_univ _),subset_union_right,?_⟩
      exact disjoint_union_left.mpr ⟨(disjoint_union_right.mp (hs U hU)).2,hd z⟩
    · intro U hU W hW he
      have hu := (disjoint_union_right.mp (hs U hU)).1
      have hw := (disjoint_union_right.mp (hs W hW)).1
      rw [← union_sdiff_cancel_right hu,← union_sdiff_cancel_right hw]
      exact congrArg (· \ z.toFinset) he
  have hc : E.card * 2^(n - (2*r+2)) ≤ 2^n * extremalNumber n P := by
    rw [← smul_eq_mul, ← sum_const]
    apply (sum_le_sum hl).trans
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    simpa [T,n,smul_eq_mul] using
      sum_le_card_nsmul T (fun S => (E.bipartiteBelow R S).card) (extremalNumber n P) (fun S _ => hu S)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^(n-(2*r+2)))
  apply hc.trans
  rw [mul_right_comm, ← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

/-- With `x = y` only the first endpoint is prescribed. -/
def Placed (P : SimpleGraph W) (x y : W) (G : SimpleGraph V) (u v : V) (r : ℕ) :=
  ∀ S : Finset V, S.card ≤ r → u ∉ S → (x ≠ y → v ∉ S) →
    ∃ f : P.Copy G, f x = u ∧ (x ≠ y → f y = v) ∧ ∀ i, f i ∉ S

open scoped Classical in
noncomputable def defects (P : SimpleGraph W) (x y : W) (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) :=
  G.edgeFinset.filter fun z => ¬ ∃ u v, s(u,v) = z ∧ Placed P x y G u v r

omit [Fintype W] in
lemma not_defective (hz : s(u,v) ∈ G.edgeFinset) (hu : s(u,v) ∉ defects P x y G r) :
    Placed P x y G u v r ∨ Placed P x y G v u r := by
  classical
  by_contra h
  apply hu
  refine mem_filter.mpr ⟨hz,?_⟩
  rintro ⟨a,b,he,hp⟩
  rcases Sym2.eq_iff.mp he with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact h (Or.inl hp)
  · exact h (Or.inr hp)

/-- The same estimate is available for a one-vertex root, with at most `r*n`
extra exceptions. The root must not be isolated. -/
theorem defects_bound (hy : P.Adj x y ∨ (x = y ∧ x ∈ P.support))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : Fintype.card W + 2*r ≤ Fintype.card V) :
    (defects P x y G r).card ≤ 2^(2*r+2) * extremalNumber (Fintype.card V) P + Fintype.card V * r := by
  classical
  rcases hy with hxy | ⟨rfl,hx⟩
  · apply le_add_right ((card_le_card ?_).trans (unfit_bound hxy G hn))
    intro e he
    obtain ⟨he,ht⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨he,?_⟩
    rintro ⟨u,v,rfl,h⟩
    apply ht
    refine ⟨u,v,rfl,fun S hs hu hv => ?_⟩
    obtain ⟨f,hf,hf',ha⟩ := h S hs hu (hv hxy.ne)
    exact ⟨f,hf,fun _ => hf',ha⟩
  obtain ⟨t,hxt⟩ := P.mem_support.mp hx
  have hw (u : V) : ∃ B : Finset V, B.card ≤ r ∧
      ∀ v, Along P x t G u v r → v ∉ B → Placed P x x G u v r := by
    by_cases h : ∀ S : Finset V, S.card ≤ r → u ∉ S →
        ∃ f : P.Copy G, f x = u ∧ ∀ i, f i ∉ S
    · refine ⟨∅,by simp,fun _ _ _ S hs hu _ => ?_⟩
      obtain ⟨f,hf,ha⟩ := h S hs hu
      exact ⟨f,hf,by simp,ha⟩
    · push Not at h
      obtain ⟨S,hs,hu,hh⟩ := h
      refine ⟨S,hs,fun v hv hb => ?_⟩
      obtain ⟨f,hf,_,ha⟩ := hv S hs hu hb
      obtain ⟨i,hi⟩ := hh f hf
      exact (ha i hi).elim
  choose B hb ht using hw
  let C (u : V) := (B u).image (fun v => s(u,v))
  have hc : (univ.biUnion C).card ≤ Fintype.card V * r := by
    rw [← card_univ, ← smul_eq_mul, ← sum_const]
    exact card_biUnion_le.trans (sum_le_sum fun u _ => card_image_le.trans (hb u))
  refine le_trans (card_le_card ?_) <| (card_union_le ..).trans
    (Nat.add_le_add (unfit_bound hxt G hn) hc)
  intro e he
  obtain ⟨he,hp⟩ := mem_filter.mp he
  by_cases h : e ∈ unfit P x t G r
  · exact mem_union_left _ h
  obtain ⟨u,v,rfl,hf⟩ := not_unfit he h
  have hv : v ∈ B u := by
    by_contra hv
    exact hp ⟨u,v,rfl,ht u v hf hv⟩
  exact mem_union_right _ (mem_biUnion.mpr ⟨u,mem_univ _,mem_image.mpr ⟨v,hv,rfl⟩⟩)

/-- Force an entire copy disjoint from a bounded set. -/
lemma copy_outside (S : Finset V) (hn : Fintype.card W + S.card ≤ Fintype.card V)
    (he : extremalNumber (Fintype.card V) P + S.card * Fintype.card V < G.edgeFinset.card) :
    ∃ f : P.Copy G, ∀ w, f w ∉ S := by
  classical
  let C (u : V) := univ.image fun v => s(u,v)
  let D := G.edgeFinset \ S.biUnion C
  have hc : (S.biUnion C).card ≤ S.card * Fintype.card V := by
    rw [← smul_eq_mul, ← sum_const]
    exact card_biUnion_le.trans (sum_le_sum fun u _ => card_image_le.trans (le_of_eq card_univ))
  have hD : D ⊆ G.edgeFinset := sdiff_subset
  let J := fromEdgeSet (D : Set (Sym2 V))
  have hj : D ⊆ J.edgeFinset := by
    intro z hz
    rw [mem_edgeFinset, show J = fromEdgeSet ↑D from rfl, edgeSet_fromEdgeSet]
    exact ⟨hz,not_isDiag_of_mem_edgeFinset (hD hz)⟩
  have hlt : extremalNumber (Fintype.card V) P < D.card := by
    have hl : G.edgeFinset.card ≤ D.card + (S.biUnion C).card := card_le_card_sdiff_add_card
    omega
  have h' : P ⊑ J := by
    apply IsContained.of_extremalNumber_lt_card_edgeFinset
    convert! hlt.trans_le (card_le_card hj) using 3
  obtain ⟨f⟩ := h'
  have ha (e : Sym2 V) (hz : e ∈ D) : Disjoint e.toFinset S := by
    induction e using Sym2.inductionOn with
    | _ u v =>
      apply Finset.disjoint_left.mpr
      intro t ht ht'
      apply (mem_sdiff.mp hz).2
      apply mem_biUnion.mpr
      refine ⟨t,ht',?_⟩
      rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp ht) with rfl|rfl
      · exact mem_image.mpr ⟨v,mem_univ _,rfl⟩
      · exact mem_image.mpr ⟨u,mem_univ _,Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)⟩
  obtain ⟨g,_,hg⟩ := lift_away D hD f S hn ha
  exact ⟨g,hg⟩

end Erdos713
