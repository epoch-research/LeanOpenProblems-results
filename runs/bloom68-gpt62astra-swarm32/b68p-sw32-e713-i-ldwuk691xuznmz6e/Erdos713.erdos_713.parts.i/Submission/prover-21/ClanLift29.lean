import FormalConjecturesUtil

/-! # Lifting a bounded-point-degree configuration through dense metric clans

The finite estimates below are agnostic to the characteristic test used on the quotient.
The line assignment puts at most one representative in each point clan.  Duplicating the
line-to-port incidences within each port group simplifies all injectivity constraints.
-/

open SimpleGraph Finset Fintype Function
open scoped Classical BigOperators

namespace Erdos713.ClanLift

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- Every member of a large family of palettes has at least as many colors as there are palettes. -/
lemma choose_distinct {J : Type*} [Fintype J] (pal : J → Finset V)
    (h : ∀ j, Fintype.card J ≤ #(pal j)) : ∃ f : J ↪ V, ∀ j, f j ∈ pal j := by
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' pal).mp (by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | ⟨j,hj⟩
    · simp
    · exact S.card_le_univ.trans ((h j).trans (card_le_card (subset_biUnion_of_mem _ hj))))
  exact ⟨⟨f,hf⟩, hmem⟩

/-- A witness is generous for a clan if it misses at most one member in sixteen. -/
noncomputable def generous (G : SimpleGraph V) (C : Finset V) (v : V) : Prop :=
  16 * #(C \ G.neighborFinset v) ≤ #C

/-- The neighborhood of any basepoint with near-identical rows in `C` has many generous vertices. -/
theorem anchors (G : SimpleGraph V) (C : Finset V) (c : V) (H : ℕ) (hne : C.Nonempty)
    (hrows : ∀ x ∈ C, #(G.neighborFinset c \ G.neighborFinset x) ≤ H) :
    G.degree c ≤ #((G.neighborFinset c).filter (generous G C)) + 16*H := by
  let N := G.neighborFinset c
  let B := N.filter (fun v => ¬generous G C v)
  let R (x v : V) := ¬G.Adj v x
  have hlo (v : V) (hv : v ∈ B) : #C ≤ 16*#(C.bipartiteBelow R v) := by
    have h' := (mem_filter.mp hv).2
    unfold generous at h'
    have heq : C.bipartiteBelow R v = C \ G.neighborFinset v := by
      ext x; simp [R]
    rw [heq]
    omega
  have hup (x : V) (hx : x ∈ C) : #(B.bipartiteAbove R x) ≤ H := by
    refine (card_le_card (t := G.neighborFinset c \ G.neighborFinset x) ?_).trans (hrows x hx)
    intro v hv
    rw [mem_bipartiteAbove] at hv
    have h := hv
    exact mem_sdiff.mpr ⟨(mem_filter.mp h.1).1,fun z => h.2 ((mem_neighborFinset _ _ _).mp z).symm⟩
  have hcnt : #B*#C ≤ 16*(#C*H) := calc
    #B*#C = ∑ _v ∈ B, #C := by simp
    _ ≤ ∑ v ∈ B, 16*#(C.bipartiteBelow R v) := sum_le_sum hlo
    _ = 16*(∑ x ∈ C, #(B.bipartiteAbove R x)) := by
      rw [← Finset.mul_sum, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R]
    _ ≤ 16*(#C*H) := by
      grw [sum_le_sum hup]; simp
  have hB : #B ≤ 16*H := Nat.le_of_mul_le_mul_right
    (hcnt.trans_eq (by ring)) (card_pos.mpr hne)
  have hpartition := card_filter_add_card_filter_not (s := N) (generous G C)
  change #_ + #B = #(G.neighborFinset c) at hpartition
  rw [card_neighborFinset_eq_degree] at hpartition
  dsimp only [N] at hpartition
  omega

/-- All ports can be adjacent to *every* incident line representative at a point. -/
theorem room {U : Type*} (G : SimpleGraph V) (C E : Finset V) (B : Finset U) (lines : U → V)
    (a : V) (hrep : #(C ∩ E) ≤ 1) (hB : #B ≤ 3)
    (hline : ∀ l ∈ B, generous G C (lines l)) (ha : generous G C a)
    {t : ℕ} (ht : 4*(t+1) ≤ 3*#C) :
    t ≤ #((C \ E).filter fun x => G.Adj a x ∧ ∀ l ∈ B, G.Adj (lines l) x) := by
  let S := (C \ E).filter fun x => G.Adj a x ∧ ∀ l ∈ B, G.Adj (lines l) x
  let bad (y : V) := C \ G.neighborFinset y
  have hbad : C \ S ⊆ ((C ∩ E) ∪ bad a) ∪ B.biUnion (bad ∘ lines) := by
    intro x hx
    simp only [mem_sdiff, S, mem_filter, not_and] at hx
    by_cases he : x ∈ E
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx.1,he⟩))
    have hn := hx.2 ⟨hx.1,he⟩
    by_cases hax : G.Adj a x
    · have := hn hax
      push Not at this
      obtain ⟨l,hl,hx'⟩ := this
      exact mem_union_right _ (mem_biUnion.mpr ⟨l,hl,mem_sdiff.mpr ⟨hx.1,by simpa using hx'⟩⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hx.1,by simpa using hax⟩))
  have hsize : #(C \ S) ≤ #(C ∩ E) + #(bad a) + ∑ l ∈ B, #(bad (lines l)) :=
    (card_le_card hbad).trans ((card_union_le ..).trans (Nat.add_le_add (card_union_le ..) (card_biUnion_le ..)))
  have hline' : 16 * (∑ l ∈ B, #(bad (lines l))) ≤ 3 * #C := calc
    _ = ∑ l ∈ B, 16*#(bad (lines l)) := Finset.mul_sum ..
    _ ≤ ∑ _l ∈ B, #C := sum_le_sum hline
    _ ≤ _ := by simp; gcongr
  change 16 * #(bad a) ≤ #C at ha
  have hr : C.card ≤ #(C \ S) + #S := card_le_card_sdiff_add_card
  dsimp only [S] at *
  omega

/-- The four types of vertices in the one-sided port compiler. `I` indexes slots in a single
port group; `K` indexes all marker roles in a single group. -/
abbrev Labels (P L I K : Type*) := (P × I) ⊕ (L ⊕ (P ⊕ (P × K)))

section Labels
variable {P L I K : Type*}
abbrev pt (p : P) (i : I) : Labels P L I K := .inl (p,i)
abbrev ln (l : L) : Labels P L I K := .inr (.inl l)
abbrev an (p : P) : Labels P L I K := .inr (.inr (.inl p))
abbrev mk (p : P) (k : K) : Labels P L I K := .inr (.inr (.inr (p,k)))
end Labels

/-- An injective assignment into a simple graph of all roles of any compiler with two endpoints
per marker. The lifted point-line relation is stronger than required: *every* slot at a point
is adjacent to every incident line representative. -/
theorem lift {P L I K : Type*} [Fintype P] [Fintype L] [Fintype I] [Fintype K]
    (G : SimpleGraph V) (C : P → Finset V) (rep : L ↪ V)
    (inc : P → Finset L) (dst₀ dst₁ : K → I) (H U : ℕ)
    (nonempty : ∀ p, (C p).Nonempty)
    (disj : ∀ p q, p ≠ q → Disjoint (C p) (C q))
    (small : ∀ p, #(C p) ≤ U) (large : ∀ p, 4*(Fintype.card I+1) ≤ 3*#(C p))
    (reps : ∀ p, #((C p) ∩ (univ.image rep)) ≤ 1)
    (lineCov : ∀ p l, l ∈ inc p → generous G (C p) (rep l)) (degInc : ∀ p, #(inc p) ≤ 3)
    (close : ∀ p, ∀ x ∈ C p, ∀ y ∈ C p, #(G.neighborFinset x \ G.neighborFinset y) ≤ H)
    (budget : ∀ p, ∀ x ∈ C p, Fintype.card P * U + Fintype.card L + Fintype.card P +
      Fintype.card P * Fintype.card K + 16*H ≤ G.degree x) :
    ∃ f : Labels P L I K ↪ V, (∀ l, f (ln l) = rep l) ∧
      (∀ p i, G.Adj (f (an p)) (f (pt p i))) ∧
      (∀ p l, l ∈ inc p → ∀ i, G.Adj (f (ln l)) (f (pt p i))) ∧
      ∀ p k, G.Adj (f (mk p k)) (f (pt p (dst₀ k))) ∧
        G.Adj (f (mk p k)) (f (pt p (dst₁ k))) := by
  let E := univ.image rep
  let block := univ.biUnion C ∪ E
  have hblock : #block ≤ Fintype.card P * U + Fintype.card L := calc
    _ ≤ #(univ.biUnion C) + #E := card_union_le ..
    _ ≤ (∑ p : P, #(C p)) + Fintype.card L := by
      apply Nat.add_le_add (card_biUnion_le ..)
      exact (card_image_le.trans_eq card_univ)
    _ ≤ _ := by grw [sum_le_sum (fun p _ => small p)]; simp
  choose c hc using nonempty
  let A (p : P) := ((G.neighborFinset (c p)).filter (generous G (C p))) \ block
  obtain ⟨anchor, hmA⟩ := choose_distinct A (by
    intro p
    have h1 := anchors G (C p) (c p) H ⟨c p,hc p⟩ (close p _ (hc p))
    have h2 := budget p _ (hc p)
    have h3 : #((G.neighborFinset (c p)).filter (generous G (C p))) ≤ #(A p) + #block :=
      card_le_card_sdiff_add_card
    omega)
  have hA (p : P) : generous G (C p) (anchor p) ∧ anchor p ∉ block :=
    ⟨(mem_filter.mp (mem_sdiff.mp (hmA p)).1).2,(mem_sdiff.mp (hmA p)).2⟩
  let S (p : P) := ((C p) \ E).filter fun x => G.Adj (anchor p) x ∧ ∀ l ∈ inc p, G.Adj (rep l) x
  have hav (p : P) : Fintype.card I ≤ #(S p) := by
    convert! room G (C p) E (inc p) rep (anchor p) (reps p) (degInc p) (lineCov p) (hA p).1 (large p) using 2
    ext; simp [S]
  choose port hpm using fun p : P => choose_distinct (fun _ : I => S p) (fun _ => hav p)
  have hP p i : port p i ∈ C p ∧ port p i ∉ E ∧ G.Adj (anchor p) (port p i) ∧
      ∀ l ∈ inc p, G.Adj (rep l) (port p i) := by
    have h := mem_filter.mp (hpm p i)
    exact ⟨(mem_sdiff.mp h.1).1,(mem_sdiff.mp h.1).2,h.2⟩
  let point (u : P × I) := port u.1 u.2
  have hpt : Injective point := by
    rintro ⟨p,i⟩ ⟨q,j⟩ h
    change port p i = port q j at h
    by_cases hpq : p = q
    · subst q; rw [(port p).injective h]
    · exact (Finset.disjoint_left.mp (disj p q hpq) (hP p i).1 (h.symm ▸ (hP q j).1)).elim
  have hbP (u : P × I) : point u ∈ block :=
    mem_union_left _ (mem_biUnion.mpr ⟨u.1,mem_univ _,(hP ..).1⟩)
  have hbL l : rep l ∈ block := mem_union_right _ (mem_image_of_mem _ (mem_univ l))
  let used := block ∪ univ.image anchor
  have hused : #used ≤ Fintype.card P*U + Fintype.card L + Fintype.card P :=
    (card_union_le ..).trans (Nat.add_le_add hblock (card_image_le.trans_eq card_univ))
  let W (u : P × K) := (G.neighborFinset (port u.1 (dst₀ u.2)) ∩
      G.neighborFinset (port u.1 (dst₁ u.2))) \ used
  obtain ⟨mark, hm⟩ := choose_distinct W (by
    rintro ⟨p,k⟩
    let x := port p (dst₀ k); let y := port p (dst₁ k)
    have hx : x ∈ C p := (hP ..).1
    have hy : y ∈ C p := (hP ..).1
    have h1 := close p x hx y hy
    have h2 := budget p x hx
    have h3 := card_sdiff_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
    have h4 : #(G.neighborFinset x ∩ G.neighborFinset y) ≤ #(W (p,k)) + #used :=
      card_le_card_sdiff_add_card
    rw [card_neighborFinset_eq_degree] at h3
    rw [Fintype.card_prod]
    omega)
  have hM (u : P × K) : G.Adj (mark u) (port u.1 (dst₀ u.2)) ∧
      G.Adj (mark u) (port u.1 (dst₁ u.2)) ∧ mark u ∉ used := by
    have hu := mem_sdiff.mp (hm u)
    exact ⟨((G.mem_neighborFinset ..).mp (mem_inter.mp hu.1).1).symm,
      ((G.mem_neighborFinset ..).mp (mem_inter.mp hu.1).2).symm, hu.2⟩
  let f : Labels P L I K → V := Sum.elim point (Sum.elim rep (Sum.elim anchor mark))
  have hf : Injective f := by
    apply hpt.sumElim
    · apply rep.injective.sumElim
      · apply anchor.injective.sumElim mark.injective
        intro p u hh
        exact (hM u).2.2 (hh ▸ mem_union_right _ (mem_image_of_mem anchor (mem_univ p)))
      · rintro l (p|u) hh <;> dsimp only [Sum.elim_inl,Sum.elim_inr] at hh
        · exact (hA p).2 (hh ▸ hbL l)
        · exact (hM u).2.2 (hh ▸ mem_union_left _ (hbL l))
    · rintro ⟨p,i⟩ (l|p'|u) hh <;> dsimp only [point,Sum.elim_inl,Sum.elim_inr] at hh
      · exact (hP p i).2.1 (hh.symm ▸ mem_image_of_mem _ (mem_univ l))
      · exact (hA p').2 (hh ▸ hbP (p,i))
      · exact (hM u).2.2 (hh ▸ mem_union_left _ (hbP (p,i)))
  exact ⟨⟨f,hf⟩,fun _ => rfl,fun p i => (hP p i).2.2.1,
    fun p l hl i => (hP p i).2.2.2 l hl, fun p k => ⟨(hM (p,k)).1, (hM (p,k)).2.1⟩⟩

end Erdos713.ClanLift

#print axioms Erdos713.ClanLift.lift
