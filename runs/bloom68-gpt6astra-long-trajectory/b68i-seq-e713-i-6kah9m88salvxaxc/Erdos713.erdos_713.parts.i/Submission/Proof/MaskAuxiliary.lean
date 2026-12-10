import Submission.Proof.MaskForcing

/-! A literal auxiliary graph on selected actual supports plus one isolated
auxiliary index for EVERY original physical vertex. Padding indices have empty
realization domains and no edges: they cannot manufacture a physical label.
The physical graph itself is never padded, restricted, or completed.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Finset Fintype Cleanup
namespace MaskCleanup
universe u v w
noncomputable section
open scoped Classical
variable {α : Type u} {ι : Type v} [Fintype α] [Fintype ι]

/-- Nonempty part of one globally selected family. Empty supports may be
arbitrarily repeated in the original input; they are harmless and not counted. -/
def activeSupports (S : ι → Finset α) (A : Finset ι) : Finset ι :=
  A.filter (fun i => (S i).Nonempty)

def auxSupports (S : ι → Finset α) (T : Finset ι) : T ⊕ α → Finset α
  | .inl i => S i.val
  | .inr _ => ∅

def auxLabels {S : ι → Finset α} {K : ℕ} (L : SupportLabels S K)
    (T : Finset ι) : SupportLabels (auxSupports S T) K
  | .inl i => L i.val
  | .inr _ => { toFun := fun x => False.elim (notMem_empty _ x.property)
                inj' := fun x => False.elim (notMem_empty _ x.property) }

@[simp] lemma aux_available {S : ι → Finset α} {K : ℕ} (L : SupportLabels S K)
    (T : Finset ι) (i : T) : available (auxLabels L T) (.inl i) = available L i.val := rfl

@[simp] lemma aux_entries (J : SimpleGraph α) {S : ι → Finset α} {K : ℕ}
    (L : SupportLabels S K) (T : Finset ι) (i j : T) :
    actualEntries J (auxLabels L T) (.inl i) (.inl j) = actualEntries J L i.val j.val := rfl

lemma aux_disjoint (S : ι → Finset α) (T : Finset ι)
    (hT : (T : Set ι).Pairwise (fun i j => Disjoint (S i) (S j))) :
    Pairwise (fun x y => Disjoint (auxSupports S T x) (auxSupports S T y)) := by
  intro x y hxy
  cases x with
  | inr x => simp [auxSupports]
  | inl i => cases y with
    | inr y => simp [auxSupports]
    | inl j => exact hT i.property j.property (fun he => hxy (congrArg Sum.inl (Subtype.ext he)))

lemma aux_size (S : ι → Finset α) (T : Finset ι) (K : ℕ)
    (hK : ∀ i, (S i).card ≤ K) (x : T ⊕ α) : (auxSupports S T x).card ≤ K := by
  cases x with
  | inl i => exact hK i.val
  | inr x => simp [auxSupports]

/-- Honest order conversion, including all padding isolates. The selected
family is globally disjoint, hence the stronger upper bound `2 n` is available. -/
lemma aux_order (S : ι → Finset α) (T : Finset ι)
    (hne : ∀ i ∈ T, (S i).Nonempty)
    (hT : (T : Set ι).Pairwise (fun i j => Disjoint (S i) (S j))) :
    Fintype.card α ≤ Fintype.card (T ⊕ α) ∧
    Fintype.card (T ⊕ α) ≤ 2 * Fintype.card α := by
  have hcard : Fintype.card T ≤ Fintype.card α :=
    disjoint_support_order_le (fun i : T => S i.val) (fun i => hne i.val i.property)
      (fun i j hij => hT i.property j.property (fun he => hij (Subtype.ext he)))
  simp only [Fintype.card_sum]
  omega

/-- Edges are precisely the selected ordered pairs, viewed as ordinary edges.
Only the two actual-support summands can be adjacent. -/
def auxGraph (T : Finset ι) (E : Finset (ι × ι))
    (hloop : ∀ p ∈ E, p.1 ≠ p.2) : SimpleGraph (T ⊕ α) where
  Adj x y := match x,y with
    | .inl i, .inl j => (i.val,j.val) ∈ E ∨ (j.val,i.val) ∈ E
    | _,_ => False
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact h.symm
    · exact h.elim
    · exact h.elim
    · exact h.elim⟩
  loopless := ⟨by
    intro x h
    cases x with
    | inr x => exact h
    | inl i => rcases h with h | h <;> exact hloop _ h rfl⟩

/-- The row shore. Its complement covers all other indices, including isolates. -/
def auxShore (T U : Finset ι) : Set (T ⊕ α) :=
  {x | match x with | .inl i => i.val ∈ U | .inr _ => False}

lemma aux_bipartite (T U V : Finset ι) (E : Finset (ι × ι))
    (hloop : ∀ p ∈ E, p.1 ≠ p.2) (hUV : Disjoint U V)
    (hcut : ∀ p ∈ E, p.1 ∈ U ∧ p.2 ∈ V) :
    (auxGraph (α := α) T E hloop).IsBipartiteWith (auxShore T U) (auxShore T U)ᶜ := by
  refine ⟨Set.disjoint_left.mpr (fun _ hx hn => hn hx), ?_⟩
  intro x y h
  cases x with
  | inr x => exact h.elim
  | inl i => cases y with
    | inr y => exact h.elim
    | inl j =>
      rcases h with h | h
      · exact Or.inl ⟨(hcut _ h).1, fun hj => disjoint_left.mp hUV hj (hcut _ h).2⟩
      · exact Or.inr ⟨(fun hi => disjoint_left.mp hUV hi (hcut _ h).2), (hcut _ h).1⟩

/-- Directed cut orientation prevents the two orders of an edge from being
counted twice. This is an actual injection into unordered auxiliary edges. -/
lemma aux_edge_count (T U V : Finset ι) (E : Finset (ι × ι))
    (hloop : ∀ p ∈ E, p.1 ≠ p.2) (hUV : Disjoint U V)
    (hcut : ∀ p ∈ E, p.1 ∈ U ∧ p.2 ∈ V)
    (hT : ∀ p ∈ E, p.1 ∈ T ∧ p.2 ∈ T) :
    E.card ≤ Nat.card (auxGraph (α := α) T E hloop).edgeSet := by
  let G := auxGraph (α := α) T E hloop
  let f : E → G.edgeSet := fun p =>
    ⟨s(Sum.inl (⟨p.val.1,(hT _ p.property).1⟩ : T),
       Sum.inl (⟨p.val.2,(hT _ p.property).2⟩ : T)), Or.inl p.property⟩
  have hf : Function.Injective f := by
    intro p q hpq
    have he := congrArg Subtype.val hpq
    rcases Sym2.eq_iff.mp he with he | he
    · apply Subtype.ext
      exact Prod.ext (congrArg Subtype.val (Sum.inl.inj he.1))
        (congrArg Subtype.val (Sum.inl.inj he.2))
    · have hpq' : p.val.1 = q.val.2 := congrArg Subtype.val (Sum.inl.inj he.1)
      exact (disjoint_left.mp hUV (hpq' ▸ (hcut _ p.property).1) (hcut _ q.property).2).elim
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Fintype.card_le_of_injective f hf

lemma aux_le_supportGraph (J : SimpleGraph α) (S : ι → Finset α)
    (T : Finset ι) (E : Finset (ι × ι)) (hloop : ∀ p ∈ E, p.1 ≠ p.2)
    (hedge : ∀ p ∈ E, ∃ x ∈ S p.1, ∃ y ∈ S p.2, J.Adj x y) :
    auxGraph (α := α) T E hloop ≤ supportGraph J (auxSupports S T) := by
  intro x y h
  refine ⟨h.ne, ?_⟩
  cases x with
  | inr x => exact h.elim
  | inl i => cases y with
    | inr y => exact h.elim
    | inl j =>
      rcases h with h | h
      · exact hedge _ h
      · obtain ⟨x,hx,y,hy,hxy⟩ := hedge _ h
        exact ⟨y,hy,x,hx,hxy.symm⟩

/-- Exact `K Δ(J)` auxiliary cap measured against ORIGINAL physical order;
padding adds no edges and does not spoil the global disjointness argument. -/
lemma aux_degree_cap (J : SimpleGraph α) (S : ι → Finset α)
    (T : Finset ι) (E : Finset (ι × ι)) (hloop : ∀ p ∈ E, p.1 ≠ p.2)
    (hedge : ∀ p ∈ E, ∃ x ∈ S p.1, ∃ y ∈ S p.2, J.Adj x y)
    (hT : (T : Set ι).Pairwise (fun i j => Disjoint (S i) (S j)))
    (K : ℕ) (hK : ∀ i, (S i).card ≤ K) (D : ℝ) (hD : 0 ≤ D)
    (hd : ∀ x, (J.degree x : ℝ) ≤ D * Real.sqrt (Fintype.card α)) (x : T ⊕ α) :
    ((auxGraph T E hloop).degree x : ℝ) ≤
      ((K : ℝ) * D) * Real.sqrt (Fintype.card α) := by
  have hle : (auxGraph T E hloop).degree x ≤ (supportGraph J (auxSupports S T)).degree x :=
    SimpleGraph.degree_le_of_le (aux_le_supportGraph J S T E hloop hedge)
  have hcap := support_degree_real_cap J (auxSupports S T) K 1 (aux_size S T K hK)
    (incidence_le_one _ (aux_disjoint S T hT)) D hD hd x
  exact (by exact_mod_cast hle : ((auxGraph T E hloop).degree x : ℝ) ≤
    (supportGraph J (auxSupports S T)).degree x).trans (by simpa using hcap)

/-- Availability on the entire nonisolated auxiliary support is the chosen
class's shore availability. This includes isolated vertices of Q after forcing. -/
lemma aux_uniform_available (J : SimpleGraph α) {S : ι → Finset α} {K : ℕ}
    (L : SupportLabels S K) (M : LabeledMask K) (T U V : Finset ι)
    (E : Finset (ι × ι)) (hloop : ∀ p ∈ E, p.1 ≠ p.2) (hUV : Disjoint U V)
    (hcut : ∀ p ∈ E, p.1 ∈ U ∧ p.2 ∈ V)
    (hclass : ∀ p ∈ E, actualMask J L p.1 p.2 = M)
    (x : T ⊕ α) (hx : x ∈ (auxGraph T E hloop).support) :
    (if x ∈ auxShore T U then M.1 else M.2.1) = available (auxLabels L T) x := by
  obtain ⟨y,hy⟩ := (SimpleGraph.mem_support _).mp hx
  cases x with
  | inr x => exact hy.elim
  | inl i => cases y with
    | inr y => exact hy.elim
    | inl j =>
      rcases hy with hy | hy
      · have hi : Sum.inl i ∈ auxShore (α := α) T U := (hcut _ hy).1
        rw [if_pos hi, aux_available]
        exact (congrArg Prod.fst (hclass _ hy)).symm
      · have hi : Sum.inl i ∉ auxShore (α := α) T U :=
          fun hi => disjoint_left.mp hUV hi (hcut _ hy).2
        rw [if_neg hi, aux_available]
        exact (congrArg (fun m : LabeledMask K => m.2.1) (hclass _ hy)).symm

lemma aux_uniform_entries (J : SimpleGraph α) {S : ι → Finset α} {K : ℕ}
    (L : SupportLabels S K) (M : LabeledMask K) (T U V : Finset ι)
    (E : Finset (ι × ι)) (hloop : ∀ p ∈ E, p.1 ≠ p.2) (hUV : Disjoint U V)
    (hcut : ∀ p ∈ E, p.1 ∈ U ∧ p.2 ∈ V)
    (hclass : ∀ p ∈ E, actualMask J L p.1 p.2 = M)
    (x y : T ⊕ α) (hxy : (auxGraph T E hloop).Adj x y)
    (hx : x ∈ auxShore T U) :
    M.2.2 ⊆ actualEntries J (auxLabels L T) x y := by
  cases x with
  | inr x => exact hx.elim
  | inl i => cases y with
    | inr y => exact hxy.elim
    | inl j =>
      rcases hxy with hxy | hxy
      · rw [aux_entries, ← hclass _ hxy]
        exact Subset.rfl
      · exact (disjoint_left.mp hUV hx (hcut _ hxy).2).elim

/-- Concrete GLOBAL ordinary source lift from a supported, prescribed-shore
quotient copy in the literal uniform auxiliary graph. -/
def aux_source_copy {β : Type w} {γ : Type*}
    (J : SimpleGraph α) (F : SimpleGraph γ) (Q : SimpleGraph β) (side : β → Bool)
    {S : ι → Finset α} {K : ℕ} (L : SupportLabels S K) (M : LabeledMask K)
    (source : F.Copy (maskProduct Q side M)) (T U V : Finset ι)
    (E : Finset (ι × ι)) (hloop : ∀ p ∈ E, p.1 ≠ p.2) (hUV : Disjoint U V)
    (hcut : ∀ p ∈ E, p.1 ∈ U ∧ p.2 ∈ V)
    (hclass : ∀ p ∈ E, actualMask J L p.1 p.2 = M)
    (hT : (T : Set ι).Pairwise (fun i j => Disjoint (S i) (S j)))
    (f : Q.Copy (auxGraph (α := α) T E hloop))
    (hf : Respects side (auxShore T U) (auxShore T U)ᶜ f)
    (hsupp : ∀ b, f b ∈ (auxGraph T E hloop).support) : F.Copy J :=
  sourceMaskCopy J Q side F (auxLabels L T) M source (aux_disjoint S T hT) f.toEmbedding
    (by
      intro b
      have hav := aux_uniform_available J L M T U V E hloop hUV hcut hclass (f b) (hsupp b)
      have hb := hf b
      cases hside : side b <;> simp only [hside, Bool.false_eq_true, if_false, if_true] at hb ⊢
      · rw [if_neg hb] at hav
        exact hav.le
      · rw [if_pos hb] at hav
        exact hav.le)
    (by
      intro b c hbc hb hc
      exact aux_uniform_entries J L M T U V E hloop hUV hcut hclass _ _
        (f.toHom.map_adj hbc) (by
          change f b ∈ auxShore T U
          simpa [hb] using hf b))

end
end MaskCleanup
