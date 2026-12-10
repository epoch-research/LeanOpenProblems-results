import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionFrames

/-! Compression of the three filtered pencils and honest padding to `Fin m`.
Only actual entries are transported; extra rows/columns are entirely holes. -/
noncomputable section
namespace FanoExtraction
open LatinRepair
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} {G : SimpleGraph V}
namespace Frame.Labeling
variable {F : Frame G} {m : ℕ} (L : F.Labeling m)

/-- Relabel an actual cell; the existential witnesses are filtered pencil members. -/
def Entry (i j k : Fin m) : Prop :=
  ∃ (r : F.Row) (c : F.Col) (s : F.Sym),
    L.row r = i ∧ L.col c = j ∧ L.sym s = k ∧ ∃ p, F.Cell r.val c.val s.val p

lemma entry_functional (i j k k' : Fin m) (h : L.Entry i j k) (h' : L.Entry i j k') : k = k' := by
  obtain ⟨r,c,s,hr,hc,hs,p,hp⟩ := h
  obtain ⟨r',c',s',hr',hc',hs',p',hp'⟩ := h'
  have er := L.row.injective (hr.trans hr'.symm)
  have ec := L.col.injective (hc.trans hc'.symm)
  subst r'; subst c'
  have es : s = s' := Subtype.ext (hp.symbol_unique hp')
  exact hs.symm.trans ((congrArg L.sym es).trans hs')

lemma entry_row (i j j' k : Fin m) (h : L.Entry i j k) (h' : L.Entry i j' k) : j = j' := by
  obtain ⟨r,c,s,hr,hc,hs,p,hp⟩ := h
  obtain ⟨r',c',s',hr',hc',hs',p',hp'⟩ := h'
  have er := L.row.injective (hr.trans hr'.symm)
  have es := L.sym.injective (hs.trans hs'.symm)
  subst r'; subst s'
  have ec : c = c' := Subtype.ext (hp.row_injective hp')
  exact hc.symm.trans ((congrArg L.col ec).trans hc')

lemma entry_col (i i' j k : Fin m) (h : L.Entry i j k) (h' : L.Entry i' j k) : i = i' := by
  obtain ⟨r,c,s,hr,hc,hs,p,hp⟩ := h
  obtain ⟨r',c',s',hr',hc',hs',p',hp'⟩ := h'
  have ec := L.col.injective (hc.trans hc'.symm)
  have es := L.sym.injective (hs.trans hs'.symm)
  subst c'; subst s'
  have er : r = r' := Subtype.ext (hp.col_injective hp')
  exact hr.symm.trans ((congrArg L.row er).trans hr')

/-- The constructed honest partial Latin square of order m. -/
def table : OptionPartialLatin (Fin m) (Fin m) (Fin m) :=
  ofRelation L.Entry L.entry_functional L.entry_row L.entry_col

lemma table_some (i j k : Fin m) : L.table.cell i j = some k ↔ L.Entry i j k :=
  ofRelation_some _ _ _ _ i j k

lemma table_none (i j : Fin m) : L.table.cell i j = none ↔ ¬ ∃ k, L.Entry i j k :=
  ofRelation_none _ _ _ _ i j

/-- Option-valued labels avoid any nonemptiness/default-value assumption. -/
def rowLabel (r : V) : Option (Fin m) :=
  if h : F.Pencil F.u r then some (L.row ⟨r,h⟩) else none

def colLabel (c : V) : Option (Fin m) :=
  if h : F.Pencil F.v c then some (L.col ⟨c,h⟩) else none

lemma rowLabel_val (r : F.Row) : L.rowLabel r.val = some (L.row r) := by
  simp [rowLabel, r.property]
lemma colLabel_val (c : F.Col) : L.colLabel c.val = some (L.col c) := by
  simp [colLabel, c.property]

/-- Every fully defined bad labelled rectangle lowers to an actual bad rectangle
on ordinary vertex labels, and those labels recover all four indices. -/
lemma lower_bad {i i' j j' : Fin m} (h : L.table.Bad i i' j j') :
    ∃ (r r' c c' : V), F.table.Bad r r' c c' ∧
      L.rowLabel r = some i ∧ L.rowLabel r' = some i' ∧
      L.colLabel c = some j ∧ L.colLabel c' = some j' := by
  obtain ⟨s,t,u,ha,hg,hb,hc,htu⟩ := h
  obtain ⟨r,c,s₀,hr,hc₀,hs,A,hA⟩ := (L.table_some _ _ _).mp ha
  obtain ⟨r',c',s₁,hr',hc₁,hs',Z,hZ⟩ := (L.table_some _ _ _).mp hg
  obtain ⟨r₂,c₂,t₀,hr₂,hc₂,ht,B,hB⟩ := (L.table_some _ _ _).mp hb
  obtain ⟨r₃,c₃,u₀,hr₃,hc₃,hu,C,hC⟩ := (L.table_some _ _ _).mp hc
  have es := L.sym.injective (hs.trans hs'.symm)
  have er₂ := L.row.injective (hr.trans hr₂.symm)
  have ec₂ := L.col.injective (hc₁.trans hc₂.symm)
  have er₃ := L.row.injective (hr'.trans hr₃.symm)
  have ec₃ := L.col.injective (hc₀.trans hc₃.symm)
  subst s₁; subst r₂; subst c₂; subst r₃; subst c₃
  refine ⟨r.val,r'.val,c.val,c'.val,?_,?_,?_,?_,?_⟩
  · refine ⟨s₀.val,t₀.val,u₀.val,?_,?_,?_,?_,?_⟩
    · exact (F.table_some _ _ _).mpr ⟨A,hA⟩
    · exact (F.table_some _ _ _).mpr ⟨Z,hZ⟩
    · exact (F.table_some _ _ _).mpr ⟨B,hB⟩
    · exact (F.table_some _ _ _).mpr ⟨C,hC⟩
    · intro he
      have et : t₀ = u₀ := Subtype.ext he
      exact htu (ht.symm.trans ((congrArg L.sym et).trans hu))
  · exact (L.rowLabel_val r).trans (congrArg some hr)
  · exact (L.rowLabel_val r').trans (congrArg some hr')
  · exact (L.colLabel_val c).trans (congrArg some hc₀)
  · exact (L.colLabel_val c').trans (congrArg some hc₁)

lemma B_le [Fintype V] : L.table.B ≤ F.table.B := by
  let P (q : V × (V × (V × V))) (z : Fin m × (Fin m × (Fin m × Fin m))) : Prop :=
    F.table.Bad q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
      L.rowLabel q.1 = some z.1 ∧ L.rowLabel q.2.1 = some z.2.1 ∧
      L.colLabel q.2.2.1 = some z.2.2.1 ∧ L.colLabel q.2.2.2 = some z.2.2.2
  have hex : ∀ z, L.table.Bad z.1 z.2.1 z.2.2.1 z.2.2.2 → ∃ q, P q z := by
    intro z hz
    obtain ⟨r,r',c,c',hb,h⟩ := L.lower_bad hz
    exact ⟨(r,r',c,c'),hb,h⟩
  let e : {z : Fin m × (Fin m × (Fin m × Fin m)) //
      L.table.Bad z.1 z.2.1 z.2.2.1 z.2.2.2} →
      {q : V × (V × (V × V)) // F.table.Bad q.1 q.2.1 q.2.2.1 q.2.2.2} :=
    fun z => ⟨Classical.choose (hex z z.property), (Classical.choose_spec (hex z z.property)).1⟩
  have hi : Function.Injective e := by
    intro z z' he
    have h := (Classical.choose_spec (hex z z.property)).2
    have h' := (Classical.choose_spec (hex z' z'.property)).2
    have he' : (e z).val = (e z').val := congrArg Subtype.val he
    change L.rowLabel (e z).val.1 = some z.val.1 ∧
      L.rowLabel (e z).val.2.1 = some z.val.2.1 ∧
      L.colLabel (e z).val.2.2.1 = some z.val.2.2.1 ∧
      L.colLabel (e z).val.2.2.2 = some z.val.2.2.2 at h
    change L.rowLabel (e z').val.1 = some z'.val.1 ∧
      L.rowLabel (e z').val.2.1 = some z'.val.2.1 ∧
      L.colLabel (e z').val.2.2.1 = some z'.val.2.2.1 ∧
      L.colLabel (e z').val.2.2.2 = some z'.val.2.2.2 at h'
    rw [he'] at h
    apply Subtype.ext
    exact Prod.ext (Option.some.inj (h.1.symm.trans h'.1))
      (Prod.ext (Option.some.inj (h.2.1.symm.trans h'.2.1))
        (Prod.ext (Option.some.inj (h.2.2.1.symm.trans h'.2.2.1))
          (Option.some.inj (h.2.2.2.symm.trans h'.2.2.2))))
  unfold OptionPartialLatin.B count
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_le_of_injective e hi

end Frame.Labeling
end FanoExtraction
