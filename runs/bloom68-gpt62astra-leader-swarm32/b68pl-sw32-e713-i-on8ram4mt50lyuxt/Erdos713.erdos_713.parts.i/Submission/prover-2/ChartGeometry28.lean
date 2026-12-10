import Submission.ChartCount28

/-! Nondegeneracy and partial Latin charts of complete quadrangle records. -/
open SimpleGraph Function Finset
namespace Erdos713.Chart28
variable {V : Type*}
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false

abbrev Corn (k : Fin 4) (s : Fin 6) : Prop := k=lo s ∨ k=hi s
abbrev Apex (z : Fin 3) (s : Fin 6) : Prop := s=front z ∨ s=back z
abbrev OnJoin (z j : Fin 3) : Prop := z=iLo j ∨ z=iHi j
def cp (i : Fin 4) : Fin 7 := ⟨i.val,by omega⟩
def ap (i : Fin 3) : Fin 7 := ⟨4+i.val,by omega⟩
def sl (s : Fin 6) : Fin 9 := ⟨s.val,by omega⟩
def aj (s : Fin 3) : Fin 9 := ⟨6+s.val,by omega⟩

def apexJoin (J : V→V→V) (a : Quad V) (j : Fin 3) := J (diag J a (iLo j)) (diag J a (iHi j))

@[simp] theorem pt_cp (J : V → V → V) (a : Quad V) (k : Fin 4) : pt J a (cp k) = a k := by fin_cases k <;> rfl
@[simp] theorem pt_ap (J : V → V → V) (a : Quad V) (z : Fin 3) : pt J a (ap z) = diag J a z := by fin_cases z <;> rfl
@[simp] theorem ln_sl (J : V → V → V) (a : Quad V) (s : Fin 6) : ln J a (sl s) = side J a s := by fin_cases s <;> rfl
@[simp] theorem ln_aj (J : V → V → V) (a : Quad V) (j : Fin 3) : ln J a (aj j) = apexJoin J a j := by fin_cases j <;> rfl

theorem Sound.aj_adj {G : SimpleGraph V} {J a} (h : Sound G J a) (hJ : Selects G J) {z j} (hw : OnJoin z j) :
    G.Adj (diag J a z) (apexJoin J a j) := by
  have hh := hJ.adj (h.2 j)
  rcases hw with rfl|rfl
  · exact hh.1
  · exact hh.2

theorem Sound.corners_inj {G : SimpleGraph V} {J a} (h : Sound G J a) : Injective a := by
  intro i j he
  by_contra hn
  have hc : ∀ i j : Fin 4, i≠j → ∃ s : Fin 6, (i=lo s ∧ j=hi s) ∨ (j=lo s ∧ i=hi s) := by decide
  obtain ⟨s,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := hc i j hn
  · exact (h.1.1.1 s).1 he
  · exact (h.1.1.1 s).1 he.symm

theorem Sound.apices_inj {G : SimpleGraph V} {J a} (h : Sound G J a) : Injective (diag J a) := by
  intro i j he
  by_contra hn
  have hc : ∀ i j : Fin 3, i≠j → ∃ s : Fin 3, (i=iLo s ∧ j=iHi s) ∨ (j=iLo s ∧ i=iHi s) := by decide
  obtain ⟨s,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := hc i j hn
  · exact (h.2 s).1 he
  · exact (h.2 s).1 he.symm

theorem Sound.corner_ne_apex {G : SimpleGraph V} {J a} (h : Sound G J a) (hJ : Selects G J) (k : Fin 4) (z : Fin 3) :
    a k ≠ diag J a z := by
  intro he
  have hc : ∀ k : Fin 4, ∀ z : Fin 3, ∃ s t j, s≠t ∧ k≠j ∧ Apex z s ∧ Corn j s ∧ Corn k t ∧ Corn j t := by decide
  obtain ⟨s,t,j,hst,hkj,hzs,hjs,hkt,hjt⟩ := hc k z
  have hks : G.Adj (a k) (side J a s) := he.symm ▸ h.1.adj hJ z hzs
  have ej := hJ (h.corners_inj.ne hkj) hks (h.1.1.1.adj hJ _ hjs).symm
  have ej' := hJ (h.corners_inj.ne hkj) (h.1.1.1.adj hJ _ hkt).symm (h.1.1.1.adj hJ _ hjt).symm
  exact h.1.1.2.ne hst (ej.symm.trans ej')

theorem Sound.good {G : SimpleGraph V} {J a} (h : Sound G J a) (hJ : Selects G J) : Good G J a := by
  refine ⟨h.1.1.2,?_,?_⟩
  · have hc : ∀ i : Fin 7, (∃ k, i=cp k) ∨ ∃ z, i=ap z := by decide
    intro i j he
    rcases hc i with ⟨k,rfl⟩|⟨z,rfl⟩ <;> rcases hc j with ⟨k',rfl⟩|⟨z',rfl⟩ <;> simp only [pt_cp,pt_ap] at he
    · rw [h.corners_inj he]
    · exact False.elim (h.corner_ne_apex hJ _ _ he)
    · exact False.elim (h.corner_ne_apex hJ _ _ he.symm)
    · rw [h.apices_inj he]
  · intro i j hij
    have hc : ∀ i j, i∈Rows j → ((∃ k s, i=cp k ∧ j=sl s ∧ Corn k s) ∨
      (∃ z s, i=ap z ∧ j=sl s ∧ Apex z s) ∨ (∃ z u, i=ap z ∧ j=aj u ∧ OnJoin z u)) := by decide
    rcases hc i j hij with ⟨k,s,rfl,rfl,hs⟩|⟨z,s,rfl,rfl,hs⟩|⟨z,u,rfl,rfl,hu⟩ <;> simp only [pt_cp,pt_ap,ln_sl,ln_aj]
    · exact (h.1.1.1.adj hJ _ hs).symm
    · exact h.1.adj hJ _ hs
    · exact h.aj_adj hJ hu

theorem Sound.apex_adj_side_iff {G : SimpleGraph V} {J a} (h : Sound G J a) (hJ : Selects G J) (z : Fin 3) (s : Fin 6) :
    G.Adj (diag J a z) (side J a s) ↔ Apex z s := by
  refine ⟨?_,fun hzs ↦ h.1.adj hJ _ hzs⟩
  intro he
  by_contra hn
  have hc : ∀ z s, ¬ Apex z s → ∃ t k, s≠t ∧ Apex z t ∧ Corn k s ∧ Corn k t := by decide
  obtain ⟨t,k,hst,hzt,hks,hkt⟩ := hc z s hn
  have ej := hJ (h.corner_ne_apex hJ k z) (h.1.1.1.adj hJ _ hks).symm he
  have ej' := hJ (h.corner_ne_apex hJ k z) (h.1.1.1.adj hJ _ hkt).symm (h.1.adj hJ _ hzt)
  exact h.1.1.2.ne hst (ej.symm.trans ej')

theorem Sound.side_ne_join {G : SimpleGraph V} {J a} (h : Sound G J a) (hJ : Selects G J) (s : Fin 6) (j : Fin 3) :
    side J a s ≠ apexJoin J a j := by
  intro he
  have hc : ∀ s j, ∃ z, OnJoin z j ∧ ¬ Apex z s := by decide
  obtain ⟨z,hz,hn⟩ := hc s j
  apply hn
  exact (h.apex_adj_side_iff hJ _ _).mp (he.symm ▸ h.aj_adj hJ hz)

def Collinear (G : SimpleGraph V) (J : V→V→V) (a : Quad V) : Prop := ∃ l, ∀ z, G.Adj (diag J a z) l

theorem Sound.line_inj_of_noncollinear {G : SimpleGraph V} {J a} (h : Sound G J a) (hJ : Selects G J)
    (hn : ¬ Collinear G J a) : Injective (ln J a) := by
  have hsp : ∀ i : Fin 9, (∃ s,i=sl s) ∨ ∃ j,i=aj j := by decide
  intro i j he
  rcases hsp i with ⟨s,rfl⟩|⟨k,rfl⟩ <;> rcases hsp j with ⟨s',rfl⟩|⟨l,rfl⟩ <;> simp only [ln_sl,ln_aj] at he
  · rw [h.1.1.2 he]
  · exact False.elim (h.side_ne_join hJ _ _ he)
  · exact False.elim (h.side_ne_join hJ _ _ he.symm)
  · congr 1
    by_contra hkl
    apply hn
    refine ⟨apexJoin J a k, fun z ↦ ?_⟩
    have hc : ∀ k l, k≠l → ∀ z, OnJoin z k ∨ OnJoin z l := by decide
    rcases hc k l hkl z with hzk|hzl
    · exact h.aj_adj hJ hzk
    · exact he.symm ▸ h.aj_adj hJ hzl

theorem Sound.col_or_fold {G : SimpleGraph V} {J a} (h : Sound G J a) (hJ : Selects G J) (hf : AvoidNF G) :
    Collinear G J a ∨ (Good G J a ∧ Injective (ln J a) ∧ ∃ i j, pt J a i = ln J a j) := by
  by_cases hcol : Collinear G J a
  · exact Or.inl hcol
  refine Or.inr ⟨h.good hJ, h.line_inj_of_noncollinear hJ hcol, ?_⟩
  by_contra hsep
  push Not at hsep
  exact hf _ _ (h.good hJ).2.1 (h.line_inj_of_noncollinear hJ hcol) hsep (h.good hJ).2.2

end
end Erdos713.Chart28
