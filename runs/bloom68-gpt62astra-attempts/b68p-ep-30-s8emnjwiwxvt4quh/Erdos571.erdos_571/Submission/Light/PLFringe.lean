import Submission.Light.PLKeys

/-! # Projection to the actual connectors, exact exponents for shifted cuts -/
namespace PP.PL.Shape
open Finset
noncomputable section
open Classical
variable {T : Page} {P : Pin T} (B : Shape P)

def cuts := B.I.rays.filter cut
def extras := B.I.rays.filter (fun r => cut r ∧ B.shift r)
lemma cut_count : B.cuts.card = (if B.I.lc then 1 else 0)+(if B.I.rc then 1 else 0) := by
  have eq : B.cuts=(if B.I.lc then {.left} else ∅)∪(if B.I.rc then {.right} else ∅) := by
    ext x; cases x <;> by_cases l : B.I.lc <;> by_cases r : B.I.rc <;> simp [cuts,cut,l,r]
  rw [eq]; by_cases l : B.I.lc <;> by_cases r : B.I.rc <;> simp [l,r]

/-- In Q-relative coordinates the discarded positions are one key per cut
and precisely one additional peripheral slot per shifted cut. -/
lemma count_id : B.foot.f=(B.Q.card-1)+B.extras.card+B.cuts.card := by
  have N r (hr : r∈B.I.rays) : B.N r = B.Qn r+(if cut r then 1 else 0)+(if cut r ∧ B.shift r then 1 else 0) := by
    have H := B.lengths hr; by_cases h : cut r <;> by_cases e : B.shift r <;> simp only [Qn,h,e,if_true,if_false,true_and,false_and,add_zero]
    · have hh := B.N_eq hr e; omega
    · rw [show B.N r=T.k from if_neg e,show B.A r=T.k from if_neg e]; have := B.hk; omega
  have h := sum_congr rfl N; have hn := B.I.card_model B.N (fun r _ => B.nLe r); have hq := B.I.card_model B.Qn (fun _ => B.qLe)
  have pos : 0< B.Q.card := card_pos.mpr ⟨_,B.I.model_base B.pinBase⟩
  have sum : (∑ r∈B.I.rays,B.N r)=(∑ r∈B.I.rays,B.Qn r)+B.cuts.card+B.extras.card := by
    rw [h,sum_add_distrib,sum_add_distrib]; simp only [cuts,extras,card_filter]
  change B.dom.card-1=_; change B.dom.card=_ at hn; change B.Q.card=_ at hq; omega

variable {Z : Type} (idx : Z→Ray) (valid : ∀ i, idx i∈B.I.rays) (live : ∀ r∈B.I.rays, cut r → ∃i,idx i=r)

def fringe : Fringe B.foot B.frame.Q Z B.extras.card := by
  let ex (i : Fin B.extras.card) : B.extras := B.extras.equivFin.symm i
  have spec (i : Fin B.extras.card) := mem_filter.mp (ex i).prop
  let near (i : Fin B.extras.card) := (live (ex i) (spec i).1 (spec i).2.1).choose
  have en i : idx (near i)=(ex i).val := (live (ex i) (spec i).1 (spec i).2.1).choose_spec
  refine { key := fun i => B.keyPos _ (valid i), extra := fun i => B.shortPos _ (spec i).1, near := near, edge := ?_,cover := ?_ }
  · intro i; change Touch T (B.I.rp (idx (near i)) (B.A _)) (B.I.rp (ex i) (B.N _))
    rw [en]; have H := B.N_eq (spec i).1 (spec i).2.2; have e := B.I.rayTouch (spec i).1 (show B.A (ex i)< T.k by omega); rwa [H.1] at e
  · intro x; by_cases mem : x∈B.box
    · exact Or.inl mem
    have hn := fun h => mem (B.box_mem.mpr h); rcases B.I.inModel.mp (show x.val∈B.dom from x.prop) with h|⟨r,hr,s,hs,hl,e⟩
    · exact (hn (B.I.model_base h)).elim
    have no : ¬s≤ B.Qn r := fun h => hn (e ▸ B.I.model_ray B.pos hr h)
    have cr : cut r := by by_contra! h; rw [Qn,if_neg h] at no; omega
    have hh := B.lengths hr; rw [Qn,if_pos cr] at no
    obtain ⟨z,ez⟩ := live r hr cr
    by_cases he : s=B.A r
    · refine Or.inr (Or.inl ⟨z,Subtype.ext ?_⟩); change x.val=B.I.rp (idx z) (B.A _); rw [ez,← he]; exact e.symm
    have sh : B.shift r := by by_contra! h; have h₁ : B.A r=T.k := if_neg h; have h₂ : B.N r=T.k := if_neg h; omega
    let a : B.extras := ⟨r,mem_filter.mpr ⟨hr,cr,sh⟩⟩; have eq : ex (B.extras.equivFin a)=a := B.extras.equivFin.symm_apply_apply _
    have H := B.N_eq hr sh
    refine Or.inr (Or.inr ⟨B.extras.equivFin a,Subtype.ext ?_⟩)
    change x.val=B.I.rp (ex _) (B.N _); rw [eq]; change x.val=B.I.rp r (B.N r); rw [show B.N r=s by omega]; exact e.symm

end
end PP.PL.Shape
