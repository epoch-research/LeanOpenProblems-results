import Submission.Replica17.Shell.Shell20
import Submission.Replica17.Shell.Gate32
import Submission.Replica17.Shell.Dyad5
import Submission.Replica17.Shell.Triple5

open Set Filter Topology Function SimpleGraph
namespace Shell20.Cover
noncomputable section
variable (C:Shell20.Cover (Fin 5))
abbrev Γ (p:ℂ) := Dyad5.Gamma C.K p
lemma chart_pair {a b:Fin 5} {p:ℂ} (h:C.I p⊆{a,b}) : p∈interior (C.K a ∪ C.K b) := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [C.upper p] with q hq
  obtain ⟨i,hi⟩:=C.cov q
  rcases Finset.mem_insert.mp (h (hq (C.mem_I.mpr hi))) with e|e
  · exact Or.inl (e ▸ hi)
  · exact Or.inr (Finset.mem_singleton.mp e ▸ hi)
lemma dyad_TT (p:ℂ) : C.TTnonedges p (C.Γ p) := by
  intro u _ a b _ hl hΓ
  have hd : Dyad5.exactPair C.K a b ⊆ C.K a ∩ C.K b ∩ interior (C.K a ∪ C.K b) := by
    rintro q ⟨qa,qb,qh⟩; refine ⟨⟨qa,qb⟩,C.chart_pair ?_⟩
    intro i hi; simpa using qh i (C.mem_I.mp hi)
  apply Gate32.closed_dyad_exclusion _ _ (C.opn a) (C.opn b) (C.ind a) (C.ind b)
    (closure_mono hd hΓ.2) (C.chart_pair hl.subset)
  simp [dist_eq_norm,Circle.norm_coe]
lemma locus_eq : Dyad5.triple C.K = C.T := by classical exact Triple5.tripleSet_eq_card C.K
lemma locus_closed_td (h3:∀a b c:Fin 5,a≠b→a≠c→b≠c→IsTotallyDisconnected (C.K a ∩ C.K b ∩ C.K c)) :
    IsClosed C.T ∧ IsTotallyDisconnected C.T := by
  rw [← C.locus_eq]; exact Triple5.triple_closed_td C.K (fun _=>isClosed_closure) h3
lemma Γ_rank5 (hT:IsTotallyDisconnected C.T) (hdis:Pairwise (Disjoint on C.O))
    (p:ℂ) (hp:C.I p=Finset.univ) (hD:∀r>0,IsPreconnected (Metric.ball p r \ C.T)) : (C.Γ p).IsAcyclic := by
  apply (C.rank5_tree hT hp (C.Γ p) ?_ (C.dyad_TT _)).isAcyclic
  apply Dyad5.connected_of_active_all C.K p
  · intro i; exact C.mem_I.mp (by simp [hp])
  · intro i j ha hb
    exact Dyad5.dense_link_reaches C.O C.opn hdis C.cov p (by simpa only [C.locus_eq] using hD) ha hb
lemma Γ_sat (hT:IsTotallyDisconnected C.T) {p:ℂ} {a b c:Fin 5}
    (h₁:(C.Γ p).Adj a b) (h₂:(C.Γ p).Adj b c) (h₃:(C.Γ p).Adj c a) (i:Fin 5) (hi:i∉C.I p) : C.Sat p i := by
  classical
  let s : Finset (Fin 5) := {a,b,c}
  have ac : a≠c := h₃.ne.symm
  have inc:s⊆C.I p := by
    have aa:=Dyad5.gamma_active (fun k=>show IsClosed (C.K k) from isClosed_closure) h₁
    have bb:=Dyad5.gamma_active (fun k=>show IsClosed (C.K k) from isClosed_closure) h₂
    intro j hj; simp only [s,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl; exact C.mem_I.mpr aa.1; exact C.mem_I.mpr aa.2; exact C.mem_I.mpr bb.2
  refine C.triangle_sat _ hT (C.dyad_TT p) inc (by simp [s,h₁.ne,h₂.ne,ac]) ?_ (fun he=>hi (inc he))
  intro x hx y hy hxy
  simp only [s,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> first | exact h₁ | exact h₂ | exact h₃ | exact h₁.symm | exact h₂.symm | exact h₃.symm | contradiction
end
end Shell20.Cover
#print axioms Shell20.Cover.Γ_sat