import Submission.Ribbon184

/-! Simple, edge-disjoint ribbon families, without a covering requirement. -/
namespace EG184.Readying
set_option linter.style.openClassical false
open scoped Classical
universe u
variable {V : Type u} {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B} {F : Fans J B P}

structure Family (F : Fans J B P) where
  rs : List (Ribbon V)
  good : ∀ p ∈ rs, RibbonOK F p
  disj : (rs.map Ribbon.edges).Pairwise Disjoint

noncomputable def ink (rs : List (Ribbon V)) := used (rs.map Ribbon.edges)

@[simp] theorem mem_ink {rs : List (Ribbon V)} {e : Sym2 V} :
    e ∈ ink rs ↔ ∃ p ∈ rs, e ∈ p.edges := by simp [ink, used]
@[simp] theorem ink_nil : ink ([] : List (Ribbon V)) = ∅ := by simp [ink, used]
@[simp] theorem ink_cons (p : Ribbon V) (ps : List (Ribbon V)) :
    ink (p :: ps) = p.edges ∪ ink ps := by ext; simp
@[simp] theorem ink_append (ps qs : List (Ribbon V)) : ink (ps ++ qs) = ink ps ∪ ink qs := by
  ext; simp only [mem_ink, List.mem_append, Finset.mem_union]; aesop

theorem Family.sub (D : Family F) : ink D.rs ⊆ mainEdges F := by
  intro e he; obtain ⟨p,hp,he⟩ := mem_ink.mp he; exact (D.good p hp).sub he

@[simp] theorem disj_cons (p : Ribbon V) (ps : List (Ribbon V)) :
    ((p :: ps).map Ribbon.edges).Pairwise Disjoint ↔
      Disjoint p.edges (ink ps) ∧ (ps.map Ribbon.edges).Pairwise Disjoint := by
  rw [List.map_cons, List.pairwise_cons, and_congr_left_iff]; intro _
  simp only [List.forall_mem_map]; constructor
  · intro h; apply Finset.disjoint_left.mpr; intro e hp hps
    obtain ⟨q,hq,he⟩ := mem_ink.mp hps
    exact Finset.disjoint_left.mp (h q hq) hp he
  · intro h q hq; exact h.mono_right (fun e he => mem_ink.mpr ⟨q,hq,he⟩)

theorem disj_append {ps qs : List (Ribbon V)} (hp : (ps.map Ribbon.edges).Pairwise Disjoint)
    (hq : (qs.map Ribbon.edges).Pairwise Disjoint) (hd : Disjoint (ink ps) (ink qs)) :
    ((ps ++ qs).map Ribbon.edges).Pairwise Disjoint := by
  rw [List.map_append, List.pairwise_append]; refine ⟨hp,hq,?_⟩
  simp only [List.forall_mem_map]; intro p hpm q hqm
  exact hd.mono (fun _ he => mem_ink.mpr ⟨p,hpm,he⟩) (fun _ he => mem_ink.mpr ⟨q,hqm,he⟩)

end EG184.Readying
