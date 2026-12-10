import Submission.UpMono
import Submission.UpLight

/-! Compression into a simple bipartite graph on the two endpoint neighborhoods. -/
namespace E571.Up
noncomputable section
open Function Finset SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {P : Pattern} {k : ℕ}

theorem compressed (s : Finset (Word V (k+3))) {a b : V} (c : V → ℕ) (hs : s.Nonempty)
    (harc : ∀ p ∈ s, Arc G p) (hend : ∀ p ∈ s, ends p = (a,b)) (hl : Layer c s)
    (hpair : Set.InjOn pair (↑s : Set (Word V (k+3))))
    (hdis : ∀ p ∈ s, ∀ q ∈ s, ∀ i j : Fin k, val p (i.val+2) = val q (j.val+2) → p = q) :
    ∃ B : Pattern, Fintype.card B.V ≤ G.degree a + G.degree b ∧ s.card ≤ B.graph.edgeFinset.card ∧ B.qgraph k ⊑ G := by
  classical
  let X := s.image (fun p => val p 1)
  let Y := s.image (fun p => val p (k+2))
  let U := X ∪ Y
  have h₁ (p) (hp : p ∈ s) : G.Adj a (val p 1) := by
    have he : val p 0 = a := congrArg Prod.fst (hend p hp); simpa [he] using harc p hp 0 (by omega)
  have h₂ (p) (hp : p ∈ s) : G.Adj b (val p (k+2)) := by
    have he : val p (k+3) = b := congrArg Prod.snd (hend p hp); simpa [he] using (harc p hp (k+2) (by omega)).symm
  have hU : U.card ≤ G.degree a + G.degree b := by
    refine (card_union_le ..).trans (add_le_add (card_le_card (t := G.neighborFinset a) ?_) (card_le_card (t := G.neighborFinset b) ?_)) <;>
      rintro _ hv <;> obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    · exact (G.mem_neighborFinset _ _).mpr (h₁ p hp)
    · exact (G.mem_neighborFinset _ _).mpr (h₂ p hp)
  let left (p : s) : U := ⟨val p.1 1,mem_union_left _ (mem_image_of_mem _ p.2)⟩
  let right (p : s) : U := ⟨val p.1 (k+2),mem_union_right _ (mem_image_of_mem _ p.2)⟩
  let B : Pattern := {
    V := U, E := s, src := left, dst := right, side := fun v => decide (c v.1 = k+2)
    src_side := fun p => by simp [left,hl _ p.2 _ (by omega : 1 ≤ k+3)]
    dst_side := fun p => by simp [right,hl _ p.2 _ (by omega : k+2 ≤ k+3)]
    distinct := fun p q eq => Subtype.ext (hpair p.2 q.2 (by simpa [pair_eq,left,right] using congrArg (Prod.map Subtype.val Subtype.val) eq)) }
  refine ⟨B,(Fintype.card_coe U).le.trans hU,(Fintype.card_coe s).ge.trans (pat_edges B),?_⟩
  have hcX (v) (hv : v ∈ X) : c v = 1 := by obtain ⟨p,hp,rfl⟩ := mem_image.mp hv; exact hl p hp _ (by omega)
  have hcY (v) (hv : v ∈ Y) : c v = k+2 := by obtain ⟨p,hp,rfl⟩ := mem_image.mp hv; exact hl p hp _ (by omega)
  obtain ⟨p,hp⟩ := hs
  have ha : c a = 0 := by rw [← (show val p 0 = a from congrArg Prod.fst (hend p hp))]; exact hl _ hp _ (by omega)
  have hb : c b = k+3 := by rw [← (show val p (k+3) = b from congrArg Prod.snd (hend p hp))]; exact hl _ hp _ le_rfl
  let ap (i : Bool) := if i then b else a
  let u : Bool ⊕ B.V → V := Sum.elim ap Subtype.val
  have hap : Injective ap := by intro i j eq; have hh := congrArg c eq; cases i <;> cases j <;> simp_all only [ap,Bool.false_eq_true,if_false,if_true,ha,hb] <;> omega
  have hu : Injective u := by
    apply inj_elim hap Subtype.val_injective
    intro i v eq; have hh := congrArg c eq
    have hxy : c v.1 = 1 ∨ c v.1 = k+2 := (mem_union.mp v.2).imp (hcX _) (hcY _)
    cases i <;> simp only [ap,if_true,Bool.false_eq_true,if_false,ha,hb] at hh <;> omega
  let r (p : B.E) := middle p.1
  have hv (e : B.E) (i : ℕ) (hi : i ≤ k+1) : val (r e) i = val e.1 (1+i) := val_seg _ _ _ _ hi
  have hin (z : B.E × Fin k) : inside r z = val z.1.1 (z.2.val+2) := by rw [inside,hv _ _ (by omega),show 1+(z.2.val+1)=z.2.val+2 by omega]
  apply lift_routes u hu r
  · exact fun e => (harc e.1 e.2).seg (by omega)
  · intro e; exact pair_eq e.1
  · intro v; change G.Adj (ap (decide (c v.1 = k+2))) v.1
    rcases mem_union.mp v.2 with h|h
    · have hn : c v.1 ≠ k+2 := by have := hcX _ h; omega
      obtain ⟨q,hq,eq⟩ := mem_image.mp h; simpa [ap,hn,eq] using h₁ _ hq
    · have hy := hcY _ h; obtain ⟨q,hq,eq⟩ := mem_image.mp h; simpa [ap,hy,eq] using h₂ _ hq
  · rintro ⟨e,i⟩ ⟨f,j⟩ hh; simp only [hin] at hh
    have heq : e = f := Subtype.ext (hdis _ e.2 _ f.2 i j hh); subst f
    have hij := idx_eq_of_val_eq (hl.simple e.2) (i := i.val+2) (j := j.val+2) (by omega) (by omega) hh
    exact Prod.ext rfl (Fin.ext (Nat.add_right_cancel hij))
  · rintro (i|v) z eq <;> rw [hin] at eq <;> have hh := congrArg c eq <;> rw [hl _ z.1.2 _ (by omega)] at hh
    · cases i <;> simp [u,ap,ha,hb] at hh <;> omega
    · change c v.1 = _ at hh; rcases mem_union.mp v.2 with hx|hy
      · have := hcX _ hx; omega
      · have := hcY _ hy; omega

end
end E571.Up
