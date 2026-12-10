import Submission.LiftBasic
import Submission.LiftStack

/-! One change of physical representative at a projected position. The
spokes of older tours remain forbidden, including those in popped cycles. -/
namespace EG.Lift
open SimpleGraph

variable {B R : ES} {X Z : VS} {π : ℕ → ℕ} {D : ℕ}

lemma Setup.join (s : Setup B R X Z π D) {A F : ES} (hA : A ⊆ B) (hF : ∀ t ∈ X, deg F t ≤ D)
    {x y root : ℕ} (l : Live x root) (hx : x ∈ verts A) (hy : y ∈ verts A) (hπ : π y = π x)
    (newY : y ≠ x → y ∉ l.path.support)
    (free : ∀ t ∈ X, π t = π x → ∀ z ∈ Z, s(t,z) ∉ l.all) :
    ∃ (m : Live y root) (W : ES), W ⊆ R \ F ∧
      Batch (fun t ↦ t ∈ X ∧ t ∈ verts A ∧ π t = π x) Z W ∧
      m.all = l.all ∪ W ∧ m.bill Z D ≤ l.bill Z D + W.card ∧
      ∀ t ∈ m.path.support, t ∉ Z → t = y ∨ t ∈ l.path.support := by
  by_cases h : y = x
  · subst y; exact ⟨l, ∅, by simp, Batch.empty .., by simp, by simp, fun _ ht _ ↦ Or.inr ht⟩
  have bx := verts_mono hA hx
  have by' := verts_mono hA hy
  have nx := Finset.disjoint_left.mp s.cleared bx
  have ny := Finset.disjoint_left.mp s.cleared by'
  obtain ⟨xt,yt,pool⟩ := s.collision x bx y by' (Ne.symm h) hπ.symm
  obtain ⟨z,hz,rx,ry,fx,fy,guard⟩ := fresh_middle pool (hF x xt) (hF y yt) (middles Z l.path)
  have zx : Full.Adj z x := fun eq ↦ nx (eq ▸ hz)
  have yz : Full.Adj y z := fun eq ↦ ny (eq ▸ hz)
  have fresh : s(z,x) ∉ l.all := Sym2.eq_swap ▸ free x xt rfl z hz
  obtain ⟨n, hn, hbill, hsupp⟩ := l.middle zx fresh hz D guard
  have yn : y ∉ n.path.support := by
    intro mem; rcases hsupp _ mem with he | ho
    · exact yz.ne he
    · exact newY h ho
  have fe : s(y,z) ∉ n.all := by
    rw [hn, Finset.mem_insert]; rintro (eq | old)
    · rcases Sym2.eq_iff.mp eq with hh | hh
      · exact yz.ne hh.1
      · exact h hh.1
    · exact free y yt hπ z hz old
  let m := n.push yz yn fe
  let W : ES := {s(x,z),s(y,z)}
  have hw : W ⊆ R \ F := by
    intro e he; rcases Finset.mem_insert.mp he with rfl | he
    · exact Finset.mem_sdiff.mpr ⟨rx,fx⟩
    · obtain rfl := Finset.mem_singleton.mp he; exact Finset.mem_sdiff.mpr ⟨ry,fy⟩
  refine ⟨m,W,hw,Batch.pair ⟨xt,hx,rfl⟩ ⟨yt,hy,hπ⟩ nx ny hz (Ne.symm h),?_,?_,?_⟩
  · change (n.push yz yn fe).all = _
    rw [Live.push_all, hn, Sym2.eq_swap (a := z) (b := x)]
    ext; simp only [W, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; tauto
  · have hcard : 0 < W.card := Finset.card_pos.mpr ⟨s(x,z), Finset.mem_insert_self ..⟩
    change (n.push yz yn fe).bill Z D ≤ _
    rw [Live.push_bill, if_neg ny]; omega
  · intro t ht nt
    rcases List.mem_cons.mp ht with ht | ht
    · exact Or.inl ht
    · rcases hsupp _ ht with rfl | ho
      · exact (nt hz).elim
      · exact Or.inr ho

end EG.Lift
