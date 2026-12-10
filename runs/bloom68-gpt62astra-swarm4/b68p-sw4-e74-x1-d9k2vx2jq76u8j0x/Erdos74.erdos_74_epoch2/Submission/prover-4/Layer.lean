import Submission.BallColor
import Submission.Stitch

/-! # Coloring by layers as larger collections of odd walks are hit -/

namespace Erdos74
open SimpleGraph

/-- Length bound on walks tested at scale `i`. -/
def girthScale (i : ℕ) : ℕ := 2*((2*(i+1)+1)*((i+1)*(i+2))+(i+1))+1

private def centers {V : Type*} [DecidableEq V] (D : ℕ → Finset (Sym2 V)) : ℕ → Finset V
  | 0 => ∅
  | i+1 => centers D i ∪ (D (i+1)).biUnion Sym2.toFinset

private theorem centersCard {V : Type*} [DecidableEq V] {D : ℕ → Finset (Sym2 V)}
    (h : ∀ i, (D i).card ≤ i) (i : ℕ) : (centers D i).card ≤ i*(i+1) := by
  induction i with
  | zero => simp [centers]
  | succ i ih =>
    have hU := Finset.card_biUnion_le_card_mul (D (i+1)) Sym2.toFinset 2 fun e _ ↦
      show e.toFinset.card ≤ 2 by rw [Sym2.card_toFinset]; split <;> decide
    calc
      _ ≤ (centers D i).card + ((D (i+1)).biUnion Sym2.toFinset).card := Finset.card_union_le ..
      _ ≤ i*(i+1) + (i+1)*2 := Nat.add_le_add ih (hU.trans (Nat.mul_le_mul_right 2 (h (i+1))))
      _ = (i+1)*(i+1+1) := by ring

private def near {V : Type*} (G : SimpleGraph V) (T : Finset V) (r : ℕ) (x : V) : Prop :=
  ∃ t ∈ T, ∃ w : G.Walk t x, w.length ≤ r

/-- Stop at the first center on the reversed walk. No edge that is used before this
point was deleted, since both endpoints of each deleted edge are centers. -/
private theorem rescue {V : Type*} {G : SimpleGraph V} {T : Finset V} {D : Finset (Sym2 V)}
    (hd : ∀ {x y : V}, s(x,y) ∈ D → x ∈ T) {x t : V} (p : G.Walk x t) (ht : t ∈ T) :
    near (G.deleteEdges ↑D) T p.length x := by
  classical
  induction p with
  | nil => exact ⟨_,ht,.nil,by simp⟩
  | @cons x u t h p ih =>
    by_cases hx : x ∈ T
    · exact ⟨x,hx,.nil,by simp⟩
    obtain ⟨a,ha,q,hq⟩ := ih ht
    have he : (G.deleteEdges ↑D).Adj x u := deleteEdges_adj.mpr ⟨h, fun hh ↦ hx (hd hh)⟩
    exact ⟨a,ha,q.concat he.symm,by simpa using Nat.add_le_add_right hq 1⟩

/-- At each successive length cutoff `girthScale i`, we only need `i` edges
hitting the odd closed walks. This guarantees that the whole graph is four-colorable. -/
theorem layerColor {V : Type*} (G : SimpleGraph V)
    (h : ∀ i : ℕ, ∃ D : Finset (Sym2 V), D.card ≤ i ∧ ∀ v (w : (G.deleteEdges ↑D).Walk v v),
      w.length ≤ girthScale i → Even w.length) : G.Colorable 4 := by
  classical
  choose D hD hev using h
  let T := centers D
  let P (i : ℕ) (x : V) := near G (T i) i x
  have hmono (i : ℕ) : T i ⊆ T (i+1) := Finset.subset_union_left
  have hdel (i : ℕ) {x y : V} (he : s(x,y) ∈ D i) : x ∈ T i := by
    cases i with
    | zero =>
      have hz : D 0 = ∅ := Finset.card_eq_zero.mp (by have hh := hD 0; omega)
      simp [hz] at he
    | succ i =>
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,he,by simp⟩)
  have self (i : ℕ) {x : V} (hx : x ∈ T i) : P i x := ⟨x,hx,.nil,by simp⟩
  apply stitchLayers G P
  · intro i x y hx e
    obtain ⟨a,ha,q,hq⟩ := hx
    exact ⟨a,hmono i ha,q.concat e,by simpa using Nat.add_le_add_right hq 1⟩
  · intro j
    cases j with
    | zero =>
      refine ⟨fun _ ↦ 0, ?_⟩
      rintro x y ⟨a,ha,_⟩
      exact (Finset.notMem_empty a ha).elim
    | succ i =>
      let H := G.deleteEdges (D i : Set (Sym2 V))
      have hn := centersCard hD (i+1)
      obtain ⟨c,hc⟩ := ballColor H (T (i+1)) (i+1) (girthScale i)
        (by dsimp [girthScale, T]; gcongr) (hev i)
      have near' {x : V} (hx : P (i+1) x) : near H (T (i+1)) (i+1) x := by
        obtain ⟨t,ht,q,hq⟩ := hx
        obtain ⟨a,ha,p,hp⟩ := rescue (D := D i) (fun z ↦ hmono i (hdel i z)) q.reverse ht
        exact ⟨a,ha,p,hp.trans (by simpa using hq)⟩
      refine ⟨c,?_⟩
      intro x y hx hx' hy _ e
      refine hc (near' hx) (near' hy) (deleteEdges_adj.mpr ⟨e,?_⟩)
      exact fun he ↦ hx' i (by omega) (self i (hdel i he))
  · apply outsideColor G _ D girthScale _ _ hev
    · intro i; unfold girthScale; omega
    · intro i x hx y _ _ he
      exact hx ⟨i, self i (hdel i he)⟩

end Erdos74
