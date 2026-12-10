import Submission.HeavyRichBroom
import Submission.HeavyGlue

/-! # The two terminal brooms in a complete rich rectangle

The right broom is extracted avoiding the anchor `v`; the cost of avoiding
its footprint on the left is constant.  At odd parity the anchor itself
serves as the left apex.  At even parity we instead extract another broom,
whose leaves are in the large column set of the rectangle.
-/

namespace Erdos571.Heavy

open ApexPaths SimpleGraph Finset

/-- A positive-length simple path, and in particular a rich pair, has distinct endpoints. -/
private lemma ne_of_rich {V : Type} {G : SimpleGraph V} {h R : ℕ} {x y : V}
    (hh : 0 < h) (hrich : Rich G h R x y) : x ≠ y := by
  intro hxy
  obtain ⟨p, hp, hx, hy, -⟩ := hrich ∅ (by simp)
  have heq := hp.1 (hx.trans (hxy.trans hy.symm))
  exact hh.ne (by simpa [Fin.ext_iff] using heq)

/-- The neighbors in `X` which are not used by the right broom suffice for
all the odd-parity left terminals, and also for an even-parity spare. -/
private lemma fresh_neighbors {V : Type} {G : SimpleGraph V} {X Y : Finset V}
    {s t r m : ℕ} (B : Broom G Y s t r) (hX : gluePool s t m r ≤ X.card) :
    open Classical in s+1 ≤ (X \ B.footprint).card := by
  classical
  have hc := card_le_card_sdiff_add_card (s := X) (t := B.footprint)
  rw [B.card_footprint] at hc
  dsimp [gluePool] at hX
  omega

/-- Build a left star whose leaves are in `X`, disjoint from a given right broom. -/
private lemma neighbor_star {V : Type} {G : SimpleGraph V} {X Y : Finset V}
    {s t r m : ℕ} (B : Broom G Y s t r) (v : V) (hv : v ∉ B.footprint)
    (hAdj : ∀ x ∈ X, G.Adj v x) (hX : gluePool s t m r ≤ X.card) :
    ∃ L : Broom G X 1 s 0, Disjoint L.footprint B.footprint := by
  classical
  have hcard : Fintype.card (Fin s) ≤ (X \ B.footprint).card := by
    simpa using (Nat.le_succ s).trans (fresh_neighbors B hX)
  obtain ⟨g,hg⟩ := Function.Embedding.exists_of_card_le_finset hcard
  have mem (i : Fin s) := mem_sdiff.mp (hg (Set.mem_range_self i))
  refine ⟨zeroBroom v g (fun i => hAdj _ (mem i).1) (fun i => (mem i).1), ?_⟩
  rw [zeroBroom_footprint]
  refine disjoint_left.mpr fun w hw hw' => ?_
  rcases mem_insert.mp hw with rfl | hw
  · exact hv hw'
  · obtain ⟨i, _, rfl⟩ := mem_map.mp hw
    exact (mem i).2 hw'

/-- Richness and the large-degree cutoff depend on the constant in the lower
bound for `Y`, but the required size `gluePool` of `X` does not. -/
theorem force_rich_rectangle (s t m h r K A : ℕ) (hm : 0 < m) (hh : 2 ≤ h)
    (hr : r < h) (hK : 1 ≤ K) (hA : 0 < A) :
    ∃ R D : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ), D ≤ d → (∀ v, G.degree v ≤ K*d) → ∀ (v : V) (X Y : Finset V),
      (∀ x ∈ X, G.Adj v x) → gluePool s t m r ≤ X.card → d^(h-1) ≤ A*Y.card →
      (∀ x ∈ X, ∀ y ∈ Y, Rich G h R x y) →
      apexGraph (completeBipartiteGraph (Fin s) (Fin t)) Sum.isRight (m*h+r) ⊑ G := by
  classical
  -- At most (1+t+t*(s*r)) vertices are forbidden when building the left star.
  obtain ⟨Rr,Dr,rightB⟩ := richBroom s t r h K A 1 hh hr hK
  obtain ⟨Rl,Dl,leftB⟩ := richBroom 1 s 0 h K A (1+t+t*(s*r)) hh (by omega) hK
  let M := gluePool s t m r
  let R := Rr + Rl + glueBound s t m h r
  refine ⟨R, Dr + Dl + A*M, ?_⟩
  intro V _ G _ d hd hdeg v X Y hAdj hX hcol rich
  have hD1 : Dr ≤ d := by omega
  have hD2 : Dl ≤ d := by omega
  have hY : M ≤ Y.card := Nat.le_of_mul_le_mul_left (c := A)
    ((show A*M ≤ d by omega).trans ((Nat.le_self_pow (by omega : h-1 ≠ 0) d).trans hcol)) hA
  have hXY : Disjoint X Y := disjoint_left.mpr fun {z} hzX hzY =>
    ne_of_rich (by omega) (rich z hzX z hzY) rfl
  obtain ⟨x,hx⟩ : X.Nonempty := card_pos.mp ((show 0 < gluePool s t m r by
    unfold gluePool; omega).trans_le hX)
  obtain ⟨B,hBv⟩ := rightB G d R hD1 (by dsimp [R]; omega) hdeg x Y {v}
    (by simpa using (hAdj x hx).ne.symm) (by simp) hcol (rich x hx)
  have hv : v ∉ B.footprint := fun hz => disjoint_left.mp hBv hz (mem_singleton_self v)
  have leftStar : ∃ L : Broom G (if m%2=1 then X else Y) 1 s 0, Disjoint L.footprint B.footprint := by
    by_cases hp : m%2=1
    · rw [if_pos hp]
      exact neighbor_star B v hv hAdj hX
    · rw [if_neg hp]
      have hf := fresh_neighbors B hX
      obtain ⟨w,hw⟩ : (X \ B.footprint).Nonempty := card_pos.mp (by omega)
      exact leftB G d R hD2 (by dsimp [R]; omega) hdeg w Y B.footprint
        (mem_sdiff.mp hw).2 (by simp) hcol (rich w (mem_sdiff.mp hw).1)
  obtain ⟨L,sep⟩ := leftStar
  exact heavyGlue hm (by omega) L B sep hXY hX hY (by dsimp [R]; omega) rich

end Erdos571.Heavy
