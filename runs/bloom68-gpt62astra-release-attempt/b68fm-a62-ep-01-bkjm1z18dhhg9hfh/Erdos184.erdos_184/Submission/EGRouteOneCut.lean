import Submission.EGBase

/-!
# Cut estimates for routing one path

When forbidden vertices are deleted, charge at most `Z.card` lost neighbors
per vertex on the smaller side of the cut. In contrast, spent edges are
charged only once in total, since the sides of the cut are disjoint.
-/

namespace EG.RouteOne

open Finset

theorem mem_neigh {D : Edges} {v w : ℕ} {U : Finset ℕ} :
    w ∈ neigh D v U ↔ w ∈ U ∧ s(v,w) ∈ D := Finset.mem_filter

private theorem card_le_three {L A B C : Finset ℕ} (h : L ⊆ A ∪ B ∪ C) :
    L.card ≤ A.card + B.card + C.card :=
  (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))

/-- At least half the prescribed degree survives at each terminal. -/
theorem survivors_large {E F : Edges} {P Z : Finset ℕ} {n q v : ℕ} (hq : 0 < q)
    (hn : n ≤ q * (neigh E v P).card) (hz : Z.card ≤ n / (10*q))
    (hf : (neigh F v P).card ≤ n / (100*q)) :
    n ≤ 2*q*(neigh (E \ F) v (P \ Z)).card := by
  have hsub : neigh E v P ⊆ neigh (E \ F) v (P \ Z) ∪ Z ∪ neigh F v P := by
    intro w hw
    obtain ⟨hp, he⟩ := mem_neigh.mp hw
    by_cases hF : s(v,w) ∈ F
    · exact mem_union_right _ (mem_neigh.mpr ⟨hp, hF⟩)
    apply mem_union_left
    by_cases hZ : w ∈ Z
    · exact mem_union_right _ hZ
    · exact mem_union_left _ (mem_neigh.mpr ⟨mem_sdiff.mpr ⟨hp, hZ⟩, mem_sdiff.mpr ⟨he, hF⟩⟩)
  have h := hn.trans (Nat.mul_le_mul_left q (card_le_three hsub))
  have hZ := (Nat.le_div_iff_mul_le (by positivity : 0 < 10*q)).mp hz
  have hF := (Nat.le_div_iff_mul_le (by positivity : 0 < 100*q)).mp hf
  linarith only [h, hZ, hF]

private theorem cut_swap (D : Edges) (L R : Finset ℕ) : cutSize D L R = cutSize D R L := by
  classical
  unfold cutSize neigh
  simp only [card_filter]
  rw [sum_comm]
  conv_lhs => enter [2, y, 2, x]; rw [Sym2.eq_swap]

/-- Sending each ordered crossing incidence to its unoriented edge is
injective: a reversed pair would have a vertex on both sides. -/
private theorem cut_le_edges (F : Edges) {L R : Finset ℕ} (hd : Disjoint L R) :
    cutSize F L R ≤ F.card := by
  classical
  rw [cutSize, ← card_sigma (σ := fun _ : ℕ => ℕ) L (fun v => neigh F v R)]
  apply card_le_card_of_injOn (fun p => s(p.1,p.2))
  · intro p hp
    exact (mem_neigh.mp (mem_sigma.mp hp).2).2
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact (disjoint_left.mp hd (mem_sigma.mp hab).1 (mem_neigh.mp (mem_sigma.mp hcd).2).1).elim

private theorem cut_deletions {E F : Edges} {P L R Z : Finset ℕ}
    (hd : Disjoint L R) (hcover : P \ L ⊆ R ∪ Z) :
    cutSize E L (P \ L) ≤ cutSize (E \ F) L R + F.card + L.card * Z.card := by
  have h (v : ℕ) : neigh E v (P \ L) ⊆ neigh (E \ F) v R ∪ neigh F v R ∪ Z := by
    intro w hw
    obtain ⟨hwP, he⟩ := mem_neigh.mp hw
    rcases mem_union.mp (hcover hwP) with hwR | hwZ
    · apply mem_union_left
      by_cases hF : s(v,w) ∈ F
      · exact mem_union_right _ (mem_neigh.mpr ⟨hwR, hF⟩)
      · exact mem_union_left _ (mem_neigh.mpr ⟨hwR, mem_sdiff.mpr ⟨he, hF⟩⟩)
    · exact mem_union_right _ hwZ
  calc
    cutSize E L (P \ L) ≤ ∑ v ∈ L, ((neigh (E \ F) v R).card + (neigh F v R).card + Z.card) :=
      sum_le_sum fun v _ => card_le_three (h v)
    _ = cutSize (E \ F) L R + cutSize F L R + L.card * Z.card := by simp [cutSize, sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_left (cut_le_edges F hd) _) _

/-- Apply expansion on a side of at most half the reservoir. The surviving
cut has at least `n²/(4q²)` edges as soon as this side has size `n/(2q)`. -/
private theorem half_cut {E F : Edges} {P L R Z : Finset ℕ} {n q : ℕ} (hq : 3 ≤ q)
    (hex : Expands E P ((n : ℝ) / q)) (hL : L ⊆ P) (hhalf : 2*L.card ≤ P.card)
    (hbig : n ≤ 2*q*L.card) (hd : Disjoint L R) (hcover : P \ L ⊆ R ∪ Z)
    (hZ : Z.card ≤ n / (10*q)) (hF : F.card ≤ n^2 / q^4) :
    n^2 ≤ 4*q^2*cutSize (E \ F) L R := by
  have hq0 : 0 < q := by omega
  have he := hex L hL hhalf
  rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hq0)] at he
  have he' : n * L.card ≤ q * cutSize E L (P \ L) := by rw [mul_comm q]; exact_mod_cast he
  have hcut := he'.trans (Nat.mul_le_mul_left q (cut_deletions (F := F) hd hcover))
  have hZ4 : Z.card * (4*q) ≤ n :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right q (by decide : 4 ≤ 10))).trans
      ((Nat.le_div_iff_mul_le (by positivity)).mp hZ)
  have hclean : 3*n*L.card ≤ 4*q*(cutSize (E \ F) L R + F.card) := by
    linarith only [hcut, Nat.mul_le_mul_left L.card hZ4]
  have hq2 : 8 ≤ q^2 := (by decide : 8 ≤ 3^2).trans (Nat.pow_le_pow_left hq 2)
  have hcoef : 8*q^2 ≤ q^4 := (Nat.mul_le_mul_right _ hq2).trans_eq (by ring)
  have hF8 : F.card * (8*q^2) ≤ n^2 :=
    (Nat.mul_le_mul_left _ hcoef).trans ((Nat.le_div_iff_mul_le (by positivity)).mp hF)
  linarith only [Nat.mul_le_mul_left q hclean, Nat.mul_le_mul_left n hbig, hF8]

/-- The next layer in `R` accessible by an available edge from `L`. -/
noncomputable def frontier (D : Edges) (L R : Finset ℕ) : Finset ℕ :=
  open scoped Classical in R.filter fun w => ∃ v ∈ L, s(v,w) ∈ D

theorem mem_frontier {D : Edges} {L R : Finset ℕ} {w : ℕ} :
    w ∈ frontier D L R ↔ w ∈ R ∧ ∃ v ∈ L, s(v,w) ∈ D := by
  classical
  exact mem_filter

private theorem cut_le_frontier (D : Edges) (L R : Finset ℕ) :
    cutSize D L R ≤ L.card * (frontier D L R).card := by
  calc
    cutSize D L R ≤ ∑ _v ∈ L, (frontier D L R).card := by
      apply sum_le_sum
      intro v hv
      apply card_le_card
      intro w hw
      obtain ⟨hwR, he⟩ := mem_neigh.mp hw
      exact mem_frontier.mpr ⟨hwR, v, hv, he⟩
    _ = _ := by simp

/-- Until one side of the available cut is small, a step adds at least
`n/(4q²)` vertices. Use expansion on the smaller side, whichever it is. -/
theorem frontier_growth {E F : Edges} {P Z L : Finset ℕ} {n q : ℕ}
    (hq : 3 ≤ q) (hn : 0 < n) (hP : P.card ≤ n) (hex : Expands E P ((n : ℝ) / q))
    (hL : L ⊆ P \ Z) (hbig : n ≤ 2*q*L.card) (hopp : n ≤ 2*q*((P \ Z) \ L).card)
    (hZ : Z.card ≤ n / (10*q)) (hF : F.card ≤ n^2 / q^4) :
    n ≤ 4*q^2*(frontier (E \ F) L ((P \ Z) \ L)).card := by
  let R := (P \ Z) \ L
  have hp : L ∪ R = P \ Z := union_sdiff_of_subset hL
  have hd : Disjoint L R := disjoint_sdiff
  have hsize : L.card + R.card ≤ P.card := by
    rw [← card_union_of_disjoint hd, hp]; exact card_le_card sdiff_subset
  have cover {S T : Finset ℕ} (h : S ∪ T = P \ Z) : P \ S ⊆ T ∪ Z := by
    intro v hv
    obtain ⟨hvP, hvS⟩ := mem_sdiff.mp hv
    by_cases hvZ : v ∈ Z
    · exact mem_union_right _ hvZ
    · have hu : v ∈ S ∪ T := h ▸ mem_sdiff.mpr ⟨hvP, hvZ⟩
      exact mem_union_left _ ((mem_union.mp hu).resolve_left hvS)
  have hLP : L ⊆ P := hL.trans sdiff_subset
  have hlo : n^2 ≤ 4*q^2*cutSize (E \ F) L R := by
    by_cases hle : L.card ≤ R.card
    · exact half_cut hq hex hLP (by omega) hbig hd (cover hp) hZ hF
    · rw [cut_swap]
      exact half_cut hq hex (sdiff_subset.trans sdiff_subset) (by omega) hopp hd.symm
        (cover (union_comm R L ▸ hp)) hZ hF
  have hup := (cut_le_frontier (E \ F) L R).trans
    (Nat.mul_le_mul_right _ ((card_le_card hLP).trans hP))
  apply Nat.le_of_mul_le_mul_left _ hn
  calc n*n = n^2 := (sq _).symm
       _ ≤ 4*q^2*(n*(frontier (E \ F) L R).card) := hlo.trans (Nat.mul_le_mul_left _ hup)
       _ = _ := by ring

end EG.RouteOne
