import Submission.Proof.WeakRainbow
import Submission.Proof.F160Data
import Submission.Proof.SubdivisionBounds

/-! Actual retained thin cells in a spanning physical subgraph. Caps are
frozen in `G`, but imposed only on the two diagonals of a retained cell. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
open Finset
open scoped Classical
namespace WeakSector
attribute [local instance 2000] graphDecidable
variable {V : Type*} [Fintype V]

noncomputable def codeg (G : SimpleGraph V) (a b : V) : ℕ :=
  (G.neighborFinset a ∩ G.neighborFinset b).card

lemma codeg_comm (G : SimpleGraph V) (a b : V) : codeg G a b = codeg G b a := by
  simp [codeg, inter_comm]

/-- A retained square b-a-u-v-b. No condition is imposed on any other pair. -/
def ThinCell (G K : SimpleGraph V) (C : ℕ) (b a u v : V) : Prop :=
  b ≠ u ∧ a ≠ v ∧ K.Adj b a ∧ K.Adj b v ∧ K.Adj u a ∧ K.Adj u v ∧
    codeg G b u ≤ C ∧ codeg G a v ≤ C

noncomputable def rootPool (G K : SimpleGraph V) (C : ℕ) (b a v : V) : Finset V :=
  univ.filter fun u => ThinCell G K C b a u v

@[simp] lemma mem_rootPool (G K : SimpleGraph V) (C : ℕ) (b a u v : V) :
    u ∈ rootPool G K C b a v ↔ ThinCell G K C b a u v := by simp [rootPool]

lemma rootPool_symm (G K : SimpleGraph V) (C : ℕ) (b a v : V) :
    rootPool G K C b a v = rootPool G K C b v a := by
  ext u
  simp only [mem_rootPool, ThinCell, codeg_comm G a v]
  tauto

@[simp] lemma rootPool_self (G K : SimpleGraph V) (C : ℕ) (b a : V) :
    rootPool G K C b a a = ∅ := by ext u; simp [ThinCell]

@[simp] lemma middle_not_mem_rootPool (G K : SimpleGraph V) (C : ℕ) (b a v : V) :
    b ∉ rootPool G K C b a v := by simp [ThinCell]

lemma rootPool_card (G K : SimpleGraph V) (hKG : K ≤ G) (C : ℕ) (b a v : V) :
    (rootPool G K C b a v).card ≤ C - 1 := by
  by_cases he : (rootPool G K C b a v).Nonempty
  · obtain ⟨u,hu⟩ := he
    have hi := (mem_rootPool G K C b a u v).1 hu
    have hs : insert b (rootPool G K C b a v) ⊆ G.neighborFinset a ∩ G.neighborFinset v := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact mem_inter.2 ⟨by simpa using (hKG hi.2.2.1).symm,
          by simpa using (hKG hi.2.2.2.1).symm⟩
      · have hi := (mem_rootPool G K C b a x v).1 hx
        exact mem_inter.2 ⟨by simpa using (hKG hi.2.2.2.2.1).symm,
          by simpa using (hKG hi.2.2.2.2.2.1).symm⟩
    have hb := (card_le_card hs).trans hi.2.2.2.2.2.2.2
    rw [card_insert_of_notMem (middle_not_mem_rootPool G K C b a v)] at hb
    omega
  · rw [not_nonempty_iff_eq_empty.1 he]; simp

/-- The crucial local color cap. It is derived from actual thin cells;
no global codegree hypothesis, and no exceptional relation, occurs. -/
theorem rootPool_color_cap (G K : SimpleGraph V) (hKG : K ≤ G) (C : ℕ) (b u : V) :
    (colorSupport (K.neighborFinset b) (rootPool G K C b) u).card ≤ C := by
  let A := colorSupport (K.neighborFinset b) (rootPool G K C b) u
  by_cases he : A.Nonempty
  · obtain ⟨v,hv⟩ := he
    obtain ⟨_,a,ha,hu⟩ := mem_filter.1 hv
    have hi := (mem_rootPool G K C b a u v).1 hu
    have hs : A ⊆ G.neighborFinset b ∩ G.neighborFinset u := by
      intro w hw
      obtain ⟨hw,b',hb',hu'⟩ := mem_filter.1 hw
      have hj := (mem_rootPool G K C b b' u w).1 hu'
      exact mem_inter.2 ⟨by simpa using hKG hj.2.2.2.1,
        by simpa using hKG hj.2.2.2.2.2.1⟩
    exact (card_le_card hs).trans hi.2.2.2.2.2.2.1
  · change A.card ≤ C
    rw [not_nonempty_iff_eq_empty.1 he]; simp

/-- Actual retained squares containing an oriented fixed edge, counted once
by their other corner and other neighbor. -/
noncomputable def edgeCellCount (G K : SimpleGraph V) (C : ℕ) (b a : V) : ℕ :=
  ∑ v ∈ K.neighborFinset b, (rootPool G K C b a v).card

lemma edgeCellCount_le (G K : SimpleGraph V) (hKG : K ≤ G) (C : ℕ) (b a : V) :
    edgeCellCount G K C b a ≤
      (linkNeighbors (K.neighborFinset b) (rootPool G K C b) a).card * C := by
  calc
    _ = ∑ v ∈ linkNeighbors (K.neighborFinset b) (rootPool G K C b) a,
        (rootPool G K C b a v).card := by
      symm
      apply sum_subset (filter_subset _ _)
      intro v hv hn
      have he : ¬ (rootPool G K C b a v).Nonempty := by
        intro h; exact hn (mem_filter.2 ⟨hv,h⟩)
      simp [not_nonempty_iff_eq_empty.1 he]
    _ ≤ ∑ _v ∈ linkNeighbors (K.neighborFinset b) (rootPool G K C b) a, C :=
      sum_le_sum (fun v _ => (rootPool_card G K hKG C b a v).trans (Nat.sub_le _ _))
    _ = _ := by simp

/-- Minimum link degree is deduced from the actual per-edge cell census. -/
lemma link_degree_of_core (G K : SimpleGraph V) (hKG : K ≤ G) (C m : ℕ)
    (hC : 0 < C) (b a : V) (hfloor : m*C ≤ edgeCellCount G K C b a) :
    m ≤ (linkNeighbors (K.neighborFinset b) (rootPool G K C b) a).card := by
  exact Nat.le_of_mul_le_mul_right (hfloor.trans (edgeCellCount_le G K hKG C b a)) hC

/-- A fresh physical nine-vertex lock, globally injective, through a fixed
oriented core edge. All seven new images avoid the SAME used set. -/
structure FreshLock (K : SimpleGraph V) (W : Finset V) (a b : V) where
  image : Fin 9 → V
  certificate : Finite713.LockCertificate K image
  fixed0 : image 0 = a
  fixed1 : image 1 = b
  fresh : ∀ i, i ≠ 0 → i ≠ 1 → image i ∉ W

/-- The actual local physical theorem, with an explicit finite size guard.
The guard concerns link size and cell density, not any off-family pair. -/
theorem fresh_lock_of_thin_core (G K : SimpleGraph V) (hKG : K ≤ G)
    (X Y : Set V) (hXY : K.IsBipartiteWith X Y)
    (C m w : ℕ) (hC : 0 < C) (a b : V) (hb : b ∈ X) (hba : K.Adj b a)
    (W : Finset V) (haW : a ∈ W) (hbW : b ∈ W) (hW : W.card ≤ w)
    (hcore : ∀ v, K.Adj b v → m*C ≤ edgeCellCount G K C b v)
    (hlarge : (K.neighborFinset b).card * (2*C+1) <
      (m-w*(C+1)) * (m-(w*(C+1)+C*C+1))) :
    Nonempty (FreshLock K W a b) := by
  let S := K.neighborFinset b
  let L := rootPool G K C b
  obtain ⟨f⟩ := exists_rainbowFan S W L a C m w (by simpa [S] using hba) haW
    (rootPool_symm G K C b) (rootPool_self G K C b)
    (fun x y => (rootPool_card G K hKG C b x y).trans (Nat.sub_le _ _))
    (rootPool_color_cap G K hKG C b)
    (fun v hv => link_degree_of_core G K hKG C m hC b v (hcore v (by simpa [S] using hv))) hW hlarge
  have hcY (i : Fin 4) : f.cross i ∈ Y :=
    hXY.mem_of_mem_adj hb (by simpa [S] using f.cross_mem i)
  have hm0 := (mem_rootPool G K C b _ _ _).1 f.mem0
  have hm1 := (mem_rootPool G K C b _ _ _).1 f.mem1
  have hm2 := (mem_rootPool G K C b _ _ _).1 f.mem2
  have hm3 := (mem_rootPool G K C b _ _ _).1 f.mem3
  have hrX (i : Fin 4) : f.root i ∈ X := by
    fin_cases i
    · exact hXY.mem_of_mem_adj' (hcY 0) hm0.2.2.2.2.1
    · exact hXY.mem_of_mem_adj' (hcY 1) hm1.2.2.2.2.1
    · exact hXY.mem_of_mem_adj' (hcY 0) hm2.2.2.2.2.1
    · exact hXY.mem_of_mem_adj' (hcY 1) hm3.2.2.2.2.1
  have hbc (i : Fin 4) : b ≠ f.cross i := by
    intro h; exact Set.disjoint_left.1 hXY.disjoint hb (h.symm ▸ hcY i)
  have hbr (i : Fin 4) : b ≠ f.root i := by
    intro h; exact f.root_fresh i (h ▸ hbW)
  have hcr (i j : Fin 4) : f.cross i ≠ f.root j := by
    intro h; exact Set.disjoint_left.1 hXY.disjoint (hrX j) (h ▸ hcY i)
  let g : Fin 9 → V := ![f.cross 0,b,f.cross 1,f.root 0,f.cross 2,f.root 1,
    f.root 2,f.cross 3,f.root 3]
  have hgi : Function.Injective g := by
    intro i j he
    fin_cases i <;> fin_cases j <;>
      simp_all [g, f.cross_injective.eq_iff, f.root_injective.eq_iff, Ne.symm]
  have he0 : K.Adj b (f.cross 0) := by simpa [S] using f.cross_mem 0
  have he1 : K.Adj b (f.cross 1) := by simpa [S] using f.cross_mem 1
  have he2 : K.Adj b (f.cross 2) := by simpa [S] using f.cross_mem 2
  have he3 : K.Adj b (f.cross 3) := by simpa [S] using f.cross_mem 3
  refine ⟨{ image := g, certificate := ?_, fixed0 := f.fixed, fixed1 := rfl, fresh := ?_ }⟩
  · exact ⟨hgi,he0.symm,he1,hm0.2.2.2.2.2.1,hm1.2.2.2.2.2.1.symm,
      hm2.2.2.2.2.2.1,hm3.2.2.2.2.2.1.symm,
      hm0.2.2.2.2.1.symm,he2,hm1.2.2.2.2.1.symm,
      hm2.2.2.2.2.1.symm,he3,hm3.2.2.2.2.1.symm⟩
  · intro i hi0 hi1
    fin_cases i <;> simp_all [g, f.cross_fresh, f.root_fresh]

end WeakSector
