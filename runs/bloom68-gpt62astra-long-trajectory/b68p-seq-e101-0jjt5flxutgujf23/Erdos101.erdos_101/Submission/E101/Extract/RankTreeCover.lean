import Submission.E101.Extract.RankTreeStop
import Submission.E101.Extract.RankTreeCharge

/-! # From a Jensen top to one disjoint passing partition

`e` is the exponent of the resolution `q = 2^e`; the absolute stopping
side is `2^(j+e)`, independent of the top exponent `l+2`. No extra supply
of passing squares or bound on the raw upper bill is assumed here.
-/
namespace E101.RankTree
noncomputable section
open Finset RankBill

abbrev top (l : ℕ) (a : Addr) : Node := ⟨l+2,a⟩
abbrev mesh (S : Node) (e : ℕ) (a : Addr) : Node := ⟨S.lev-e,a⟩

theorem side_mesh {S : Node} {e : ℕ} (he : e ≤ S.lev) (a : Addr) : S.side = 2^e * (mesh S e a).side := by
  simp only [Node.side, ← pow_add, Nat.add_sub_of_le he]

/-- Test both densities on **every** aligned mesh cell of the triple. -/
def Passes (e : ℕ) (b w : Addr → ℝ) (d U : ℝ) (S : Node) : Prop :=
  ∀ a, (mesh S e a).cells ⊆ (S.halo 1).cells →
    d ≤ Jensen.mean (mesh S e a).cells b ∧ Jensen.mean (mesh S e a).cells w ≤ U

abbrev Bad (N j l : ℕ) (a : Addr) (b w : Addr → ℝ) (d U : ℝ) :=
  Jensen.bad (Jensen.dyadic (Jensen.squareBoard N)) j (l+2) (top l a).cells b w d U

/-- The only part of a buffered Jensen top needed below. -/
structure Budget (N j l : ℕ) (a : Addr) (b w : Addr → ℝ) (d U ε : ℝ) : Prop where
  height : l+2 ≤ N
  part : (top l a).cells ∈ (Jensen.dyadic (Jensen.squareBoard N) (l+2)).parts
  bad : ((Bad N j l a b w d U).card : ℝ) ≤ ε * (top l a).cells.card

/-- Recover the full square, with its address, from Jensen's part-valued output. -/
theorem budget_of_part {N j l : ℕ} {H : Finset Addr} {b w : Addr → ℝ} {d U ε : ℝ}
    (hN : l+2 ≤ N) (hH : H ∈ (Jensen.dyadic (Jensen.squareBoard N) (l+2)).parts)
    (hbad : (Jensen.bad (Jensen.dyadic (Jensen.squareBoard N)) j (l+2) H b w d U).card ≤ ε * H.card) :
    ∃ a, (top l a).cells = H ∧ Budget N j l a b w d U ε := by
  obtain ⟨p,hp⟩ := (Jensen.dyadic _ _).nonempty_of_mem_parts hH
  have eqn := (Jensen.dyadic_part_eq_tile hN ((Jensen.dyadic _ _).le hH hp)).symm
  rw [(Jensen.dyadic _ _).part_eq_of_mem hH hp] at eqn
  subst H
  exact ⟨_,rfl,hN,hH,hbad⟩

variable {N j l e : ℕ} {a : Addr} {b w : Addr → ℝ} {d U ε : ℝ}

/-- Why this test cell failed and where all its unit atoms were charged. -/
structure FailedCell (e : ℕ) (b w : Addr → ℝ) (d U : ℝ) (bad : Finset Addr) (S : Node) (t : Addr) : Prop where
  triple : (mesh S e t).cells ⊆ (S.halo 1).cells
  fails : Jensen.mean (mesh S e t).cells b < d ∨ U < Jensen.mean (mesh S e t).cells w
  charged : (mesh S e t).cells ⊆ bad

/-- Every test in the subtree has its *entire* halo in the top. -/
theorem halo_in_top {S : Node} (hs : S.cells ⊆ (Node.quarter l a).cells) :
    (S.halo 1).cells ⊆ (top l a).cells := (Node.halo_mono hs 1).trans (Node.quarter_margin l a)

/-- Failure produces a *whole* aligned mesh tile in the actual Jensen bad
union. `inside` checks the halo, not merely the tested square. -/
theorem Budget.witness (h : Budget N j l a b w d U ε) {S : Node}
    (lo : j+e ≤ S.lev) (hi : S.lev ≤ l+2) (inside : (S.halo 1).cells ⊆ (top l a).cells)
    (fail : ¬ Passes e b w d U S) : ∃ t, FailedCell e b w d U (Bad N j l a b w d U) S t := by
  classical
  unfold Passes at fail; push Not at fail
  obtain ⟨t,ht,hfail⟩ := fail
  have price : Jensen.mean (mesh S e t).cells b < d ∨ U < Jensen.mean (mesh S e t).cells w := by
    by_cases hd : d ≤ Jensen.mean (mesh S e t).cells b
    · exact Or.inr (hfail hd)
    · exact Or.inl (lt_of_not_ge hd)
  refine ⟨t,ht,price,fun z hz => (Jensen.mem_bad_iff (Jensen.dyadic_mono _) h.part).2 ?_⟩
  have hzH := inside (ht hz)
  refine ⟨hzH,S.lev-e,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  have hzB := (Jensen.dyadic _ _).le h.part hzH
  simp only [Jensen.levelMean,Jensen.dyadic_part_eq_tile (show S.lev-e ≤ N by have := h.height; omega) hzB,
    Node.mem_cells.mp hz]
  exact price

private theorem top_side (l : ℕ) (a : Addr) : (top l a).side = 4*(Node.quarter l a).side := by
  simp [Node.side,Node.quarter,pow_add,mul_comm]

/-- One failed tile of the root already exceeds the allowed area. -/
theorem Budget.quarter_passes (h : Budget N j l a b w d U ε) (room : j+e ≤ l)
    (small : 16*(2^e : ℝ)^2*ε < 1) : Passes e b w d U (Node.quarter l a) := by
  by_contra hf
  let Q := Node.quarter l a
  obtain ⟨t,ht⟩ := h.witness (S := Q) room (Nat.le_add_right ..) (Node.quarter_margin l a) hf
  let T := mesh Q e t
  have charge : (T.side : ℝ)^2 ≤ ε * ((top l a).side:ℝ)^2 := by
    simpa only [Node.card_cells,Nat.cast_pow] using (show (T.cells.card:ℝ) ≤ _ from
      (Nat.cast_le.mpr (card_le_card ht.charged)).trans h.bad)
  have eQ : (Q.side:ℝ) = (2:ℝ)^e * T.side := by exact_mod_cast side_mesh (S := Q) (by dsimp [Q,Node.quarter]; omega : e ≤ Q.lev) t
  have eH : ((top l a).side:ℝ) = 4*Q.side := by exact_mod_cast top_side l a
  rw [eH,eQ] at charge
  have hp : (0:ℝ) < T.side := Nat.cast_pos.mpr T.side_pos
  nlinarith only [mul_lt_mul_of_pos_right small (sq_pos_of_pos hp),charge]

/-- Upper bound for the fraction of the quarter in leaves strictly above the floor. -/
def loss (e : ℕ) (ε : ℝ) : ℝ := (36*(2:ℝ)^e)^2 * ε

structure Cover (e j : ℕ) (b w : Addr → ℝ) (d U ε : ℝ) (Q : Node) (F : Finset Node) : Prop where
  tree : Stopped (Passes e b w d U) (j+e) Q F
  large : ∑ S ∈ F.filter (fun S => j+e < S.lev), (S.side:ℝ)^2 ≤ loss e ε * (Q.side:ℝ)^2

/-- An above-floor leaf passes; it is its *child* that has a failing tile.
The tile may be outside the leaf. Its side is exactly `r_S/(2q)` and its
`4q`-neighbor enlargement contains the whole leaf. -/
theorem Budget.large_witness (h : Budget N j l a b w d U ε) {F : Finset Node} {S : Node}
    (tree : Stopped (Passes e b w d U) (j+e) (Node.quarter l a) F) (hs : S ∈ F) (above : j+e < S.lev) :
    ∃ C t, C.Child S ∧ FailedCell e b w d U (Bad N j l a b w d U) C t ∧
      S.side = 2*2^e*(mesh C e t).side ∧ S.cells ⊆ ((mesh C e t).halo (4*2^e)).cells := by
  obtain ⟨_,_,hlev,reason⟩ := tree.terminal hs
  obtain ⟨C,hC,fail⟩ := reason.resolve_left (Nat.ne_of_gt above)
  have lev := hC.1
  have lo : j+e ≤ C.lev := by omega
  have hi : C.lev ≤ l+2 := by change S.lev ≤ l at hlev; omega
  obtain ⟨t,ht⟩ := h.witness lo hi (halo_in_top (hC.sub.trans (tree.partition.subset hs))) fail
  have ratio : S.side = 2*2^e*(mesh C e t).side := by
    have ep : S.side = C.side*2 := by simp only [Node.side,← lev,pow_succ]
    rw [ep,side_mesh (S := C) (by omega : e ≤ C.lev) t]; ring
  exact ⟨C,t,hC,ht,ratio,reverse_halo (ht.triple.trans (Node.halo_mono hC.sub 1)) ratio⟩

/-- A single tree: every leaf passes, leaves partition `Q`, and above-floor
leaves occupy at most `1296 q² ε` of `Q`. All failed-child tests lie in `H`. -/
theorem Budget.cover (h : Budget N j l a b w d U ε) (room : j+e ≤ l)
    (small : 16*(2^e : ℝ)^2*ε < 1) : ∃ F, Cover e j b w d U ε (Node.quarter l a) F := by
  classical
  let Q := Node.quarter l a
  obtain ⟨F,tree⟩ := exists_stopped (Q := Q) room (h.quarter_passes room small)
  refine ⟨F,tree,?_⟩
  let A := F.filter fun S => j+e < S.lev
  let q : ℕ := 2^e
  have ch : ∑ S ∈ A, S.side^2 ≤ (2*(4*q)+1)^2 * (Bad N j l a b w d U).card := by
    apply neighbor_charge (tree.partition.disjoint.subset (by exact_mod_cast filter_subset ..))
    intro S hs
    obtain ⟨hs,above⟩ := mem_filter.mp hs
    obtain ⟨C,t,_,ht,_,near⟩ := h.large_witness tree hs above
    exact ⟨mesh C e t,ht.charged,near⟩
  have qpos : 0 < q := Nat.two_pow_pos _
  have coef : (2*(4*q)+1)^2 ≤ (9*q)^2 := Nat.pow_le_pow_left (by omega) 2
  have bound := ch.trans (Nat.mul_le_mul_right _ coef)
  have bound' : ∑ S ∈ A, (S.side:ℝ)^2 ≤ (9*(2:ℝ)^e)^2 * (Bad N j l a b w d U).card := by exact_mod_cast bound
  have hbudget := h.bad
  rw [Node.card_cells,Nat.cast_pow,top_side,Nat.cast_mul,Nat.cast_ofNat] at hbudget
  exact bound'.trans ((mul_le_mul_of_nonneg_left hbudget (sq_nonneg _)).trans_eq (by unfold loss; ring))

end
end E101.RankTree
