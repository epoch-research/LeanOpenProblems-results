import Submission.AnnTree
import Submission.AnnDom

/-! ## Separating bounded-complexity neighborhoods by alternating color palettes -/

open SimpleGraph
namespace E74.Ann
variable {V : Type*}

private noncomputable def ends (E : Finset (Sym2 V)) : Finset V := by
  classical exact E.biUnion Sym2.toFinset

private theorem ends_card (E : Finset (Sym2 V)) : (ends E).card ≤ E.card * 2 := by
  classical
  calc
    (ends E).card ≤ ∑ e ∈ E, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ _ := (Finset.sum_le_sum (fun e _ => show e.toFinset.card ≤ 2 by rw [Sym2.card_toFinset]; split <;> decide)).trans_eq (by simp)

private theorem in_ends {x y : V} {E : Finset (Sym2 V)} (h : s(x,y) ∈ E) : x ∈ ends E := by
  classical
  exact Finset.mem_biUnion.mpr ⟨s(x,y), h, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩

/-- At stage `n` gather endpoints from this and earlier deletion sets. -/
private noncomputable def centers (B : ℕ → Finset (Sym2 V)) (n : ℕ) : Finset V := by
  classical exact (Finset.range (n+1)).biUnion (fun i => ends (B i))

private theorem centers_mono (B : ℕ → Finset (Sym2 V)) {i n : ℕ} (h : i ≤ n) :
    centers B i ⊆ centers B n := by
  classical
  intro x hx
  obtain ⟨j, hj, he⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range_succ_iff.mpr ((Finset.mem_range_succ_iff.mp hj).trans h), he⟩

private theorem in_centers (B : ℕ → Finset (Sym2 V)) (n : ℕ) : ends (B n) ⊆ centers B n := by
  classical
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨n, Finset.self_mem_range_succ _, hx⟩

private theorem centers_card (B : ℕ → Finset (Sym2 V)) (hB : ∀ n, (B n).card ≤ n) (n : ℕ) :
    (centers B n).card ≤ (n+1) * (n*2) := by
  classical
  calc
    (centers B n).card ≤ ∑ j ∈ Finset.range (n+1), (ends (B j)).card := Finset.card_biUnion_le
    _ ≤ _ := (Finset.sum_le_sum (fun j hj => (ends_card _).trans (Nat.mul_le_mul_right 2 ((hB j).trans (Finset.mem_range_succ_iff.mp hj))))).trans_eq (by simp)

private def region (G : SimpleGraph V) (S : ℕ → Finset V) : ℕ → Set V
  | 0 => S 0
  | n+1 => {x | x ∈ S (n+1) ∨ x ∈ region G S n ∨ ∃ y ∈ region G S n, G.Adj x y}

private def ring (G : SimpleGraph V) (S : ℕ → Finset V) : ℕ → Set V
  | 0 => region G S 0
  | n+1 => region G S (n+1) \ region G S n

private theorem centers_region (G : SimpleGraph V) (S : ℕ → Finset V) (i : ℕ) :
    (S i : Set V) ⊆ region G S i := by
  intro x hx
  cases i with
  | zero => exact hx
  | succ i => exact Or.inl hx

private theorem step_adj (G : SimpleGraph V) (S : ℕ → Finset V) {x y i}
    (hx : x ∈ region G S i) (hxy : G.Adj x y) : y ∈ region G S (i+1) :=
  Or.inr (Or.inr ⟨x, hx, hxy.symm⟩)

private theorem region_dom (G : SimpleGraph V) (S : ℕ → Finset V) (E : Finset (Sym2 V))
    (J : Finset V) (n : ℕ) (hE : ends E ⊆ J) (hS : ∀ j ≤ n, S j ⊆ J) :
    ∀ x ∈ region G S n, ∃ s ∈ J, ∃ p : (G.deleteEdges E).Walk x s, p.length ≤ n := by
  induction n with
  | zero =>
    exact fun x hx => ⟨x, hS 0 le_rfl hx, .nil, le_rfl⟩
  | succ n ih =>
    intro x hx
    rcases hx with h | h | ⟨y, hy, hxy⟩
    · exact ⟨x, hS _ le_rfl h, .nil, Nat.zero_le _⟩
    · obtain ⟨s, hs, p, hp⟩ := ih (fun j hj => hS j (hj.trans (Nat.le_succ n))) x h
      exact ⟨s, hs, p, hp.trans (Nat.le_succ n)⟩
    · by_cases he : s(x,y) ∈ E
      · exact ⟨x, hE (in_ends he), .nil, Nat.zero_le _⟩
      · obtain ⟨s, hs, p, hp⟩ := ih (fun j hj => hS j (hj.trans (Nat.le_succ n))) y hy
        have hd : (G.deleteEdges E).Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨hxy, he⟩
        exact ⟨s, hs, .cons hd p, Nat.succ_le_succ hp⟩

/-- The local scale at stage `i` must absorb short-path witnesses from the next region. -/
def scale (i : ℕ) := domBound ((i+1+1)*((i+1)*2)) (i+1) + i

theorem from_uniform (G : SimpleGraph V) (B : ℕ → Finset (Sym2 V))
    (hB : ∀ i, (B i).card ≤ i)
    (hun : ∀ i (T : Finset V), T.card ≤ scale i → Patch G T (B i)) :
    G.Colorable 4 := by
  classical
  let S := centers B
  let W := region G S
  have rings (i : ℕ) : ∃ c : V → Bool, regionProper G (ring G S i) c := by
    cases i with
    | zero =>
      have hcard : (S 0).card = 0 := Nat.eq_zero_of_le_zero (by simpa [S] using centers_card B hB 0)
      exact ⟨fun _ => false, by simp [regionProper, ring, region, Finset.card_eq_zero.mp hcard]⟩
    | succ i =>
      let H := G.deleteEdges (B i)
      let J := S (i+1)
      have hbound : domBound J.card (i+1) ≤ scale i := by
        unfold scale
        apply (Nat.le_add_right _ _).trans'
        unfold domBound
        have hJ : J.card ≤ (i+1+1)*((i+1)*2) := centers_card B hB _
        gcongr
      obtain ⟨c, hc⟩ := dominated_color H J (W (i+1)) (i+1)
        (region_dom G S (B i) J (i+1) ((in_centers B i).trans (centers_mono _ (Nat.le_succ _))) (fun _ h => centers_mono B h))
        (fun T ht => by
          obtain ⟨d, hd⟩ := hun i T (ht.trans hbound)
          exact ⟨d, fun hx hy hxy hyx hadj => hd hxy hyx (SimpleGraph.deleteEdges_adj.mp hadj).1 (SimpleGraph.deleteEdges_adj.mp hadj).2⟩)
      refine ⟨c, fun {x y} hx hy hxy => hc hx.1 hy.1 (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, ?_⟩)⟩
      exact fun he => hx.2 (centers_region G S i ((in_centers B i) (in_ends he)))
  choose colors hcolors using rings
  let inn (x : V) := ∃ i, x ∈ W i
  have nbring {x y : V} (hxy : G.Adj x y) (h : inn x) : inn y := by
    obtain ⟨i, hx⟩ := h
    exact ⟨i+1, step_adj G S hx hxy⟩
  have farTests (T : Finset V) : ∃ c : V → Bool, ∀ ⦃x y⦄, x ∈ T → y ∈ T → ¬inn x → G.Adj x y → c x ≠ c y := by
    obtain ⟨c, hc⟩ := hun T.card T (Nat.le_add_left _ _)
    refine ⟨c, fun {x y} hx hy hm hxy => hc hx hy hxy (fun he => hm ?_)⟩
    exact ⟨T.card, centers_region G S T.card ((in_centers B T.card) (in_ends he))⟩
  choose farC hFar using farTests
  obtain ⟨far, hfar'⟩ := Finset.rado_selection farC
  have hfar {x y} (hx : ¬inn x) (hxy : G.Adj x y) : far x ≠ far y := by
    obtain ⟨T, hT, hs⟩ := hfar' {x,y}
    rw [hs x (by simp), hs y (by simp)]
    exact hFar T (hT (by simp)) (hT (by simp)) hx hxy
  let index (x : V) (h : inn x) := Nat.find (p := fun i => x ∈ W i) h
  let idxColor (i : ℕ) : Fin 2 := ⟨i%2, Nat.mod_lt _ (by decide)⟩
  let color (x : V) : Fin 2 × Bool := if hx : inn x then
    (idxColor (index x hx), colors (index x hx) x) else (0,far x)
  have in_ring (x : V) (h : inn x) : x ∈ ring G S (index x h) := by
    have hs : x ∈ W (index x h) := Nat.find_spec h
    cases he : index x h with
    | zero => rwa [he] at hs
    | succ i =>
      exact ⟨he ▸ hs, fun hx => Nat.find_min h (show i < index x h by omega) hx⟩
  have idx_le {x y : V} (hxy : G.Adj x y) (hx : inn x) (hy : inn y) : index y hy ≤ index x hx + 1 :=
    Nat.find_min' hy (step_adj G S (Nat.find_spec hx) hxy)
  have hc : ∀ ⦃x y⦄, G.Adj x y → color x ≠ color y := by
    intro x y hxy heq
    by_cases hx : inn x
    · have hy := nbring hxy hx
      have hxp : idxColor (index x hx) = idxColor (index y hy) := by simpa [color, hx, hy] using congrArg Prod.fst heq
      have hxy1 := idx_le hxy hx hy
      have hyx1 := idx_le hxy.symm hy hx
      have heqv : index x hx = index y hy := by
        have hmod : index x hx % 2 = index y hy % 2 := congrArg Fin.val hxp
        omega
      have hyv := in_ring y hy
      rw [← heqv] at hyv
      apply hcolors _ (in_ring x hx) hyv hxy
      simpa [color, hx, hy, ← heqv] using congrArg Prod.snd heq
    · have hy : ¬ inn y := fun hy => hx (nbring hxy.symm hy)
      exact hfar hx hxy (by simpa [color, hx, hy] using congrArg Prod.snd heq)
  simpa using (SimpleGraph.Coloring.mk color (fun {_ _} hxy => hc hxy) : G.Coloring (Fin 2 × Bool)).colorable

end E74.Ann
