import Submission.E571.ShortPrep
import Submission.E571.ShortRouting

/-! The bounded-tag-degree alternative for two-links. A fixed point has at
most `D` possible sponsors. Numerous passing tags give many *distinct*
actual incidences at each such tag. Hence, after any bounded exclusion, a
sponsor sees enough distinct tags to make a white star. -/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical BigOperators
namespace Erdos571.Upper.ShortCommon
open ShortRouting ShortPrep SponsorCore PathTools
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Avoiding the finite set of all possible middle vertices witnesses that
its size must actually exceed the two-link threshold. -/
theorem common_adj {A : ℕ} {u b : V} (link : Link G 2 A u b) :
    A < ((G.neighborFinset u).filter (G.Adj b)).card := by
  by_contra! h
  obtain ⟨f,h₀,h₁,hf⟩ := link _ h
  apply hf (1 : Fin 3) (by decide) (by decide)
  apply mem_filter.mpr
  exact ⟨(G.mem_neighborFinset _ _).mpr (h₀ ▸ adj_first f.toHom),h₁ ▸ (adj_last f.toHom).symm⟩

omit [Fintype V] in
private theorem filter_loss (X B : Finset V) (p : V → Prop) :
    (X.filter p).card ≤ ((X \ B).filter p).card + B.card := by
  have h := card_le_card_sdiff_add_card (s := X.filter p) (t := B)
  simpa only [show (X.filter p \ B) = (X \ B).filter p by ext z; simp; tauto] using h

omit [Fintype V] in
/-- Every row in the selected tag set has many passing points, not
necessarily inside the actual core. Average **over all those points**. -/
theorem many_tags (R : V → V → Prop) {C D : ℕ} {U W : Finset V} (hD : 0 < D) (hw : W.Nonempty)
    (hu : U.card ≤ D) (row : ∀ b ∈ W, D ≤ C*(U.filter (fun u => R u b)).card) :
    ∃ u ∈ U, W.card ≤ C*(W.filter (R u)).card := by
  have non : U.Nonempty := by
    obtain ⟨b,hb⟩ := hw; have h := row b hb
    by_contra hn; rw [not_nonempty_iff_eq_empty.mp hn] at h; simp at h; omega
  obtain ⟨u,hum,hmax⟩ := max_row (fun b u => R u b) W non
  have lower : W.card*D ≤ C*edges (fun b u => R u b) W U := by simpa [edges,mul_sum] using sum_le_sum row
  refine ⟨u,hum,Nat.le_of_mul_le_mul_right ?_ hD⟩
  calc
    _ ≤ C*edges (fun b u => R u b) W U := lower
    _ ≤ C*(U.card*(W.filter (R u)).card) := Nat.mul_le_mul_left _ hmax
    _ ≤ C*(D*(W.filter (R u)).card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hu)
    _ = _ := by ring

/-- Saturated incidences force the residual stars. The tag side can be
punctured by *any* prescribed set of `N` physical vertices. -/
theorem cherry_stars {C F D t N A : ℕ} {U W : Finset V} (hD : 0 < D) (hc : 0 < C) (hf : 0 < F)
    (ht : 0 < t) (lots : 2*(F*C)*N ≤ D) (bright : 2*(F*C)*t+N ≤ A)
    (degree : ∀ x, (G.neighborFinset x).card ≤ D) (hu : U.card ≤ D)
    (hW : D ≤ F*W.card) (row : ∀ b ∈ W, D ≤ C*(U.filter (fun u => Link G 2 A u b)).card) :
    Stars G W t N := by
  classical
  have hw : W.Nonempty := by by_contra hn; rw [not_nonempty_iff_eq_empty.mp hn] at hW; simp at hW; omega
  obtain ⟨u,_,hp⟩ := many_tags (Link G 2 A) hD hw hu row
  let T := W.filter (Link G 2 A u)
  have large : D ≤ F*C*T.card := hW.trans ((Nat.mul_le_mul_left _ hp).trans_eq (Nat.mul_assoc ..).symm)
  intro ban hb
  let B := T \ ban
  let Y := G.neighborFinset u \ ban
  have bbig : D ≤ 2*(F*C)*B.card := by
    have h : T.card ≤ B.card + ban.card := card_le_card_sdiff_add_card
    nlinarith only [large,lots,Nat.mul_le_mul_left (2*(F*C)) h,Nat.mul_le_mul_left (2*(F*C)) hb]
  have bnon : B.Nonempty := by by_contra hn; rw [not_nonempty_iff_eq_empty.mp hn] at bbig; simp at bbig; omega
  have bdeg (b) (h : b ∈ B) : 2*(F*C)*t ≤ (Y.filter (G.Adj b)).card := by
    have h₁ := common_adj (mem_filter.mp (mem_sdiff.mp h).1).2
    have h₂ := filter_loss (G.neighborFinset u) ban (G.Adj b)
    change A < ((G.neighborFinset u).filter (G.Adj b)).card at h₁
    change _ ≤ (Y.filter (G.Adj b)).card + ban.card at h₂
    omega
  have ynon : Y.Nonempty := by
    obtain ⟨b,hb⟩ := bnon
    have h := bdeg b hb
    by_contra hy; rw [not_nonempty_iff_eq_empty.mp hy] at h; simp only [filter_empty,card_empty] at h
    exact (by positivity : 0 < 2*(F*C)*t).not_ge h
  obtain ⟨y,hy,hmax⟩ := max_row G.Adj B ynon
  have hed : B.card*(2*(F*C)*t) ≤ edges G.Adj B Y := by simpa [edges] using sum_le_sum bdeg
  have enough : t ≤ (B.filter (fun b => G.Adj b y)).card := by
    refine Nat.le_of_mul_le_mul_left ?_ hD
    calc
      D*t ≤ (2*(F*C)*B.card)*t := Nat.mul_le_mul_right _ bbig
      _ = B.card*(2*(F*C)*t) := by ring
      _ ≤ edges G.Adj B Y := hed
      _ ≤ Y.card*(B.filter (fun b => G.Adj b y)).card := hmax
      _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans (degree u))
  refine ⟨y,(mem_sdiff.mp hy).2,enough.trans (card_le_card ?_)⟩
  intro b h
  obtain ⟨hm,adj⟩ := mem_filter.mp h
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hm
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hm).1,adj.symm⟩,hn⟩

end Erdos571.Upper.ShortCommon
