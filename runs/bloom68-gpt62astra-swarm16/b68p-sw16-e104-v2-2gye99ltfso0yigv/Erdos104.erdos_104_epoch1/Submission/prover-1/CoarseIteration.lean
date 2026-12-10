import Submission.CoarseCut
namespace Erdos104.Coarse.Layout
open CircleRadChart MatchingWall E104Partition Function
attribute [local instance low] Classical.propDecidable
noncomputable section
variable {E U V : Type*} [DecidableEq E] [DecidableEq U] [DecidableEq V]
def weight (K L₀ : ℕ) : ℕ → ℕ
  | 0 => L₀
  | j+1 => thinH (coarseC K) (weight K L₀ j)
theorem le_thinH (C L : ℕ) : L ≤ thinH C L := by
  unfold thinH
  ring_nf
  omega
theorem weight_mono (K L : ℕ) : Monotone (weight K L) :=
  monotone_nat_of_le_succ fun _ ↦ le_thinH ..
def Eligible (D : Layout E U V) (S₀ : Finset E) (X : RP → Finset RP) (R p L : ℕ) (S : Finset E) : Prop :=
  S ⊆ S₀ ∧ ∃ W : Finset RP, D.Fits S W (L * R^p) ∧ R^(2*p) ≤ L*S.card ∧
    ∀ e ∈ S, X (D.anchor e) = W
theorem room_of_scale {R p L m K : ℕ} (hr : 1 ≤ R) (hp : 3 ≤ p)
    (hscale : 8*K*L^2*65^4 ≤ R) (hd : R^(2*(p+2)) ≤ L*m) :
    4 * (2 * (K * (L * R^(p+2))) * ((64*(R-1)+1)^4-1)) ≤ m := by
  have hL : 0 < L := by by_contra! he; have := Nat.pow_pos hr (n := 2*(p+2)); simp [Nat.eq_zero_of_le_zero he] at hd; omega
  apply Nat.le_of_mul_le_mul_left (c := L) _ hL
  calc
    _ ≤ L*(4*(2*(K*(L*R^(p+2)))*(65*R)^4)) := by
      gcongr
      exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (by omega) 4)
    _ = (8*K*L^2*65^4) * R^(p+6) := by
      rw [show p+6 = (p+2)+4 by omega, pow_add R (p+2) 4]; ring
    _ ≤ R * R^(p+6) := Nat.mul_le_mul_right _ hscale
    _ = R^(p+7) := by exact (pow_succ' R (p+6)).symm
    _ ≤ R^(2*(p+2)) := Nat.pow_le_pow_right hr (by omega)
    _ ≤ _ := hd
theorem eligible_children {D : Layout E U V} (B : Bisector) {R p L K : ℕ}
    {S₀ S : Finset E} {X : RP → Finset RP} (hr : 1 ≤ R)
    (h : D.Eligible S₀ X R (p+2) L S) (hfib : D.Fibers S₀ K)
    (hun : D.SmallWall S R) (hp : 3 ≤ p) (hscale : 8*K*L^2*65^4 ≤ R) :
    ∃ Z : Finset (Finset E),
      (∀ T ∈ Z, D.Eligible S₀ (fun a ↦ child B R (X a) a) R p (thinH (coarseC K) L) T ∧ T ⊆ S) ∧
      (Z : Set (Finset E)).PairwiseDisjoint id ∧ S.card ≤ 4 * ∑ T ∈ Z, T.card := by
  obtain ⟨hsub, W, hFit, hd, hlab⟩ := h
  obtain ⟨c⟩ := exists_rawCut D B hr hFit (hfib.mono hsub) hun (room_of_scale hr hp hscale hd)
  let H := thinH (coarseC K) L
  let w i := (c.portion i).card
  let load i := ((c.portion i).image D.row).card + ((c.portion i).image D.col).card
  let good := goodPortions c.t w load R p H
  obtain ⟨hpass, hchild⟩ := thinPortions c.t w load hr c.pass hd c.count c.mass c.load
  have base {i} (hi : i ∈ good) : i ∈ c.t := (mem_goodPortions.mp hi).1
  have nonempty {i} (hi : i ∈ good) : (c.portion i).Nonempty := by
    have hh := (hchild i hi).2.2
    have hp' := Nat.pow_pos hr (n := 2*p)
    apply Finset.card_pos.mp
    by_contra! h0
    change R^(2*p) ≤ _ * (c.portion i).card at hh
    rw [Nat.eq_zero_of_le_zero h0, Nat.mul_zero] at hh
    omega
  have inj : Set.InjOn c.portion good := by
    intro i hi j hj eq
    by_contra ne
    obtain ⟨e,he⟩ := nonempty hi
    exact Finset.disjoint_left.mp (c.disj (base hi) (base hj) ne) he (eq ▸ he)
  refine ⟨good.image c.portion, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hT
    have hS := c.sub i (base hi)
    obtain ⟨hl,_,hw⟩ := hchild i hi
    refine ⟨⟨hS.trans hsub, c.window i, ⟨fun e he ↦ (c.hom i (base hi) e he).1,
      (c.width i (base hi)).trans (Nat.mul_le_mul_right _ (le_thinH ..)), ?_, ?_⟩, hw, ?_⟩,hS⟩
    · exact (Nat.le_add_right _ _).trans hl
    · exact (Nat.le_add_left _ _).trans hl
    · intro e he
      dsimp only; rw [hlab e (hS he)]; exact (c.hom i (base hi) e he).2
  · intro T hT T' hT' hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hT'
    exact c.disj (base hi) (base hj) (fun e ↦ hne (congrArg c.portion e))
  · rw [Finset.sum_image inj]; exact hpass
theorem bound_of_leaf_hits (D : Layout E U V) (B : Bisector) (S₀ hit : Finset E) (init : Finset RP)
    {R b t L K : ℕ} (hr : 1 ≤ R) (hb : 3 ≤ b) (hscale : 8*K*(weight K L t)^2*65^4 ≤ R)
    (hFit : D.Fits S₀ init (L*R^(b+2*t))) (hd : R^(2*(b+2*t)) ≤ L*S₀.card)
    (hpairs : D.Fibers S₀ K)
    (wall : ∀ j < t, ∀ S, D.Eligible S₀ (lists B R init j) R (b+2*(t-j)) (weight K L j) S →
      D.SmallWall S R)
    (terminal : ∀ S, D.Eligible S₀ (lists B R init t) R b (weight K L t) S → (S∩hit).Nonempty) :
    S₀.card ≤ 4^t * (K*(weight K L t * R^b)^2) * (S₀∩hit).card := by
  let H (j : ℕ) := D.Eligible S₀ (lists B R init j) R (b+2*(t-j)) (weight K L j)
  apply card_le_pow_mul_hit S₀ hit H
  · intro j hj S hS
    have hh := hS
    change D.Eligible _ _ _ _ _ _ at hh
    rw [show b+2*(t-j) = (b+2*(t-(j+1)))+2 by omega] at hh
    exact eligible_children B hr hh hpairs (wall j hj S hS) (by omega)
      ((by gcongr; exact weight_mono K L hj.le :
        8*K*(weight K L j)^2*65^4 ≤ 8*K*(weight K L t)^2*65^4).trans hscale)
  · intro S hS
    change D.Eligible _ _ _ _ _ _ at hS
    simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero] at hS
    obtain ⟨hsub, W, hf, _⟩ := hS
    exact ⟨(hpairs.mono hsub).total hf, terminal S (by exact ⟨hsub,W,hf,‹_›⟩)⟩
  · exact ⟨Finset.Subset.rfl, init, hFit, hd, fun _ _ ↦ rfl⟩
end
end Erdos104.Coarse.Layout
