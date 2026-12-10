import Submission.Interfaces

/-! Count endpoint pairs at a fixed anchor, then double-count `p`-element sets
of near partners of the far endpoints. -/

namespace E571
open Finset SimpleGraph
noncomputable section

namespace RectangleProof

variable {V : Type}

private def tail {n : ℕ} (f : Word V (n+1)) : Word V n := fun i ↦ f i.succ

/-- Endpoints of walks of exactly `n` steps from `v`. -/
private def reach [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → V → Finset V
  | 0, v => {v}
  | n+1, v => (G.neighborFinset v).biUnion (reach G n)

private lemma card_reach [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : ℕ} (hD : ∀ w, G.degree w ≤ D) (n : ℕ) (v : V) : (reach G n v).card ≤ D^n := by
  induction n generalizing v with
  | zero => simp [reach]
  | succ n ih =>
    calc
      (reach G (n+1) v).card ≤ ∑ w ∈ G.neighborFinset v, (reach G n w).card := card_biUnion_le
      _ ≤ (G.neighborFinset v).card * D^n := sum_le_card_nsmul _ _ _ fun w _ ↦ ih w
      _ ≤ D * D^n := Nat.mul_le_mul_right _ (hD v)
      _ = _ := (pow_succ' D n).symm

private lemma last_mem_reach [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (f : Word V n) (h : ∀ i : Fin n, G.Adj (f i.castSucc) (f i.succ)) :
    f (Fin.last n) ∈ reach G n (f 0) := by
  induction n with
  | zero => exact mem_singleton_self _
  | succ n ih =>
    apply mem_biUnion.mpr
    exact ⟨tail f 0, (G.mem_neighborFinset ..).mpr (h 0), ih (tail f) (fun i ↦ h i.succ)⟩

open Classical in
/-- With the first endpoint fixed, deleting it is injective. The remaining
window starts at the anchor and ends at the fixed second endpoint. -/
private lemma fiber_cap {n M : ℕ} (hn : 0 < n) (S : Finset (Word V (n+1))) (v : V)
    (hv : ∀ f ∈ S, tail f 0 = v) (hc : WindowCap S n M) (xy : V × V) :
    (S.filter (fun f ↦ endpoints f = xy)).card ≤ M := by
  classical
  have hseg : (fun f : Word V (n+1) ↦ segment f 1 n (by omega)) = tail := by
    funext f i
    apply congrArg f
    apply Fin.ext
    exact Nat.add_comm 1 i.val
  have hw := hc 1 n (by omega) hn le_rfl (v,xy.2)
  rw [hseg] at hw
  apply le_trans _ hw
  apply card_le_card_of_injOn tail
  · intro f hf
    obtain ⟨hf, he⟩ := mem_filter.mp hf
    have hend := congrArg Prod.snd he
    exact mem_filter.mpr ⟨mem_image_of_mem _ hf, Prod.ext (hv f hf) hend⟩
  · intro f hf g hg he
    have hends := (mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm
    funext i
    exact Fin.cases (congrArg Prod.fst hends) (congrFun he) i

/-- The partners of each far endpoint are neighbors of `v`. The sum of the
partner counts counts all realized ordered pairs, at a cost of at most `M`
paths per pair. -/
private lemma anchored_count [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D n M : ℕ} (hn : 0 < n) (hD : ∀ w, G.degree w ≤ D) (v : V) (S : Finset (Word V (n+1)))
    (hs : ∀ f ∈ S, IsPath G f ∧ tail f 0 = v) (hc : WindowCap S n M) :
    ∃ (F : Finset V) (P : V → Finset V), F.card ≤ D^n ∧ (∀ y, P y ⊆ G.neighborFinset v) ∧
      S.card ≤ M * (∑ y ∈ F, (P y).card) ∧ ∀ y, ∀ x ∈ P y, ∃ f ∈ S, endpoints f = (x,y) := by
  classical
  let N := G.neighborFinset v
  let F := reach G n v
  let pairs := S.image endpoints
  let P (y : V) := N.filter (fun x ↦ (x,y) ∈ pairs)
  have hpool (xy : V × V) (hxy : xy ∈ pairs) : xy.1 ∈ N ∧ xy.2 ∈ F := by
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hxy
    obtain ⟨hp, hv⟩ := hs f hf
    have hfirst : G.Adj (f 0) (tail f 0) := hp.2 0
    have hlast := last_mem_reach G (tail f) (fun i ↦ hp.2 i.succ)
    rw [hv] at hfirst hlast
    exact ⟨(G.mem_neighborFinset ..).mpr hfirst.symm, hlast⟩
  have hcount : S.card ≤ pairs.card * M := calc
    _ = ∑ xy ∈ pairs, (S.filter (fun f ↦ endpoints f = xy)).card := card_eq_sum_card_image ..
    _ ≤ _ := sum_le_card_nsmul _ _ _ fun xy _ ↦ fiber_cap hn S v (fun f hf ↦ (hs f hf).2) hc xy
  have hsum : pairs.card ≤ ∑ y ∈ F, (P y).card := calc
    _ = ∑ y ∈ F, (pairs.filter (fun xy ↦ xy.2 = y)).card :=
      card_eq_sum_card_fiberwise fun xy hxy ↦ (hpool xy hxy).2
    _ ≤ _ := by
      apply sum_le_sum
      intro y _
      apply card_le_card_of_injOn Prod.fst
      · rintro ⟨a,b⟩ hab
        obtain ⟨hpair, hend⟩ := mem_filter.mp hab
        change b = y at hend
        subst y
        exact mem_filter.mpr ⟨(hpool _ hpair).1, hpair⟩
      · intro a ha b hb he
        exact Prod.ext he ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  refine ⟨F, P, card_reach G hD n v, fun _ ↦ filter_subset .., ?_, ?_⟩
  · rw [mul_comm] at hcount
    exact hcount.trans (Nat.mul_le_mul_left M hsum)
  · intro y x hx
    exact mem_image.mp (mem_filter.mp hx).2

/-- At least `H/(2*C)` far vertices have degree at least `D/(2*C)`.
We compare scaled sums to avoid rounding either cutoff. -/
private lemma many_rich {β : Type} (F : Finset β) (d : β → ℕ) {D H C : ℕ}
    (hD : 0 < D) (hF : F.card ≤ H) (hd : ∀ y ∈ F, d y ≤ D)
    (hmass : D*H ≤ C * (∑ y ∈ F, d y)) :
    H ≤ 2*C * (F.filter (fun y ↦ D ≤ 2*C*d y)).card := by
  let rich (y : β) := D ≤ 2*C*d y
  let R := F.filter rich
  let L := F.filter (fun y ↦ ¬rich y)
  have hR : ∑ y ∈ R, 2*C*d y ≤ R.card * (2*C*D) :=
    sum_le_card_nsmul _ _ _ fun y hy ↦ Nat.mul_le_mul_left _ (hd y (mem_filter.mp hy).1)
  have hL : ∑ y ∈ L, 2*C*d y ≤ H*D := calc
    _ ≤ L.card * D := sum_le_card_nsmul _ _ _ fun _ hy ↦ (lt_of_not_ge (mem_filter.mp hy).2).le
    _ ≤ H*D := Nat.mul_le_mul_right D ((card_filter_le ..).trans hF)
  have htot : 2*C * (∑ y ∈ F, d y) ≤ R.card * (2*C*D) + H*D := calc
    _ = ∑ y ∈ F, 2*C*d y := mul_sum ..
    _ = (∑ y ∈ R, 2*C*d y) + ∑ y ∈ L, 2*C*d y := (sum_filter_add_sum_filter_not F rich _).symm
    _ ≤ _ := Nat.add_le_add hR hL
  change H ≤ 2*C*R.card
  apply Nat.le_of_mul_le_mul_left (c := D) _ hD
  nlinarith only [Nat.mul_le_mul_left 2 hmass, htot]

/-- If the near pool has size `a ≤ K*d` and at least `d ≥ 2*p` partners
are available, at least a `(2*K)^(-p)` fraction of its `p`-subsets fit. -/
private lemma compare_choose {a d p K : ℕ} (hp : 2*p ≤ d) (ha : a ≤ K*d) :
    a.choose p ≤ (2*K)^p * d.choose p := by
  have hbase : a ≤ (2*K)*(d+1-p) := calc
    _ ≤ K*d := ha
    _ ≤ K*(2*(d+1-p)) := Nat.mul_le_mul_left K (by omega)
    _ = _ := by ac_rfl
  apply Nat.le_of_mul_le_mul_left (c := p.factorial) _ (Nat.factorial_pos _)
  calc
    p.factorial * a.choose p = a.descFactorial p := (Nat.descFactorial_eq_factorial_mul_choose ..).symm
    _ ≤ a^p := Nat.descFactorial_le_pow ..
    _ ≤ ((2*K)*(d+1-p))^p := Nat.pow_le_pow_left hbase p
    _ = (2*K)^p * (d+1-p)^p := mul_pow ..
    _ ≤ (2*K)^p * d.descFactorial p := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial ..)
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ac_rfl

/-- Count incidences `X ⊆ P y` between `p`-subsets of `N` and rich far
vertices `y`. Choose `X` with the most incident vertices. -/
private lemma popular_subset {α β : Type} (N : Finset α) (R : Finset β) (P : β → Finset α)
    {K D p : ℕ} (hK : 0 < K) (hN : N.card ≤ D) (hR : R.Nonempty) (hP : ∀ y ∈ R, P y ⊆ N)
    (hsize : K*(2*p) ≤ D) (hrich : ∀ y ∈ R, D ≤ K*(P y).card) :
    ∃ X ⊆ N, X.card = p ∧ ∃ Y : Finset β, R.card ≤ (2*K)^p * Y.card ∧ ∀ y ∈ Y, X ⊆ P y := by
  classical
  obtain ⟨z, hz, hmin⟩ := R.exists_min_image (fun y ↦ (P y).card) hR
  have hpz : 2*p ≤ (P z).card := Nat.le_of_mul_le_mul_left (hsize.trans (hrich z hz)) hK
  have hpc : p ≤ (P z).card := by omega
  let U := N.powersetCard p
  have hU : U.Nonempty := powersetCard_nonempty.mpr (hpc.trans (card_le_card (hP z hz)))
  let fits (y : β) (X : Finset α) := X ⊆ P y
  let far (X : Finset α) := R.bipartiteBelow fits X
  obtain ⟨X, hX, hmax⟩ := U.exists_max_image (fun X ↦ (far X).card) hU
  have lower (y : β) (hy : y ∈ R) : (P z).card.choose p ≤ (U.bipartiteAbove fits y).card := calc
    _ ≤ (P y).card.choose p := Nat.choose_le_choose p (hmin y hy)
    _ = ((P y).powersetCard p).card := (card_powersetCard ..).symm
    _ ≤ _ := card_le_card fun W hW ↦ (mem_bipartiteAbove fits).mpr
      ⟨powersetCard_mono (hP y hy) hW, (mem_powersetCard.mp hW).1⟩
  have hcount : R.card * (P z).card.choose p ≤ U.card * (far X).card :=
    card_mul_le_card_mul fits lower hmax
  have hchoices : U.card ≤ (2*K)^p * (P z).card.choose p :=
    (card_powersetCard p N).le.trans (compare_choose hpz (hN.trans (hrich z hz)))
  obtain ⟨hXN,hcard⟩ := mem_powersetCard.mp hX
  refine ⟨X, hXN, hcard, far X, ?_, fun y hy ↦ ((mem_bipartiteBelow fits).mp hy).2⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hpc)
  calc
    R.card * (P z).card.choose p ≤ U.card * (far X).card := hcount
    _ ≤ ((2*K)^p * (P z).card.choose p) * (far X).card := Nat.mul_le_mul_right _ hchoices
    _ = _ := by ac_rfl

end RectangleProof

open RectangleProof in
/-- Many capped paths through the anchor give a rectangle of realized
endpoint pairs, with a positive fraction of the far pool scale. -/
theorem rectangle : E571.RectangleStatement := by
  classical
  intro j M B p hj hB hM _hp
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have hn : 0 < n := by omega
  let C := B*M
  let K := 2*C
  let A := K*(2*K)^p
  refine ⟨A, K*(2*p) + A*p + 1, ?_⟩
  intro V _ G _ D v S hT hdeg hs hc hbig
  have hD : 0 < D := by omega
  have hK : 0 < K := by dsimp [K, C]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨F, P, hF, hP, hcount, hwit⟩ := anchored_count G hn hdeg v S hs hc
  have hmass : D*D^n ≤ C * (∑ y ∈ F, (P y).card) := calc
    _ = D^(n+1) := (pow_succ' ..).symm
    _ ≤ B*S.card := hbig
    _ ≤ B*(M * (∑ y ∈ F, (P y).card)) := Nat.mul_le_mul_left _ hcount
    _ = _ := (Nat.mul_assoc ..).symm
  let R := F.filter (fun y ↦ D ≤ K*(P y).card)
  have hR : D^n ≤ K*R.card := many_rich F (fun y ↦ (P y).card) hD hF
    (fun y _ ↦ (card_le_card (hP y)).trans (hdeg v)) hmass
  have hne : R.Nonempty := by
    apply card_pos.mp
    by_contra! hz
    rw [Nat.le_zero.mp hz, mul_zero] at hR
    exact (Nat.pow_pos hD).not_ge hR
  obtain ⟨X, hXN, hcard, Y, hY, hrect⟩ := popular_subset (G.neighborFinset v) R P hK (hdeg v) hne
    (fun y _ ↦ hP y) (show K*(2*p) ≤ D by omega) (fun _ hy ↦ (mem_filter.mp hy).2)
  have hfar : D^n ≤ A*Y.card :=
    hR.trans ((Nat.mul_le_mul_left K hY).trans_eq (Nat.mul_assoc ..).symm)
  have hroom : A*p ≤ A*Y.card :=
    (show A*p ≤ D by omega).trans ((le_self_pow₀ hD hn.ne').trans hfar)
  exact ⟨X, Y, fun x hx ↦ (G.mem_neighborFinset ..).mp (hXN hx), hcard.ge,
    Nat.le_of_mul_le_mul_left hroom hA, hfar, fun x hx y hy ↦ hwit y x (hrect y hy hx)⟩

end
end E571
