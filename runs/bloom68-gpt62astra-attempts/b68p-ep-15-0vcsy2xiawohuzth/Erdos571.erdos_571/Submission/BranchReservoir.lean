import Submission.BranchInterfaces

/-! # A common reservoir from many paths with rich ends

All density estimates are in multiplied form, so pinning a vertex and
successively restricting the common neighborhood need no rounding. -/

noncomputable section
namespace Erdos571.Branch

open Finset

/-- Right vertices of degree at least `D/(2*K)` account for a positive
fraction of the right-side size scale `H`. -/
private theorem many_large_degrees {β : Type} (Y : Finset β) (d : β → ℕ)
    {D H K : ℕ} (hD : 0 < D) (hY : Y.card ≤ H) (hd : ∀ y ∈ Y, d y ≤ D)
    (hmass : H*D ≤ K * ∑ y ∈ Y, d y) :
    H ≤ 2*K * (Y.filter (fun y => D ≤ 2*K*d y)).card := by
  let large (y : β) := D ≤ 2*K*d y
  have high : (∑ y ∈ Y.filter large, 2*K*d y) ≤ (Y.filter large).card * (2*K*D) :=
    sum_le_card_nsmul _ _ _ fun y hy => Nat.mul_le_mul_left _ (hd y (mem_filter.mp hy).1)
  have low : (∑ y ∈ Y.filter (fun y => ¬large y), 2*K*d y) ≤ H*D := calc
    _ ≤ (Y.filter (fun y => ¬large y)).card * D := sum_le_card_nsmul _ _ _ fun _ hy =>
      (lt_of_not_ge (mem_filter.mp hy).2).le
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_filter_le ..).trans hY)
  have total := add_le_add high low
  rw [sum_filter_add_sum_filter_not, ← Finset.mul_sum] at total
  apply Nat.le_of_mul_le_mul_right _ hD
  change H*D ≤ (2*K*(Y.filter large).card)*D
  nlinarith only [total, hmass]

/-- On a nonempty set of right vertices of uniformly large degree, some
left vertex sees at least a `1/L` fraction. -/
private theorem choose_left {α β : Type} (R : α → β → Prop) [DecidableRel R]
    (X : Finset α) (Y : Finset β)
    {D L : ℕ} (hD : 0 < D) (hX : X.card ≤ D) (hY : Y.Nonempty)
    (hd : ∀ y ∈ Y, D ≤ L*(X.filter (fun x => R x y)).card) :
    ∃ x ∈ X, Y.card ≤ L*(Y.filter (R x)).card := by
  obtain ⟨y, hy, hmin⟩ := Y.exists_min_image (fun b => (X.filter (fun a => R a b)).card) hY
  have hpos := hD.trans_le (hd y hy)
  have hXne : X.Nonempty := card_pos.mp ((Nat.pos_of_mul_pos_left hpos).trans_le (card_filter_le ..))
  obtain ⟨x, hx, hmax⟩ := X.exists_max_image (fun a => (Y.filter (R a)).card) hXne
  have count := card_mul_le_card_mul' R hmin hmax
  refine ⟨x, hx, Nat.le_of_mul_le_mul_right ?_ hD⟩
  calc
    Y.card * D ≤ Y.card * (L * (X.filter (fun a => R a y)).card) := Nat.mul_le_mul_left _ (hd y hy)
    _ = (Y.card * (X.filter (fun a => R a y)).card) * L := by ac_rfl
    _ ≤ (X.card * (Y.filter (R x)).card) * L := Nat.mul_le_mul_right _ count
    _ ≤ (D * (Y.filter (R x)).card) * L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hX)
    _ = _ := by ac_rfl

/-- Choose distinct left vertices and restrict the right set each time. The
extra `L*s` in the degree budget pays for deleting the chosen left vertices. -/
private theorem common_neighbors {α β : Type} (R : α → β → Prop) [DecidableRel R]
    {D L : ℕ} (hD : 0 < D)
    (s : ℕ) (X : Finset α) (Y : Finset β) (hX : X.card ≤ D) (hY : Y.Nonempty)
    (hd : ∀ y ∈ Y, D + L*s ≤ L*(X.filter (fun x => R x y)).card) :
    ∃ S ⊆ X, ∃ U ⊆ Y, S.card = s ∧ Y.card ≤ L^s * U.card ∧
      ∀ x ∈ S, ∀ y ∈ U, R x y := by
  classical
  induction s generalizing X Y with
  | zero => exact ⟨∅, empty_subset _, Y, Subset.rfl, rfl, by simp, by simp⟩
  | succ s ih =>
    obtain ⟨x, hx, hstep⟩ := choose_left R X Y hD hX hY
      (fun y hy => (Nat.le_add_right ..).trans (hd y hy))
    let Y' := Y.filter (R x)
    have hY' : Y'.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (hY.card_pos.trans_le hstep))
    have budget (y : β) (hy : y ∈ Y') :
        D + L*s ≤ L*((X.erase x).filter (fun a => R a y)).card := by
      obtain ⟨hy, hxy⟩ := mem_filter.mp hy
      have e := card_erase_add_one (mem_filter.mpr ⟨hx, hxy⟩ : x ∈ X.filter (fun a => R a y))
      have h := hd y hy
      rw [← e, Nat.mul_succ, Nat.mul_add, Nat.mul_one] at h
      rw [filter_erase]
      omega
    obtain ⟨S, hS, U, hU, hs, hu, hR⟩ := ih (X.erase x) Y' (card_erase_le.trans hX) hY' budget
    have hfresh : x ∉ S := fun h => notMem_erase _ _ (hS h)
    refine ⟨insert x S, insert_subset hx (hS.trans (erase_subset ..)), U,
      hU.trans (filter_subset ..), by rw [card_insert_of_notMem hfresh, hs], ?_, ?_⟩
    · calc Y.card ≤ L*Y'.card := hstep
           _ ≤ L*(L^s*U.card) := Nat.mul_le_mul_left _ hu
           _ = _ := by rw [pow_succ]; ac_rfl
    · intro a ha b hb
      rcases mem_insert.mp ha with rfl | ha
      · exact (mem_filter.mp (hU hb)).2
      · exact hR a ha b hb

/-- Pigeonhole with constant weight `T` on each object. -/
private theorem pin_weighted {α β : Type} [Fintype β] [DecidableEq β] (A : Finset α) (f : α → β)
    {q T : ℕ} (hn : 0 < Fintype.card β) (hmany : Fintype.card β * q ≤ T*A.card) :
    ∃ v, q ≤ T*(A.filter (fun w => f w = v)).card := by
  obtain ⟨v, _, hv⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (s := A) (w := fun _ => T) (b := q) (fun a _ => mem_univ (f a))
    (univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hn)) (by simpa [nsmul_eq_mul, mul_comm] using hmany)
  exact ⟨v, by simpa [nsmul_eq_mul, mul_comm] using hv⟩

open scoped Classical in
/-- End pairs of words pinned at the second vertex `v`. The suffix bounds
`Y`, and the fiber bound `B` controls the passage from words to pairs.
Use only unequal rich pairs, so the final rectangle is automatically disjoint. -/
private theorem pinned_pairs (ct : Counts) {V : Type} [Fintype V] (G : SimpleGraph V)
    {k D M B : ℕ} (hk : 0 < k) (hdeg : Bounded G D) (v : V) (A : Finset (Word V (k+1)))
    (hA : ∀ w ∈ A, IsPath G w ∧ Rich G (k+1) M (w 0) (w (Fin.last _)))
    (hB : ∀ x y, (A.filter (fun w => w ⟨1, by omega⟩ = v ∧ w 0 = x ∧ w (Fin.last _) = y)).card ≤ B) :
    ∃ Y : Finset V, v ∉ Y ∧ Y.card ≤ D^k ∧
      (A.filter (fun w => w ⟨1, by omega⟩ = v)).card ≤ B *
        ∑ y ∈ Y, ((G.neighborFinset v).filter (fun x => x ≠ y ∧ Rich G (k+1) M x y)).card := by
  let tails := (paths G k).filter (fun q => q 0 = v)
  let Y := tails.image (fun q => q (Fin.last k))
  let lefts (y : V) := (G.neighborFinset v).filter (fun x => x ≠ y ∧ Rich G (k+1) M x y)
  refine ⟨Y, ?_, card_image_le.trans (ct.start G hdeg k v), ?_⟩
  · intro hv
    obtain ⟨q, hq, hlast⟩ := mem_image.mp hv
    obtain ⟨hq, hfirst⟩ := mem_filter.mp hq
    have hp : IsPath G q := by simpa [paths] using hq
    have eq := congrArg Fin.val (hp.1 (hfirst.trans hlast.symm))
    change 0 = k at eq
    omega
  · let P := A.filter (fun w => w ⟨1, by omega⟩ = v)
    let ends (w : Word V (k+1)) : (_ : V) × V := ⟨w (Fin.last _), w 0⟩
    change P.card ≤ B * ∑ y ∈ Y, (lefts y).card
    rw [← card_sigma]
    refine card_le_mul_card_image_of_maps_to (f := ends) ?_ B ?_
    · intro w hw
      obtain ⟨hw, hpin⟩ := mem_filter.mp hw
      obtain ⟨hp, hr⟩ := hA w hw
      have ht : IsPath G (Fin.tail w) := ⟨hp.1.comp (Fin.succ_injective _), fun i => hp.2 i.succ⟩
      refine mem_sigma.mpr ⟨mem_image.mpr ⟨Fin.tail w, mem_filter.mpr ⟨?_, hpin⟩, rfl⟩,
        mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ?_, ?_, hr⟩⟩
      · simpa [paths] using ht
      · rw [← hpin]
        exact (hp.2 0).symm
      · intro he
        have eq := congrArg Fin.val (hp.1 he)
        change 0 = k+1 at eq
        omega
    · intro ⟨y, x⟩ _
      apply (card_le_card ?_).trans (hB x y)
      intro w hw
      obtain ⟨hw, he⟩ := mem_filter.mp hw
      obtain ⟨hw, hpin⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨hw, hpin, congrArg (fun p : (_ : V) × V => p.2) he,
        congrArg Sigma.fst he⟩

/-- Many paths with rich ends and bounded pinned multiplicity yield a common
reservoir, with constants independent of the required richness `M`. -/
theorem reservoirLaw (ct : Counts) : ReservoirLaw := by
  classical
  intro j s B T hj _hT
  let K := T*B + 1
  refine ⟨2*K * (4*K)^s, 4*K*s, by dsimp [K]; positivity, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := j) (by omega)
  intro V _ G D M hN hdeg A hn hmany hA hB
  have hD : 0 < D := Nat.zero_lt_of_lt hN
  obtain ⟨v, hv⟩ := pin_weighted A (fun w => w ⟨1, by omega⟩) hn hmany
  obtain ⟨Y, hvY, hY, hpairs⟩ := pinned_pairs ct G (by omega : 0 < k) hdeg v A hA (hB v)
  let X := G.neighborFinset v
  let R (x y : V) := x ≠ y ∧ Rich G (k+1) M x y
  let d (y : V) := (X.filter (fun x => R x y)).card
  have hX : X.card ≤ D := by
    apply le_trans _ (hdeg v)
    rw [degree, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
    exact (G.card_neighborFinset_eq_degree v).le
  have mass : D^k*D ≤ K * ∑ y ∈ Y, d y := calc
    _ = D^(k+1) := (pow_succ ..).symm
    _ ≤ _ := hv
    _ ≤ T * (B * ∑ y ∈ Y, d y) := Nat.mul_le_mul_left T hpairs
    _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  let Z := Y.filter (fun y => D ≤ 2*K*d y)
  have hZ : D^k ≤ 2*K*Z.card := many_large_degrees Y d hD hY
    (fun _ _ => (card_filter_le ..).trans hX) mass
  have hZne : Z.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left ((pow_pos hD k).trans_le hZ))
  have budget (y : V) (hy : y ∈ Z) : D + 4*K*s ≤ 4*K*(X.filter (fun x => R x y)).card := by
    have hd : D ≤ 2*K*d y := (mem_filter.mp hy).2
    change D + 4*K*s ≤ 4*K*d y
    nlinarith only [hd, hN]
  obtain ⟨S, hS, U, hU, hs, hu, hR⟩ := common_neighbors R (L := 4*K) hD s X Z hX hZne budget
  refine ⟨v, S, U, hs.ge, fun x hx => (G.mem_neighborFinset _ _).mp (hS hx),
    disjoint_left.mpr (fun ⦃x⦄ hx hy => (hR x hx x hy).1 rfl),
    fun hvU => hvY ((mem_filter.mp (hU hvU)).1), ?_, fun x hx y hy => (hR x hx y hy).2⟩
  simpa [Nat.mul_assoc] using hZ.trans (Nat.mul_le_mul_left (2*K) hu)

end Erdos571.Branch
