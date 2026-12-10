import Submission.HeavySeq

/-!
# Quantitative extraction at the last interface of rich paths

The two sides of an interface are separate finite sets, not necessarily disjoint as
sets of vertices of the underlying simple graph. The cleaning is a weighted deletion
argument on these two sides and does not use any coloring or simplicity of paths.
-/

namespace Erdos571.Corridor

open Finset SimpleGraph Function

namespace HeavyClean

open Classical in
private theorem sum_le_filter_card_mul {β : Type*} (B : Finset β) (R : β → Prop)
    (w : β → ℕ) (u : ℕ) (hzero : ∀ b, ¬ R b → w b = 0) (hu : ∀ b, w b ≤ u) :
    (∑ b ∈ B, w b) ≤ (B.filter R).card * u := by
  classical
  calc
    (∑ b ∈ B, w b) = ∑ b ∈ B.filter R, w b := by
      symm
      apply sum_subset (filter_subset ..)
      intro b hb hb'
      exact hzero b (fun hr => hb' (mem_filter.mpr ⟨hb, hr⟩))
    _ ≤ ∑ _b ∈ B.filter R, u := sum_le_sum (fun b _ => hu b)
    _ = _ := by simp

open Classical in
/-- Weighted bipartite deletion. The weight of any single edge is at most the
capacity supplied at *either* of its endpoints. Deleting an endpoint of low
degree therefore costs at most `m` times its capacity. -/
theorem weighted_bipartite_core {α β : Type*} (R : α → β → Prop) (W : α → β → ℕ)
    (u : α → ℕ) (v : β → ℕ) (m : ℕ)
    (hzero : ∀ a b, ¬ R a b → W a b = 0) (hu : ∀ a b, W a b ≤ u a)
    (hv : ∀ a b, W a b ≤ v b) (A : Finset α) (B : Finset β)
    (hbig : m * ((∑ a ∈ A, u a) + ∑ b ∈ B, v b) < ∑ a ∈ A, ∑ b ∈ B, W a b) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, A'.Nonempty ∧ B'.Nonempty ∧
      (∀ a ∈ A', m ≤ (B'.filter (R a)).card) ∧ (∀ b ∈ B', m ≤ (A'.filter (R · b)).card) := by
  classical
  by_cases ha : ∀ a ∈ A, m ≤ (B.filter (R a)).card
  · by_cases hb : ∀ b ∈ B, m ≤ (A.filter (R · b)).card
    · have hA : A.Nonempty := by
        by_contra! he
        simp [he] at hbig
      have hB : B.Nonempty := by
        by_contra! he
        simp [he] at hbig
      exact ⟨A, Subset.rfl, B, Subset.rfl, hA, hB, ha, hb⟩
    · push Not at hb
      obtain ⟨b, hb, hsmall⟩ := hb
      have hcost : (∑ a ∈ A, W a b) ≤ m * v b :=
        (sum_le_filter_card_mul A (R · b) (W · b) _ (fun a => hzero a b) (fun a => hv a b)).trans
          (Nat.mul_le_mul_right _ hsmall.le)
      have he : (∑ a ∈ A, ∑ y ∈ B.erase b, W a y) + (∑ a ∈ A, W a b) =
          ∑ a ∈ A, ∑ y ∈ B, W a y := by
        rw [← sum_add_distrib]
        exact sum_congr rfl (fun a _ => sum_erase_add B _ hb)
      have hbig' : m * ((∑ a ∈ A, u a) + ∑ y ∈ B.erase b, v y) <
          ∑ a ∈ A, ∑ y ∈ B.erase b, W a y := by
        rw [← he, ← sum_erase_add B v hb] at hbig
        nlinarith only [hbig, hcost]
      obtain ⟨A', hA', B', hB', h⟩ :=
        weighted_bipartite_core R W u v m hzero hu hv A (B.erase b) hbig'
      exact ⟨A', hA', B', hB'.trans (erase_subset _ _), h⟩
  · push Not at ha
    obtain ⟨a, ha, hsmall⟩ := ha
    have hcost : (∑ b ∈ B, W a b) ≤ m * u a :=
      (sum_le_filter_card_mul B (R a) (W a) _ (hzero a) (hu a)).trans
        (Nat.mul_le_mul_right _ hsmall.le)
    have hbig' : m * ((∑ x ∈ A.erase a, u x) + ∑ y ∈ B, v y) <
        ∑ x ∈ A.erase a, ∑ y ∈ B, W x y := by
      rw [← sum_erase_add A (fun x => ∑ y ∈ B, W x y) ha, ← sum_erase_add A u ha] at hbig
      nlinarith only [hbig, hcost]
    obtain ⟨A', hA', B', hB', h⟩ :=
      weighted_bipartite_core R W u v m hzero hu hv (A.erase a) B hbig'
    exact ⟨A', hA'.trans (erase_subset _ _), B', hB', h⟩
termination_by A.card + B.card
decreasing_by
  all_goals simp only [card_erase_of_mem ‹_ ∈ _›]; have := card_pos.mpr ⟨_, ‹_ ∈ _›⟩; omega

open Classical in
/-- Removing endpoints with fewer than `x/(2*c*k)` incidences loses less than
half the required pair count. Division is avoided throughout. -/
theorem trim_dense_right {β : Type*} (B : Finset β) (deg : β → ℕ) (x c k N : ℕ)
    (hk : 0 < k) (hsize : B.card * x ≤ k * N) (hmany : N < c * ∑ b ∈ B, deg b) :
    N < (2*c) * ∑ b ∈ B.filter (fun b => x ≤ (2*c*k)*deg b), deg b := by
  classical
  let good (b : β) := x ≤ (2*c*k)*deg b
  let poor := B.filter (fun b => ¬ good b)
  have hpoor : (2*c*k) * (∑ b ∈ poor, deg b) ≤ k*N := calc
    _ = ∑ b ∈ poor, (2*c*k)*deg b := mul_sum ..
    _ ≤ ∑ _b ∈ poor, x := sum_le_sum fun b hb => le_of_lt <| lt_of_not_ge (mem_filter.mp hb).2
    _ = poor.card * x := by simp
    _ ≤ B.card * x := Nat.mul_le_mul_right _ (card_filter_le ..)
    _ ≤ k*N := hsize
  have he : (2*c) * (∑ b ∈ poor, deg b) ≤ N := by
    apply Nat.le_of_mul_le_mul_left (c := k) _ hk
    calc
      _ = (2*c*k) * (∑ b ∈ poor, deg b) := by ac_rfl
      _ ≤ k*N := hpoor
  have hpart : (∑ b ∈ B.filter good, deg b) + (∑ b ∈ poor, deg b) = ∑ b ∈ B, deg b :=
    sum_filter_add_sum_filter_not B good deg
  rw [← hpart] at hmany
  change N < (2*c) * ∑ b ∈ B.filter good, deg b
  nlinarith only [hmany, he]

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

open Classical in
/-- If a family of paths exceeds both deletion budgets combined, its last
interface contains a nonempty subinterface with the stipulated minimum degree.
The budgets are for all prefixes beginning in `X` and all pin pairs in `X × Y`. -/
theorem path_last_core {j Δ m M : ℕ} (hj : 2 ≤ j) {P Q : Finset (Seq V j)}
    {X Y : Finset V} (hdeg : ∀ v, G.degree v ≤ Δ) (hQP : Q ⊆ P)
    (hwalk : ∀ p ∈ Q, IsWalk G p) (hsub : SliceBound P (j-1) M)
    (hx : ∀ p ∈ Q, p 0 ∈ X) (hy : ∀ p ∈ Q, p (Fin.last j) ∈ Y)
    (hmass : m * (X.card * Δ^(j-1) + Y.card * (M * X.card)) < Q.card) :
    ∃ Y' ⊆ Y, ∃ Z : Finset V, Y'.Nonempty ∧ Z.Nonempty ∧
      (∀ z ∈ Z, m ≤ (Y'.filter (fun y => G.Adj z y)).card) ∧
      (∀ y ∈ Y', m ≤ (Z.filter (fun z => G.Adj z y)).card) := by
  classical
  let i : Fin (j+1) := ⟨j-1, by omega⟩
  let pre (p : Seq V j) : Seq V (j-1) := slice p 0 (j-1) (by omega)
  let starts := Q.image pre
  let u (z : V) := (starts.filter (fun q => q (Fin.last (j-1)) = z)).card
  let v (_y : V) := M * X.card
  let front (z : V) := Q.filter (fun p => p i = z)
  let W (z y : V) := ((front z).filter (fun p => p (Fin.last j) = y)).card
  have hadj (p : Seq V j) (hp : p ∈ Q) : G.Adj (p i) (p (Fin.last j)) := by
    let a : Fin j := ⟨j-1, by omega⟩
    have ha : a.succ = Fin.last j := by
      apply Fin.ext
      change j-1+1 = j
      omega
    have hi : a.castSucc = i := by apply Fin.ext; rfl
    simpa only [ha, hi] using hwalk p hp a
  have hzero (z y : V) (hzy : ¬ G.Adj z y) : W z y = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpf, hpy⟩ := mem_filter.mp hp
    obtain ⟨hpQ, hpz⟩ := mem_filter.mp hpf
    exact hzy (hpz ▸ hpy ▸ hadj p hpQ)
  have hu (z y : V) : W z y ≤ u z := by
    apply card_le_card_of_injOn pre
    · intro p hp
      obtain ⟨hpf, _⟩ := mem_filter.mp hp
      obtain ⟨hpQ, hpz⟩ := mem_filter.mp hpf
      refine mem_filter.mpr ⟨mem_image_of_mem pre hpQ, ?_⟩
      simpa [pre, slice, i] using hpz
    · intro p hp q hq heq
      have hend : p (Fin.last j) = q (Fin.last j) := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
      funext t
      by_cases ht : t.val ≤ j-1
      · exact HeavySeq.eq_at_of_slice_eq (s := 0) (h := j-1) heq t (by omega) (by omega)
      · have ht' : t = Fin.last j := by
          apply Fin.ext
          change t.val = j
          have := t.isLt
          omega
        exact ht' ▸ hend
  have hv (z y : V) : W z y ≤ v y := by
    apply card_le_mul_card_image_of_maps_to (f := fun p : Seq V j => p 0)
    · intro p hp
      exact hx p (mem_filter.mp (mem_filter.mp hp).1).1
    · intro x _
      apply le_trans _ (card_pinAt_le_boundary hsub x y z i (by dsimp [i]; omega)
        (by dsimp [i]; omega) (Or.inr rfl))
      apply card_le_card
      intro p hp
      obtain ⟨hp', hpx⟩ := mem_filter.mp hp
      obtain ⟨hpf, hpy⟩ := mem_filter.mp hp'
      obtain ⟨hpQ, hpz⟩ := mem_filter.mp hpf
      exact mem_pinAt.mpr ⟨mem_filter.mpr ⟨hQP hpQ, hpx, hpy⟩, hpz⟩
  have hsumu : (∑ z, u z) = starts.card := (card_eq_sum_card_fiberwise
    (f := fun q : Seq V (j-1) => q (Fin.last (j-1))) (fun _ _ => mem_univ _)).symm
  have hsumW : Q.card = ∑ z, ∑ y ∈ Y, W z y := calc
    Q.card = ∑ z, (front z).card := card_eq_sum_card_fiberwise (f := fun p : Seq V j => p i)
      (fun _ _ => mem_univ _)
    _ = _ := sum_congr rfl (fun z _ => card_eq_sum_card_fiberwise
      (f := fun p : Seq V j => p (Fin.last j)) (fun p hp => hy p (mem_filter.mp hp).1))
  have hsumu' : starts.card ≤ X.card * Δ^(j-1) := card_prefixImage_le hdeg hwalk hx
  have hbig : m * ((∑ z, u z) + ∑ y ∈ Y, v y) < ∑ z, ∑ y ∈ Y, W z y := by
    rw [hsumu, ← hsumW]
    simp only [v, sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right hsumu' _)).trans_lt hmass
  obtain ⟨Z, _, Y', hY', hZ, hY, hleft, hright⟩ :=
    weighted_bipartite_core G.Adj W u v m hzero hu hv univ Y hbig
  refine ⟨Y', hY', Z, hY, hZ, ?_, ?_⟩
  · intro z hz
    convert! hleft z hz using 1
    exact congrArg card (Finset.ext (by simp))
  · intro y hy'
    convert! hright y hy' using 1
    exact congrArg card (Finset.ext (by simp))

end HeavyClean

variable {V : Type*} [Fintype V] {j : ℕ}

/-- A pair of endpoints admitting at least `T` sequences of `P`. -/
abbrev heavyRich (P : Finset (Seq V j)) (T : ℕ) (x y : V) : Prop :=
  T ≤ (pin P x y).card

/-- The members of the original family whose endpoint pair is rich. -/
noncomputable def heavyBad (P : Finset (Seq V j)) (T : ℕ) : Finset (Seq V j) :=
  open Classical in P.filter (fun p => heavyRich P T (p 0) (p (Fin.last j)))

@[simp] theorem mem_heavyBad {P : Finset (Seq V j)} {T : ℕ} {p : Seq V j} :
    p ∈ heavyBad P T ↔ p ∈ P ∧ heavyRich P T (p 0) (p (Fin.last j)) := by
  classical
  exact mem_filter

/-- The losses in the size of the hub neighborhood and in its rich-link density.
Most importantly, this constant does not involve the target minimum degree. -/
def heavyCleanD (j K L M : ℕ) : ℕ := 2*(L*M)*K^j

/-- The richness cutoff sufficient for a last interface of minimum degree `m`. -/
def heavyCleanThreshold (j K L M m : ℕ) : ℕ := 2*(L*M)*(m*(M+1)*K^j)+1

theorem heavyCleanD_pos {K L M : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hM : 1 ≤ M) :
    0 < heavyCleanD j K L M := by
  unfold heavyCleanD
  positivity

namespace HeavyClean

open Classical in
private theorem exists_large_fiber {α β : Type*} [Fintype β] (B : Finset α) (f : α → β) (L N : ℕ)
    (hmass : Fintype.card β * N < L*B.card) : ∃ w, N < L*(B.filter (fun a => f a = w)).card := by
  classical
  by_contra! hn
  exact hmass.not_ge <| calc
    L*B.card = ∑ w : β, L*(B.filter (fun a => f a = w)).card := by
      rw [← mul_sum, ← card_eq_sum_card_fiberwise (f := f) (fun a (_ : a ∈ B) => mem_univ _)]
    _ ≤ ∑ _w : β, N := sum_le_sum (fun w _ => hn w)
    _ = _ := by simp

open Classical in
/-- Once the second vertex is fixed, every `x,y` pin costs at most `M`.
This counts the resulting rich pairs by summing over the pool of ends. -/
private theorem fixed_second_le {P B : Finset (Seq V j)} {M T : ℕ} {X Y : Finset V}
    (hj : 2 ≤ j) (w : V) (hsub : SliceBound P (j-1) M) (hB : B ⊆ heavyBad P T)
    (hsecond : ∀ p ∈ B, p ⟨1, by omega⟩ = w)
    (hx : ∀ p ∈ B, p 0 ∈ X) (hy : ∀ p ∈ B, p (Fin.last j) ∈ Y) :
    B.card ≤ M * ∑ y ∈ Y, (X.filter (fun x => heavyRich P T x y)).card := by
  classical
  let i : Fin (j+1) := ⟨1, by omega⟩
  calc
    B.card = ∑ y ∈ Y, (B.filter (fun p => p (Fin.last j) = y)).card :=
      card_eq_sum_card_fiberwise hy
    _ ≤ ∑ y ∈ Y, M*(X.filter (fun x => heavyRich P T x y)).card := by
      apply sum_le_sum
      intro y _
      apply card_le_mul_card_image_of_maps_to (f := fun p : Seq V j => p 0)
      · intro p hp
        obtain ⟨hpB, hpy⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨hx p hpB, hpy ▸ (mem_heavyBad.mp (hB hpB)).2⟩
      · intro x _
        apply le_trans _ (card_pinAt_le_boundary hsub x y w i (by change 0 < (1 : ℕ); decide)
          (by change 1 < j; omega) (Or.inl rfl))
        apply card_le_card
        intro p hp
        obtain ⟨hp', hpx⟩ := mem_filter.mp hp
        obtain ⟨hpB, hpy⟩ := mem_filter.mp hp'
        exact mem_pinAt.mpr ⟨mem_filter.mpr ⟨(mem_heavyBad.mp (hB hpB)).1, hpx, hpy⟩, hsecond p hpB⟩
    _ = _ := (mul_sum ..).symm

open Classical in
/-- Restrict to all rich paths with endpoints in the given pools; the rich
paths in this count no longer have a prescribed second vertex. -/
private theorem rich_completion_mass (P : Finset (Seq V j)) (T : ℕ) (X Y : Finset V) :
    ∃ Q ⊆ P, (∀ p ∈ Q, p 0 ∈ X) ∧ (∀ p ∈ Q, p (Fin.last j) ∈ Y) ∧
      T * (∑ y ∈ Y, (X.filter (fun x => heavyRich P T x y)).card) ≤ Q.card := by
  classical
  let Q := P.filter (fun p => p 0 ∈ X ∧ p (Fin.last j) ∈ Y ∧ heavyRich P T (p 0) (p (Fin.last j)))
  have hx (p) (hp : p ∈ Q) : p 0 ∈ X := (mem_filter.mp hp).2.1
  have hy (p) (hp : p ∈ Q) : p (Fin.last j) ∈ Y := (mem_filter.mp hp).2.2.1
  refine ⟨Q, filter_subset .., hx, hy, ?_⟩
  rw [mul_sum, card_eq_sum_card_fiberwise (f := fun p : Seq V j => p (Fin.last j)) hy]
  apply sum_le_sum
  intro y hyY
  apply mul_card_image_le_card_of_maps_to (f := fun p : Seq V j => p 0)
  · intro p hp
    obtain ⟨hpQ, hpy⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hx p hpQ, hpy ▸ (mem_filter.mp hpQ).2.2.2⟩
  · intro x hxR
    obtain ⟨hxX, hxR⟩ := mem_filter.mp hxR
    apply hxR.trans (card_le_card ?_)
    intro p hp
    obtain ⟨hpP, hpx, hpy⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hpP, ?_⟩, hpy⟩, hpx⟩
    rw [hpx, hpy]
    exact ⟨hxX, hyY, hxR⟩

end HeavyClean

open Classical in
/-- Quantitative heavy last-interface extraction. Any larger `T` is allowed, so
it can independently dominate a budget for avoiding previously used vertices.
The degree threshold is `d₀ = 1`. No injectivity hypothesis on paths is needed. -/
theorem heavy_last_interface {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Seq V j)} {K L M d m T : ℕ} (hj : 2 ≤ j) (hK : 1 ≤ K)
    (_hL : 1 ≤ L) (_hM : 1 ≤ M) (hd : 1 ≤ d) (hT : heavyCleanThreshold j K L M m ≤ T)
    (hdeg : ∀ v, G.degree v ≤ K*d) (hwalk : ∀ p ∈ P, IsWalk G p) (hsub : SliceBound P (j-1) M)
    (hbad : Fintype.card V * d^j < L*(heavyBad P T).card) :
    ∃ (w : V) (X Y Z : Finset V), X ⊆ G.neighborFinset w ∧ d ≤ heavyCleanD j K L M * X.card ∧
      (∀ y ∈ Y, X.card ≤ heavyCleanD j K L M * (X.filter (fun x => heavyRich P T x y)).card) ∧
      Y.Nonempty ∧ Z.Nonempty ∧ (∀ z ∈ Z, m ≤ (Y.filter (fun y => G.Adj z y)).card) ∧
      (∀ y ∈ Y, m ≤ (Z.filter (fun z => G.Adj z y)).card) := by
  classical
  let i : Fin (j+1) := ⟨1, by omega⟩
  obtain ⟨w, hw⟩ := HeavyClean.exists_large_fiber (heavyBad P T) (fun p => p i) L (d^j) hbad
  let B := (heavyBad P T).filter (fun p => p i = w)
  let X := G.neighborFinset w
  let Y₀ := B.image (fun p => p (Fin.last j))
  let deg (y : V) := (X.filter (fun x => heavyRich P T x y)).card
  let Y₁ := Y₀.filter (fun y => X.card ≤ heavyCleanD j K L M * deg y)
  have hB : B ⊆ heavyBad P T := filter_subset ..
  have hBs (p) (hp : p ∈ B) : p i = w := (mem_filter.mp hp).2
  have hBw (p) (hp : p ∈ B) : IsWalk G p := hwalk p (mem_heavyBad.mp (hB hp)).1
  have hBx (p) (hp : p ∈ B) : p 0 ∈ X := by
    apply (G.mem_neighborFinset _ _).mpr
    rw [← hBs p hp]
    exact (hBw p hp ⟨0, by omega⟩).symm
  have hBy (p) (hp : p ∈ B) : p (Fin.last j) ∈ Y₀ := mem_image_of_mem _ hp
  have hX : X.card ≤ K*d := hdeg w
  have hY : Y₀.card ≤ (K*d)^(j-1) := card_suffixEndImage_le hdeg (by omega) hBw hBs
  have hpow : (K*d)^(j-1) * (K*d) = K^j*d^j := (Nat.pow_pred_mul (by omega : 0 < j)).trans (mul_pow ..)
  have hbox : Y₀.card * X.card ≤ K^j * d^j := hpow ▸ Nat.mul_le_mul hY hX
  have hden : d^j < (L*M) * ∑ y ∈ Y₀, deg y := calc
    _ < L*B.card := hw
    _ ≤ L * (M * ∑ y ∈ Y₀, deg y) := Nat.mul_le_mul_left _
      (HeavyClean.fixed_second_le hj w hsub hB hBs hBx hBy)
    _ = _ := by ac_rfl
  have hxlarge : d ≤ heavyCleanD j K L M * X.card := by
    have hbox' : (∑ y ∈ Y₀, deg y) ≤ Y₀.card * X.card := calc
      _ ≤ ∑ _y ∈ Y₀, X.card := sum_le_sum (fun _ _ => card_filter_le ..)
      _ = _ := by simp
    have h' : d ≤ (L*M*K^(j-1))*X.card := by
      apply Nat.le_of_mul_le_mul_right (c := d^(j-1)) _ (pow_pos hd _)
      calc
        d*d^(j-1) = d^j := by rw [mul_comm]; exact Nat.pow_pred_mul (by omega)
        _ ≤ (L*M) * (Y₀.card * X.card) := hden.le.trans (Nat.mul_le_mul_left _ hbox')
        _ ≤ (L*M) * ((K*d)^(j-1) * X.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hY)
        _ = _ := by rw [mul_pow]; ac_rfl
    apply h'.trans (Nat.mul_le_mul_right _ ?_)
    calc
      (L*M)*K^(j-1) ≤ (L*M)*K^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hK (by omega))
      _ ≤ heavyCleanD j K L M := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  let E := ∑ y ∈ Y₁, deg y
  have hE : d^j < (2*(L*M))*E := HeavyClean.trim_dense_right Y₀ deg X.card (L*M) (K^j) (d^j)
    (pow_pos hK _) hbox hden
  have hpos : 0 < E := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, mul_zero] at hE
    omega
  obtain ⟨Q, hQP, hQx, hQy, hQ⟩ := HeavyClean.rich_completion_mass P T X Y₁
  have hpre : X.card*(K*d)^(j-1) ≤ K^j*d^j := by
    rw [mul_comm, ← hpow]
    exact Nat.mul_le_mul_left _ hX
  have hpairs : Y₁.card*(M*X.card) ≤ M*(K^j*d^j) := calc
    _ = M*(Y₁.card*X.card) := by ac_rfl
    _ ≤ M*(Y₀.card*X.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (card_filter_le ..))
    _ ≤ _ := Nat.mul_le_mul_left _ hbox
  have hmass : m * (X.card * (K*d)^(j-1) + Y₁.card * (M*X.card)) < Q.card := calc
    _ ≤ m*(K^j*d^j + M*(K^j*d^j)) := Nat.mul_le_mul_left _ (Nat.add_le_add hpre hpairs)
    _ = (m*(M+1)*K^j)*d^j := by ring
    _ ≤ (m*(M+1)*K^j)*((2*(L*M))*E) := Nat.mul_le_mul_left _ hE.le
    _ = (2*(L*M)*(m*(M+1)*K^j))*E := by ac_rfl
    _ < T*E := Nat.mul_lt_mul_of_pos_right (by unfold heavyCleanThreshold at hT; omega) hpos
    _ ≤ Q.card := hQ
  obtain ⟨Y, hYY, Z, hYn, hZn, hzdeg, hydeg⟩ := HeavyClean.path_last_core hj hdeg hQP
    (fun p hp => hwalk p (hQP hp)) hsub hQx hQy hmass
  exact ⟨w, X, Y, Z, Subset.rfl, hxlarge, (fun y hy => (mem_filter.mp (hYY hy)).2),
    hYn, hZn, hzdeg, hydeg⟩

end Erdos571.Corridor
