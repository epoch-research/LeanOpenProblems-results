import Mathlib

/-! Greedy finite sparse pivots, nested nets and charging crowded states to net deaths. -/

noncomputable section
namespace Erdos104.CompressedNet
open Finset Metric

variable {X : Type*} [MetricSpace X]

/-- A finite variable-radius greedy packing. Cover control is in the radius of the query. -/
theorem variable_packing (P : Finset X) (r : X → ℝ) (hr : ∀ x, 0 ≤ r x) :
    ∃ S ⊆ P, (∀ x ∈ P, ∃ p ∈ S, dist x p ≤ 2*r x) ∧
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → r p+r q < dist p q := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hP : P.Nonempty
    · obtain ⟨a,ha,ham⟩ := P.exists_min_image r hP
      let T := P.filter fun z => 2*r z < dist z a
      have hT : T ⊂ P := (ssubset_iff_of_subset (filter_subset _ _)).2
        ⟨a,ha,by simp [not_lt,hr a]⟩
      obtain ⟨S,hSP,hcov,hdis⟩ := ih T hT
      refine ⟨insert a S,insert_subset ha (hSP.trans hT.subset),?_,?_⟩
      · intro x hx
        by_cases h : dist x a ≤ 2*r x
        · exact ⟨a,mem_insert_self ..,h⟩
        obtain ⟨p,hp,h⟩ := hcov x (mem_filter.mpr ⟨hx,lt_of_not_ge h⟩)
        exact ⟨p,mem_insert_of_mem hp,h⟩
      · have hdist (q : X) (hq : q ∈ S) : r q + r a < dist q a := by
          obtain ⟨hqP,hqa⟩ := mem_filter.mp (hSP hq)
          linarith [ham q hqP]
        intro p hp q hq hpq
        simp only [mem_insert] at hp hq
        rcases hp with hpa|hp <;> rcases hq with hqa|hq
        · exact (hpq (hpa.trans hqa.symm)).elim
        · rw [hpa,add_comm,dist_comm]; exact hdist _ hq
        · rw [hqa]; exact hdist _ hp
        · exact hdis _ hp _ hq hpq
    · exact ⟨∅,empty_subset _,by simp [not_nonempty_iff_eq_empty.mp hP]⟩

/-- A nearest-neighbor threshold, including all ties, on a finite set. -/
def fiber (P : Finset X) (x : X) (t : ℝ) : Finset X := by classical exact P.filter fun y => dist x y ≤ t

@[simp] theorem mem_fiber {P : Finset X} {x y : X} {t : ℝ} : y ∈ fiber P x t ↔ y ∈ P ∧ dist x y ≤ t := by
  classical simp [fiber]

private theorem radius (P : Finset X) {k : ℕ} (hk : 0 < k) (hkP : k ≤ P.card) (x : X) :
    ∃ r : ℝ, 0 ≤ r ∧ k ≤ (fiber P x r).card ∧ ∀ t < r, (fiber P x t).card < k := by
  classical
  have hP : P.Nonempty := card_pos.mp (hk.trans_le hkP)
  let D := P.image (dist x)
  have hD : D.Nonempty := hP.image _
  let B := D.filter fun t => k ≤ (fiber P x t).card
  have heq : fiber P x (D.max' hD) = P := by
    ext y; simp only [mem_fiber, and_iff_left_iff_imp]; intro hy
    exact le_max' _ _ (mem_image_of_mem _ hy)
  have hB : B.Nonempty := ⟨D.max' hD,mem_filter.mpr ⟨max'_mem _ _,by simpa [heq] using hkP⟩⟩
  have hm := mem_filter.mp (min'_mem B hB)
  obtain ⟨y,hy,hyr⟩ := mem_image.mp hm.1
  refine ⟨B.min' hB,hyr ▸ dist_nonneg,hm.2,?_⟩
  intro t ht
  by_contra! hb
  let F := fiber P x t
  have hF : F.Nonempty := card_pos.mp (hk.trans_le hb)
  obtain ⟨z,hz,hmax⟩ := F.exists_max_image (dist x) hF
  have hFt : F ⊆ fiber P x (dist x z) := fun y hy => mem_fiber.mpr ⟨(mem_fiber.mp hy).1,hmax y hy⟩
  have hzb : dist x z ∈ B := mem_filter.mpr ⟨mem_image_of_mem _ (mem_fiber.mp hz).1,hb.trans (card_le_card hFt)⟩
  exact (not_le_of_gt ht) ((min'_le B _ hzb).trans (mem_fiber.mp hz).2)

/-- ≤ |P|/k centers are enough to make the ball with one third of the nearest-center
radius contain fewer than k points at EVERY unselected query. -/
theorem sparse_pivots (P : Finset X) {k : ℕ} (hk : 0 < k) (hkP : k ≤ P.card) :
    ∃ S ⊆ P, k*S.card ≤ P.card ∧ S.Nonempty ∧
    ∀ x ∈ P, x ∉ S → ∃ p ∈ S, (∀ s ∈ S, dist x p ≤ dist x s) ∧
      (fiber P x (dist x p/3)).card < k := by
  classical
  choose r hr0 hr hr' using radius P hk hkP
  obtain ⟨S,hSP,hcov,hdis⟩ := variable_packing P r hr0
  have hpair : (S : Set X).PairwiseDisjoint (fun x => fiber P x (r x)) := by
    intro p hp q hq hn
    apply disjoint_left.mpr; intro x hx hx'
    have h1 := (mem_fiber.mp hx).2
    have h2 := (mem_fiber.mp hx').2
    rw [dist_comm q x] at h2
    linarith [hdis p hp q hq hn,dist_triangle p x q]
  have hP : P.Nonempty := card_pos.mp (hk.trans_le hkP)
  obtain ⟨u,hu⟩ := hP
  obtain ⟨p,hp,_⟩ := hcov u hu
  refine ⟨S,hSP,?_,⟨p,hp⟩,?_⟩
  · calc k*S.card = ∑ _ ∈ S, k := by simp [Nat.mul_comm]
         _ ≤ ∑ p ∈ S, (fiber P p (r p)).card := sum_le_sum fun p _ => hr p
         _ = _ := (card_biUnion hpair).symm
         _ ≤ _ := card_le_card (by intro x hx; obtain ⟨q,_,hq⟩ := mem_biUnion.mp hx; exact (mem_fiber.mp hq).1)
  · intro x hx hn
    obtain ⟨p,hp,hmin⟩ := S.exists_min_image (dist x) ⟨p,hp⟩
    obtain ⟨s,hs,hd⟩ := hcov x hx
    have hpos : 0 < dist x p := dist_pos.mpr (fun h => hn (h ▸ hp))
    exact ⟨p,hp,hmin,hr' _ _ (by linarith [hmin s hs])⟩

/-- Constant-radius separated cover, with strict separation and inclusive covering. -/
theorem net (P : Finset X) {t : ℝ} (ht : 0 ≤ t) :
    ∃ N ⊆ P, (∀ p ∈ P, ∃ q ∈ N, dist p q ≤ t) ∧
      ∀ p ∈ N, ∀ q ∈ N, p ≠ q → t < dist p q := by
  obtain ⟨S,hSP,hc,hs⟩ := variable_packing P (fun _ => t/2) (by intro; positivity)
  have he : 2*(t/2)=t := by ring
  exact ⟨S,hSP,by simpa only [he] using hc,by simpa only [← two_mul,he] using hs⟩

/-- Radius doubling with the invariant that original input is within twice the current
radius, even after repeated thinning. -/
theorem dyadic_net (S : Finset X) (r : ℝ) (hr : 0 < r) :
    ∃ N : ℕ → Finset X, N 0 ⊆ S ∧ Antitone N ∧
    (∀ j, ∀ p ∈ S, ∃ q ∈ N j, dist p q ≤ 2*(r*2^j)) ∧
    (∀ j p, p ∈ N j → ∀ q ∈ N j, p ≠ q → r*2^j < dist p q) := by
  classical
  choose V hV hcov hsep using fun (s : Finset X) (j : ℕ) => net s (t:=r*2^j) (by positivity)
  let N : ℕ → Finset X := Nat.rec (V S 0) (fun j Q => V Q (j+1))
  refine ⟨N,hV S 0,antitone_nat_of_succ_le (fun j => hV (N j) (j+1)),?_,?_⟩
  · intro j; induction j with
    | zero =>
      intro p hp; obtain ⟨q,hq,h⟩ := hcov S 0 p hp
      exact ⟨q,hq,by linarith⟩
    | succ j ih =>
      intro p hp; obtain ⟨q,hq,h⟩ := ih p hp
      obtain ⟨a,ha,h'⟩ := hcov (N j) (j+1) q hq
      exact ⟨a,ha,by rw [pow_succ] at h' ⊢; linarith [dist_triangle p q a]⟩
  · intro j; cases j with
    | zero => exact hsep S 0
    | succ j => exact hsep (N j) (j+1)

/-- Scale-invariant finite packing constant for complex points. Only compactness of a
fixed disk is used, not volume or an explicit bound in the radius ratio. -/
theorem complex_packing (R : ℝ) : ∃ M : ℕ, ∀ (p : ℂ) (t : ℝ), 0 < t →
    ∀ Q : Finset ℂ, (∀ x ∈ Q, dist x p ≤ R*t) →
      (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → t < dist x y) → Q.card ≤ M := by
  classical
  obtain ⟨T,hT,hs⟩ := (Metric.totallyBounded_iff.mp (isCompact_closedBall (0:ℂ) R).totallyBounded) (1/2) (by norm_num)
  refine ⟨hT.toFinset.card,fun p t ht Q h hsep => ?_⟩
  let f (x : ℂ) := (x-p)/(t:ℂ)
  have H (x : ℂ) (hx : x ∈ Q) : ∃ c ∈ T, dist (f x) c < 1/2 := by
    have hf : f x ∈ closedBall 0 R := by
      simp only [mem_closedBall,dist_zero_right, f, norm_div,Complex.norm_of_nonneg ht.le,div_le_iff₀ ht]
      simpa [dist_eq_norm] using h x hx
    simpa only [Set.mem_iUnion,exists_prop,mem_ball] using hs hf
  choose! c hc hdist using H
  refine card_le_card_of_injOn c (fun x hx => hT.mem_toFinset.mpr (hc x hx)) ?_
  intro x hx y hy hxy
  by_contra hn
  have hd : dist (f x) (f y) < 1 := by
    calc _ ≤ dist (f x) (c x)+dist (c x) (f y) := dist_triangle ..
         _ < _ := by rw [dist_comm (c x) (f y),hxy]; linarith [hxy ▸ hdist _ hx,hdist _ hy]
  rw [dist_eq_norm] at hd
  dsimp only [f] at hd
  rw [← sub_div, sub_sub_sub_cancel_right,norm_div, Complex.norm_of_nonneg ht.le,
    div_lt_iff₀ ht] at hd
  have H := hsep x hx y hy hn; rw [dist_eq_norm] at H; linarith

/-- Radius at integer level. -/
def scale (r : ℝ) (j : ℕ) : ℝ := r*2^j

theorem scale_pos {r : ℝ} (hr : 0 < r) (j : ℕ) : 0 < scale r j := by unfold scale; positivity

theorem scale_mono {r : ℝ} (hr : 0 ≤ r) : Monotone (scale r) := by intro a b h; dsimp [scale]; gcongr; norm_num

theorem scale_add (r : ℝ) (j h : ℕ) : scale r (j+h) = scale r j * 2^h := by simp [scale,pow_add,mul_assoc]

/-- Points with a second representative in proximity at their own net level. -/
def crowded (N : ℕ → Finset X) (r B : ℝ) (j : ℕ) : Finset X := by
  classical exact (N j).filter fun p => ∃ q ∈ N j, p ≠ q ∧ dist p q ≤ B*scale r j

@[simp] theorem mem_crowded {N : ℕ → Finset X} {r B : ℝ} {j : ℕ} {p : X} :
    p ∈ crowded N r B j ↔ p ∈ N j ∧ ∃ q ∈ N j, p ≠ q ∧ dist p q ≤ B*scale r j := by
  classical simp [crowded]

/-- Bound the sum of fixed-lag drops of a decreasing sequence. -/
private theorem sum_lag (f : ℕ → ℕ) (h : Antitone f) (m k : ℕ) :
    ∑ j ∈ range m, (f j - f (j+k)) ≤ k * f 0 := by
  have h0 : (∑ j ∈ range m, (f j - f (j+k))) + (∑ j ∈ range m, f (j+k)) = ∑ j ∈ range m, f j := by
    rw [← sum_add_distrib]; exact sum_congr rfl (fun j _ => Nat.sub_add_cancel (h (by omega)))
  have h1 : ∑ j ∈ range m, f j ≤ ∑ j ∈ range (k+m), f j :=
    sum_le_sum_of_subset (range_mono (by omega))
  rw [sum_range_add] at h1
  have h2 : ∑ j ∈ range k, f j ≤ k * f 0 := by
    simpa using sum_le_card_nsmul (range k) f (f 0) (fun j _ => h (Nat.zero_le j))
  simp only [Nat.add_comm k] at h1
  omega

/-- A packing bound in balls at the scale of a separated set. -/
def Packs (X : Type*) [MetricSpace X] (B : ℝ) (M : ℕ) : Prop :=
  ∀ p : X, ∀ t : ℝ, 0 < t → ∀ Q : Finset X, (∀ x ∈ Q, dist x p ≤ B*t) →
      (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → t < dist x y) → Q.card ≤ M

/-- Total number of crowded states across the entire hierarchy. This counts close
representatives using their disappearance after at most `h` further doublings. -/
theorem crowded_total (N : ℕ → Finset X) (hN : Antitone N) {r B : ℝ} (hr : 0 < r)
    (sep : ∀ j p, p ∈ N j → ∀ q ∈ N j, p ≠ q → scale r j < dist p q)
    {h M : ℕ} (hstep : B ≤ 2^h) (hpack : Packs X B M) (hm : 0 ≤ B) (m : ℕ) :
    ∑ j ∈ range m, (crowded N r B j).card ≤ M*h*(N 0).card := by
  classical
  have step (j : ℕ) : (crowded N r B j).card ≤ M*((N j).card - (N (j+h)).card) := by
    let V := N j \ N (j+h)
    let blk (p : X) := fiber (N j) p (B*scale r j)
    have cover : crowded N r B j ⊆ V.biUnion blk := by
      intro p hp
      obtain ⟨hp,q,hq,hne,hd⟩ := mem_crowded.mp hp
      by_cases hp' : p ∈ N (j+h)
      · have hq' : q ∉ N (j+h) := by
          intro ht
          have := sep (j+h) _ hp' _ ht hne
          rw [scale_add] at this
          nlinarith [mul_le_mul_of_nonneg_left hstep (scale_pos hr j).le]
        exact mem_biUnion.mpr ⟨q,mem_sdiff.mpr ⟨hq,hq'⟩,mem_fiber.mpr ⟨hp,by rwa [dist_comm]⟩⟩
      · exact mem_biUnion.mpr ⟨p,mem_sdiff.mpr ⟨hp,hp'⟩,mem_fiber.mpr ⟨hp,by simpa only [dist_self] using mul_nonneg hm (scale_pos hr j).le⟩⟩
    have hB (p : X) : (blk p).card ≤ M := hpack p _ (scale_pos hr j) _
      (fun x hx => by simpa [dist_comm] using (mem_fiber.mp hx).2)
      (fun x hx y hy => sep j x (mem_fiber.mp hx).1 y (mem_fiber.mp hy).1)
    calc (crowded N r B j).card ≤ (V.biUnion blk).card := card_le_card cover
         _ ≤ ∑ p ∈ V, (blk p).card := card_biUnion_le
         _ ≤ ∑ _ ∈ V, M := sum_le_sum fun p _ => hB p
         _ = M*((N j).card - (N (j+h)).card) := by simp [V, card_sdiff_of_subset (hN (show j≤j+h by omega)),Nat.mul_comm]
  calc _ ≤ ∑ j ∈ range m, M * ((N j).card - (N (j+h)).card) := sum_le_sum fun j _ => step j
       _ ≤ M * (h * (N 0).card) := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (sum_lag _ (fun i j hij => card_le_card (hN hij)) _ _)
       _ = _ := by ring

/-- At an isolated state, the whole sample consists of a nearby cluster and points very far
from it: no middle-radius points, even if the child-to-parent transition is degenerate. -/
theorem isolated_gap (S : Finset X) (N : ℕ → Finset X) {r B : ℝ} {j : ℕ} {p : X}
    (cov : ∀ s ∈ S, ∃ q ∈ N j, dist s q ≤ 2*scale r j) (hp : p ∈ N j)
    (hi : p ∉ crowded N r B j) (s : X) (hs : s ∈ S) :
    dist p s ≤ 2*scale r j ∨ (B-2)*scale r j < dist p s := by
  obtain ⟨q,hq,hd⟩ := cov s hs
  by_cases hq' : p=q
  · left; rwa [hq',dist_comm]
  right
  have hh : B*scale r j < dist p q := lt_of_not_ge fun h => hi (mem_crowded.mpr ⟨hp,q,hq,hq',h⟩)
  linarith [dist_triangle p s q]

/-- An integral level to test a dilated annulus spanning a consecutive interval. -/
theorem guard_level {r b L d : ℝ} (hr : 0 < r) (hb : 0 < b) (hL : 1 ≤ L)
    {i j : ℕ} (hij : i ≤ j) (hlo : b*scale r i ≤ L*d) (hhi : d ≤ (3*b*L)*scale r j) :
    ∃ k, i ≤ k ∧ k ≤ j ∧ b*scale r k ≤ L*d ∧ d ≤ (3*b*L)*scale r k := by
  classical
  let G := (Icc i j).filter fun k => b*scale r k ≤ L*d
  have he : G.Nonempty := ⟨i,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hij⟩,hlo⟩⟩
  let k := G.max' he
  have hk : k ∈ G := max'_mem _ _
  obtain ⟨hkij,hklo⟩ := mem_filter.mp hk
  obtain ⟨hik,hkj⟩ := mem_Icc.mp hkij
  refine ⟨k,hik,hkj,hklo,?_⟩
  by_cases h : k=j
  · rwa [h]
  have hk' : k+1 ∉ G := fun h' => (Nat.not_succ_le_self k) (le_max' _ _ h')
  have hh : L*d < b*scale r (k+1) := lt_of_not_ge fun hc => hk' (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hc⟩)
  rw [scale_add, pow_one] at hh
  have hd : 0 ≤ d := nonneg_of_mul_nonneg_right (le_trans (mul_nonneg hb.le (scale_pos hr i).le) hlo) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hL hd,mul_le_mul_of_nonneg_right hL (mul_nonneg hb.le (scale_pos hr k).le)]

/-- If many distinguished witnesses have a band index `j`, a pivot separated at scale `j`,
and at most `D` records per index/pivot, their number is bounded independently of the
range of levels. This is the expanded-annulus overlap estimate after applying the guards. -/
theorem band_count [DecidableEq X] {W : Type*} (U : Finset W) (level : W → ℕ) (p : W → X) (y : X)
    {r δ α β B : ℝ} (hr : 0 < r) (ha : 0 < α) {q M D : ℕ} (hq : β ≤ α * 2^q)
    (hlo : ∀ u ∈ U, α*scale r (level u) ≤ δ) (hhi : ∀ u ∈ U, δ ≤ β*scale r (level u))
    (near : ∀ u ∈ U, dist (p u) y ≤ B*scale r (level u))
    (sep : ∀ u ∈ U, ∀ v ∈ U, level u = level v → p u ≠ p v → scale r (level u) < dist (p u) (p v))
    (hpk : Packs X B M)
    (fiberD : ∀ u ∈ U, (U.filter fun v => level v = level u ∧ p v = p u).card ≤ D) :
    U.card ≤ D*M*(q+1) := by
  classical
  by_cases hU : U.Nonempty
  · obtain ⟨u₀,hu,hmin⟩ := U.exists_min_image level hU
    have hlevels : ∀ u ∈ U, level u ≤ level u₀ + q := by
      intro u hu'
      by_contra! hend
      have h1 := hlo u hu'; have h2 := hhi u₀ hu
      have h3 : scale r (level u₀ + q) < scale r (level u) := by
        dsimp [scale]; gcongr; norm_num
      rw [scale_add] at h3
      nlinarith [mul_lt_mul_of_pos_left h3 ha,mul_le_mul_of_nonneg_right hq (scale_pos hr (level u₀)).le]
    let J := Icc (level u₀) (level u₀+q)
    have hc (j : ℕ) : (U.filter fun u => level u=j).card ≤ D*M := by
      let Uj := U.filter fun u => level u=j
      have hf (u : W) (hu : u ∈ Uj) : u ∈ U ∧ level u=j := mem_filter.mp hu
      have hnum : (Uj.image p).card ≤ M := by
        apply hpk y _ (scale_pos hr j)
        · intro x hx; obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
          simpa [(hf u hu).2] using near u (hf u hu).1
        · intro x hx x' hx' hn; obtain ⟨u,hu,rfl⟩ := mem_image.mp hx; obtain ⟨v,hv,rfl⟩ := mem_image.mp hx'
          simpa [(hf u hu).2] using sep u (hf u hu).1 v (hf v hv).1 ((hf u hu).2.trans (hf v hv).2.symm) hn
      refine (card_le_mul_card_image Uj D ?_).trans (Nat.mul_le_mul_left _ hnum)
      intro x hx; obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      refine (card_le_card ?_).trans (fiberD u (hf u hu).1)
      intro v hv; obtain ⟨hv,hxy⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨(hf v hv).1,(hf v hv).2.trans (hf u hu).2.symm,hxy⟩
    exact (card_le_mul_card_image_of_maps_to (t:=J) (fun u hu => mem_Icc.mpr ⟨hmin u hu,hlevels u hu⟩)
      (D*M) (fun j _ => hc j)).trans_eq (by rw [show J.card = q+1 by simp [J, Nat.add_assoc]])
  · simp [not_nonempty_iff_eq_empty.mp hU]

end Erdos104.CompressedNet
