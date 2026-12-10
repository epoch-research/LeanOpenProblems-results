import Submission.E773.Dirichlet14

/-!
# Extracting common major-arc denominators from a finite dense edge set

No sum estimates or primality assumptions enter here. Partition a dense fiber
into short intervals for a first approximation; use its extreme points and
absence of wrap-around for the sharper estimate. For a mixed product we use
the affine lemma twice, pigeonholing the first denominators. The underlying
results only need upper bounds on the coordinates, not the lower half-box.

* `quadratic_box`: write `W = 64*E`. For `W² ≤ K`, `K² ≤ E*#G`, and
  `W² ε K² ≤ 1`, small `A m² − B n²` and `C m n` modulo one on every
  edge imply `1 ≤ q ≤ W⁹` and all three distances `≤ W¹² ε/K²`.
* `linear_box`: `W ≤ K` and `4 ε K ≤ 1` suffice for the analogous bound
  `q ≤ W²`, with precision `W³ ε/K` for the two coefficients.
* `linear_chart` handles the two linear chart expressions simultaneously.
* `_of_le` needs only the upper side of the box; `quadratic_box_real` and
  `linear_box_real` allow a real reciprocal density, using `128*E`.

The distances are the actual round-based `Erdos773.Dirichlet.distToInt`.
-/

namespace Erdos773.WeylShort3

open Finset Dirichlet
open scoped BigOperators
noncomputable section

private lemma di_sub (x y : ℝ) : distToInt (x-y) ≤ distToInt x + distToInt y := by
  refine (distToInt_le_abs _ (round x - round y)).trans ?_
  rw [Int.cast_sub, show x-y-((round x:ℝ)-round y) = (x-round x)-(y-round y) by ring]
  exact abs_sub _ _

private lemma di_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  simp only [distToInt_eq_norm, AddCircle.coe_neg, norm_neg]

private lemma di_mul (d : ℕ) (x : ℝ) : distToInt ((d:ℝ)*x) ≤ (d:ℝ)*distToInt x := by
  refine (distToInt_le_abs _ ((d:ℤ)*round x)).trans_eq ?_
  rw [Int.cast_mul, Int.cast_natCast, ← mul_sub, abs_mul, Nat.abs_cast, distToInt]

private lemma di_diffs {x y b ε : ℝ} (hx : distToInt (x+b) ≤ ε)
    (hy : distToInt (y+b) ≤ ε) : distToInt (x-y) ≤ 2*ε := by
  have h := di_sub (x+b) (y+b)
  rw [add_sub_add_right_eq_sub] at h
  linarith only [h, hx, hy]

/-- Multiplication by `d` really scales the distance if the residual does not wrap. -/
private lemma di_nowrap {x : ℝ} {d : ℕ} (h : (d:ℝ)*distToInt x ≤ 1/2) :
    distToInt ((d:ℝ)*x) = (d:ℝ)*distToInt x := by
  let u := x - (round x:ℝ)
  have hu : |(d:ℝ)*u| = (d:ℝ)*distToInt x := by rw [abs_mul, Nat.abs_cast]; rfl
  rw [show (d:ℝ)*x = (d:ℝ)*u + (((d:ℤ)*round x : ℤ):ℝ) by dsimp [u]; push_cast; ring,
    distToInt_add_intCast, distToInt_eq_norm ((d:ℝ)*u)]
  exact ((AddCircle.norm_coe_eq_abs_iff (1:ℝ) one_ne_zero).2 (by simpa only [abs_one, hu] using h)).trans hu

/-- Refine a short denominator using a single large integer multiplier. -/
private lemma improve {x z : ℝ} {q d T M : ℕ} (hscale : T ≤ M*d)
    (hun : (d:ℝ)*distToInt ((q:ℝ)*x) ≤ 1/2) (hd : distToInt ((d:ℝ)*x) ≤ z) :
    distToInt ((q:ℝ)*x)*(T:ℝ) ≤ (M:ℝ)*q*z := by
  have hq := di_mul q ((d:ℝ)*x)
  rw [show (q:ℝ)*(d*x) = (d:ℝ)*(q*x) by ring, di_nowrap hun] at hq
  have hT : (T:ℝ) ≤ (M:ℝ)*d := by exact_mod_cast hscale
  calc
    _ ≤ distToInt ((q:ℝ)*x)*((M:ℝ)*d) := mul_le_mul_of_nonneg_left hT (distToInt_nonneg _)
    _ = (M:ℝ)*((d:ℝ)*distToInt ((q:ℝ)*x)) := by ring
    _ ≤ (M:ℝ)*((q:ℝ)*z) := mul_le_mul_of_nonneg_left
      (hq.trans (mul_le_mul_of_nonneg_left hd (by positivity))) (by positivity)
    _ = _ := by ring

/-- Three ordered indices with both gaps measured from the first, in one short block. -/
private lemma close_three {s : Finset ℕ} {D K : ℕ} (hD : 0 < D) (hK : 8*D ≤ K)
    (hden : K ≤ D*s.card) (hbox : ∀ i ∈ s, i ≤ K) :
    ∃ i ∈ s, ∃ u v : ℕ, 0 < u ∧ u < v ∧ v ≤ 8*D ∧ i+u ∈ s ∧ i+v ∈ s := by
  classical
  let H := 8*D
  have hH : 0 < H := by dsimp [H]; positivity
  have hpos : 0 < K := hH.trans_le hK
  have hbin : (range (K/H+1)).card * 2 < s.card := by
    rw [card_range]
    by_contra! hn
    have h₁ := Nat.mul_le_mul_left D hn
    have h₂ := Nat.div_mul_le_self K H
    have h₃ : (K/H+1)*H ≤ 2*K := by nlinarith only [h₂, (show H ≤ K from hK)]
    dsimp [H] at h₃ h₁
    nlinarith only [h₃, h₁, hden, hpos]
  obtain ⟨b, _, hf⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun i : ℕ ↦ i/H) (s := s) (t := range (K/H+1))
    (fun i hi ↦ mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hbox i hi)))) hbin
  let F := s.filter fun i ↦ i / H = b
  change 2 < F.card at hf
  have hF : F.Nonempty := card_pos.mp (by omega)
  let i := F.min' hF
  let k := F.max' hF
  have him : i ∈ F := F.min'_mem hF
  have hkm : k ∈ F := F.max'_mem hF
  have hmid : ¬ F ⊆ {i,k} := fun h ↦ (not_le_of_gt hf) ((card_le_card h).trans card_le_two)
  obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp hmid
  simp only [mem_insert, mem_singleton, not_or] at hj'
  have hij : i ≤ j := F.min'_le j hj
  have hjk : j ≤ k := F.le_max' j hj
  have hlo := Nat.div_mul_le_self i H
  have hhi := Nat.lt_div_mul_add (a := k) hH
  rw [(mem_filter.mp him).2] at hlo
  rw [(mem_filter.mp hkm).2] at hhi
  refine ⟨i, (mem_filter.mp him).1, j-i, k-i, by omega, by omega, ?_, ?_, ?_⟩
  · change k-i ≤ H; omega
  · simpa only [Nat.add_sub_of_le hij] using (mem_filter.mp hj).1
  · simpa only [Nat.add_sub_of_le (hij.trans hjk)] using (mem_filter.mp hkm).1

/-- The extreme indices witness a gap of at least `K/(2D)`. -/
private lemma far_two {s : Finset ℕ} {D K : ℕ} (hD : 0 < D) (hK : 8*D ≤ K)
    (hden : K ≤ D*s.card) :
    ∃ i ∈ s, ∃ j ∈ s, i ≤ j ∧ K ≤ (2*D)*(j-i) := by
  classical
  have htwo : 2 ≤ s.card := by
    by_contra! hh
    have h := Nat.mul_le_mul_left D (show s.card ≤ 1 by omega)
    simp only [mul_one] at h
    omega
  have hs : s.Nonempty := card_pos.mp (by omega)
  let i := s.min' hs
  let j := s.max' hs
  have hij : i ≤ j := min'_le _ _ (max'_mem _ _)
  have hspan : s.card ≤ (Icc i j).card := card_le_card fun x hx ↦
    mem_Icc.mpr ⟨s.min'_le x hx, s.le_max' x hx⟩
  rw [Nat.card_Icc] at hspan
  have hd : s.card ≤ 2*(j-i) := by omega
  refine ⟨i, min'_mem _ _, j, max'_mem _ _, hij, hden.trans ?_⟩
  simpa only [← mul_assoc, mul_comm D 2] using Nat.mul_le_mul_left D hd

/-- Affine returns on a dense subset of `[0,K]`. Here and below, giving the
precision in multiplied form makes repeated extractions division-free. -/
theorem linear_fiber {s : Finset ℕ} {D K : ℕ} {A b ε : ℝ} (hD : 0 < D)
    (hK : 8*D ≤ K) (hden : K ≤ D*s.card) (hbox : ∀ i ∈ s, i ≤ K)
    (hε : 0 ≤ ε) (hsmall : 4*ε*(K:ℝ) ≤ 1)
    (hhit : ∀ i ∈ s, distToInt (A*(i:ℝ)+b) ≤ ε) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 8*D ∧ distToInt ((q:ℝ)*A)*K ≤ (8*(D:ℝ))^2*ε := by
  have diff (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≤ j) :
      distToInt (((j-i:ℕ):ℝ)*A) ≤ 2*ε := by
    rw [Nat.cast_sub hij, show ((j:ℝ)-i)*A = A*j-A*i by ring]
    exact di_diffs (hhit j hj) (hhit i hi)
  obtain ⟨a, ha, u, v, hu, huv, hv, hau, _⟩ := close_three hD hK hden hbox
  have huD : u ≤ 8*D := huv.le.trans hv
  have hshort : distToInt ((u:ℝ)*A) ≤ 2*ε := by
    simpa using diff a (a+u) ha hau (by omega)
  obtain ⟨i, hi, j, hj, hij, hgap⟩ := far_two hD hK hden
  have hdK : ((j-i:ℕ):ℝ) ≤ K := by exact_mod_cast (Nat.sub_le j i).trans (hbox j hj)
  have hun : ((j-i:ℕ):ℝ)*distToInt ((u:ℝ)*A) ≤ 1/2 := by
    have hh := mul_le_mul hdK hshort (distToInt_nonneg _) (Nat.cast_nonneg K)
    nlinarith only [hh, hsmall]
  have himp := improve hgap hun (diff i j hi hj hij)
  push_cast at himp
  refine ⟨u, hu, huD, himp.trans ?_⟩
  have huD' : (u:ℝ) ≤ 8*D := by exact_mod_cast huD
  calc
    _ = (4*(D:ℝ))*u*ε := by ring
    _ ≤ (8*(D:ℝ))*(8*D)*ε := by gcongr; linarith
    _ = _ := by ring

private lemma sq_gap {i j : ℕ} (hij : i ≤ j) : (j-i)^2 ≤ j^2-i^2 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hij
  simp only [Nat.add_sub_cancel_left]
  have h : i^2 + r^2 ≤ (i+r)^2 := by nlinarith only [Nat.zero_le (i*r)]
  omega

/-- Pure-square returns with an arbitrary constant offset on a dense fiber.
The denominator is the product of the three differences in a short triple. -/
theorem quadratic_fiber {s : Finset ℕ} {D K : ℕ} {A b ε : ℝ} (hD : 0 < D)
    (hK : 8*D ≤ K) (hden : K ≤ D*s.card) (hbox : ∀ i ∈ s, i ≤ K)
    (hε : 0 ≤ ε) (hsmall : 64*(D:ℝ)*ε*(K:ℝ)^2 ≤ 1)
    (hhit : ∀ i ∈ s, distToInt (A*(i:ℝ)^2+b) ≤ ε) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ (8*D)^3 ∧ distToInt ((q:ℝ)*A)*(K:ℝ)^2 ≤ (8*(D:ℝ))^5*ε := by
  obtain ⟨a, ha, u, v, hu, huv, hv, hau, hav⟩ := close_three hD hK hden hbox
  let q := u*v*(v-u)
  have hq : 0 < q := Nat.mul_pos (Nat.mul_pos hu (hu.trans huv)) (Nat.sub_pos_of_lt huv)
  have hqD : q ≤ (8*D)^3 := by
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (huv.le.trans hv) hv) ((Nat.sub_le _ _).trans hv)
  let diff (t : ℕ) := A*((a+t:ℕ):ℝ)^2 - A*(a:ℝ)^2
  have hit (t : ℕ) (ht : a+t ∈ s) : distToInt (diff t) ≤ 2*ε :=
    di_diffs (hhit (a+t) ht) (hhit a ha)
  have heq : (q:ℝ)*A = (u:ℝ)*diff v - (v:ℝ)*diff u := by
    simp only [q, diff, Nat.cast_mul, Nat.cast_sub huv.le, Nat.cast_add]
    ring
  have hvD : (v:ℝ) ≤ 8*D := by exact_mod_cast hv
  have huD : (u:ℝ) ≤ 8*D := by exact_mod_cast huv.le.trans hv
  have short : distToInt ((q:ℝ)*A) ≤ 4*(8*(D:ℝ))*ε := by
    rw [heq]
    calc
      _ ≤ distToInt ((u:ℝ)*diff v) + distToInt ((v:ℝ)*diff u) := di_sub _ _
      _ ≤ (u:ℝ)*(2*ε) + (v:ℝ)*(2*ε) := add_le_add
        ((di_mul _ _).trans (mul_le_mul_of_nonneg_left (hit v hav) (by positivity)))
        ((di_mul _ _).trans (mul_le_mul_of_nonneg_left (hit u hau) (by positivity)))
      _ ≤ (8*(D:ℝ))*(2*ε) + (8*(D:ℝ))*(2*ε) := by gcongr
      _ = _ := by ring
  obtain ⟨i, hi, j, hj, hij, hgap⟩ := far_two hD hK hden
  let d := j^2-i^2
  have hscale : K^2 ≤ (2*D)^2*d := calc
    _ ≤ ((2*D)*(j-i))^2 := by gcongr
    _ = (2*D)^2*(j-i)^2 := mul_pow ..
    _ ≤ _ := Nat.mul_le_mul_left _ (sq_gap hij)
  have hdK : (d:ℝ) ≤ (K:ℝ)^2 := by
    exact_mod_cast (Nat.sub_le (j^2) (i^2)).trans (Nat.pow_le_pow_left (hbox j hj) 2)
  have hun : (d:ℝ)*distToInt ((q:ℝ)*A) ≤ 1/2 := by
    have hh := mul_le_mul hdK short (distToInt_nonneg _) (sq_nonneg (K:ℝ))
    nlinarith only [hh, hsmall]
  have hfar : distToInt ((d:ℝ)*A) ≤ 2*ε := by
    have hij2 : i^2 ≤ j^2 := by gcongr
    rw [show (d:ℝ)*A = A*(j:ℝ)^2 - A*(i:ℝ)^2 by
      simp only [d, Nat.cast_sub hij2, Nat.cast_pow]; ring]
    exact di_diffs (hhit j hj) (hhit i hi)
  have himp := improve hscale hun hfar
  push_cast at himp
  refine ⟨q, hq, hqD, himp.trans ?_⟩
  have hqD' : (q:ℝ) ≤ (8*(D:ℝ))^3 := by exact_mod_cast hqD
  calc
    _ = ((2*(D:ℝ))^2*2)*q*ε := by ring
    _ ≤ (8*(D:ℝ))^2*(8*D)^3*ε := by gcongr; nlinarith only [sq_nonneg (D:ℝ)]
    _ = _ := by ring

/-- Many rich horizontal fibers, with the density losses split evenly between
indices and fibers. The range has `K+1` rather than `K` elements. -/
private lemma rich_rows {G : Finset (ℕ × ℕ)} {E K : ℕ} (hK : 0 < K)
    (hden : K^2 ≤ E*G.card) (hbox : ∀ p ∈ G, p.1 ≤ K ∧ p.2 ≤ K) :
    ∃ R : Finset ℕ, K ≤ (4*E)*R.card ∧ ∀ n ∈ R, n ≤ K ∧
      ∃ s : Finset ℕ, K ≤ (4*E)*s.card ∧ ∀ m ∈ s, (m,n) ∈ G := by
  classical
  let T := range (K+1)
  let S (n : ℕ) := (G.filter (fun p ↦ p.2 = n)).image Prod.fst
  have hm {m n : ℕ} : m ∈ S n ↔ (m,n) ∈ G := by
    simp only [S, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨x,y⟩, ⟨h,rfl⟩,rfl⟩; exact h
    · intro h; exact ⟨(m,n), ⟨h,rfl⟩,rfl⟩
  have hc (n : ℕ) : (S n).card = (G.filter fun p ↦ p.2 = n).card := by
    apply card_image_of_injOn
    intro p hp p' hp' h
    exact Prod.ext h ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm)
  have hs : G.card = ∑ n ∈ T, (S n).card := by
    simp_rw [hc]
    exact card_eq_sum_card_fiberwise (f := Prod.snd) fun p hp ↦
      mem_range.mpr (Nat.lt_succ_of_le (hbox p hp).2)
  have hbound (n : ℕ) : (S n).card ≤ K+1 := calc
    _ ≤ (range (K+1)).card := card_le_card (fun m hm' ↦
      mem_range.mpr (Nat.lt_succ_of_le (hbox (m,n) (hm.mp hm')).1))
    _ = _ := card_range _
  let P (n : ℕ) := K ≤ (4*E)*(S n).card
  let R := T.filter P
  have hu (n : ℕ) : (4*E)*(S n).card ≤ K + (if P n then (4*E)*(K+1) else 0) := by
    by_cases h : P n
    · rw [if_pos h]; exact (Nat.mul_le_mul_left _ (hbound n)).trans (Nat.le_add_left ..)
    · simpa only [if_neg h, add_zero] using (le_of_lt (lt_of_not_ge h))
  have hsum : (4*E)*G.card ≤ (K+1)*K + R.card*((4*E)*(K+1)) := by
    rw [hs, Finset.mul_sum]
    refine (sum_le_sum (fun n _ ↦ hu n)).trans_eq ?_
    rw [sum_add_distrib, ← sum_filter P]
    simp [T,R]
  have he : K+1 ≤ 2*K := by omega
  have hup : (K+1)*K + R.card*((4*E)*(K+1)) ≤ (2*K)*K + R.card*((4*E)*(2*K)) := by gcongr
  have hmul : K*K ≤ ((4*E)*R.card)*K := by
    nlinarith only [Nat.mul_le_mul_left 4 hden, hsum.trans hup]
  refine ⟨R, Nat.le_of_mul_le_mul_right hmul hK, ?_⟩
  intro n hn
  obtain ⟨hnT, hnP⟩ := mem_filter.mp hn
  exact ⟨Nat.le_of_lt_succ (mem_range.mp hnT), S n, hnP, fun m hm' ↦ hm.mp hm'⟩

/-- Pigeonhole a bounded choice of denominator without assuming that its fibers
are equal in size. -/
private lemma color_fiber {R : Finset ℕ} {Q : ℕ} {P : ℕ → ℕ → Prop} (hQ : 0 < Q)
    (h : ∀ n ∈ R, ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ P q n) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ ∃ S ⊆ R, R.card ≤ Q*S.card ∧ ∀ n ∈ S, P q n := by
  classical
  have hx (n : ℕ) : ∃ q : ℕ, n ∈ R → 1 ≤ q ∧ q ≤ Q ∧ P q n := by
    by_cases hn : n ∈ R
    · obtain ⟨q, hq⟩ := h n hn; exact ⟨q, fun _ ↦ hq⟩
    · exact ⟨1, fun hh ↦ False.elim (hn hh)⟩
  choose f hf using hx
  let T := Icc 1 Q
  let S (q : ℕ) := R.filter fun n ↦ f n = q
  obtain ⟨q,hq,hmax⟩ := T.exists_max_image (fun q ↦ (S q).card) ⟨1,mem_Icc.mpr ⟨le_rfl,hQ⟩⟩
  have hmap : (R:Set ℕ).MapsTo f T := fun n hn ↦ mem_Icc.mpr ⟨(hf n hn).1,(hf n hn).2.1⟩
  have hcard : R.card ≤ Q*(S q).card := calc
    _ = ∑ t ∈ T, (S t).card := card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _t ∈ T, (S q).card := sum_le_sum fun t ht ↦ hmax t ht
    _ = _ := by simp [T, Nat.card_Icc]
  refine ⟨q, (mem_Icc.mp hq).1, (mem_Icc.mp hq).2, S q, filter_subset _ _, hcard, ?_⟩
  intro n hn
  obtain ⟨hn', e⟩ := mem_filter.mp hn
  exact e ▸ (hf n hn').2.2

private def flip (G : Finset (ℕ × ℕ)) := G.map (Equiv.prodComm ℕ ℕ).toEmbedding

private lemma mem_flip {p : ℕ × ℕ} {G : Finset (ℕ × ℕ)} : p ∈ flip G ↔ p.swap ∈ G := by
  simp [flip, mem_map_equiv]

private lemma some_row {G : Finset (ℕ × ℕ)} {E K : ℕ} (hK : 0 < K)
    (hden : K^2 ≤ E*G.card) (hbox : ∀ p ∈ G, p.1 ≤ K ∧ p.2 ≤ K) :
    ∃ n : ℕ, ∃ s : Finset ℕ, K ≤ (4*E)*s.card ∧ (∀ i ∈ s, i ≤ K) ∧
      ∀ i ∈ s, (i,n) ∈ G := by
  obtain ⟨R,hR,hr⟩ := rich_rows hK hden hbox
  rcases R.eq_empty_or_nonempty with h | ⟨n, hn⟩
  · simp [h] at hR; omega
  · obtain ⟨_,s,hs,he⟩ := hr n hn
    exact ⟨n,s,hs,fun i hi ↦ (hbox _ (he i hi)).1,he⟩

/-- An affine fiber criterion applies both across a row and down a column,
with the same hypotheses on the one-dimensional set and arbitrary offset. -/
private lemma axis_pair {G : Finset (ℕ × ℕ)} {E K : ℕ} {A B ε : ℝ} {v : ℕ → ℝ}
    {P : ℝ → Prop} (hK : 0 < K) (hden : K^2 ≤ E*G.card)
    (hbox : ∀ p ∈ G, p.1 ≤ K ∧ p.2 ≤ K)
    (hhit : ∀ p ∈ G, distToInt (A*v p.1 - B*v p.2) ≤ ε)
    (hf : ∀ {s : Finset ℕ} {a b : ℝ}, K ≤ (4*E)*s.card → (∀ i ∈ s, i ≤ K) →
      (∀ i ∈ s, distToInt (a*v i+b) ≤ ε) → P a) : P A ∧ P B := by
  obtain ⟨n,s,hs,hsub,hsg⟩ := some_row hK hden hbox
  have hden' : K^2 ≤ E*(flip G).card := by simpa [flip] using hden
  have hb' : ∀ p ∈ flip G, p.1 ≤ K ∧ p.2 ≤ K := fun p hp ↦
    ⟨(hbox _ (mem_flip.mp hp)).2,(hbox _ (mem_flip.mp hp)).1⟩
  obtain ⟨m,t,ht,htb,hte⟩ := some_row hK hden' hb'
  constructor
  · exact hf (b := -(B*v n)) hs hsub (fun i hi ↦ by
      simpa only [← sub_eq_add_neg] using hhit (i,n) (hsg _ hi))
  · apply hf (b := -(A*v m)) ht htb
    intro j hj
    rw [show B*v j + -(A*v m) = -(A*v m - B*v j) by ring, di_neg]
    exact hhit (m,j) (mem_flip.mp (hte j hj))

private lemma scale_precision {q d W s t : ℕ} {a T ε : ℝ} (hT : 0 < T) (hε : 0 ≤ ε)
    (hd : d ≤ W^s) (hq : distToInt ((q:ℝ)*a)*T ≤ (W:ℝ)^t*ε) :
    distToInt (((d*q:ℕ):ℝ)*a) ≤ (W:ℝ)^(s+t)*ε/T := by
  apply (le_div_iff₀ hT).2
  rw [Nat.cast_mul, mul_assoc]
  calc
    _ ≤ ((d:ℝ)*distToInt ((q:ℝ)*a))*T := mul_le_mul_of_nonneg_right (di_mul _ _) hT.le
    _ ≤ (d:ℝ)*((W:ℝ)^t*ε) := by rw [mul_assoc]; gcongr
    _ ≤ (W:ℝ)^s*((W:ℝ)^t*ε) := by gcongr; exact_mod_cast hd
    _ = _ := by rw [pow_add]; ring

/-- Mixed coefficient alone. Two applications of the affine criterion actually
only require `4 ε K ≤ 1`, not smallness at the quadratic scale. -/
theorem bilinear_box_of_le {G : Finset (ℕ × ℕ)} {E K : ℕ} {C ε : ℝ}
    (hE : 1 ≤ E) (hK : (64*E)^2 ≤ K) (hden : K^2 ≤ E*G.card)
    (hbox : ∀ p ∈ G, p.1 ≤ K ∧ p.2 ≤ K) (hε : 0 ≤ ε) (hsmall : 4*ε*(K:ℝ) ≤ 1)
    (hhit : ∀ p ∈ G, distToInt (C*(p.1:ℝ)*(p.2:ℝ)) ≤ ε) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ (64*E)^3 ∧
      distToInt ((q:ℝ)*C)*(K:ℝ)^2 ≤ (64*(E:ℝ))^6*ε := by
  let D := 4*E
  let Q := 8*D
  let F := D*Q
  have hD : 0 < D := by dsimp [D]; omega
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hF : 0 < F := Nat.mul_pos hD hQ
  have hQW : Q ≤ 64*E := by dsimp [Q,D]; omega
  have hF8 : 8*F ≤ (64*E)^2 := by dsimp [F,Q,D]; ring_nf; omega
  have hQK : Q ≤ K := (show Q ≤ 8*F by dsimp [F]; nlinarith only [Nat.mul_le_mul_right Q hD]).trans
    (hF8.trans hK)
  have hKp : 0 < K := hQ.trans_le hQK
  have hKr : (0:ℝ) < K := by exact_mod_cast hKp
  obtain ⟨R, hR, hrows⟩ := rich_rows hKp hden hbox
  let z := (Q:ℝ)^2*ε / K
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hzK : z*K = (Q:ℝ)^2*ε := div_mul_cancel₀ _ hKr.ne'
  have hret : ∀ n ∈ R, ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ distToInt (((q:ℝ)*C)*n) ≤ z := by
    intro n hn
    obtain ⟨_,s,hs,hsg⟩ := hrows n hn
    have hh (m : ℕ) (hm : m ∈ s) : distToInt ((C*(n:ℝ))*(m:ℝ)+0) ≤ ε := by
      rw [add_zero, mul_right_comm]; exact hhit (m,n) (hsg m hm)
    obtain ⟨q,hq,hqu,hp⟩ := linear_fiber hD hQK hs
      (fun m hm ↦ (hbox _ (hsg m hm)).1) hε hsmall hh
    refine ⟨q,hq,hqu,(le_div_iff₀ hKr).2 ?_⟩
    simpa only [Q, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hp
  obtain ⟨q,hq,hqu,S,hSR,hcard,hSn⟩ := color_fiber hQ hret
  have hden2 : K ≤ F*S.card := calc
    _ ≤ D*R.card := hR
    _ ≤ D*(Q*S.card) := Nat.mul_le_mul_left _ hcard
    _ = _ := by dsimp [F]; ring
  have hsmall2 : 4*z*(K:ℝ) ≤ 1 := by
    rw [mul_assoc, hzK]
    have heq : 4*(Q:ℝ)^2 = (64*(E:ℝ))^2 := by dsimp [Q,D]; push_cast; ring
    have hKR : (64*(E:ℝ))^2 ≤ K := by exact_mod_cast hK
    calc
      _ = (64*(E:ℝ))^2*ε := by rw [← heq]; ring
      _ ≤ (K:ℝ)*ε := mul_le_mul_of_nonneg_right hKR hε
      _ ≤ 1 := by nlinarith only [hsmall, mul_nonneg hε hKr.le]
  have hh2 (n : ℕ) (hn : n ∈ S) : distToInt (((q:ℝ)*C)*(n:ℝ)+0) ≤ z := by simpa using hSn n hn
  obtain ⟨r,hr,hru,hp⟩ := linear_fiber hF (hF8.trans hK) hden2
    (fun n hn ↦ (hrows n (hSR hn)).1) hz hsmall2 hh2
  have hp' := mul_le_mul_of_nonneg_right hp hKr.le
  rw [mul_assoc ((8*(F:ℝ))^2), hzK] at hp'
  have hFW : 8*(F:ℝ) ≤ (64*(E:ℝ))^2 := by exact_mod_cast hF8
  have hQW' : (Q:ℝ) ≤ 64*(E:ℝ) := by exact_mod_cast hQW
  refine ⟨r*q, Nat.mul_pos hr hq, ?_, ?_⟩
  · calc
      _ ≤ (64*E)^2*(64*E) := Nat.mul_le_mul (hru.trans hF8) (hqu.trans hQW)
      _ = _ := by ring
  · calc
      _ = (distToInt ((r:ℝ)*((q:ℝ)*C))*K)*K := by rw [Nat.cast_mul, mul_assoc (r:ℝ), sq, mul_assoc]
      _ ≤ (8*(F:ℝ))^2*((Q:ℝ)^2*ε) := hp'
      _ ≤ ((64*(E:ℝ))^2)^2 * ((64*(E:ℝ))^2*ε) := by gcongr
      _ = _ := by ring

/-- Dense edges carrying an affine relation have a short common denominator for
both coefficients. Only the upper side of the box is needed. -/
theorem linear_box_of_le {G : Finset (ℕ × ℕ)} {E K : ℕ} {A B ε : ℝ}
    (hE : 1 ≤ E) (hK : 64*E ≤ K) (hden : K^2 ≤ E*G.card)
    (hbox : ∀ p ∈ G, p.1 ≤ K ∧ p.2 ≤ K) (hε : 0 ≤ ε) (hsmall : 4*ε*(K:ℝ) ≤ 1)
    (hhit : ∀ p ∈ G, distToInt (A*(p.1:ℝ)-B*(p.2:ℝ)) ≤ ε) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ (64*E)^2 ∧
      distToInt ((q:ℝ)*A) ≤ (64*(E:ℝ))^3*ε/K ∧ distToInt ((q:ℝ)*B) ≤ (64*(E:ℝ))^3*ε/K := by
  let W := 64*E
  have hW : (W:ℝ) = 64*(E:ℝ) := by simp [W]
  have hu : 8*(4*E) ≤ W := by dsimp [W]; omega
  have hD : 0 < 4*E := by omega
  have hKp : 0 < K := by omega
  have hKr : (0:ℝ) < K := by exact_mod_cast hKp
  let P (a : ℝ) := ∃ q : ℕ, 1 ≤ q ∧ q ≤ W ∧ distToInt ((q:ℝ)*a)*K ≤ (W:ℝ)^2*ε
  obtain ⟨ha,hb⟩ := axis_pair (v := fun i ↦ (i:ℝ)) (P := P) hKp hden hbox hhit
    (fun {s} {a b} hs hsb hh ↦ by
      obtain ⟨q,hq,hqu,hp⟩ := linear_fiber hD (hu.trans hK) hs hsb hε hsmall hh
      refine ⟨q,hq,hqu.trans hu,hp.trans ?_⟩
      gcongr; exact_mod_cast hu)
  obtain ⟨q,hq,hqu,hqa⟩ := ha
  obtain ⟨r,hr,hru,hrb⟩ := hb
  rw [← hW]
  refine ⟨r*q,Nat.mul_pos hr hq,?_,?_,?_⟩
  · simpa only [sq] using Nat.mul_le_mul hru hqu
  · exact scale_precision (s := 1) (t := 2) hKr hε (by simpa using hru) hqa
  · rw [Nat.mul_comm r q]
    exact scale_precision (s := 1) (t := 2) hKr hε (by simpa using hqu) hrb

/-- Half-box formulation for `A m − B n`. -/
theorem linear_box {G : Finset (ℕ × ℕ)} {E K : ℕ} {A B ε : ℝ}
    (hE : 1 ≤ E) (hK : 64*E ≤ K) (hden : K^2 ≤ E*G.card)
    (hbox : ∀ p ∈ G, K ≤ 2*p.1 ∧ p.1 ≤ K ∧ K ≤ 2*p.2 ∧ p.2 ≤ K)
    (hε : 0 ≤ ε) (hsmall : 4*ε*(K:ℝ) ≤ 1)
    (hhit : ∀ p ∈ G, distToInt (A*(p.1:ℝ)-B*(p.2:ℝ)) ≤ ε) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ (64*E)^2 ∧
      distToInt ((q:ℝ)*A) ≤ (64*(E:ℝ))^3*ε/K ∧ distToInt ((q:ℝ)*B) ≤ (64*(E:ℝ))^3*ε/K :=
  linear_box_of_le hE hK hden (fun p hp ↦ ⟨(hbox p hp).2.1,(hbox p hp).2.2.2⟩) hε hsmall hhit

/-- The two linear chart expressions, with opposite coordinate order, give one
common denominator for `p, p', h, h'`. -/
theorem linear_chart {G : Finset (ℕ × ℕ)} {E K : ℕ} {p p' h h' ε : ℝ}
    (hE : 1 ≤ E) (hK : 64*E ≤ K) (hden : K^2 ≤ E*G.card)
    (hbox : ∀ w ∈ G, w.1 ≤ K ∧ w.2 ≤ K) (hε : 0 ≤ ε) (hsmall : 4*ε*(K:ℝ) ≤ 1)
    (hhit : ∀ w ∈ G, distToInt (p*(w.1:ℝ)-p'*(w.2:ℝ)) ≤ ε ∧
      distToInt (h*(w.2:ℝ)-h'*(w.1:ℝ)) ≤ ε) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ (64*E)^4 ∧
      distToInt ((q:ℝ)*p) ≤ (64*(E:ℝ))^5*ε/K ∧ distToInt ((q:ℝ)*p') ≤ (64*(E:ℝ))^5*ε/K ∧
      distToInt ((q:ℝ)*h) ≤ (64*(E:ℝ))^5*ε/K ∧ distToInt ((q:ℝ)*h') ≤ (64*(E:ℝ))^5*ε/K := by
  let W := 64*E
  have hW : (W:ℝ) = 64*(E:ℝ) := by simp [W]
  have hKn : 0 < K := by omega
  have hKr : (0:ℝ) < K := by exact_mod_cast hKn
  obtain ⟨a,ha,hau,hap,hap'⟩ := linear_box_of_le hE hK hden hbox hε hsmall (fun w hw ↦ (hhit w hw).1)
  have hh (w : ℕ × ℕ) (hw : w ∈ G) : distToInt (h'*(w.1:ℝ)-h*(w.2:ℝ)) ≤ ε := by
    rw [← neg_sub (h*(w.2:ℝ)) (h'*(w.1:ℝ)), di_neg]; exact (hhit w hw).2
  obtain ⟨b,hb,hbu,hbh',hbh⟩ := linear_box_of_le hE hK hden hbox hε hsmall hh
  have mult {q d : ℕ} {x : ℝ} (hd : d ≤ W^2) (hx : distToInt ((q:ℝ)*x) ≤ (W:ℝ)^3*ε/K) :
      distToInt (((d*q:ℕ):ℝ)*x) ≤ (W:ℝ)^5*ε/K :=
    scale_precision (s := 2) (t := 3) hKr hε hd ((le_div_iff₀ hKr).mp hx)
  rw [← hW] at hap hap' hbh' hbh ⊢
  refine ⟨a*b,Nat.mul_pos ha hb,?_,?_,?_,mult hau hbh,mult hau hbh'⟩
  · calc
      _ ≤ W^2*W^2 := Nat.mul_le_mul hau hbu
      _ = _ := by ring
  · rw [Nat.mul_comm a b]; exact mult hbu hap
  · rw [Nat.mul_comm a b]; exact mult hbu hap'

/-- Quadratic short-slope extraction. Both phase bounds on the dense edge set
lead to a **single** positive natural denominator for all three coefficients.
The input may be anywhere in `[0,K] × [0,K]`. -/
theorem quadratic_box_of_le {G : Finset (ℕ × ℕ)} {E K : ℕ} {A B C ε : ℝ}
    (hE : 1 ≤ E) (hK : (64*E)^2 ≤ K) (hden : K^2 ≤ E*G.card)
    (hbox : ∀ p ∈ G, p.1 ≤ K ∧ p.2 ≤ K) (hε : 0 ≤ ε)
    (hsmall : (64*(E:ℝ))^2*ε*(K:ℝ)^2 ≤ 1)
    (hhit : ∀ p ∈ G, distToInt (A*(p.1:ℝ)^2-B*(p.2:ℝ)^2) ≤ ε ∧
      distToInt (C*(p.1:ℝ)*(p.2:ℝ)) ≤ ε) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ (64*E)^9 ∧
      distToInt ((q:ℝ)*A) ≤ (64*(E:ℝ))^12*ε/(K:ℝ)^2 ∧
      distToInt ((q:ℝ)*B) ≤ (64*(E:ℝ))^12*ε/(K:ℝ)^2 ∧
      distToInt ((q:ℝ)*C) ≤ (64*(E:ℝ))^12*ε/(K:ℝ)^2 := by
  let W := 64*E
  have hW : (W:ℝ) = 64*(E:ℝ) := by simp [W]
  rw [← hW] at hsmall ⊢
  have hWsq : W ≤ W^2 := Nat.le_self_pow (by decide) W
  have hW1 : 1 ≤ W := by dsimp [W]; omega
  have hW1r : (1:ℝ) ≤ W := by exact_mod_cast hW1
  have hu : 8*(4*E) ≤ W := by dsimp [W]; omega
  have hfit : 8*(4*E) ≤ K := hu.trans (hWsq.trans hK)
  have hD : 0 < 4*E := by omega
  have hKp : 0 < K := by omega
  have hKr : (0:ℝ) < K := by exact_mod_cast hKp
  have hcD : 64*(4*E) ≤ W^2 := by
    have h4 : 4 ≤ W := by dsimp [W]; omega
    calc
      _ = W*4 := by dsimp [W]; ring
      _ ≤ W*W := Nat.mul_le_mul_left _ h4
      _ = _ := by ring
  have hsmallQ : 64*((4*E:ℕ):ℝ)*ε*(K:ℝ)^2 ≤ 1 := by
    apply le_trans _ hsmall; gcongr; exact_mod_cast hcD
  have hsmallL : 4*ε*(K:ℝ) ≤ 1 := by
    apply le_trans _ hsmall; gcongr
    · exact_mod_cast (show 4 ≤ W^2 by omega)
    · exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) K
  let P (a : ℝ) := ∃ q : ℕ, 1 ≤ q ∧ q ≤ W^3 ∧ distToInt ((q:ℝ)*a)*(K:ℝ)^2 ≤ (W:ℝ)^6*ε
  obtain ⟨ha,hb⟩ := axis_pair (v := fun i ↦ (i:ℝ)^2) (P := P) hKp hden hbox
    (fun p hp ↦ (hhit p hp).1) (fun {s} {a b} hs hsb hh ↦ by
      obtain ⟨q,hq,hqu,hp⟩ := quadratic_fiber hD hfit hs hsb hε hsmallQ hh
      refine ⟨q,hq,hqu.trans (by gcongr),hp.trans ?_⟩
      apply mul_le_mul_of_nonneg_right _ hε
      calc
        _ ≤ (W:ℝ)^5 := by gcongr; exact_mod_cast hu
        _ ≤ _ := pow_le_pow_right₀ hW1r (by decide))
  have hc : P C := by
    simpa only [P,hW] using bilinear_box_of_le hE hK hden hbox hε hsmallL (fun p hp ↦ (hhit p hp).2)
  obtain ⟨a,ha,hau,hpa⟩ := ha
  obtain ⟨b,hb,hbu,hpb⟩ := hb
  obtain ⟨c,hc,hcu,hpc⟩ := hc
  have prod2 {x y : ℕ} (hx : x ≤ W^3) (hy : y ≤ W^3) : x*y ≤ W^6 := calc
    _ ≤ W^3*W^3 := Nat.mul_le_mul hx hy
    _ = _ := by ring
  have hT : 0 < (K:ℝ)^2 := by positivity
  refine ⟨a*b*c,Nat.mul_pos (Nat.mul_pos ha hb) hc,?_,?_,?_,?_⟩
  · calc
      _ ≤ W^6*W^3 := Nat.mul_le_mul (prod2 hau hbu) hcu
      _ = _ := by ring
  · rw [show a*b*c = (b*c)*a by ring]
    exact scale_precision (s := 6) (t := 6) hT hε (prod2 hbu hcu) hpa
  · rw [show a*b*c = (a*c)*b by ring]
    exact scale_precision (s := 6) (t := 6) hT hε (prod2 hau hcu) hpb
  · exact scale_precision (s := 6) (t := 6) hT hε (prod2 hau hbu) hpc

/-- Half-box version, in the direct hypothesis format of the chart argument. -/
theorem quadratic_box {G : Finset (ℕ × ℕ)} {E K : ℕ} {A B C ε : ℝ}
    (hE : 1 ≤ E) (hK : (64*E)^2 ≤ K) (hden : K^2 ≤ E*G.card)
    (hbox : ∀ p ∈ G, K ≤ 2*p.1 ∧ p.1 ≤ K ∧ K ≤ 2*p.2 ∧ p.2 ≤ K)
    (hε : 0 ≤ ε) (hsmall : (64*(E:ℝ))^2*ε*(K:ℝ)^2 ≤ 1)
    (hhit : ∀ p ∈ G, distToInt (A*(p.1:ℝ)^2-B*(p.2:ℝ)^2) ≤ ε ∧
      distToInt (C*(p.1:ℝ)*(p.2:ℝ)) ≤ ε) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ (64*E)^9 ∧
      distToInt ((q:ℝ)*A) ≤ (64*(E:ℝ))^12*ε/(K:ℝ)^2 ∧
      distToInt ((q:ℝ)*B) ≤ (64*(E:ℝ))^12*ε/(K:ℝ)^2 ∧
      distToInt ((q:ℝ)*C) ≤ (64*(E:ℝ))^12*ε/(K:ℝ)^2 :=
  quadratic_box_of_le hE hK hden (fun p hp ↦ ⟨(hbox p hp).2.1,(hbox p hp).2.2.2⟩) hε hsmall hhit

/-- Round a real reciprocal density upward, losing at most a factor two. -/
private lemma ceil_density {E : ℝ} {K M : ℕ} (hE : 1 ≤ E) (hd : (K:ℝ)^2/E ≤ M) :
    ∃ D : ℕ, 1 ≤ D ∧ 64*(D:ℝ) ≤ 128*E ∧ K^2 ≤ D*M := by
  have he : 0 < E := by linarith
  let D := ⌈E⌉₊
  have hlow : E ≤ (D:ℝ) := Nat.le_ceil _
  have hup : (D:ℝ) < E+1 := Nat.ceil_lt_add_one he.le
  refine ⟨D,Nat.ceil_pos.mpr he,by linarith,?_⟩
  have hmul : (K:ℝ)^2 ≤ (D:ℝ)*M := calc
    _ ≤ (M:ℝ)*E := (div_le_iff₀ he).mp hd
    _ = E*M := mul_comm ..
    _ ≤ _ := mul_le_mul_of_nonneg_right hlow (by positivity)
  exact_mod_cast hmul

/-- Version with real reciprocal density and the direct cardinality hypothesis
`K²/E ≤ #G`. The coefficient `128` absorbs the ceiling. -/
theorem quadratic_box_real {G : Finset (ℕ × ℕ)} {K : ℕ} {E A B C ε : ℝ}
    (hE : 1 ≤ E) (hK : (128*E)^2 ≤ (K:ℝ)) (hden : (K:ℝ)^2/E ≤ G.card)
    (hbox : ∀ p ∈ G, p.1 ≤ K ∧ p.2 ≤ K) (hε : 0 ≤ ε)
    (hsmall : (128*E)^2*ε*(K:ℝ)^2 ≤ 1)
    (hhit : ∀ p ∈ G, distToInt (A*(p.1:ℝ)^2-B*(p.2:ℝ)^2) ≤ ε ∧
      distToInt (C*(p.1:ℝ)*(p.2:ℝ)) ≤ ε) :
    ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ (128*E)^9 ∧
      distToInt ((q:ℝ)*A) ≤ (128*E)^12*ε/(K:ℝ)^2 ∧
      distToInt ((q:ℝ)*B) ≤ (128*E)^12*ε/(K:ℝ)^2 ∧
      distToInt ((q:ℝ)*C) ≤ (128*E)^12*ε/(K:ℝ)^2 := by
  obtain ⟨D,hD,hu,hd⟩ := ceil_density hE hden
  have hKD : (64*D)^2 ≤ K := by exact_mod_cast (pow_le_pow_left₀ (by positivity) hu 2).trans hK
  have hsmallD : (64*(D:ℝ))^2*ε*(K:ℝ)^2 ≤ 1 := by apply le_trans _ hsmall; gcongr
  obtain ⟨q,hq,hqu,hA,hB,hC⟩ := quadratic_box_of_le hD hKD hd hbox hε hsmallD hhit
  have hQ : (q:ℝ) ≤ (128*E)^9 := calc
    _ ≤ (64*(D:ℝ))^9 := by exact_mod_cast hqu
    _ ≤ _ := by gcongr
  have herr : (64*(D:ℝ))^12*ε/(K:ℝ)^2 ≤ (128*E)^12*ε/(K:ℝ)^2 := by gcongr
  exact ⟨q,hq,hQ,hA.trans herr,hB.trans herr,hC.trans herr⟩

/-- Affine extraction with real reciprocal density. -/
theorem linear_box_real {G : Finset (ℕ × ℕ)} {K : ℕ} {E A B ε : ℝ}
    (hE : 1 ≤ E) (hK : 128*E ≤ (K:ℝ)) (hden : (K:ℝ)^2/E ≤ G.card)
    (hbox : ∀ p ∈ G, p.1 ≤ K ∧ p.2 ≤ K) (hε : 0 ≤ ε) (hsmall : 4*ε*(K:ℝ) ≤ 1)
    (hhit : ∀ p ∈ G, distToInt (A*(p.1:ℝ)-B*(p.2:ℝ)) ≤ ε) :
    ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ (128*E)^2 ∧
      distToInt ((q:ℝ)*A) ≤ (128*E)^3*ε/K ∧ distToInt ((q:ℝ)*B) ≤ (128*E)^3*ε/K := by
  obtain ⟨D,hD,hu,hd⟩ := ceil_density hE hden
  have hKD : 64*D ≤ K := by exact_mod_cast hu.trans hK
  obtain ⟨q,hq,hqu,hA,hB⟩ := linear_box_of_le hD hKD hd hbox hε hsmall hhit
  have hQ : (q:ℝ) ≤ (128*E)^2 := calc
    _ ≤ (64*(D:ℝ))^2 := by exact_mod_cast hqu
    _ ≤ _ := by gcongr
  have herr : (64*(D:ℝ))^3*ε/K ≤ (128*E)^3*ε/K := by gcongr
  exact ⟨q,hq,hQ,hA.trans herr,hB.trans herr⟩


end
end Erdos773.WeylShort3
