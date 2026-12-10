import Mathlib

/-!
# Dense three-dimensional cubes in a natural-number interval

All density and scale bounds are stated without division, over `ℕ`. The core counting
argument packs translates of points with no forward neighbour at any of the candidate
shifts. Spacing the candidate shifts by `D` lets the same argument select microscopic
or macroscopic cubes. The directions need not be distinct.
-/

namespace Erdos773.CubeSelect

open Finset

/-- Points from which the forward shift by `h` stays in `S`. -/
def pairBases (S : Finset ℕ) (h : ℕ) : Finset ℕ :=
  S.filter fun x => x + h ∈ S

@[simp] theorem mem_pairBases {S : Finset ℕ} {h x : ℕ} :
    x ∈ pairBases S h ↔ x ∈ S ∧ x + h ∈ S := mem_filter

theorem pairBases_subset (S : Finset ℕ) (h : ℕ) : pairBases S h ⊆ S := filter_subset _ _

/-- Basepoints of full forward 3-cubes of directions `a,b,c` in `S`. -/
def cubeBases (S : Finset ℕ) (a b c : ℕ) : Finset ℕ :=
  pairBases (pairBases (pairBases S a) b) c

@[simp] theorem mem_cubeBases {S : Finset ℕ} {a b c x : ℕ} :
    x ∈ cubeBases S a b c ↔ x ∈ S ∧ x+a ∈ S ∧ x+b ∈ S ∧ x+c ∈ S ∧
      x+a+b ∈ S ∧ x+a+c ∈ S ∧ x+b+c ∈ S ∧ x+a+b+c ∈ S := by
  simp only [cubeBases, mem_pairBases, add_left_comm, add_comm,
    and_assoc, and_left_comm]

theorem cubeBases_subset (S : Finset ℕ) (a b c : ℕ) : cubeBases S a b c ⊆ S :=
  fun _ hx => (mem_cubeBases.mp hx).1

/-- The density denominator after a single rich-direction selection. -/
def stepLoss (K : ℕ) : ℕ := 64 * K ^ 2

/-- Shift scale: a bound on all small directions, and a reciprocal lower scale
for each large direction. -/
def cubeSpan (K : ℕ) : ℕ := 8 * 64 ^ 3 * K ^ 4

/-- Final density denominator after three rich-direction selections. -/
def cubeLoss (K : ℕ) : ℕ := 64 ^ 7 * K ^ 8

/-- Among the positive-index shifts `j*D`, `1 ≤ j ≤ 8*K`, some shift has
at least `M/(64*K²)` basepoints, provided the shifts fit into a length `2*M`.
This includes the harmless degenerate spacing `D = 0`. -/
theorem rich_multiple {M K D : ℕ} {S : Finset ℕ} (hK : 0 < K)
    (hfit : 8*K*D ≤ 2*M) (hS : S ⊆ Icc M (2*M)) (hd : M ≤ K*S.card) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 8*K ∧ M ≤ stepLoss K * (pairBases S (j*D)).card := by
  let r := 8*K
  let F := fun i => pairBases S ((i+1)*D)
  let B := (range r).biUnion F
  let T := S \ B
  have hr : 0 < r := Nat.mul_pos (by decide) hK
  obtain ⟨k, hk, hmax⟩ := (range r).exists_max_image (fun i => (F i).card)
    (nonempty_range_iff.mpr hr.ne')
  refine ⟨k+1, by omega, mem_range.mp hk, ?_⟩
  have hB : B.card ≤ r*(F k).card := calc
    B.card ≤ ∑ i ∈ range r, (F i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range r, (F k).card := sum_le_sum hmax
    _ = _ := by simp
  -- The surviving points cannot meet each other under any of the shifts.
  have sep {x y i j : ℕ} (hx : x ∈ T) (hy : y ∈ T) (hj : j < r) (hlt : i < j)
      (he : x + i*D = y + j*D) : False := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have he' : y + (l+1)*D = x := by nlinarith only [he]
    apply (mem_sdiff.mp hy).2
    exact mem_biUnion.mpr ⟨l, mem_range.mpr (by omega), mem_pairBases.mpr
      ⟨(mem_sdiff.mp hy).1, he' ▸ (mem_sdiff.mp hx).1⟩⟩
  have hpack : (T ×ˢ range r).card ≤ (range (4*M+1)).card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.1 + p.2*D)
    · intro ⟨x,i⟩ hxi
      obtain ⟨hx, hi⟩ := mem_product.mp hxi
      have hx' := (mem_Icc.mp (hS (mem_sdiff.mp hx).1)).2
      have hi' : i*D ≤ r*D := Nat.mul_le_mul_right D (mem_range.mp hi).le
      change r * D ≤ 2*M at hfit
      exact mem_range.mpr (by change x + i*D < 4*M+1; omega)
    · intro ⟨x,i⟩ hxi ⟨y,j⟩ hyj he
      obtain ⟨hx, hi⟩ := mem_product.mp hxi
      obtain ⟨hy, hj⟩ := mem_product.mp hyj
      change x + i*D = y + j*D at he
      rcases lt_trichotomy i j with h | rfl | h
      · exact (sep hx hy (mem_range.mp hj) h he).elim
      · have hxy := Nat.add_right_cancel he
        simp [hxy]
      · exact (sep hy hx (mem_range.mp hi) h he.symm).elim
  have hT : r*T.card ≤ 4*M+1 := by simpa [mul_comm] using hpack
  have hST : S.card ≤ T.card + B.card := card_le_card_sdiff_add_card
  have hsum : r*S.card ≤ 4*M+1 + r*(r*(F k).card) := calc
    _ ≤ r*(T.card + B.card) := Nat.mul_le_mul_left r hST
    _ = r*T.card + r*B.card := Nat.mul_add ..
    _ ≤ _ := Nat.add_le_add hT (Nat.mul_le_mul_left r hB)
  have hmin : 8*M ≤ r*S.card := by simpa only [r, Nat.mul_assoc] using Nat.mul_le_mul_left 8 hd
  have havg : M ≤ r*(r*(F k).card) := by omega
  calc
    M ≤ r*(r*(F k).card) := havg
    _ = stepLoss K * (pairBases S ((k+1)*D)).card := by dsimp [r, F, stepLoss]; ring

private theorem le_stepLoss (K : ℕ) : K ≤ stepLoss K :=
  (Nat.le_self_pow (n := 2) (by decide) K).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 64))

/-- The common engine of `small_cubes` and `large_cubes`. One may prescribe the
spacing scale `D` of the candidate directions. -/
theorem spaced_cubes {M K D : ℕ} {S : Finset ℕ} (hK : 0 < K)
    (hfit : cubeSpan K * D ≤ 2*M) (hS : S ⊆ Icc M (2*M)) (hd : M ≤ K*S.card) :
    ∃ a b c : ℕ, D ≤ a ∧ D ≤ b ∧ D ≤ c ∧ a ≤ cubeSpan K * D ∧ b ≤ cubeSpan K * D ∧
      c ≤ cubeSpan K * D ∧ M ≤ cubeLoss K * (cubeBases S a b c).card := by
  have span₂ : 8 * stepLoss (stepLoss K) = cubeSpan K := by dsimp [stepLoss, cubeSpan]; ring
  have span₁ : 8 * stepLoss K ≤ cubeSpan K := by
    rw [← span₂]; exact Nat.mul_le_mul_left 8 (le_stepLoss _)
  have span₀ : 8 * K ≤ cubeSpan K := (Nat.mul_le_mul_left 8 (le_stepLoss _)).trans span₁
  have fits {L : ℕ} (e : 8*L ≤ cubeSpan K) : 8*L*D ≤ 2*M :=
    (Nat.mul_le_mul_right D e).trans hfit
  obtain ⟨i, i0, hi, d₁⟩ := rich_multiple hK (fits span₀) hS hd
  have s₁ := (pairBases_subset S (i*D)).trans hS
  have k₁ := hK.trans_le (le_stepLoss K)
  obtain ⟨j, j0, hj, d₂⟩ := rich_multiple k₁ (fits span₁) s₁ d₁
  have s₂ := (pairBases_subset _ (j*D)).trans s₁
  have k₂ := k₁.trans_le (le_stepLoss _)
  obtain ⟨k, k0, hk, d₃⟩ := rich_multiple k₂ (fits span₂.le) s₂ d₂
  refine ⟨i*D, j*D, k*D, Nat.le_mul_of_pos_left _ i0, Nat.le_mul_of_pos_left _ j0,
    Nat.le_mul_of_pos_left _ k0, Nat.mul_le_mul_right _ (hi.trans span₀),
    Nat.mul_le_mul_right _ (hj.trans span₁), Nat.mul_le_mul_right _ (hk.trans span₂.le), ?_⟩
  have e : stepLoss (stepLoss (stepLoss K)) = cubeLoss K := by dsimp [stepLoss, cubeLoss]; ring
  rw [← e]; exact d₃

/-- Three positive shifts bounded by `8*64^3*K^4`, with at least
`M / (64^7*K^8)` common full-cube basepoints. -/
theorem small_cubes {M K : ℕ} {S : Finset ℕ} (hK : 2 ≤ K) (hM : cubeSpan K ≤ M)
    (hS : S ⊆ Icc M (2*M)) (hd : M ≤ K*S.card) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ≤ cubeSpan K ∧ b ≤ cubeSpan K ∧
      c ≤ cubeSpan K ∧ M ≤ cubeLoss K * (cubeBases S a b c).card := by
  have fit : cubeSpan K * 1 ≤ 2*M := by omega
  simpa only [Nat.mul_one, Nat.succ_le_iff] using spaced_cubes (by omega : 0 < K) fit hS hd

/-- Three macroscopic positive shifts. Each shift and the number of common
basepoints have division-free lower bounds, so there is no loss to rounding. -/
theorem large_cubes {M K : ℕ} {S : Finset ℕ} (hK : 2 ≤ K) (hM : cubeSpan K ≤ M)
    (hS : S ⊆ Icc M (2*M)) (hd : M ≤ K*S.card) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ M ≤ cubeSpan K * a ∧ M ≤ cubeSpan K * b ∧
      M ≤ cubeSpan K * c ∧ M ≤ cubeLoss K * (cubeBases S a b c).card := by
  let D := M / cubeSpan K + 1
  have p : 0 < cubeSpan K := by dsimp [cubeSpan]; positivity
  have lb : M ≤ cubeSpan K * D := (Nat.lt_mul_div_succ M p).le
  have fit : cubeSpan K * D ≤ 2*M := calc
    _ = cubeSpan K * (M / cubeSpan K) + cubeSpan K := Nat.mul_succ _ _
    _ ≤ M + M := Nat.add_le_add (Nat.mul_div_le ..) hM
    _ = 2*M := by omega
  obtain ⟨a,b,c,ha,hb,hc,_,_,_,hs⟩ := spaced_cubes (by omega : 0 < K) fit hS hd
  have d0 : 0 < D := Nat.succ_pos _
  exact ⟨a, b, c, d0.trans_le ha, d0.trans_le hb, d0.trans_le hc,
    lb.trans (Nat.mul_le_mul_left _ ha), lb.trans (Nat.mul_le_mul_left _ hb),
    lb.trans (Nat.mul_le_mul_left _ hc), hs⟩

/-- Pure-power version of the shift polynomial, for absorbing constants. -/
theorem cubeSpan_le_pow {K : ℕ} (hK : 2 ≤ K) : cubeSpan K ≤ K^25 := calc
  cubeSpan K = 2^21 * K^4 := rfl
  _ ≤ K^21 * K^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hK _)
  _ = K^25 := (pow_add K 21 4).symm

/-- Pure-power version of the density polynomial. -/
theorem cubeLoss_le_pow {K : ℕ} (hK : 2 ≤ K) : cubeLoss K ≤ K^50 := calc
  cubeLoss K = 2^42 * K^8 := rfl
  _ ≤ K^42 * K^8 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hK _)
  _ = K^50 := (pow_add K 42 8).symm

/-! ## Auxiliary selections for reciprocal-phase applications -/

/-- A color fiber retaining a `1 / V.card` proportion, with no rounding loss. -/
theorem rich_color {α β : Type*} [DecidableEq β] (A : Finset α) (V : Finset β)
    (f : α → β) (hA : A.Nonempty) (hf : ∀ x ∈ A, f x ∈ V) :
    ∃ v ∈ V, A.card ≤ V.card * (A.filter fun x => f x = v).card := by
  obtain ⟨x, hx⟩ := hA
  let w := fun v => (A.filter fun y => f y = v).card
  obtain ⟨v, hv, hm⟩ := V.exists_max_image w ⟨f x, hf x hx⟩
  refine ⟨v, hv, ?_⟩
  calc
    A.card = ∑ b ∈ V, w b := card_eq_sum_card_fiberwise hf
    _ ≤ ∑ _b ∈ V, w v := sum_le_sum hm
    _ = _ := by simp [w]

/-- Density-preserving formulation of `rich_color` for a palette of at most `L` colors. -/
theorem dense_color {α β : Type*} [DecidableEq β] {M K L : ℕ} (A : Finset α)
    (V : Finset β) (f : α → β) (hM : 0 < M) (hd : M ≤ K*A.card) (hV : V.card ≤ L)
    (hf : ∀ x ∈ A, f x ∈ V) :
    ∃ v ∈ V, M ≤ (K*L) * (A.filter fun x => f x = v).card := by
  obtain ⟨v, hv, h⟩ := rich_color A V f (card_pos.mp (Nat.pos_of_mul_pos_left (hM.trans_le hd))) hf
  refine ⟨v, hv, ?_⟩
  rw [Nat.mul_assoc]
  exact hd.trans (Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_right _ hV)))

/-- From density `1/K`, obtain `n+1` distinct increasing nodes, expressed as offsets
from one of the actual points. All offsets are strictly less than `4*n*K`. -/
theorem close_nodes {M K n : ℕ} {S : Finset ℕ} (hn : 0 < n) (hK : 0 < K)
    (hM : 4*n*K ≤ M) (hS : S ⊆ Icc M (2*M)) (hd : M ≤ K*S.card) :
    ∃ x₀ ∈ S, ∃ t : Fin (n+1) → ℕ, StrictMono t ∧ t 0 = 0 ∧
      ∀ i, t i < 4*n*K ∧ x₀ + t i ∈ S := by
  let B := 4*n*K
  let r := 2*M/B + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hcap : r*B ≤ 3*M := calc
    _ = (2*M/B)*B + B := Nat.succ_mul _ _
    _ ≤ 2*M + M := Nat.add_le_add (Nat.div_mul_le_self ..) hM
    _ = _ := by omega
  have hc : (range r).card * n < S.card := by
    rw [card_range]
    by_contra! h
    have hbnd : 4*M ≤ r*B := calc
      _ ≤ 4*(K*(r*n)) := Nat.mul_le_mul_left _ (hd.trans (Nat.mul_le_mul_left _ h))
      _ = _ := by dsimp [B]; ring
    have := hB.trans_le hM
    omega
  obtain ⟨q, _, hq⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (f := fun x => x/B)
    (fun x hx => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (hS hx)).2))) hc
  let F := S.filter fun x => x/B = q
  let z : Fin (n+1) ↪o ℕ := F.orderEmbOfCardLe hq
  have hz (i : Fin (n+1)) : z i ∈ S ∧ z i / B = q := mem_filter.mp (F.orderEmbOfCardLe_mem hq i)
  have lo : q*B ≤ z 0 := Nat.mul_le_of_le_div _ _ _ (hz 0).2.ge
  have hi (i : Fin (n+1)) : z i < q*B + B := by
    rw [← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul hB).mp ((hz i).2 ▸ Nat.lt_succ_self q)
  have hmin (i : Fin (n+1)) : z 0 ≤ z i := z.monotone (Fin.zero_le i)
  refine ⟨z 0, (hz 0).1, fun i => z i - z 0, ?_, Nat.sub_self _, ?_⟩
  · intro i j hij
    have := z.strictMono hij
    have := hmin i
    change z i - z 0 < z j - z 0
    omega
  · intro i
    have := hi i
    refine ⟨(by change z i - z 0 < B; omega), ?_⟩
    simpa only [Nat.add_sub_of_le (hmin i)] using (hz i).1

/-- The interpolation-ready 17-node instance, centered at a member `x₀` of `S`. -/
theorem close_seventeen {M K : ℕ} {S : Finset ℕ} (hK : 0 < K) (hM : 64*K ≤ M)
    (hS : S ⊆ Icc M (2*M)) (hd : M ≤ K*S.card) :
    ∃ x₀ ∈ S, ∃ t : Fin 17 → ℕ, StrictMono t ∧ t 0 = 0 ∧
      ∀ i, t i < 64*K ∧ x₀ + t i ∈ S :=
  close_nodes (n := 16) (by decide) hK hM hS hd

/-- A macroscopic pair in a rich fiber, for comparing a phase at its two endpoints. -/
theorem far_pair {M K : ℕ} {S : Finset ℕ} (hK : 0 < K) (hM : 2*K ≤ M)
    (hd : M ≤ K*S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x < y ∧ M ≤ (2*K)*(y-x) := by
  have hcard : 2 ≤ S.card := Nat.le_of_mul_le_mul_left (by simpa only [mul_comm K 2] using hM.trans hd) hK
  have hne : S.Nonempty := card_pos.mp (by omega)
  let x := S.min' hne
  let y := S.max' hne
  have sub : S ⊆ Icc x y := fun z hz => mem_Icc.mpr ⟨S.min'_le z hz, S.le_max' z hz⟩
  have hc : S.card ≤ y+1-x := by simpa only [Nat.card_Icc] using card_le_card sub
  have hxy : x < y := by omega
  have hc' : S.card ≤ 2*(y-x) := by omega
  refine ⟨x, S.min'_mem hne, y, S.max'_mem hne, hxy, ?_⟩
  calc
    M ≤ K*(2*(y-x)) := hd.trans (Nat.mul_le_mul_left _ hc')
    _ = _ := by ring

end Erdos773.CubeSelect
