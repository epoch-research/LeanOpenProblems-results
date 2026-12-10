import FormalConjecturesUtil

/-! # A partition incidence inequality

A point family is split into small cells. Each curve has a finite trace (its set of
marked points), and distinct curves have bounded pairwise intersections. Curves
meeting a cell in more than the intersection bound must have different traces there.
-/

namespace Erdos104

open Finset

variable {α κ ι : Type*}

/-- `P` is partitioned by `block`, each block has at most `B` points. `trace c` is a
curve restricted to `P`; each curve hits at most `T` blocks and two distinct curves
share at most `D` points. The first term charges at most `D` points to each curve/box
incidence. In the second term, heavier traces in a box cannot repeat. -/
theorem gridIncidence_bound [DecidableEq α] [DecidableEq ι]
    (P : Finset α) (C : Finset κ) (blocks : Finset ι) (block : α → ι)
    (trace : κ → Finset α) (D B T : ℕ)
    (hblocks : ∀ p ∈ P, block p ∈ blocks)
    (hsize : ∀ i ∈ blocks, (P.filter (block · = i)).card ≤ B)
    (htrace : ∀ c ∈ C, trace c ⊆ P)
    (htouch : ∀ c ∈ C, ((trace c).image block).card ≤ T)
    (hpair : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → ((trace c) ∩ (trace d)).card ≤ D) :
    ∑ c ∈ C, (trace c).card ≤ C.card * T * D + blocks.card * (2 ^ B * B) := by
  classical
  let S (i : ι) (c : κ) := (trace c).filter (block · = i)
  let Q (i : ι) := P.filter (block · = i)
  have hSsub : ∀ i c, c ∈ C → S i c ⊆ Q i := by
    intro i c hc p hp
    rw [mem_filter] at hp ⊢
    exact ⟨htrace c hc hp.1, hp.2⟩
  have hheavy (i : ι) : (C.filter (fun c ↦ D < (S i c).card)).card ≤ 2 ^ (Q i).card := by
    rw [← Finset.card_powerset]
    apply Finset.card_le_card_of_injOn (S i)
    · intro c hc; exact mem_powerset.mpr (hSsub i c (mem_filter.mp hc).1)
    · intro c hc d hd h
      obtain ⟨hcC,hcD⟩ := mem_filter.mp hc
      by_contra hne
      have hs : S i c ⊆ trace c ∩ trace d := by
        intro p hp
        exact mem_inter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp (h ▸ hp : p ∈ S i d)).1⟩
      exact hcD.not_ge ((card_le_card hs).trans (hpair c hcC d (mem_filter.mp hd).1 hne))
  have hsmall : ∀ c ∈ C, (∑ i ∈ blocks, if D < (S i c).card then 0 else (S i c).card) ≤ T * D := by
    intro c hc
    let I := (trace c).image block
    calc
      _ ≤ ∑ i ∈ blocks, (if i ∈ I then D else 0) := by
        apply sum_le_sum; intro i _
        by_cases hi : i ∈ I
        · split_ifs <;> omega
        · have hno : S i c = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro p hp
            exact hi (mem_image.mpr ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩)
          simp [hi, hno]
      _ = (blocks.filter (· ∈ I)).card * D := by rw [← sum_filter]; simp
      _ ≤ T * D := by
        have hle : blocks.filter (· ∈ I) ⊆ I := fun _ hi ↦ (mem_filter.mp hi).2
        exact Nat.mul_le_mul_right D ((card_le_card hle).trans (htouch c hc))
  have hlarge (i : ι) (hi : i ∈ blocks) :
      (∑ c ∈ C, if D < (S i c).card then (S i c).card else 0) ≤ 2 ^ B * B := by
    rw [← sum_filter]
    calc
      _ ≤ ∑ _c ∈ C.filter (fun c ↦ D < (S i c).card), B := by
        apply sum_le_sum; intro c hc
        exact (card_le_card (hSsub i c (mem_filter.mp hc).1)).trans (hsize i hi)
      _ = (C.filter (fun c ↦ D < (S i c).card)).card * B := by simp
      _ ≤ _ := Nat.mul_le_mul_right B ((hheavy i).trans (Nat.pow_le_pow_right (by decide) (hsize i hi)))
  calc
    _ = ∑ c ∈ C, ∑ i ∈ blocks, (S i c).card := by
      apply sum_congr rfl; intro c hc
      exact card_eq_sum_card_fiberwise (fun p hp ↦ hblocks p (htrace c hc hp))
    _ = ∑ c ∈ C, ∑ i ∈ blocks,
          ((if D < (S i c).card then 0 else (S i c).card) +
           (if D < (S i c).card then (S i c).card else 0)) := by
      apply sum_congr rfl; intro c _; apply sum_congr rfl; intro i _; split_ifs <;> simp
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (s := C) (t := blocks) (f := fun c i ↦ if D < (S i c).card then (S i c).card else 0)]
      apply add_le_add
      · simpa [mul_assoc] using sum_le_sum hsmall
      · simpa using sum_le_sum hlarge

/-- A discrete monotone chain, either with both coordinates nondecreasing, or with
its two coordinates ordered oppositely. -/
def gridChain (S : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ S, ∀ q ∈ S, p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∨ q.1 ≤ p.1 ∧ q.2 ≤ p.2) ∨
  (∀ p ∈ S, ∀ q ∈ S, p.1 ≤ q.1 ∧ q.2 ≤ p.2 ∨ q.1 ≤ p.1 ∧ p.2 ≤ q.2)

private def gridBlock (b : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1 / b, p.2 / b)

private theorem gridBlock_card_le {n b : ℕ} {S : Finset (ℕ × ℕ)}
    (_hb : 0 < b) (hS : ∀ p ∈ S, p.1 < n ∧ p.2 < n) (hchain : gridChain S) :
    (S.image (gridBlock b)).card ≤ 2 * (n / b + 1) := by
  classical
  let q := n / b + 1
  let F := S.image (gridBlock b)
  have hbox (p : ℕ × ℕ) (hp : p ∈ F) : p.1 < q ∧ p.2 < q := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (hS x hx).1.le),
      Nat.lt_succ_of_le (Nat.div_le_div_right (hS x hx).2.le)⟩
  have hmono : ∀ {x y : ℕ}, x ≤ y → x / b ≤ y / b := fun h ↦ Nat.div_le_div_right h
  rw [← card_range (2 * q)]
  change F.card ≤ _
  rcases hchain with h | h
  · apply card_le_card_of_injOn (fun p : ℕ × ℕ ↦ p.1 + p.2)
    · intro p hp; obtain ⟨hp1,hp2⟩ := hbox p hp; exact mem_range.mpr (by dsimp only; omega)
    · intro p hp r hr he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
      change x.1 / b + x.2 / b = y.1 / b + y.2 / b at he
      rcases h x hx y hy with hxy | hyx
      · exact Prod.ext (by have := hmono hxy.1; have := hmono hxy.2; dsimp [gridBlock]; omega)
          (by have := hmono hxy.1; have := hmono hxy.2; dsimp [gridBlock]; omega)
      · exact Prod.ext (by have := hmono hyx.1; have := hmono hyx.2; dsimp [gridBlock]; omega)
          (by have := hmono hyx.1; have := hmono hyx.2; dsimp [gridBlock]; omega)
  · apply card_le_card_of_injOn (fun p : ℕ × ℕ ↦ p.1 + (q - (p.2 + 1)))
    · intro p hp; obtain ⟨hp1,hp2⟩ := hbox p hp; exact mem_range.mpr (by dsimp only; omega)
    · intro p hp r hr he
      obtain ⟨hp1,hp2⟩ := hbox p hp
      obtain ⟨hr1,hr2⟩ := hbox r hr
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
      change x.1 / b + (q - (x.2 / b + 1)) = y.1 / b + (q - (y.2 / b + 1)) at he
      dsimp [gridBlock] at hp1 hp2 hr1 hr2
      rcases h x hx y hy with hxy | hyx
      · exact Prod.ext (by have := hmono hxy.1; have := hmono hxy.2; dsimp [gridBlock]; omega)
          (by have := hmono hxy.1; have := hmono hxy.2; dsimp [gridBlock]; omega)
      · exact Prod.ext (by have := hmono hyx.1; have := hmono hyx.2; dsimp [gridBlock]; omega)
          (by have := hmono hyx.1; have := hmono hyx.2; dsimp [gridBlock]; omega)

/-- Estimate for a family of subsets of the `n` by `n` grid. Distinct traces have
bounded intersections, and each trace decomposes into at most `L` monotone chains.
For `C.card ≤ n²`, this is `o(n³)` by taking `b` large, then `n` large. -/
theorem gridIncidence_rank_bound
    (n b : ℕ) (hb : 0 < b) (C : Finset κ) (trace : κ → Finset (ℕ × ℕ)) (D L : ℕ)
    (hcoord : ∀ c ∈ C, ∀ p ∈ trace c, p.1 < n ∧ p.2 < n)
    (hcover : ∀ c ∈ C, ∃ U : Finset (Finset (ℕ × ℕ)), U.card ≤ L ∧ trace c ⊆ U.biUnion id ∧
      ∀ S ∈ U, S ⊆ trace c ∧ gridChain S)
    (hpair : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → ((trace c) ∩ (trace d)).card ≤ D) :
    ∑ c ∈ C, (trace c).card ≤ C.card * (L * (2 * (n / b + 1))) * D +
      (n / b + 1)^2 * (2 ^ (b^2) * b^2) := by
  classical
  let q := n / b + 1
  let P := range n ×ˢ range n
  let blocks := range q ×ˢ range q
  have hq (x : ℕ) (h : x < n) : x / b < q := Nat.lt_succ_of_le (Nat.div_le_div_right h.le)
  have hblocks : ∀ p ∈ P, gridBlock b p ∈ blocks := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨mem_range.mpr (hq _ (mem_range.mp h1)), mem_range.mpr (hq _ (mem_range.mp h2))⟩
  have hsize : ∀ i ∈ blocks, (P.filter (gridBlock b · = i)).card ≤ b^2 := by
    intro i _
    calc
      _ ≤ (range b ×ˢ range b).card := by
        apply card_le_card_of_injOn (fun p : ℕ × ℕ ↦ (p.1 % b, p.2 % b))
        · intro p hp
          exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hb), mem_range.mpr (Nat.mod_lt _ hb)⟩
        · intro p hp r hr he
          have h := (mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          have e1 := congrArg Prod.fst he; have e2 := congrArg Prod.snd he
          dsimp [gridBlock] at h1 h2 e1 e2
          exact Prod.ext
            (by rw [← Nat.div_add_mod p.1 b, ← Nat.div_add_mod r.1 b, h1, e1])
            (by rw [← Nat.div_add_mod p.2 b, ← Nat.div_add_mod r.2 b, h2, e2])
      _ = _ := by simp [sq]
  have htrace : ∀ c ∈ C, trace c ⊆ P := by
    intro c hc p hp
    exact mem_product.mpr ⟨mem_range.mpr (hcoord c hc p hp).1, mem_range.mpr (hcoord c hc p hp).2⟩
  have htouch : ∀ c ∈ C, ((trace c).image (gridBlock b)).card ≤ L * (2*q) := by
    intro c hc
    obtain ⟨U,hL,hU,spec⟩ := hcover c hc
    calc
      _ ≤ (U.biUnion fun S ↦ S.image (gridBlock b)).card := by
        apply card_le_card
        intro i hi
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
        obtain ⟨S,hS,hpS⟩ := mem_biUnion.mp (hU hp)
        exact mem_biUnion.mpr ⟨S, hS, mem_image_of_mem _ hpS⟩
      _ ≤ ∑ S ∈ U, (S.image (gridBlock b)).card := card_biUnion_le
      _ ≤ U.card * (2*q) := by
        apply sum_le_card_nsmul U _ (2*q)
        intro S hS
        exact gridBlock_card_le hb (fun p hp ↦ hcoord c hc p ((spec S hS).1 hp)) (spec S hS).2
      _ ≤ _ := Nat.mul_le_mul_right _ hL
  simpa [blocks, q, Nat.pow_two] using
    gridIncidence_bound P C blocks (gridBlock b) trace D (b^2) (L*(2*q)) hblocks hsize htrace htouch hpair

open Filter Asymptotics

/-- A numeric little-o criterion obtained by first taking a large fixed block
size and then letting `n` tend to infinity. -/
theorem isLittleO_cube_of_mul_bound (I : ℕ → ℕ) (K : ℕ)
    (hI : ∀ b : ℕ, 0 < b → ∃ E : ℕ, ∀ n : ℕ, 0 < n → b * I n ≤ K * n^3 + E * n^2) :
    (fun n ↦ (I n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)^3) := by
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨b,hb⟩ := exists_nat_gt (((K : ℝ) + 1)/ε)
  have hbε : (K : ℝ) + 1 < (b : ℝ) * ε := (div_lt_iff₀ hε).mp hb
  have hbpos : (0 : ℝ) < b := lt_trans (by positivity) hb
  obtain ⟨E, hE⟩ := hI b (by exact_mod_cast hbpos)
  filter_upwards [eventually_ge_atTop E, eventually_ge_atTop 1] with n hn hnpos
  simp only [Real.norm_natCast, norm_pow]
  apply (mul_le_mul_iff_of_pos_left hbpos).mp
  calc
    (b : ℝ) * I n ≤ (K : ℝ) * (n : ℝ)^3 + (E : ℝ) * (n : ℝ)^2 := by
      exact_mod_cast hE n (by omega)
    _ ≤ (K : ℝ) * (n : ℝ)^3 + (n : ℝ) * (n : ℝ)^2 := by gcongr
    _ = ((K : ℝ) + 1) * (n : ℝ)^3 := by ring
    _ ≤ ((b : ℝ) * ε) * (n : ℝ)^3 := by gcongr
    _ = _ := by ring

/-- The sequence-level conclusion of `gridIncidence_rank_bound`, allowing a
constant factor `M` in the number of curves. -/
theorem isLittleO_gridIncidence (I : ℕ → ℕ) (D L M : ℕ)
    (hI : ∀ n b : ℕ, 0 < b → I n ≤ M * n^2 * (L * (2 * (n / b + 1))) * D +
      (n / b + 1)^2 * (2 ^ (b^2) * b^2)) :
    (fun n ↦ (I n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)^3) := by
  let K := 2*M*L*D
  apply isLittleO_cube_of_mul_bound I K
  intro b hb
  let H := 2 ^ (b^2) * b^2
  refine ⟨K*b + 4*b*H, ?_⟩
  intro n hn
  have hq : n / b + 1 ≤ 2 * n := by have := Nat.div_le_self n b; omega
  have hmod : b * (n / b + 1) ≤ n + b := by
    simpa [Nat.mul_add] using Nat.add_le_add_right (Nat.mul_div_le n b) b
  calc
    b * I n ≤ b * (M * n^2 * (L * (2 * (n / b + 1))) * D + (n / b + 1)^2 * H) :=
      Nat.mul_le_mul_left _ (hI n b hb)
    _ = K * n^2 * (b * (n / b + 1)) + b * (n / b + 1)^2 * H := by dsimp [K]; ring
    _ ≤ K * n^2 * (n + b) + b * (2*n)^2 * H := by gcongr
    _ = _ := by ring

end Erdos104
