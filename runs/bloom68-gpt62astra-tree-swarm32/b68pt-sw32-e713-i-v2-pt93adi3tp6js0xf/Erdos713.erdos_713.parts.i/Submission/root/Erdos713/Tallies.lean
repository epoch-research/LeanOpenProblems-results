import Submission.Erdos713.Link
import Submission.Erdos713.BookBound

/-! # Wedge summations in book-free graphs, including the non-bipartite overlap term -/
open Finset SimpleGraph
namespace E713
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

open scoped Classical in
noncomputable def closeNeighbors (K : ℕ) (u : V) : Finset V :=
  (G.neighborFinset u).filter (fun v => K ≤ (commonF G u v).card)

@[simp] lemma mem_closeNeighbors {K : ℕ} {u x : V} :
    x ∈ closeNeighbors G K u ↔ G.Adj u x ∧ K ≤ (commonF G u x).card := by
  classical simp [closeNeighbors]

open scoped Classical in
lemma inter_adj_card (S : Finset V) (v : V) :
    (S ∩ G.neighborFinset v).card = ∑ x ∈ S, if G.Adj v x then (1 : ℕ) else 0 := by
  have he : S.filter (G.Adj v) = S ∩ G.neighborFinset v := by ext u; simp
  rw [← he, ← sum_filter]; simp

open scoped Classical in
lemma sum_inter_adj (S T : Finset V) :
    (∑ x ∈ S, (T ∩ G.neighborFinset x).card) = ∑ y ∈ T, (S ∩ G.neighborFinset y).card := by
  simp_rw [inter_adj_card]; rw [sum_comm]
  congr! 3 with _ _; exact G.adj_comm ..

open scoped Classical in
lemma sum_adj_swap {A : Type*} [AddCommMonoid A] (f : V → V → A) :
    (∑ x, ∑ y ∈ G.neighborFinset x, f x y) = ∑ y, ∑ x ∈ G.neighborFinset y, f x y := by
  simp_rw [G.neighborFinset_eq_filter, sum_filter]; rw [sum_comm]
  congr! 3 with _ _; exact G.adj_comm ..

open scoped Classical in
lemma card_close_inter {s K : ℕ} (hf : LinkFree G s) (hK : 2*s+2 ≤ K)
    {u z : V} (hu : G.Adj u z) :
    (closeNeighbors G K u ∩ G.neighborFinset z).card ≤ s := by
  have hlim : (anchors G K z u ∪ anchors G K u z).card < s :=
    Nat.lt_of_not_ge fun hn => hf z u hu.symm (hasLink_of_anchors G hK hn)
  refine (card_le_card ?_).trans hlim.le
  intro w hw
  obtain ⟨ha,hb⟩ := mem_inter.mp hw
  have ⟨huw,hc⟩ := (mem_closeNeighbors _).mp ha
  exact mem_union_left _ ((mem_anchors _).mpr ⟨(G.mem_neighborFinset _ _).mp hb,huw.ne.symm,hc⟩)

open scoped Classical in
lemma close_count {s K : ℕ} (hf : LinkFree G s) (hK : 2*s+2 ≤ K) (u : V) :
    K * (closeNeighbors G K u).card ≤ s * G.degree u := by
  let A := closeNeighbors G K u
  calc
    _ = ∑ _x ∈ A, K := by simp [A, Nat.mul_comm]
    _ ≤ ∑ x ∈ A, (commonF G u x).card := sum_le_sum fun x hx => ((mem_closeNeighbors G).mp hx).2
    _ = ∑ x ∈ G.neighborFinset u, (A ∩ G.neighborFinset x).card := sum_inter_adj G A _
    _ ≤ ∑ _x ∈ G.neighborFinset u, s := sum_le_sum fun x hx =>
      card_close_inter G hf hK ((G.mem_neighborFinset _ _).mp hx)
    _ = _ := by simp [Nat.mul_comm]

open scoped Classical in
lemma card_anchor_inter (K : ℕ) (x y : V) :
    (anchors G K x y ∩ anchors G K y x).card =
      ∑ u, if x ∈ closeNeighbors G K u ∧ y ∈ closeNeighbors G K u then (1 : ℕ) else 0 := by
  have he : univ.filter (fun u => x ∈ closeNeighbors G K u ∧ y ∈ closeNeighbors G K u) =
      anchors G K x y ∩ anchors G K y x := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_inter, mem_anchors, mem_closeNeighbors]
    rw [commonF_comm G u x, commonF_comm G u y]
    constructor
    · rintro ⟨⟨hux,h₁⟩, huy,h₂⟩
      exact ⟨⟨hux.symm,huy.ne,h₂⟩,huy.symm,hux.ne,h₁⟩
    · rintro ⟨⟨hxu,_,h₂⟩, hyu,_,h₁⟩
      exact ⟨⟨hxu.symm,h₁⟩,hyu.symm,h₂⟩
  rw [← he, ← sum_filter]; simp

open scoped Classical in
lemma overlap_count {s K : ℕ} (hf : LinkFree G s) (hK : 2*s+2 ≤ K) :
    K * ∑ x, ∑ y ∈ G.neighborFinset x, (anchors G K x y ∩ anchors G K y x).card ≤
    s ^ 2 * ∑ x, G.degree x := by
  let A := closeNeighbors G K
  have hper (u : V) :
       (∑ x, ∑ y ∈ G.neighborFinset x, if x ∈ A u ∧ y ∈ A u then (1 : ℕ) else 0) ≤
       (A u).card * s := by
    have he (x : V) : (∑ y ∈ G.neighborFinset x, if x ∈ A u ∧ y ∈ A u then (1:ℕ) else 0) =
        if x ∈ A u then (A u ∩ G.neighborFinset x).card else 0 := by
      split_ifs with h
      · simp [h, inter_comm]
      · simp [h]
    simp_rw [he, ← sum_filter]; simp only [filter_mem_eq_inter, univ_inter]
    rw [← Nat.nsmul_eq_mul, ← sum_const]
    apply sum_le_sum; intro x hx
    exact card_close_inter G hf hK ((mem_closeNeighbors G).mp hx).1
  calc
    _ = K * ∑ u, ∑ x, ∑ y ∈ G.neighborFinset x, if x ∈ A u ∧ y ∈ A u then (1:ℕ) else 0 := by
      congr 1
      simp_rw [card_anchor_inter, @sum_comm _ _ _ _ (G.neighborFinset _) (univ : Finset V)]
      rw [sum_comm]
    _ ≤ K * ∑ u, (A u).card * s := Nat.mul_le_mul_left _ (sum_le_sum fun u _ => hper u)
    _ = ∑ u, K * (A u).card * s := by rw [mul_sum]; simp_rw [Nat.mul_assoc]
    _ ≤ ∑ u, (s * G.degree u) * s := sum_le_sum fun u _ => Nat.mul_le_mul_right _ (close_count G hf hK u)
    _ = _ := by rw [← sum_mul, ← mul_sum]; ring

end E713

namespace E713
open Finset SimpleGraph
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable def zBook (K : ℕ) (x y : V) : ℕ := (anchors G K x y).card + 1

open scoped Classical in
/-- The total budget for the ordered-edge weights, with the triangle overlap correction. -/
theorem total_z_mul {s K : ℕ} (hf : LinkFree G s) (hK : 2*s+2 ≤ K) :
    2 * K * (∑ x, ∑ y ∈ G.neighborFinset x, zBook G K x y) ≤
    ((s+1)*K+s^2) * ∑ x, G.degree x := by
  let I := fun x y => (anchors G K x y ∩ anchors G K y x).card
  have hloc {x y : V} (ha : G.Adj x y) : zBook G K x y + zBook G K y x ≤ s+1+I x y := by
    have hlt : (anchors G K x y ∪ anchors G K y x).card < s :=
      Nat.lt_of_not_ge fun hn => hf x y ha (hasLink_of_anchors G hK hn)
    have := card_union_add_card_inter (anchors G K x y) (anchors G K y x)
    dsimp [zBook,I]; omega
  let B := ∑ x, ∑ y ∈ G.neighborFinset x, zBook G K x y
  let E := ∑ x, G.degree x
  let O := ∑ x, ∑ y ∈ G.neighborFinset x, I x y
  have h₂ : B*2 ≤ (s+1)*E+O := by
    calc
      _ = (∑ x, ∑ y ∈ G.neighborFinset x, zBook G K x y) +
          (∑ y, ∑ x ∈ G.neighborFinset y, zBook G K x y) := by
            change B*2 = B+_
            rw [mul_two]
            congr 1
            exact sum_adj_swap G _
      _ = ∑ x, ∑ y ∈ G.neighborFinset x, (zBook G K x y+zBook G K y x) := by simp [sum_add_distrib]
      _ ≤ ∑ x, ∑ y ∈ G.neighborFinset x, (s+1+I x y) :=
        sum_le_sum fun x _ => sum_le_sum fun y hy => hloc ((G.mem_neighborFinset _ _).mp hy)
      _ = _ := by simp [sum_add_distrib,E,O,Nat.mul_comm (s+1),sum_mul]
  have hO : K*O ≤ s^2*E := overlap_count G hf hK
  change 2*K*B ≤ ((s+1)*K+s^2)*E
  calc
    _ = K*(B*2) := by ring
    _ ≤ K*((s+1)*E+O) := Nat.mul_le_mul_left _ h₂
    _ = K*((s+1)*E) + K*O := by ring
    _ ≤ K*((s+1)*E)+s^2*E := Nat.add_le_add_left hO _
    _ = _ := by ring

open scoped Classical in
/-- Exchange the order of summation in a two-walk count. -/
private lemma wedge_swap {R : Type*} [AddCommMonoid R] (f : V → V → R) :
    (∑ y, ∑ x ∈ G.neighborFinset y, ∑ z ∈ G.neighborFinset y, f x z) =
    ∑ x, ∑ z, ∑ _y ∈ commonF G x z, f x z := by
  rw [sum_adj_swap G (fun y x => ∑ z ∈ G.neighborFinset y, f x z)]
  refine sum_congr rfl fun x _ => ?_
  calc _ = ∑ y ∈ G.neighborFinset x, ∑ z, if G.Adj y z then f x z else 0 := by
             apply sum_congr rfl; intro y _
             rw [G.neighborFinset_eq_filter, sum_filter]
       _ = ∑ z, ∑ y ∈ G.neighborFinset x, if G.Adj y z then f x z else 0 := sum_comm
       _ = _ := by
             refine sum_congr rfl fun z _ => ?_
             rw [← sum_filter]
             have hcommon : (G.neighborFinset x).filter (fun y => G.Adj y z) = commonF G x z := by
               ext u; simp [G.adj_comm u z]
             rw [hcommon]

open scoped Classical in
lemma pair_capacity :
    (∑ y, ∑ x ∈ G.neighborFinset y, ∑ z ∈ G.neighborFinset y, ((commonF G x z).card:ℝ)⁻¹) ≤
      (Fintype.card V : ℝ)^2 := by
  rw [wedge_swap G (fun x z => ((commonF G x z).card:ℝ)⁻¹)]
  calc _ ≤ ∑ _x : V, ∑ _z : V, (1:ℝ) := by
             apply sum_le_sum; intro x _; apply sum_le_sum; intro z _
             simp only [sum_const, nsmul_eq_mul]
             by_cases h : ((commonF G x z).card : ℝ) = 0 <;> simp [h]
       _ = _ := by simp [sq]

open scoped Classical in
lemma wedge_budget {s K : ℕ} (hf : LinkFree G s) :
    (∑ y, ∑ x ∈ G.neighborFinset y, (G.degree y:ℝ)/(zBook G K x y)) ≤
      (Fintype.card V:ℝ)^2 + (1+2*(s:ℝ)*(K+1))*(∑ y, G.degree y : ℕ) := by
  let E := ∑ y, G.degree y
  let C : ℕ := 1+2*s*(K+1)
  have hlocal (x y : V) (hxy : G.Adj x y) : (G.degree y : ℝ)/(zBook G K x y) ≤
      (∑ z ∈ G.neighborFinset y, ((commonF G x z).card:ℝ)⁻¹) + (C : ℝ) := by
    let F (z : V) := (zBook G K x y) < (commonF G x z).card
    have hp (z : V) (hyz : G.Adj y z) : 0 < (commonF G x z).card :=
      card_pos.mpr ⟨y,(mem_commonF _).mpr ⟨hxy,hyz.symm⟩⟩
    have h₁ : (1 : ℝ) ≤ zBook G K x y := by exact_mod_cast (Nat.succ_pos _)
    calc
      _ = ∑ _z ∈ G.neighborFinset y, (zBook G K x y : ℝ)⁻¹ := by simp [div_eq_mul_inv]
      _ ≤ ∑ z ∈ G.neighborFinset y,
            (((commonF G x z).card : ℝ)⁻¹ + (if F z then (1:ℝ) else 0)) := by
             refine sum_le_sum fun z h => ?_
             have h₂ : (0 : ℝ) < (commonF G x z).card := by exact_mod_cast hp z ((G.mem_neighborFinset _ _).mp h)
             split_ifs with hb
             · have hi := inv_anti₀ (by norm_num : (0:ℝ)<1) h₁
               simpa using (le_trans hi (by simp : (1:ℝ)⁻¹ ≤ _))
             · dsimp [F] at hb
               rw [add_zero]; exact inv_anti₀ h₂ (by exact_mod_cast (not_lt.mp hb))
      _ ≤ _ := by
             rw [sum_add_distrib, sum_boole]
             apply add_le_add_right; exact_mod_cast bad_neighbor_count G hf (K := K) hxy
  calc
    _ ≤ ∑ y, ∑ x ∈ G.neighborFinset y,
          ((∑ z ∈ G.neighborFinset y, ((commonF G x z).card:ℝ)⁻¹) + (C:ℝ)) :=
             sum_le_sum fun y _ => sum_le_sum fun x hx => hlocal x y ((G.mem_neighborFinset _ _).mp hx).symm
    _ = (∑ y, ∑ x ∈ G.neighborFinset y, ∑ z ∈ G.neighborFinset y, ((commonF G x z).card:ℝ)⁻¹) +
          (C:ℝ)*(E:ℝ) := by simp [sum_add_distrib, E, Nat.cast_sum, sum_mul, mul_comm (C:ℝ)]
    _ ≤ _ := by apply add_le_add (pair_capacity G); simp [E,C]

end E713

namespace E713
open Finset SimpleGraph
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

open scoped Classical in
/-- Sharp leading constant for book exclusion: the threshold `K` may first be fixed
arbitrarily large relative to the book size, then the vertex count taken to infinity. -/
theorem book_finite_bound {s K : ℕ} (hf : LinkFree G s) (hK : 2*s+2 ≤ K) :
    (2 * (G.edgeFinset.card : ℝ))^2 ≤
      (Fintype.card V : ℝ) * (((s:ℝ)+1+(s:ℝ)^2/(K:ℝ))/2) *
        ((Fintype.card V : ℝ)^2 + (1+2*(s:ℝ)*(K+1))*(2*G.edgeFinset.card)) := by
  let d (y : V) := (G.degree y : ℝ)
  let S (y : V) := ∑ x ∈ G.neighborFinset y, (zBook G K x y : ℝ)
  let z (y : V) := S y / d y
  let A := ((s:ℝ)+1+(s:ℝ)^2/(K:ℝ))/2
  let Z := ∑ x, ∑ y ∈ G.neighborFinset x, zBook G K x y
  let D := ∑ y, G.degree y
  have hD : D = 2*G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hdc : ∑ y, d y = (D : ℝ) := by simp [D,d]
  have hd (v : V) : 0 ≤ d v := by dsimp [d]; positivity
  have hz₁ (x y : V) : (1:ℝ) ≤ zBook G K x y := by exact_mod_cast Nat.succ_pos _
  have hS₁ (v : V) : d v ≤ S v := by
    calc d v = ∑ _x ∈ G.neighborFinset v, (1 : ℝ) := by simp [d]
         _ ≤ _ := sum_le_sum fun _ _ => hz₁ _ _
  have hz (v : V) : 0 ≤ z v := div_nonneg ((hd _).trans (hS₁ _)) (hd _)
  have hpos (v : V) (hv : 0 < d v) : 0 < z v := div_pos (hv.trans_le (hS₁ v)) hv
  have hd0 (v : V) (hv : d v = 0) : G.neighborFinset v = ∅ := by
    change (G.degree v : ℝ) = 0 at hv
    exact card_eq_zero.mp (by rw [G.card_neighborFinset_eq_degree]; exact_mod_cast hv)
  have hdS : ∑ v, d v * z v = (Z:ℝ) := by
    calc _ = ∑ v, S v := by
               refine sum_congr rfl fun v _ => ?_
               by_cases hv : d v = 0
               · simp [z,hv,S,hd0 v hv]
               · dsimp [z]; field_simp
         _ = (Z:ℝ) := by
               have he := sum_adj_swap G (fun x y => (zBook G K x y : ℝ))
               simpa [S,Z] using he.symm
  have hb : (2*(K:ℝ))*(Z:ℝ) ≤ (((s:ℝ)+1)*(K:ℝ)+(s:ℝ)^2)*(D:ℝ) := by
    exact_mod_cast total_z_mul G hf hK
  have hk : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hav : ∑ v, d v * z v ≤ A * ∑ v, d v := by
    rw [hdS, hdc]
    apply le_of_mul_le_mul_right (a := 2*(K:ℝ)) _ (by positivity)
    calc (Z:ℝ)*(2*(K:ℝ)) ≤ (((s:ℝ)+1)*(K:ℝ)+(s:ℝ)^2)*(D:ℝ) := by rwa [mul_comm] at hb
         _ = A*(D:ℝ)*(2*(K:ℝ)) := by dsimp [A]; field_simp
  have hj := weightedHarmonic_aux univ d z (fun v _ => hd v) (fun v _ => hz v) (fun v _ => hpos v) hA hav
  have heach (y : V) : d y ^ 2 / z y ≤ ∑ x ∈ G.neighborFinset y, d y / (zBook G K x y : ℝ) := by
    have hcs := Finset.sq_sum_div_le_sum_sq_div (G.neighborFinset y) (fun _ => (1:ℝ))
      (g := fun x => (zBook G K x y : ℝ)) (fun x _ => zero_lt_one.trans_le (hz₁ x y))
    calc
      _ = d y * (d y ^ 2 / S y) := by dsimp [z]; rw [div_div_eq_mul_div]; ring
      _ ≤ d y * ∑ x ∈ G.neighborFinset y, (1:ℝ)/(zBook G K x y : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (hd y)
            simpa [d,S] using hcs
      _ = _ := by rw [mul_sum]; congr! 1 with x; ring
  have hs := sum_le_sum (s := univ) (fun y _ => heach y)
  rw [hdc, Finset.card_univ] at hj
  have hw := wedge_budget G (K := K) hf
  have hfinal := hj.trans <| mul_le_mul_of_nonneg_left (hs.trans hw) (mul_nonneg (Nat.cast_nonneg _) hA)
  simpa only [hD, Nat.cast_mul, Nat.cast_ofNat, D] using hfinal

end E713
