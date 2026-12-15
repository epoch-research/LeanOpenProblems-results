import Submission.Hex
import Submission.Leaf

/-!
## Upper bound for the hexagon

In a hexagon-free graph, a subset of a neighborhood expands by a factor
comparable to the minimum degree. We apply this twice, separating the
second layer according to a choice of parent in the first layer.
-/

open SimpleGraph Finset Filter Asymptotics

namespace Erdos713

section Expansion

variable {V : Type*} {G : SimpleGraph V}

private lemma hex_inj_three {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Function.Injective ![x, y, z] := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm] at h ⊢

/-- Close the path `a-y-w-z-b` through the common neighbor `x` of its endpoints. -/
private lemma hex_of_path {x a y w z b : V}
    (hxa : G.Adj x a) (hay : G.Adj a y) (hwy : G.Adj w y)
    (hwz : G.Adj w z) (hbz : G.Adj b z) (hxb : G.Adj x b)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hwa : w ≠ a) (hwb : w ≠ b) (hab : a ≠ b)
    (hxw : x ≠ w) (hby : b ≠ y) (haz : a ≠ z) : hexGraph ⊑ G := by
  refine contains_hex ![x, y, z] ![w, b, a] (hex_inj_three hxy hxz hyz)
    (hex_inj_three hwb hwa hab.symm) ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hxw, hxb.ne, hxa.ne, hwy.ne.symm, hby.symm, hay.ne.symm,
        hwz.ne.symm, hbz.ne.symm, haz.symm]
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      first | exact (h rfl).elim | exact hxb | exact hxa | exact hwy.symm |
        exact hay.symm | exact hwz.symm | exact hbz.symm

private lemma hex_fresh {S : Finset V} (h : 3 < S.card) (u v w : V) :
    ∃ a ∈ S, a ≠ u ∧ a ≠ v ∧ a ≠ w := by
  classical
  have he : ({u,v,w} : Finset V).card ≤ 3 :=
    (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))
  obtain ⟨a,ha,hn⟩ := exists_mem_notMem_of_card_lt_card (he.trans_lt h)
  exact ⟨a,ha,by simpa using hn⟩

/-- In `S ⊆ N(x)`, each `w ∈ S` has at most one neighbor other than `x`
with more than three neighbors in `S`. This also works if `y` or `z` belongs to `S`. -/
private lemma hex_heavy_unique [DecidableRel G.Adj] (hf : hexGraph.Free G)
    {S : Finset V} {x w y z : V} (hS : ∀ a ∈ S, G.Adj x a) (hw : w ∈ S)
    (hwy : G.Adj w y) (hwz : G.Adj w z) (hxy : x ≠ y) (hxz : x ≠ z)
    (hy : 3 < (S.bipartiteBelow G.Adj y).card)
    (hz : 3 < (S.bipartiteBelow G.Adj z).card) : y = z := by
  by_contra hyz
  obtain ⟨a,ha,haw,haz,_⟩ := hex_fresh hy w z x
  obtain ⟨b,hb,hbw,hby,hba⟩ := hex_fresh hz w y a
  obtain ⟨ha,hay⟩ := (mem_bipartiteBelow _).mp ha
  obtain ⟨hb,hbz⟩ := (mem_bipartiteBelow _).mp hb
  exact hf (hex_of_path (hS a ha) hay hwy hwz hbz (hS b hb) hxy hxz hyz
    haw.symm hbw.symm hba.symm (hS w hw).ne hby haz)

variable [Fintype V]

open scoped Classical in
/-- Expand a subset of a neighborhood while avoiding a small exceptional set `E`. -/
private lemma hex_expand (hf : hexGraph.Free G) {k : ℕ}
    (hd : ∀ v ∈ G.support, 4 * k + 2 ≤ G.degree v)
    {x : V} {S E : Finset V} (hS : ∀ a ∈ S, G.Adj x a) (hx : x ∈ E)
    (hE : E.card ≤ k + 1) :
    ∃ T : Finset V, S.card * k ≤ T.card ∧ ∀ y ∈ T, y ∉ E ∧ ∃ a ∈ S, G.Adj a y := by
  let T := univ.filter fun y => y ∉ E ∧ (∃ a ∈ S, G.Adj a y) ∧
    (S.bipartiteBelow G.Adj y).card ≤ 3
  refine ⟨T, ?_, fun y hy => ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < 3 by decide)
    rw [Nat.mul_assoc]
    refine card_mul_le_card_mul G.Adj ?_ (fun y hy => (mem_filter.mp hy).2.2.2)
    intro w hw
    let N := G.neighborFinset w \ E
    let U := N.filter fun y => 3 < (S.bipartiteBelow G.Adj y).card
    have hn {y : V} (hy : y ∈ N) : G.Adj w y ∧ y ∉ E := by
      simpa [N] using hy
    have hu : U.card ≤ 1 := by
      apply card_le_one_iff.mpr
      intro y z hy hz
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      exact hex_heavy_unique hf hS hw (hn hy).1 (hn hz).1
        (fun e => (hn hy).2 (e ▸ hx)) (fun e => (hn hz).2 (e ▸ hx)) hy' hz'
    have hi : N \ U ⊆ T.bipartiteAbove G.Adj w := by
      intro y hy
      obtain ⟨hyn,hyu⟩ := mem_sdiff.mp hy
      obtain ⟨hwy,hye⟩ := hn hyn
      refine (mem_bipartiteAbove _).mpr ⟨mem_filter.mpr
        ⟨mem_univ _, hye, ⟨w,hw,hwy⟩, ?_⟩, hwy⟩
      exact le_of_not_gt fun h => hyu (mem_filter.mpr ⟨hyn,h⟩)
    have hdeg := hd w (G.mem_support.mpr ⟨x,(hS w hw).symm⟩)
    have he : G.degree w - E.card ≤ N.card := by
      rw [← card_neighborFinset_eq_degree]; exact le_card_sdiff ..
    have he' := le_card_sdiff U N
    exact (show k * 3 ≤ (N \ U).card by omega).trans (card_le_card hi)
  · exact ⟨(mem_filter.mp hy).2.1, (mem_filter.mp hy).2.2.1⟩

open scoped Classical in
/-- The `k` selected first neighbors give at least `k²` second neighbors.
Assign each of these a parent, and expand the resulting fibers separately.
Two distinct fibers cannot reach a common vertex outside the exceptional set. -/
private lemma hex_volume (hf : hexGraph.Free G) {k : ℕ}
    (hd : ∀ v ∈ G.support, 4 * k + 2 ≤ G.degree v) (hG : G ≠ ⊥) :
    k ^ 3 ≤ Fintype.card V := by
  obtain ⟨x,v,hxv⟩ := ne_bot_iff_exists_adj.mp hG
  have : Nonempty V := ⟨x⟩
  have hdx := hd x (G.mem_support.mpr ⟨v,hxv⟩)
  obtain ⟨A,ha,hcard⟩ := exists_subset_card_eq (show k ≤ (G.neighborFinset x).card by
    rw [card_neighborFinset_eq_degree]; omega)
  let E := insert x A
  have hx : x ∈ E := mem_insert_self ..
  have hE : E.card ≤ k + 1 := (card_insert_le x A).trans (by rw [hcard])
  have hA (a : V) (h : a ∈ A) : G.Adj x a := (G.mem_neighborFinset x a).mp (ha h)
  obtain ⟨B,hB,hmem⟩ := hex_expand hf hd hA hx hE
  have hpar : ∀ y ∈ B, ∃ a ∈ A, G.Adj a y := fun y hy => (hmem y hy).2
  choose! p hp hpa using hpar
  let S (a : V) := B.filter fun y => p y = a
  have hs (a y : V) (hy : y ∈ S a) : G.Adj a y := by
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    rw [← he]; exact hpa y hy
  have hexp (a : V) (ha : a ∈ A) := hex_expand hf hd (hs a) (mem_insert_of_mem ha) hE
  choose! C hC hmemC using hexp
  have hdj : (A : Set V).PairwiseDisjoint C := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro w hwa hwb
    obtain ⟨hw,y,hy,hyw⟩ := hmemC a ha w hwa
    obtain ⟨_,z,hz,hzw⟩ := hmemC b hb w hwb
    have hyE := (hmem y (mem_filter.mp hy).1).1
    have hzE := (hmem z (mem_filter.mp hz).1).1
    have haE : a ∈ E := mem_insert_of_mem ha
    have hbE : b ∈ E := mem_insert_of_mem hb
    have hne {u t : V} (hu : u ∈ E) (ht : t ∉ E) : u ≠ t := fun e => ht (e ▸ hu)
    have hyz : y ≠ z := fun e => hab ((mem_filter.mp hy).2.symm.trans
      ((congrArg p e).trans (mem_filter.mp hz).2))
    exact hf (hex_of_path (hA a ha) (hs a y hy) hyw.symm hzw.symm (hs b z hz) (hA b hb)
      (hne hx hyE) (hne hx hzE) hyz (hne haE hw).symm (hne hbE hw).symm hab
      (hne hx hw) (hne hbE hyE) (hne haE hzE))
  have hsum : B.card = ∑ a ∈ A, (S a).card :=
    card_eq_sum_card_fiberwise (f := p) (fun y hy => hp y hy)
  calc
    _ = A.card * k * k := by rw [hcard]; ring
    _ ≤ B.card * k := Nat.mul_le_mul_right _ hB
    _ = ∑ a ∈ A, (S a).card * k := by rw [hsum, sum_mul]
    _ ≤ ∑ a ∈ A, (C a).card := sum_le_sum hC
    _ = (A.biUnion C).card := (card_biUnion hdj).symm
    _ ≤ _ := card_le_univ _

end Expansion

open scoped Classical in
/-- At order less than `(k+1)³` the host becomes empty upon pruning at threshold `4(k+1)+2`. -/
private lemma hex_upper_cubes (k : ℕ) {n : ℕ} (hn : n < (k+1)^3) :
    extremalNumber n hexGraph ≤ (4 * (k + 1) + 2) * n := by
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  intro G _ hf
  obtain ⟨J,hj,he,hd⟩ := prune_host G (4 * (k + 1) + 2)
  have hJ : hexGraph.Free J := fun h => hf (h.mono_right hj)
  have hb : J = ⊥ := by
    by_contra hJne
    have ht := hex_volume hJ hd hJne
    rw [Fintype.card_fin] at ht
    exact (not_lt_of_ge ht) hn
  have hz : J.edgeFinset = ∅ := by ext a; simp only [mem_edgeFinset, hb]; simp
  rw [hz,card_empty,zero_add] at he
  convert! he using 5

/-- Uniform version suitable for subsequences of arbitrary orders. -/
theorem hex_bound (n : ℕ) (hn : 0 < n) :
    extremalNumber n hexGraph ^ 3 ≤ 1000 * n ^ 4 := by
  have h : ∃ k : ℕ, n < (k+1)^3 := ⟨n,lt_of_lt_of_le (Nat.lt_succ_self _)
    (Nat.le_self_pow (by decide) _)⟩
  let k := Nat.find h
  have hk : n < (k+1)^3 := Nat.find_spec h
  have hpos : 0 < k := by
    by_contra! ht
    rw [Nat.eq_zero_of_le_zero ht] at hk
    norm_num at hk
    omega
  have hk' : k^3 ≤ n := by
    by_contra! ht
    have : k ≤ k-1 := Nat.find_min' h (m := k-1) (by simpa [Nat.sub_add_cancel hpos] using ht)
    omega
  have hb : extremalNumber n hexGraph ≤ (10*k) * n :=
    (hex_upper_cubes k hk).trans (Nat.mul_le_mul_right _ (by omega))
  calc
    _ ≤ (10 * k * n) ^ 3 := Nat.pow_le_pow_left hb _
    _ = 1000 * k^3 * n^3 := by ring
    _ ≤ 1000 * n * n^3 := by gcongr
    _ = _ := by ring

/-- Every subgraph of the hexagon with a power law has exponent at most `4/3`. -/
theorem upper_exponent_hex {q : ℕ} {H : SimpleGraph (Fin q)} {c α : ℝ}
    (h : H ⊑ hexGraph) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) : α * 3 ≤ 4 := by
  have hu : α * ((3 : ℕ) : ℝ) ≤ ((4 : ℕ) : ℝ) := by
    apply upper_of_monomial hc hf (C := 1000)
    apply Eventually.frequently
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.rpow_natCast]
    have hm : extremalNumber n H ^ 3 ≤ 1000 * n ^ 4 :=
      (Nat.pow_le_pow_left h.extremalNumber_le _).trans (hex_bound n hn)
    exact_mod_cast hm
  simpa using hu

end Erdos713
