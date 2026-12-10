import Submission.Regularization

/-!
# Transferring an extremal upper bound through two neighborhood centers

The cut on `X ∪ Y` has only the edges crossing between `X` and `Y`. A maximum
cut retains at least half of every degree. In that bipartite graph, count paths
`a - x - y - b` from one vertex `a`: for some `b`, many middle edges lie in
the cut between `N(a) \ {b}` and `N(b) \ {a}`. The sides are disjoint.
-/

namespace Erdos571.DensifyUpper

open Finset SimpleGraph Erdos571.Reg
open scoped BigOperators

variable {V : Type*}

/-- The edges of `G` between the two sides, with no extra ambient vertices. -/
abbrev cut (G : SimpleGraph V) (X Y : Finset V) : SimpleGraph ↥((X : Set V) ∪ (Y : Set V)) :=
  (G.between (↑X) (↑Y)).induce ((X : Set V) ∪ (Y : Set V))

private def colorCut (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x ≠ c y
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩

open scoped Classical in
/-- Every vertex retains at least half its degree across a maximum cut. -/
private theorem exists_half_cut [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ c : V → Bool, ∀ v, (G.degree v : ℝ) ≤ 2 * (colorCut G c).degree v := by
  classical
  let score (c : V → Bool) := cnt (wt (colorCut G c)) univ univ
  obtain ⟨c, _, hm⟩ := univ.exists_max_image score univ_nonempty
  refine ⟨c, fun v => ?_⟩
  let c' := Function.update c v (!(c v))
  let B := colorCut G c
  let B' := colorCut G c'
  let A : Finset V := univ \ {v}
  have same : cnt (wt B) A A = cnt (wt B') A A := by
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    have hnx : x ≠ v := by simpa [A] using hx
    have hny : y ≠ v := by simpa [A] using hy
    simp [B, B', wt, colorCut, c', Function.update_of_ne hnx, Function.update_of_ne hny]
  have ident (J : SimpleGraph V) : cnt (wt J) univ univ - cnt (wt J) A A =
      2 * deg (wt J) univ v := by
    have h := cnt_sdiff (wt J) (wt_symm J) (show ({v} : Finset V) ⊆ univ from subset_univ _)
    have h0 : cnt (wt J) {v} {v} = 0 := by simp only [cnt, deg, sum_singleton, wt, J.loopless.irrefl, if_false]
    simpa only [A, h0, sub_zero, cnt_singleton_left] using h
  have hcomp : deg (wt G) univ v = deg (wt B) univ v + deg (wt B') univ v := by
    unfold deg
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases hvy : y = v
    · subst y; simp [B, B', wt]
    · by_cases h : G.Adj v y <;> cases hc : c v <;> cases hc2 : c y <;>
        simp [B, B', wt, colorCut, c', hc, hc2, h, Function.update_of_ne hvy]
  have hmax : cnt (wt B') univ univ ≤ cnt (wt B) univ univ := hm c' (mem_univ _)
  rw [← deg_wt_univ G v, ← deg_wt_univ (colorCut G c) v]
  change deg (wt G) univ v ≤ 2 * deg (wt B) univ v
  linarith only [hmax, hcomp, ident B, ident B', same]

open scoped Classical in
/-- Count the three-edge walks `a-x-y-b` with no immediate backtrack, either by
endpoint `b` or by the first two steps `a-x-y`. -/
private theorem walk_reindex [Fintype V] (B : SimpleGraph V) [DecidableRel B.Adj] (a : V) :
    (∑ b, cnt (wt B) ((B.neighborFinset a).erase b) ((B.neighborFinset b).erase a)) =
      ∑ x ∈ B.neighborFinset a, ∑ y ∈ (B.neighborFinset x).erase a,
        (((B.neighborFinset y).erase x).card : ℝ) := by
  classical
  let F (x y b : V) : ℝ := if b ∈ (B.neighborFinset y).erase x then 1 else 0
  have fixed (b : V) : cnt (wt B) ((B.neighborFinset a).erase b) ((B.neighborFinset b).erase a) =
      ∑ x ∈ B.neighborFinset a, ∑ y ∈ (B.neighborFinset x).erase a, F x y b := by
    rw [cnt, ← filter_ne' (B.neighborFinset a) b, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x = b
    · subst x; simp [F]
    · rw [if_pos hx]
      simp only [deg, wt, F, sum_boole]
      rw [@sum_boole V ℝ _ (fun y => B.Adj x y) (fun _ => Classical.propDecidable _) _]
      congr 2
      ext y
      simp only [mem_filter, mem_erase, mem_neighborFinset]
      rw [B.adj_comm b y]
      tauto
  calc
    _ = ∑ b, ∑ x ∈ B.neighborFinset a, ∑ y ∈ (B.neighborFinset x).erase a, F x y b :=
      sum_congr rfl (fun b _ => fixed b)
    _ = ∑ x ∈ B.neighborFinset a, ∑ b, ∑ y ∈ (B.neighborFinset x).erase a, F x y b := sum_comm
    _ = ∑ x ∈ B.neighborFinset a, ∑ y ∈ (B.neighborFinset x).erase a, ∑ b, F x y b :=
      sum_congr rfl (fun x _ => sum_comm)
    _ = _ := by simp only [F, sum_ite_mem_eq, sum_const, nsmul_eq_mul, mul_one]

open scoped Classical in
private theorem exists_many_paths [Fintype V] (B : SimpleGraph V) [DecidableRel B.Adj]
    (a : V) (p : ℝ) (hp : 0 ≤ p) (hdeg : ∀ x y, p ≤ (((B.neighborFinset x).erase y).card : ℝ)) :
    ∃ b, p ^ 3 ≤ (Fintype.card V : ℝ) *
      cnt (wt B) ((B.neighborFinset a).erase b) ((B.neighborFinset b).erase a) := by
  classical
  let f (b : V) := cnt (wt B) ((B.neighborFinset a).erase b) ((B.neighborFinset b).erase a)
  have ineq (x : V) : p ^ 2 ≤ ∑ y ∈ (B.neighborFinset x).erase a,
      (((B.neighborFinset y).erase x).card : ℝ) := calc
    _ ≤ (((B.neighborFinset x).erase a).card : ℝ) * p := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right (hdeg x a) hp
    _ = ∑ _ ∈ (B.neighborFinset x).erase a, p := by simp
    _ ≤ _ := sum_le_sum fun y _ => hdeg y x
  have hsum : p ^ 3 ≤ ∑ b, f b := by
    dsimp only [f]
    rw [walk_reindex]
    calc
      _ ≤ ((B.neighborFinset a).card : ℝ) * p ^ 2 := by
        rw [pow_succ' p 2]
        exact mul_le_mul_of_nonneg_right ((hdeg a a).trans (Nat.cast_le.mpr card_erase_le)) (sq_nonneg _)
      _ = ∑ _ ∈ B.neighborFinset a, p ^ 2 := by simp
      _ ≤ _ := sum_le_sum fun x _ => ineq x
  obtain ⟨b, _, hb⟩ := univ.exists_max_image f (univ_nonempty_iff.mpr ⟨a⟩)
  exact ⟨b, hsum.trans (by simpa using (sum_le_sum fun i hi => hb i hi))⟩

open scoped Classical in
private theorem cnt_le_cut [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    cnt (wt G) X Y ≤ 2 * ((cut G X Y).edgeFinset.card : ℝ) := by
  classical
  let J := G.between (↑X) (↑Y)
  let S := (X : Set V) ∪ (Y : Set V)
  have same : cnt (wt G) X Y = cnt (wt J) X Y := by
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    have h : J.Adj x y ↔ G.Adj x y := ⟨fun e => e.1, fun e => ⟨e, Or.inl ⟨hx, hy⟩⟩⟩
    simp [wt, h]
  have mem (x : V) : x ∈ X ∪ Y ↔ x ∈ S := Finset.mem_union
  rw [same, ← cnt_univ (cut G X Y)]
  apply (cnt_mono (wt J) (wt_nonneg J) (subset_union_left (s₂:=Y)) (subset_union_right (s₁:=X))).trans_eq
  unfold cnt deg
  rw [sum_subtype (p:=fun v => v ∈ S) (X ∪ Y) mem]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_subtype (p:=fun v => v ∈ S) (X ∪ Y) mem]
  exact sum_congr rfl fun y _ => rfl

/-- Two distinct centers, outside disjoint sides `X,Y`, adjacent to their respective sides. -/
structure Attached (G : SimpleGraph V) (X Y : Finset V) (a b : V) : Prop where
  ne : a ≠ b
  disjoint : Disjoint X Y
  a_out : a ∉ (X : Set V) ∪ (Y : Set V)
  b_out : b ∉ (X : Set V) ∪ (Y : Set V)
  adj_X : ∀ x ∈ X, G.Adj a x
  adj_Y : ∀ y ∈ Y, G.Adj b y

private lemma bool_eq_of_ne {u v w : Bool} (hu : u ≠ w) (hv : v ≠ w) : u = v := by
  cases u <;> cases v <;> cases w <;> simp_all

open scoped Classical in
/-- A large minimum degree produces an attached cut with at least `d³/(128 |V|)`
edges on at most `2D` vertices, where `D` is an upper bound on all degrees. -/
theorem exists_dense_cut [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d D : ℝ) (hd : 4 ≤ d) (hdeg : ∀ v, d ≤ G.degree v ∧ (G.degree v : ℝ) ≤ D) :
    ∃ (X Y : Finset V) (a b : V), Attached G X Y a b ∧
      (X.card : ℝ) + Y.card ≤ 2 * D ∧
      (d/4) ^ 3 ≤ (Fintype.card V : ℝ) * (2 * (cut G X Y).edgeFinset.card) := by
  classical
  obtain ⟨c, hhalf⟩ := exists_half_cut G
  let B := colorCut G c
  have hBG : B ≤ G := fun _ _ h => h.1
  have hlo (v : V) : d / 2 ≤ (B.degree v : ℝ) := by
    have h : (G.degree v : ℝ) ≤ 2 * B.degree v := hhalf v
    linarith only [h, (hdeg v).1]
  have herase (x y : V) : d/4 ≤ (((B.neighborFinset x).erase y).card : ℝ) := by
    have hc : (B.degree x : ℝ) ≤ (((B.neighborFinset x).erase y).card : ℝ) + 1 := by
      rw [← card_neighborFinset_eq_degree]
      by_cases h : y ∈ B.neighborFinset x
      · exact_mod_cast (card_erase_add_one h).symm.le
      · simp [erase_eq_of_notMem h]
    linarith only [hd, hlo x, hc]
  let a := Classical.choice ‹Nonempty V›
  have hp : 0 < d/4 := by linarith
  obtain ⟨b, hmany⟩ := exists_many_paths B a (d/4) hp.le herase
  let X := (B.neighborFinset a).erase b
  let Y := (B.neighborFinset b).erase a
  change (d/4)^3 ≤ (Fintype.card V : ℝ) * cnt (wt B) X Y at hmany
  have hax (x : V) (hx : x ∈ X) : B.Adj a x := (B.mem_neighborFinset _ _).mp (mem_erase.mp hx).2
  have hby (y : V) (hy : y ∈ Y) : B.Adj b y := (B.mem_neighborFinset _ _).mp (mem_erase.mp hy).2
  have hopp : c a ≠ c b := by
    intro he
    have hz : cnt (wt B) X Y = 0 := by
      refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
      have e₁ : c x ≠ c a := Ne.symm (hax x hx).2
      have e₂ : c y ≠ c a := he ▸ Ne.symm (hby y hy).2
      have eqc := bool_eq_of_ne e₁ e₂
      simp [B, colorCut, wt, eqc]
    rw [hz, mul_zero] at hmany
    exact (pow_pos hp 3).not_ge hmany
  have hat : Attached G X Y a b := by
    refine ⟨fun h => hopp (congrArg c h), disjoint_left.mpr (fun {v} hx hy => ?_), ?_, ?_,
      fun x hx => (hax x hx).1, fun y hy => (hby y hy).1⟩
    · exact hopp (bool_eq_of_ne (hax v hx).2 (hby v hy).2)
    · rintro (hx | hy)
      · exact (hax a hx).ne rfl
      · exact notMem_erase _ _ hy
    · rintro (hx | hy)
      · exact notMem_erase _ _ hx
      · exact (hby b hy).ne rfl
  have hsize (v z : V) : (((B.neighborFinset v).erase z).card : ℝ) ≤ D := calc
    _ ≤ (B.degree v : ℝ) := by rw [← card_neighborFinset_eq_degree]; exact_mod_cast card_erase_le
    _ ≤ (G.degree v : ℝ) := Nat.cast_le.mpr (degree_le_of_le hBG)
    _ ≤ _ := (hdeg v).2
  have hcnt : cnt (wt B) X Y ≤ cnt (wt G) X Y := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    by_cases hb : B.Adj x y
    · simp [wt, hb, hBG hb]
    · simp only [wt, if_neg hb]; split <;> norm_num
  refine ⟨X, Y, a, b, hat, ?_, ?_⟩
  · exact (add_le_add (hsize a b) (hsize b a)).trans_eq (two_mul D).symm
  · apply hmany.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact hcnt.trans (cnt_le_cut G X Y)

variable {W W' : Type*}

/-- Structural input to the transfer. Only host types in universe zero are
needed for extremal numbers; the two forbidden graphs can have arbitrary vertex types. -/
def CutExtension (H : SimpleGraph W) (H' : SimpleGraph W') : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (X Y : Finset V) (a b : V),
    Attached G X Y a b → H ⊑ cut G X Y → H' ⊑ G

/-- Use a structural lemma stated for Mathlib's `between` graph on the whole
ambient type rather than on the union of the sides. -/
theorem CutExtension.of_between {H : SimpleGraph W} {H' : SimpleGraph W'}
    (h : ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (X Y : Finset V) (a b : V),
      a ≠ b → Disjoint X Y → a ∉ X → a ∉ Y → b ∉ X → b ∉ Y →
      (∀ v ∈ X, G.Adj a v) → (∀ v ∈ Y, G.Adj b v) → H ⊑ G.between (↑X) (↑Y) → H' ⊑ G) :
    CutExtension H H' := by
  intro V _ G X Y a b ha hold
  exact h G X Y a b ha.ne ha.disjoint (fun hx => ha.a_out (Or.inl hx))
    (fun hy => ha.a_out (Or.inr hy)) (fun hx => ha.b_out (Or.inl hx))
    (fun hy => ha.b_out (Or.inr hy)) ha.adj_X ha.adj_Y (hold.trans ⟨Copy.induce _ _⟩)

private theorem solve_scale {d n K A x : ℝ} (hd : 0 < d) (hn : 0 ≤ n) (hK : 0 < K) (hA : 0 ≤ A)
    (hx : x < 1) (h : (d / 4) ^ 3 ≤ n * (2 * (A * (2 * (K * d)) ^ (1 + x)))) :
    d ≤ (128 * A * (2*K)^(1+x))^(1/(2-x)) * n^(1/(2-x)) := by
  let L := 128 * A * (2*K)^(1+x)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hd' : d^(2-x) ≤ L*n := by
    apply le_of_mul_le_mul_right (a := d^(1+x)) _ (Real.rpow_pos_of_pos hd _)
    rw [← Real.rpow_add hd, show (2-x) + (1+x) = (3:ℝ) by ring]
    rw [← mul_assoc 2 K d, Real.mul_rpow (by positivity) hd.le] at h
    dsimp only [L]
    norm_num only [Real.rpow_ofNat]
    linarith only [h]
  have hroot : d ≤ (L * n)^(1/(2-x)) := by
    rw [one_div]
    exact (Real.le_rpow_inv_iff_of_pos hd.le (mul_nonneg hL hn) (by linarith only [hx])).mpr hd'
  rwa [Real.mul_rpow hL hn] at hroot

/-- Given a uniform edge upper bound for `H`, high almost-regular degree forces
an actual `H` in an attached cut. No extension property is used here. -/
theorem exists_copy_in_cut (H : SimpleGraph W) (x : ℝ) (hx : 0 < x) (hx' : x < 1)
    (A : ℝ) (hA : 0 ≤ A) (hH : ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ A * (n:ℝ)^(1+x))
    (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℝ), (∀ v, d ≤ G.degree v ∧ (G.degree v : ℝ) ≤ K*d) →
      C * (Fintype.card V : ℝ)^(1/(2-x)) < d →
      ∃ (X Y : Finset V) (a b : V), Attached G X Y a b ∧ H ⊑ cut G X Y := by
  classical
  let L := (128*A*(2*K)^(1+x))^(1/(2-x))
  let C := max 4 L
  have h4 : 4 ≤ C := le_max_left _ _
  have hC : 0 ≤ C := (by norm_num : (0:ℝ) ≤ 4).trans h4
  refine ⟨C,hC,?_⟩
  intro V _ _ G _ d hdeg hlarge
  let n : ℝ := Fintype.card V
  have hn : 1 ≤ n := by
    dsimp only [n]
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := V))
  have hs : 0 < 1/(2-x) := one_div_pos.mpr (by linarith)
  have hpow := Real.one_le_rpow hn hs.le
  have hd : 4 ≤ d := (h4.trans (le_mul_of_one_le_right hC hpow)).trans hlarge.le
  obtain ⟨X,Y,a,b,hat,hsize,hmany⟩ := exists_dense_cut G d (K*d) hd hdeg
  refine ⟨X,Y,a,b,hat,?_⟩
  by_contra hfree
  let S := (X : Set V) ∪ (Y : Set V)
  have hsc : Fintype.card ↥S ≤ X.card + Y.card := by
    rw [← Set.toFinset_card]
    simpa only [S, Set.toFinset_union, Finset.toFinset_coe] using card_union_le X Y
  have hv : (Fintype.card ↥S : ℝ) ≤ 2 * (K*d) :=
    (show (Fintype.card ↥S : ℝ) ≤ (X.card : ℝ) + Y.card by exact_mod_cast hsc).trans hsize
  have he : ((cut G X Y).edgeFinset.card : ℝ) ≤ A * (2*(K*d)) ^ (1+x) := calc
    _ ≤ (extremalNumber (Fintype.card ↥S) H : ℝ) := Nat.cast_le.mpr (card_edgeFinset_le_extremalNumber hfree)
    _ ≤ _ := (hH _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hv (by linarith only [hx])) hA)
  have hwalk : (d/4)^3 ≤ n * (2 * (A*(2*(K*d))^(1+x))) :=
    hmany.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by norm_num)) (Nat.cast_nonneg _))
  have hroot : d ≤ L * n^(1/(2-x)) :=
    solve_scale (by linarith only [hd]) (Nat.cast_nonneg _) hK hA hx' hwalk
  exact hlarge.not_ge (hroot.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- Uniform (all `n`, including `n = 0`) extremal upper transfer. -/
theorem upper_bound {H : SimpleGraph W} {H' : SimpleGraph W'} (x : ℝ)
    (hx : 0 < x) (hx' : x < 1) (hext : CutExtension H H') (A : ℝ) (hA : 0 ≤ A)
    (hH : ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ A * (n:ℝ)^(1+x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (extremalNumber n H' : ℝ) ≤ C * (n:ℝ)^(1+1/(2-x)) := by
  apply extremal_upper_of_regular (1/(2-x)) (one_div_pos.mpr (by linarith)) H'
  intro K hK
  obtain ⟨C,hC,hforce⟩ := exists_copy_in_cut H x hx hx' A hA hH K hK
  refine ⟨C,hC,?_⟩
  intro V _ _ G _ d hfree hdeg
  by_contra! hd
  obtain ⟨X,Y,a,b,hat,hold⟩ := hforce G d hdeg hd
  exact hfree (hext G X Y a b hat hold)

open Filter Asymptotics

private theorem uniform_upper_of_isBigO (H : SimpleGraph W) {s : ℝ}
    (h : (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)^s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ C*(n:ℝ)^s := by
  obtain ⟨C,hC,h⟩ := bound_of_isBigO_nat_atTop h
  refine ⟨C,hC,fun n => ?_⟩
  cases n with
  | zero =>
    have hz : extremalNumber 0 H = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [← Fintype.card_fin 0]
      exact (extremalNumber_le_iff H _).mpr fun {G} _ _ => by simpa using G.card_edgeFinset_le_card_choose_two
    rw [hz, Nat.cast_zero]
    positivity
  | succ n =>
    have hpos : 0 < ((n+1:ℕ) : ℝ)^s := Real.rpow_pos_of_pos (by positivity) _
    simpa only [Real.norm_eq_abs, Nat.abs_cast, abs_of_pos hpos] using h (x:=n+1) hpos.ne'

/-- **Upper transfer through a two-center extension.** If every occurrence of `H`
in an attached cut forces `H'` in the host, the exponent goes from `1+x` to
`1+1/(2-x)`. Neither graph is required to be connected or nonempty. -/
theorem upper {H : SimpleGraph W} {H' : SimpleGraph W'} (x : ℝ)
    (hx : 0 < x) (hx' : x < 1) (hext : CutExtension H H')
    (hH : (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] (fun n : ℕ => (n:ℝ)^(1+x))) :
    (fun n : ℕ => (extremalNumber n H' : ℝ)) =O[atTop] (fun n : ℕ => (n:ℝ)^(1+1/(2-x))) := by
  obtain ⟨A,hA,hH'⟩ := uniform_upper_of_isBigO H hH
  obtain ⟨C,_,hC⟩ := upper_bound x hx hx' hext A hA.le hH'
  apply IsBigO.of_bound C <| Filter.Eventually.of_forall fun n => ?_
  simpa only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using hC n

end Erdos571.DensifyUpper
