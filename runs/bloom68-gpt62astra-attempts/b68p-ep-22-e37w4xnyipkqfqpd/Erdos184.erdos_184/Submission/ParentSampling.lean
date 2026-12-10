import Submission.ParentNumerics
import Submission.Route

/-! # A simultaneous two-reservoir sample

Use just two singleton labels of a full uniform coloring. A union bound pays
for two cuts, two sizes, and two row tests for each *actual* sender. The number
of senders is bounded by `|S|` even in a much larger ambient type.
-/
namespace EG.Parent
noncomputable section
open Finset Hierarchy
variable {V : Type*} [DecidableEq V]

/-- The interface between random sampling and deterministic closure. -/
structure Reservoirs (F : Edges V) (C T : Finset V) (r : V → Finset V) (L : ℝ) where
  A : Finset V
  B : Finset V
  a_sub : A ⊆ C
  b_sub : B ⊆ C
  disj : Disjoint A B
  small : sz A + sz B ≤ sz C / L
  routerA : Router F A (load L)
  routerB : Router F B (load L)
  rows : ∀ x ∈ T, 4 ≤ (r x ∩ A).card ∧ 4 ≤ (r x ∩ B).card

private theorem exp_budget {n : ℕ} (hn : 0 < n) :
    Real.exp (-20*logOrder n) = Random.failBound n := by
  simpa only [Nat.cast_ofNat,Random.logOrder,Hierarchy.logOrder,Random.failBound] using Random.exp_neg_logOrder hn 20

variable [Fintype V]

private theorem row_tail {m n : ℕ} [NeZero m] (Z : Finset V) (i : Fin m) (hn : 2 ≤ n)
    (hL : 2 ≤ logOrder n) (hμ : 320 * logOrder n ≤ Random.mean Z {i}) :
    Random.prob (fun ω => ¬ 4 ≤ (Random.sample Z {i} ω).card) ≤ Random.failBound n := by
  refine le_trans ?_ ((Random.prob_lower Z {i} (δ := 1/2) (by norm_num) (by norm_num)).trans ?_)
  · apply Random.prob_mono; intro ω hb
    have hc : (Random.sample Z {i} ω).card < 4 := lt_of_not_ge hb
    have hc' : sz (Random.sample Z {i} ω) < 4 := by
      change ((Random.sample Z {i} ω).card : ℝ) < 4; exact_mod_cast hc
    linarith only [hc',hμ,hL]
  · rw [← exp_budget (by omega : 0 < n)]; apply Real.exp_le_exp.mpr; linarith only [hμ]

private theorem size_tail {m n : ℕ} [NeZero m] (C : Finset V) (i : Fin m) (hn : 2 ≤ n)
    (hμ : 80 * logOrder n ≤ Random.mean C {i}) :
    Random.prob (fun ω => ¬ sz (Random.sample C {i} ω) ≤ 2 * Random.mean C {i}) ≤ Random.failBound n := by
  refine le_trans ?_ ((Random.prob_upper C {i} (δ := 1) (by norm_num) (by norm_num)).trans ?_)
  · apply Random.prob_mono; intro ω hb; norm_num; exact (lt_of_not_ge hb).le
  · rw [← exp_budget (by omega : 0 < n)]; apply Real.exp_le_exp.mpr; linarith only [hμ]

/-- Sampled robust cuts, universal routes, all spoke rows, and both size
bounds from the very same labels. Only row containment and length are used
here: the arrival and orientation constraints are deterministic. -/
theorem choose_reservoirs {E F : Edges V} {S : Finset V}
    (w : Cluster E S (logOrder S.card)) (q : Bounds S.card (logOrder S.card) w.s)
    (hcut : Cut F w.C (kappa (logOrder S.card)) ((w.s:ℝ)/4)) (r : V → Finset V)
    (hr : ∀ x ∈ w.C ∪ w.Y, r x ⊆ w.C ∧ listSize (logOrder S.card) ≤ (r x).card) :
    Nonempty (Reservoirs F w.C (w.C ∪ w.Y) r (logOrder S.card)) := by
  classical
  let L := logOrder S.card
  let m := colors L
  let T := w.C ∪ w.Y
  have hm₂ : 2 ≤ m := q.many
  let : NeZero m := ⟨by omega⟩
  have hm : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let col (i : Fin 2) : Fin m := Fin.castLE hm₂ i
  let Q (i : Fin 2) (ω : V → Fin m) := Random.sample w.C {col i} ω
  have hL : 2 ≤ L := q.log_large
  have hparent : L^3 ≤ sz w.C := q.parent_room.trans w.parent_large
  have hC₂ : 2 ≤ w.C.card := by
    exact_mod_cast (hL.trans ((le_self_pow₀ (by linarith only [hL] : 1 ≤ L) (by decide : 3 ≠ 0)).trans hparent) : (2:ℝ) ≤ w.C.card)
  have hCn := card_le_card w.parent_sub
  have hTn : T.card ≤ S.card := card_le_card (union_subset w.parent_sub (w.listed_sub.trans sdiff_subset))
  have hε : 100*eps L = kappa L := by unfold eps; ring
  have hmean (Z : Finset V) (hZ : L^3 ≤ sz Z) (i : Fin 2) : 320*L ≤ Random.mean Z {col i} := by
    rw [Random.mean,Random.density_singleton]
    exact q.mean_room.trans (mul_le_mul_of_nonneg_left hZ (by positivity))
  -- The two tags on the left are the cut and size tests, respectively;
  -- on the right, each sender (including each listed exterior) has a row test.
  let K := (univ : Finset Bool).disjSum T
  let J := K ×ˢ (univ : Finset (Fin 2))
  let P (j : (Bool ⊕ V) × Fin 2) (ω : V → Fin m) : Prop :=
    match j.1 with
    | .inl false => Cut F (Q j.2 ω) (eps L) (sampledTol L w.s)
    | .inl true => sz (Q j.2 ω) ≤ 2 * Random.mean w.C {col j.2}
    | .inr x => 4 ≤ (Random.sample (r x) {col j.2} ω).card
  have hpoint : ∀ j ∈ J, Random.prob (fun ω => ¬ P j ω) ≤ Random.failBound S.card := by
    rintro ⟨k,i⟩ hj; rcases k with b | x
    · cases b with
      | false =>
        simpa only [P,Q,sampledTol,Random.density_singleton] using
          Random.prob_not_cut_sample_le F w.C {col i} hC₂ hCn
            (by rw [Random.density_singleton]; exact one_div_pos.mpr hm) q.eps_pos q.eps_small q.tol_pos
            (by rw [Random.density_singleton]; exact q.sample_room) (by rw [hε]; exact hcut)
      | true => exact size_tail w.C (col i) q.order (by linarith only [hmean w.C hparent i,hL])
    · have hx : x ∈ T := inr_mem_disjSum.mp (mem_product.mp hj).1
      exact row_tail _ _ q.order hL (hmean (r x) ((Nat.le_ceil _).trans (Nat.cast_le.mpr (hr x hx).2)) i)
  have hbudget : J.card < (2*S.card)^20 := calc
    _ = (2+T.card)*2 := by simp [J,K]
    _ ≤ (2*S.card)*(2*S.card) := by have := q.order; apply Nat.mul_le_mul <;> omega
    _ = (2*S.card)^2 := (sq _).symm
    _ < _ := Nat.pow_lt_pow_right (by have := q.order; omega) (by decide)
  obtain ⟨ω,good⟩ := Random.exists_all_of_card_lt_budget J P q.order hbudget hpoint
  have ht (k : Bool ⊕ V) (hk : k ∈ K) (i : Fin 2) := good (k,i) (mem_product.mpr ⟨hk,mem_univ i⟩)
  have hrouter (i : Fin 2) : Router F (Q i ω) (load L) :=
    router_of_cut _ _ ((card_le_card (Random.sample_subset _ _ _)).trans hCn) q.load_pos q.load_le
      q.eps_pos (by linarith only [q.eps_small]) q.route_room (ht (.inl false) (by simp [K]) i)
  have hsize (i : Fin 2) : sz (Q i ω) ≤ 2 * (sz w.C / (m:ℝ)) := by
    simpa only [P,Random.mean,Random.density_singleton,one_div_mul_eq_div] using ht (.inl true) (by simp [K]) i
  have h4 : 4*(sz w.C/(m:ℝ)) ≤ sz w.C/L := by
    apply (le_div_iff₀ (by linarith only [hL])).mpr
    calc 4*(sz w.C/(m:ℝ))*L = sz w.C * ((4*L)/(m:ℝ)) := by ring
         _ ≤ sz w.C * 1 := mul_le_mul_of_nonneg_left ((div_le_one hm).mpr q.sparse_colors) (Nat.cast_nonneg _)
         _ = _ := mul_one _
  have hrow (x : V) (hx : x ∈ T) (i : Fin 2) : 4 ≤ (r x ∩ Q i ω).card := by
    change 4 ≤ (r x ∩ Random.sample w.C {col i} ω).card
    rw [Random.inter_sample (hr x hx).1]; exact ht (.inr x) (inr_mem_disjSum.mpr hx) i
  refine ⟨⟨Q 0 ω,Q 1 ω,Random.sample_subset ..,Random.sample_subset ..,?_,?_,hrouter 0,hrouter 1,
    fun x hx => ⟨hrow x hx 0,hrow x hx 1⟩⟩⟩
  · apply disjoint_left.mpr; intro x hx hx'
    have he := (mem_singleton.mp (Random.mem_sample.mp hx).2).symm.trans (mem_singleton.mp (Random.mem_sample.mp hx').2)
    have : (0:ℕ) = 1 := congrArg Fin.val he
    omega
  · linarith only [hsize 0,hsize 1,h4]

end
end EG.Parent
