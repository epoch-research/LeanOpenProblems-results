import Submission.RichLeft3
import Submission.RichCross14

/-! # The two single-label hit counts on bag-constrained five-walks

The middle dart is `a → b`; the sampled witnesses are `x ∈ bag A a` and
`y ∈ bag B b`. Footprints are always read **root first**, as `F a x` or
`F b y`. In the unrestricted left-arm count the second walk step goes
`x → a`. The right-arm count uses the very same majorant with endpoints
`B,A`. This does not transpose `F` and needs neither symmetry of the
footprints nor a bipartition. All sums count repeated-vertex walks too.
-/

namespace Erdos713.Rich

open Finset SimpleGraph Diffuse Filter

variable {V W : Type*} [Fintype V] [DecidableEq W]
  (J : SimpleGraph V) [DecidableRel J.Adj] (bag : V → V → Finset V) (F : V → V → Finset W)

/-- Count the ordered witnesses hitting `w` on side `false` (left) or `true` (right). -/
def sideHit (A B : V) (w : W) (side : Bool) : ℕ :=
  ∑ a, ∑ b, if J.Adj a b then
    ((bag A a ×ˢ bag B b).filter fun z => if side = false then w ∈ F a z.1 else w ∈ F b z.2).card
  else 0

/-- Exact middle-dart sum, without a cut or a factor of two. -/
theorem sideHit_eq_sum_darts (A B : V) (w : W) (side : Bool) :
    sideHit J bag F A B w side = ∑ d : J.Dart, ((bag A d.fst ×ˢ bag B d.snd).filter
      fun z => if side = false then w ∈ F d.fst z.1 else w ∈ F d.snd z.2).card := by
  rw [sum_dart_ends J (fun a b => ((bag A a ×ˢ bag B b).filter
    fun z => if side = false then w ∈ F a z.1 else w ∈ F b z.2).card)]
  simp only [sideHit, neighborFinset_eq_filter, sum_filter]

/-- Factoring the product filter is exact, even before imposing bag validity. -/
theorem sideHit_false_eq_leftJ (A B : V) (w : W) :
    sideHit J bag F A B w false = leftJ J bag F A B w := by
  simp only [sideHit, leftJ, if_true]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [filter_product_left (fun x => w ∈ F a x), card_product]

/-- Reversing the walk exchanges the endpoints and witnesses, but preserves
root-first reading of the right-hand flag `F b y` as a left-hand flag. -/
theorem sideHit_true_eq_leftJ_swap (A B : V) (w : W) :
    sideHit J bag F A B w true = leftJ J bag F B A w := by
  simp only [sideHit, leftJ, Bool.true_eq_false, if_false]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [filter_product_right (fun y => w ∈ F b y), card_product, Nat.mul_comm]
  simp only [J.adj_comm a b]

/-- Endpoint-swap equality directly in the product-filter interface. -/
theorem sideHit_true_eq_false_swap (A B : V) (w : W) :
    sideHit J bag F A B w true = sideHit J bag F B A w false := by
  rw [sideHit_true_eq_leftJ_swap, sideHit_false_eq_leftJ]

section Mass
variable [Fintype W]

/-- Maximizing separately at each endpoint pair and summing costs exactly the
same on either side. This is equality for the *constrained* count. -/
theorem sum_sup_sideHit_eq_leftJ (side : Bool) :
    (∑ A, ∑ B, univ.sup (fun w => sideHit J bag F A B w side)) =
      ∑ A, ∑ B, univ.sup (leftJ J bag F A B) := by
  cases side with
  | false => simp only [sideHit_false_eq_leftJ]
  | true => simp only [sideHit_true_eq_leftJ_swap]; exact sum_comm

/-- The sum of the two side maxima is exactly twice the single-arm mass;
there is no factor for the number of labels. -/
theorem sum_sup_both_sideHit_eq :
    (∑ A, ∑ B, ((univ.sup fun w => sideHit J bag F A B w false) +
      (univ.sup fun w => sideHit J bag F A B w true))) =
      2 * ∑ A, ∑ B, univ.sup (leftJ J bag F A B) := by
  simp only [sum_add_distrib, sum_sup_sideHit_eq_leftJ, two_mul]

end Mass

variable [DecidableEq V] (hbag : ∀ A a x, x ∈ bag A a → J.Adj A x ∧ J.Adj a x)

include hbag in
/-- Pointwise domination, with `J.Dart` indexed root first (`a,x`) and
walk endpoints of that step reversed to `(x,a)`. -/
theorem sideHit_false_le_labeled (A B : V) (w : W) :
    sideHit J bag F A B w false ≤ labeledCount J univ
      (fun d : J.Dart => (d.snd, d.fst)) (fun d => F d.fst d.snd) A B w := by
  rw [sideHit_false_eq_leftJ]
  exact leftJ_le_labeled J bag F hbag A B w

include hbag in
/-- The identical all-dart majorant at `(B,A)` works on the right. -/
theorem sideHit_true_le_labeled (A B : V) (w : W) :
    sideHit J bag F A B w true ≤ labeledCount J univ
      (fun d : J.Dart => (d.snd, d.fst)) (fun d => F d.fst d.snd) B A w := by
  rw [sideHit_true_eq_leftJ_swap]
  exact leftJ_le_labeled J bag F hbag B A w

/-- Equivalently index the masked walk step in traversal order `(x,a)`.
Then the palette on that dart must be `F d.snd d.fst`. -/
theorem labeledCount_rootFirst_eq_toProd (A B : V) (w : W) :
    labeledCount J univ (fun d : J.Dart => (d.snd, d.fst)) (fun d => F d.fst d.snd) A B w =
      labeledCount J (univ : Finset J.Dart) Dart.toProd (fun d => F d.snd d.fst) A B w := by
  simp only [labeledCount, carrying, sum_filter]
  exact Fintype.sum_equiv (Dart.symm_involutive.toPerm : Equiv.Perm J.Dart) _ _ (fun _ => rfl)

omit [DecidableEq V] in
/-- With all darts available, the carrying-spine mass is invariant under
reindexing by dart reversal; individual dart palettes need not agree. -/
theorem card_carrying_swap (w : W) :
    (carrying (univ : Finset J.Dart) (fun d => F d.snd d.fst) w).card =
      (carrying (univ : Finset J.Dart) (fun d => F d.fst d.snd) w).card := by
  simp only [carrying, card_filter]
  exact Fintype.sum_equiv (Dart.symm_involutive.toPerm : Equiv.Perm J.Dart) _ _ (fun _ => rfl)

/-- For vertex footprints the load in traversal order is the very same
oriented load used in the cross-arm estimate. -/
theorem card_carrying_eq_dartFlagLoad (F : V → V → Finset V) (w : V) :
    (carrying (univ : Finset J.Dart) (fun d => F d.snd d.fst) w).card = dartFlagLoad J F w :=
  (card_carrying_swap J F w).trans (dartFlagLoad_eq_card_filter J F w).symm

section Majorants
variable [Fintype W]
include hbag

/-- Transfer any bound for the total maximum of the unrestricted count, with
identical endpoint order on the RHS for either input side. -/
theorem sum_sup_sideHit_le_labeled (side : Bool) :
    (∑ A, ∑ B, univ.sup fun w => sideHit J bag F A B w side) ≤
      ∑ A, ∑ B, univ.sup (labeledCount J univ (fun d : J.Dart => (d.snd, d.fst))
        (fun d => F d.fst d.snd) A B) := by
  rw [sum_sup_sideHit_eq_leftJ]
  exact sum_le_sum fun A _ => sum_le_sum fun B _ =>
    sup_mono_fun fun w _ => leftJ_le_labeled J bag F hbag A B w

/-- Finite polynomial bound specialized to all ordered darts. The size bound
is only on actual darts, and the load counts actual *oriented* spines. -/
theorem sum_sup_sideHit_sq_le (side : Bool) {n P L Δ R : ℕ} (hn : Fintype.card V ≤ n)
    (hp : ∀ d : J.Dart, (F d.fst d.snd).card ≤ P)
    (hl : ∀ w, (univ.filter fun d : J.Dart => w ∈ F d.fst d.snd).card ≤ L)
    (hd : J.maxDegree ≤ Δ) (hr : ∀ u, coRowSq J u ≤ R) :
    (∑ A, ∑ B, univ.sup fun w => sideHit J bag F A B w side)^2 ≤
      n^2 * ((2 * J.edgeFinset.card) * P * L * Δ^3 * R) := by
  refine (Nat.pow_le_pow_left (sum_sup_sideHit_le_labeled J bag F hbag side) 2).trans ?_
  exact labeledMax_sum_sq_le J univ (fun d : J.Dart => (d.snd, d.fst)) (fun d => F d.fst d.snd)
    hn (by rw [card_univ, J.dart_card_eq_twice_card_edges]) (fun d _ => hp d) hl hd hr

end Majorants

/-- Uniformity in graphs, bags, and *both* sides with a single threshold in `n`.
Use `W := V` for vertex footprints. -/
theorem eventually_sum_sup_sideHit.{u,v} (h P : ℕ) {K L ε : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (J : SimpleGraph V) [DecidableRel J.Adj], Fintype.card V ≤ n →
      (completeBipartiteGraph (Fin h) (Fin h)).Free J → (J.maxDegree : ℝ) ≤ K * Real.sqrt n →
      ∀ {W : Type v} [Fintype W] [DecidableEq W] (bag : V → V → Finset V) (F : V → V → Finset W),
        (∀ A a x, x ∈ bag A a → J.Adj A x ∧ J.Adj a x) →
        (∀ d : J.Dart, (F d.fst d.snd).card ≤ P) →
        (∀ w, ((univ.filter fun d : J.Dart => w ∈ F d.fst d.snd).card : ℝ) ≤ L * Real.sqrt n) →
        ∀ side : Bool, ((∑ A, ∑ B, univ.sup fun w => sideHit J bag F A B w side : ℕ) : ℝ) ≤
          ε * (n : ℝ)^3 * Real.sqrt n := by
  filter_upwards [eventually_leftJ.{u,v} h P hK hL he] with n hn V _ _ J _ hv hf hd W _ _ bag F hb hp hl side
  rw [sum_sup_sideHit_eq_leftJ]
  exact hn J hv hf hd bag F hb hp hl

/-- The numerical budget for the avoiding oracle: four cross tests and two
witnesses on each of the two sides, with at most `Q` forbidden labels. Here
`Q` is fixed before `n` and the labels are host vertices. The theorem only
estimates counts; it needs no palette selection or nonempty-bag assumption. -/
theorem eventually_hit_budget.{u} (h P Q : ℕ) {K L ε : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (J : SimpleGraph V) [DecidableRel J.Adj], Fintype.card V ≤ n →
      (completeBipartiteGraph (Fin h) (Fin h)).Free J → (J.maxDegree : ℝ) ≤ K * Real.sqrt n →
      ∀ (bag F : V → V → Finset V), (∀ A a x, x ∈ bag A a → J.Adj A x ∧ J.Adj a x) →
        (∀ d : J.Dart, (F d.fst d.snd).card ≤ P) → (∀ w, (dartFlagLoad J F w : ℝ) ≤ L * Real.sqrt n) →
        ((4 * (∑ A, ∑ B, crossJ J bag F A B) + 2 * Q *
          (∑ A, ∑ B, ((univ.sup fun w => sideHit J bag F A B w false) +
            (univ.sup fun w => sideHit J bag F A B w true))) : ℕ) : ℝ) ≤ ε * (n : ℝ)^3 * Real.sqrt n := by
  let c : ℝ := 4 + 4 * (Q : ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  let η := ε / c
  have hη : 0 < η := div_pos he hc
  filter_upwards [eventually_sum_crossJ_le.{u} K L hη, eventually_leftJ.{u,u} h P hK hL hη]
    with n hcross hleft V _ _ J _ hv hf hd bag F hb hp hl
  have hx := hcross J bag F hv hb hd hl
  have hm := hleft J hv hf hd bag F hb hp (fun w => by simpa only [dartFlagLoad_eq_card_filter] using hl w)
  rw [sum_sup_both_sideHit_eq]
  push_cast at hm ⊢
  calc
    _ ≤ 4 * (η * (n : ℝ)^3 * Real.sqrt n) + 2 * Q * (2 * (η * (n : ℝ)^3 * Real.sqrt n)) := by gcongr
    _ = (η * c) * (n : ℝ)^3 * Real.sqrt n := by dsimp [c]; ring
    _ = _ := by rw [show η * c = ε from div_mul_cancel₀ _ hc.ne']

end Erdos713.Rich
