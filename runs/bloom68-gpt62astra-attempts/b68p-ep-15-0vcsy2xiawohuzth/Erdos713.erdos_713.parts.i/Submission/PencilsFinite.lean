import Submission.PencilsSelect
import Submission.PencilsTrim

/-! # A finite graph-to-Latin-square theorem

The main statement uses `M = Nat.sqrt n`; no divisibility or perfect-square
hypothesis is needed. For a tolerance `t`, it suffices to have edge deficit and
ordered excess at most `t²` in their respective natural units, once `2 ≤ t² M`.
Constants are not optimized.
-/
namespace E713.Pencils
open Finset SimpleGraph Function
open scoped Classical
noncomputable section

/-- Numerical ledger for trimming and selecting. `s` is directed edge count, `e`
ordered excess, `z` one-sided spill, `D` final degree deficit, `U` uncovered pairs. -/
private lemma scale_gap {n m s e z D U h t : ℝ}
    (hn : 0 < n) (hm : 1 ≤ m) (ht : 0 < t) (small : t ≤ 1/1000)
    (large : 2 ≤ t^2*m) (nlo : m^2 ≤ n) (nhi : n ≤ (1+t^2)*m^2)
    (edge : (1-t^2)*n*m ≤ s) (exc : e ≤ 2*t^2*n*m^2)
    (moment : z^2 + n*(2*m*s) ≤ n*(n^2+s+e+n*m^2))
    (trimmed : D+s ≤ n*m + 2*z)
    (uncovered : U+n*m^2 ≤ n^2+2*m*D+n*m+e)
    (budget : 1000*t*n ≤ h) :
    3*m*(h*(n*m+2*e) + 2*n*U + 2*m^2*e) + 3*h*m^2*D < h*n*m^3 := by
  have mpos : 0 < m := by linarith
  have hpos : 0 < h := lt_of_lt_of_le (by positivity) budget
  have ts : t^2 ≤ t := by nlinarith [mul_nonneg ht.le (show 0 ≤ 1-t by linarith)]
  have em := mul_le_mul_of_nonneg_right ts (show 0 ≤ n*m^2 by positivity)
  have ed := mul_le_mul_of_nonneg_right ts (show 0 ≤ n*m by positivity)
  have coef : 0 ≤ n*(2*m-1) := mul_nonneg hn.le (by linarith)
  have zz : z^2 ≤ (3*t*n*m)^2 := by
    have a := mul_le_mul_of_nonneg_left edge coef
    have b := mul_le_mul_of_nonneg_left nhi (sq_nonneg n)
    have c := mul_le_mul_of_nonneg_left exc hn.le
    have d := mul_le_mul_of_nonneg_left large (show 0 ≤ n^2*m by positivity)
    have f : 0 ≤ t^2*n^2*m := by positivity
    have g : 0 ≤ t^2*n^2*m^2 := by positivity
    nlinarith only [moment, a, b, c, d, f, g]
  have zle : z ≤ 3*t*n*m := le_of_sq_le_sq zz (by positivity)
  have dle : D ≤ 7*t*n*m := by nlinarith only [trimmed, zle, edge, ed]
  have ule : U ≤ 18*t*n*m^2 := by
    have a := mul_le_mul_of_nonneg_left nhi hn.le
    have b := mul_le_mul_of_nonneg_left dle (show 0 ≤ 2*m by positivity)
    have c := mul_le_mul_of_nonneg_left large (show 0 ≤ n*m by positivity)
    nlinarith only [uncovered, a, b, c, exc, em]
  have one : 1 ≤ t*m := by nlinarith only [large, mul_le_mul_of_nonneg_right ts mpos.le]
  have b1 : h*(n*m+2*e) ≤ 5*t*h*n*m^2 := by
    have a := mul_le_mul_of_nonneg_left one (show 0 ≤ n*m by positivity)
    have b : n*m+2*e ≤ 5*t*n*m^2 := by nlinarith only [a, exc, em]
    nlinarith only [mul_le_mul_of_nonneg_left b hpos.le]
  have b2 : 1000*(2*n*U) ≤ 36*h*n*m^2 := by
    have a := mul_le_mul_of_nonneg_left ule (show 0 ≤ n by positivity)
    have b := mul_le_mul_of_nonneg_right budget (show 0 ≤ n*m^2 by positivity)
    nlinarith only [a,b]
  have b3 : 1000*(2*m^2*e) ≤ 4*h*n*m^2 := by
    have a : e ≤ 2*t*n*m^2 := by nlinarith only [exc,em]
    have b := mul_le_mul_of_nonneg_left a (sq_nonneg m)
    have c := mul_le_mul_of_nonneg_left nlo (show 0 ≤ 1000*t by positivity)
    have d := mul_le_mul_of_nonneg_right (c.trans budget) (show 0 ≤ n*m^2 by positivity)
    nlinarith only [b,d]
  have scale := mul_le_mul_of_nonneg_right small (show 0 ≤ h*n*m^2 by positivity)
  have bs : h*(n*m+2*e)+2*n*U+2*m^2*e ≤ h*n*m^2/20 := by
    nlinarith only [b1,b2,b3,scale, (show 0 ≤ h*n*m^2 by positivity)]
  have c := mul_le_mul_of_nonneg_left bs (show 0 ≤ 3*m by positivity)
  have d := mul_le_mul_of_nonneg_left dle (show 0 ≤ 3*h*m^2 by positivity)
  have f := mul_le_mul_of_nonneg_right small (show 0 ≤ h*n*m^3 by positivity)
  have g : 0 < h*n*m^3 := by positivity
  nlinarith only [c,d,f,g]

lemma mass_edges {V : Type*} [Fintype V] (G : SimpleGraph V) : mass G = 2*G.edgeFinset.card := by
  simpa only [mass, N, card_neighborFinset_eq_degree] using G.sum_degrees_eq_twice_card_edges

lemma sqrtNat_bounds (n : ℕ) : (n.sqrt : ℝ) ≤ Real.sqrt n ∧ Real.sqrt n < (n.sqrt : ℝ)+1 := by
  have a := Nat.sqrt_le n
  have b := Nat.lt_succ_sqrt n
  have a' : (n.sqrt : ℝ)*(n.sqrt : ℝ) ≤ n := by exact_mod_cast a
  have b' : (n : ℝ) < ((n.sqrt : ℝ)+1)*((n.sqrt : ℝ)+1) := by exact_mod_cast b
  constructor <;> nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), Real.sqrt_nonneg (n : ℝ),
    Nat.cast_nonneg (α := ℝ) n.sqrt]

end
end E713.Pencils

namespace E713
open Finset SimpleGraph Pencils
open scoped Classical

/-- From the graph alone: three padded pencils of order precisely `⌊√n⌋`,
no repeat in any row or column, filled-rectangle closure, and a uniform hole bound.
The edge assumption is one-sided; the ordinary graph need not be bipartite or linear. -/
theorem graph_to_latin_finite {n : ℕ} (G : SimpleGraph (Fin n)) (free : F.Free G)
    {t : ℝ} (ht : 0 < t) (small : t ≤ 1/1000) (large : 2 ≤ t^2*(n.sqrt : ℝ))
    (edge : (1-t^2)*(n:ℝ)*Real.sqrt n ≤ 2*(G.edgeFinset.card : ℝ))
    (exc : (excess G 1 : ℝ) ≤ t^2*(n:ℝ)^2) :
    ∃ T : Fin n.sqrt → Fin n.sqrt → Option (Fin n.sqrt),
      Closed T ∧ (holes T : ℝ) ≤ 13000*t*(n.sqrt : ℝ)^2 := by
  classical
  let M := n.sqrt
  have mpos : 0 < M := by by_contra! h; have : n.sqrt = 0 := Nat.eq_zero_of_le_zero h; norm_num [this] at large
  have m1 : (1:ℝ) ≤ M := by exact_mod_cast mpos
  have nlo' : M^2 ≤ n := by simpa only [M, sq] using Nat.sqrt_le n
  have nlo : (M:ℝ)^2 ≤ n := by exact_mod_cast nlo'
  have nhi' : n ≤ M^2+2*M := by have := Nat.lt_succ_sqrt n; dsimp [M]; nlinarith
  have nhi : (n:ℝ) ≤ (1+t^2)*(M:ℝ)^2 := by
    have a : (n:ℝ) ≤ (M:ℝ)^2+2*M := by exact_mod_cast nhi'
    have b := mul_le_mul_of_nonneg_right large (Nat.cast_nonneg (α := ℝ) M)
    change 2*(M:ℝ) ≤ t^2*(M:ℝ)*M at b
    nlinarith
  have npos : (0:ℝ) < n := by nlinarith
  have ts : t^2 ≤ t := by nlinarith [mul_nonneg ht.le (show 0 ≤ 1-t by linarith)]
  have nupper : (n:ℝ) ≤ 2*(M:ℝ)^2 := by
    nlinarith only [nhi, mul_le_mul_of_nonneg_right (show t^2 ≤ 1 by linarith) (sq_nonneg (M:ℝ))]
  have em : (1-t^2)*(n:ℝ)*M ≤ mass G := by
    rw [mass_edges, Nat.cast_mul, Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left (sqrtNat_bounds n).1 (mul_nonneg (by linarith) npos.le)).trans edge
  obtain ⟨B,sub,cap,loss⟩ := trim G M
  have bf : F.Free B := fun ⟨f⟩ => free ⟨(Copy.ofLE _ _ sub).comp f⟩
  let h := ⌈1000*t*(n:ℝ)⌉₊
  have budget : 1000*t*(n:ℝ) ≤ h := Nat.le_ceil _
  have eG : (excess G 1 : ℝ) ≤ 2*t^2*n*(M:ℝ)^2 := by
    have := mul_le_mul_of_nonneg_left nupper (show 0 ≤ t^2*(n:ℝ) by positivity)
    nlinarith only [exc, this]
  have eB : (excess B 1 : ℝ) ≤ excess G 1 := by exact_mod_cast excess_subgraph sub
  have z := spill_bound G M
  have u := missing_total B cap
  simp only [Fintype.card_fin] at loss z u
  have mo : (spill G M : ℝ)^2 + n*(2*(M:ℝ)*mass G) ≤
      (n:ℝ)*((n:ℝ)^2+mass G+excess G 1+n*(M:ℝ)^2) := by exact_mod_cast z
  have dl : (deficit B M : ℝ)+mass G ≤ (n:ℝ)*M+2*spill G M := by exact_mod_cast loss
  let U := ∑ i, (missing B i).card
  have ul : (U:ℝ)+(n:ℝ)*(M:ℝ)^2 ≤ (n:ℝ)^2+2*(M:ℝ)*deficit B M+(n:ℝ)*M+excess G 1 := by
    have b : (U:ℝ)+(n:ℝ)*(M:ℝ)^2 ≤ (n:ℝ)^2+2*(M:ℝ)*deficit B M+(n:ℝ)*M+excess B 1 := by exact_mod_cast u
    exact b.trans (by gcongr)
  have gap := Pencils.scale_gap npos m1 ht small large nlo nhi em eG mo dl ul budget
  have gapB : 3*(M:ℝ)*((h:ℝ)*((n:ℝ)*M+2*(excess B 1:ℝ))+2*(n:ℝ)*U+2*(M:ℝ)^2*excess B 1) +
      3*(h:ℝ)*(M:ℝ)^2*deficit B M < (h:ℝ)*n*(M:ℝ)^3 := by
    apply lt_of_le_of_lt _ gap; gcongr
  obtain ⟨T,closed,count⟩ := table_of_cap B bf cap (h := h) (by
    rw [Fintype.card_fin]; exact_mod_cast gapB)
  rw [Fintype.card_fin] at count
  have cnt : (holes T : ℝ)+n ≤ (M:ℝ)^2+4*M+4+6*(h:ℝ) := by exact_mod_cast count
  have hb : (h:ℝ) < 1000*t*(n:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have a := mul_le_mul_of_nonneg_left nupper (show 0 ≤ t by positivity)
  have b := mul_le_mul_of_nonneg_right ts (Nat.cast_nonneg (α := ℝ) M)
  have c : 1 ≤ t*(M:ℝ) := by change 2 ≤ t^2*(M:ℝ) at large; linarith
  have d := mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α := ℝ) M)
  refine ⟨T, closed, ?_⟩
  change (holes T : ℝ) ≤ 13000*t*(M:ℝ)^2
  nlinarith only [cnt,hb,nlo,a,d,m1]

end E713
