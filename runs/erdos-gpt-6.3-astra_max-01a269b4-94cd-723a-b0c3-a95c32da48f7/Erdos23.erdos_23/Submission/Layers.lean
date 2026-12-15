import Submission.Scale

/-! # Two distance layers and participation in pentagons -/
open SimpleGraph Finset
namespace Erdos23
noncomputable section
open Pentagon
variable {V : Type} [Fintype V] (G : SimpleGraph V)

def second (x y : V) := ∃ u, G.Adj x u ∧ G.Adj u y

def layer (x y : V) : ℝ := ind (second G x y) - a G x y

/-- Count ordered triples `(x,y,z)` for which `yz` is an edge and both endpoints
are reachable from `x` in exactly two steps. This counts the triple only once,
regardless of the number of witnesses for the two paths. -/
def participation : ℝ := ∑ x, ∑ y, ∑ z,
  a G y z * (ind (second G x y) * ind (second G x z))

omit [Fintype V] in
lemma layer_bound (x y : V) : -1 ≤ layer G x y ∧ layer G x y ≤ 1 := by
  unfold layer
  have hz : 0 ≤ a G x y := by unfold a; split <;> norm_num
  constructor <;> linarith only [hz,a_le G x y,zero_ind (second G x y),ind_one (second G x y)]

omit [Fintype V] in
lemma layer_pair (h : G.CliqueFree 3) (x y z : V) :
    a G y z * (1 + layer G x y * layer G x z) =
      a G y z - a G x y * a G y z - a G x z * a G z y +
      a G y z * (ind (second G x y) * ind (second G x z)) := by
  rw [a_symm G z y]
  have aux (v w : V) : a G x v * a G v w * ind (second G x w) = a G x v * a G v w := by
    by_cases hv : G.Adj x v
    · by_cases hw : G.Adj v w
      · have he : second G x w := ⟨v,hv,hw⟩
        rw [yes he,mul_one]
      · simp [a,hw]
    · simp [a,hv]
  have he := aux z y
  rw [a_symm G z y] at he
  unfold layer
  linarith only [aux y z,he,triangle G h x y z]

lemma layer_total (h : G.CliqueFree 3) :
    ∑ x, loss G (layer G x) = (Fintype.card V : ℝ)* (2*edges G) -
      2 * (∑ y, d G y ^ 2) + participation G := by
  have h1 (x : V) : (∑ y, ∑ z, a G x y * a G y z) = q G x := by
    simp only [q,d,←mul_sum]
  have h2 (x : V) : (∑ y, ∑ z, a G x z * a G z y) = q G x := by
    rw [sum_comm]; exact h1 x
  have h3 := sum_d G
  unfold d at h3
  simp only [loss,layer_pair G h,sum_sub_distrib,sum_add_distrib,h1,h2,h3,sum_const,
    nsmul_eq_mul,card_univ,sum_q,participation]
  ring

lemma layer_estimate (h : G.CliqueFree 3) :
    8 * (∑ x, loss G (layer G x)) ≤ (Fintype.card V : ℝ)^3 + 8*participation G := by
  let r : ℝ := Fintype.card V
  have he (x : V) : 8*r*d G x ≤ 16*d G x ^ 2 + r^2 := by
    linarith only [sq_nonneg (4*d G x - r)]
  have hs := sum_le_sum (s:=univ) fun x _ => he x
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_d,sum_const,card_univ,nsmul_eq_mul] at hs
  unfold r at hs
  rw [layer_total G h]
  linarith only [hs]

lemma Failure.many_pentagons (h : G.CliqueFree 3) (hf : Failure G) :
    7 * (Fintype.card V : ℝ)^3 < 200*participation G := by
  have hv := Failure.nonempty G hf
  have hs := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty fun x _ =>
    hf (layer G x) (layer_bound G x)
  rw [sum_const,card_univ,nsmul_eq_mul,←mul_sum] at hs
  linarith only [hs,layer_estimate G h]

/-- In the absence of a closed walk of length five this gives the stronger
`N²/32` deletion guarantee. -/
theorem no_pentagon (h : G.CliqueFree 3) (k : ℕ) (hk : Fintype.card V ^ 2 ≤ 32*k)
    (h5 : ¬∃ c : Fin 5 → V, ∀ i, G.Adj (c i) (c (i+1))) : CanDelete G k := by
  have hz : participation G = 0 := by
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => sum_eq_zero fun z _ => ?_
    by_cases he : G.Adj y z
    · by_cases hy : second G x y
      · have hn : ¬second G x z := by
          rintro ⟨v,hxv,hvz⟩
          obtain ⟨u,hxu,huy⟩ := hy
          obtain ⟨c,_,hc⟩ := mk_walk G (fun _ => True) trivial trivial trivial trivial trivial
            hxu huy he hvz.symm hxv.symm
          exact h5 ⟨c,hc⟩
        rw [no hn,mul_zero,mul_zero]
      · rw [no hy,zero_mul,mul_zero]
    · simp [a,he]
  cases isEmpty_or_nonempty V with
  | inl _ =>
    have hs := sum_d G
    simp at hs
    apply sparse; rw [hs]; positivity
  | inr _ =>
    by_contra hno
    have hi (x : V) : 4*(k:ℝ) < loss G (layer G x) :=
      lt_of_not_ge fun h' => hno (canDelete_of_loss G k _ (layer_bound G x) h')
    have hs := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty fun x _ => hi x
    rw [sum_const,card_univ,nsmul_eq_mul] at hs
    have hk' : (Fintype.card V : ℝ)^2 ≤ 32*k := by exact_mod_cast hk
    have he := layer_estimate G h
    rw [hz] at he
    linarith only [he,hs,mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]

end
end Erdos23
