import Submission.EG.ColorLanes
import Submission.EG.ColorBranches

/-!
# Independent uniform coloring tools

Import this file and use namespace `EG.Color`. No measure spaces are needed.
The ground type `V` and palette `K` are finite, `K` is nonempty, and the outcome type
is **all functions** `V → K`. For a finite ground set `U` use `V := ↥U`; for `M`
colors use `K := Fin M` with `[NeZero M]`. Key entry points:

* `colorCount S a c` counts the members of `S` of color `a`. `card_color_lower` and
  `card_color_upper` bound each bad-outcome count by `M^n * exp (-|S|/(8M))`.
  `card_color_outside` and `card_color_outside_of_large` combine the tails.
  `prob_any_color_outside` and `exists_balanced_colors` test all sets in all colors.
* `chernoff_palette S A` samples vertices at rate `rate A = |A|/|K|` by grouping colors.
  `exists_palette` realizes any numerator `r ≤ M`. Use `.lower_half`, `.upper_double`,
  `.outside`, or the parametric `.bound`. `prob_family_outside` and `exists_balanced`
  allow overlapping test sets and overlapping palette groups.
* `prob_matching` and `chernoff_matching` give exact joint survival and concentration
  for a fixed matching, with mean `|I| * (rate A)^2`. `prob_all_of_disjoint` and
  `chernoff_hits` generalize to arbitrary tests on pairwise disjoint supports.
* `expect_collisions` gives `|I|/M` for indexed distinct-end pairs; unlike a matching,
  these pairs may overlap or repeat. `prob_many_collisions` is its Markov bound.
* `prob_eq_card_div`, `card_le_of_prob_le`, `card_exists_le`, and `exists_avoid`
  turn per-test probability estimates into counts, union bounds and good witnesses.
* `exists_robust_lanes_lg` and `exists_robust_split` partition actual `EG.Ed` and
  preserve `EG.Robust` for every allowed cut and forbidden set. `exists_branch_coloring_on`
  gives simultaneous own-color neighborhood bounds and limited collisions using `EG.nbr`.
-/

namespace EG.Color
noncomputable section
open Finset
open scoped BigOperators

/-- The natural logarithm is bounded by the project's integer binary size parameter. -/
theorem log_add_one_le_lg (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ lg n := by
  have hn : n + 1 ≤ 2^(lg n) := by
    simpa [lg, Nat.log2_eq_log_two] using Nat.lt_pow_succ_log_self (b := 2) (by decide) n
  have hn' : (n : ℝ) + 1 ≤ (2 : ℝ)^lg n := by exact_mod_cast hn
  calc
    _ ≤ Real.log ((2 : ℝ)^lg n) := Real.log_le_log (by positivity) hn'
    _ = (lg n : ℝ) * Real.log 2 := Real.log_pow ..
    _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9])

/-- All-natural sufficient condition for a partition into robust lanes of width `w`.
The logarithmic overhead is paid per lane, not per vertex or per possible forbidden set. -/
theorem exists_robust_lanes_lg (V : Vs) (E : Ed) {b s M w : ℕ} (hR : Robust V E b s)
    (hb : 0 < b) (hM : 0 < M) (hw : 3*M*w ≤ 2*s)
    (hsize : 32*M*(1 + lg M + 4*lg V.card) ≤ s) :
    ∃ L : Fin M → Ed, univ.biUnion L = E ∧ (Set.univ : Set (Fin M)).PairwiseDisjoint L ∧
      ∀ a, Robust V (L a) b w := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  apply exists_robust_lanes V E hR hb hM hw
  have hlogM : Real.log M ≤ lg M := (Real.log_le_log hm (by linarith : (M : ℝ) ≤ M+1)).trans
    (log_add_one_le_lg M)
  have h : Real.log (2*(M : ℝ)*((V.card : ℝ)+1)^4) ≤ 1 + lg M + 4*(lg V.card : ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hm.ne', Real.log_pow]
    push_cast; linarith [log_add_one_le_lg V.card, Real.log_two_lt_d9]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 32*(M : ℝ))).trans (by exact_mod_cast hsize)

/-- Two-lane version for the protected patch: a disjoint edge split, each side
retaining one third of the original width, with the same forbidden fraction. -/
theorem exists_robust_split (V : Vs) (E : Ed) {b s : ℕ} (hR : Robust V E b s) (hb : 0 < b)
    (hsize : 64 * (3 + 4*lg V.card) ≤ s) :
    ∃ J K : Ed, Disjoint J K ∧ J ∪ K = E ∧ Robust V J b (s/3) ∧ Robust V K b (s/3) := by
  obtain ⟨L,hU,hD,hL⟩ := exists_robust_lanes_lg (M := 2) (w := s/3) V E hR hb (by decide)
    (by omega) (by simpa [lg] using hsize)
  exact ⟨L 0, L 1, hD (Set.mem_univ _) (Set.mem_univ _) (by decide : (0 : Fin 2) ≠ 1),
    by simpa [univ_fin2] using hU, hL 0, hL 1⟩

variable {α K Ω ι : Type*}

/-- Extend a coloring only to return a function on ambient labels. The choice of
`z` outside the ground set affects none of the tests on it. -/
def extendColor (U : Finset α) (c : U → K) (z : K) (v : α) : K :=
  open scoped Classical in if h : v ∈ U then c ⟨v,h⟩ else z

@[simp] theorem extendColor_coe (U : Finset α) (c : U → K) (z : K) (v : U) :
    extendColor U c z v = c v := by simp [extendColor, v.property]

theorem colorCount_extendColor [DecidableEq α] (S U : Finset α) (hS : S ⊆ U) (c : U → K) (z a : K) :
    colorCount S a (extendColor U c z) = colorCount (S.subtype (· ∈ U)) a c := by
  classical
  rw [colorCount_subtype]
  unfold colorCount hits
  congr 1
  ext v
  rw [mem_filter, mem_inter]
  apply and_congr_right
  intro hv
  rw [mem_fiber_of_mem U c a (hS hv)]
  simp [extendColor, hS hv]

/-- Moving test indices to their subtype does not change their number of successes. -/
theorem hits_subtype (I : Finset ι) (P : ι → Ω → Prop) (c : Ω) :
    hits (univ : Finset I) (fun i => P i.val) c = hits I P c := by
  classical
  have he : (univ.filter fun i : I => P i.val c) = (I.filter fun i => P i c).subtype (· ∈ I) := by
    ext i; simp [i.property]
  unfold hits
  rw [he, card_subtype, filter_eq_self.mpr (filter_subset ..)]

/-- Branch application on `Basic`'s natural labels. `G` lists vertices requiring a
minimum own-color degree, `H` those requiring a maximum (they may overlap). `x i,y i`
are the colored ends of a potential collision. Indices can distinguish exterior stars.
The result uses a single ambient coloring for **all three** tests. -/
theorem exists_branch_coloring_on (V : Vs) (E : Ed) (hE : On V E) (G H : Vs)
    (hG : G ⊆ V) (hH : H ⊆ V) {M : ℕ} (hM : 0 < M) {l u B : ℝ}
    (hl : ∀ v ∈ G, l ≤ (nbr E V v).card / (M : ℝ))
    (hu : ∀ v ∈ H, (nbr E V v).card / (M : ℝ) ≤ u)
    (I : Finset ι) (x y : ι → ℕ) (hxy : ∀ i ∈ I, x i ∈ V ∧ y i ∈ V ∧ x i ≠ y i)
    (hB : 0 < B) (hbudget : G.card * Real.exp (-l/8) + H.card * Real.exp (-u/8) +
      I.card / (M : ℝ) / B < 1) :
    ∃ c : ℕ → Fin M, (∀ v ∈ G, l/2 ≤ (colorCount (nbr E V v) (c v) c : ℝ)) ∧
      (∀ v ∈ H, (colorCount (nbr E V v) (c v) c : ℝ) ≤ 2*u) ∧
      (hits I (fun i c => c (x i) = c (y i)) c : ℝ) < B := by
  let _ : NeZero M := ⟨hM.ne'⟩
  let N (v : V) := (nbr E V v).subtype (· ∈ V)
  let x' (i : I) : V := ⟨x i, (hxy i i.property).1⟩
  let y' (i : I) : V := ⟨y i, (hxy i i.property).2.1⟩
  have hne (i : I) : x' i ≠ y' i := fun h => (hxy i i.property).2.2 (congrArg Subtype.val h)
  have hN (v : ℕ) : nbr E V v ⊆ V := filter_subset ..
  have hcard (v : V) : (N v).card = (nbr E V v).card := by simp [N, filter_eq_self.mpr (hN v)]
  have hself (v : V) : v ∉ N v := by
    intro hv
    have he : s(v.val,v.val) ∈ E := (mem_filter.mp (mem_subtype.mp hv)).2
    exact (hE v v he).2.2 rfl
  obtain ⟨c,cl,cu,cb⟩ := exists_branch_coloring (K := Fin M) (G.subtype (· ∈ V))
    (H.subtype (· ∈ V)) N (fun v _ => hself v)
    (l := l) (u := u) (fun v hv => by simpa [hcard] using hl v (mem_subtype.mp hv))
    (fun v hv => by simpa [hcard] using hu v (mem_subtype.mp hv)) univ x' y' (fun i _ => hne i) hB
    (by simpa [filter_eq_self.mpr hG, filter_eq_self.mpr hH] using hbudget)
  let z : Fin M := ⟨0,hM⟩
  let f := extendColor V c z
  have hf (v : V) : colorCount (nbr E V v) (f v) f = colorCount (N v) (c v) c := by
    simp only [f, extendColor_coe, colorCount_extendColor _ _ (hN v), N]
  refine ⟨f, fun v hv => ?_, fun v hv => ?_, ?_⟩
  · have h := cl ⟨v,hG hv⟩ (mem_subtype.mpr hv)
    rwa [← hf] at h
  · have h := cu ⟨v,hH hv⟩ (mem_subtype.mpr hv)
    rwa [← hf] at h
  · rw [← hits_subtype]
    have hx (i : I) : f (x i) = c (x' i) := extendColor_coe V c z (x' i)
    have hy (i : I) : f (y i) = c (y' i) := extendColor_coe V c z (y' i)
    simpa only [hits, hx, hy] using cb

end
end EG.Color
