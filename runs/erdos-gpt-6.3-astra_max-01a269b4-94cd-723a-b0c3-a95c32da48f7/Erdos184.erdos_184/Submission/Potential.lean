import Submission.Rotation
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
## The degree potential

We reduce the linear bound to a *local* assertion. In the local assertion there
is a vertex cover consisting of vertices of degree at least `n^(b/(b+1))`,
and we need the assertion only when the cover has size at least `n/6`.

Apply the rotation lemma. If many of the possible ends have this high a
degree relative to their closed neighbourhood, we can remove all their
incident edges at a cost linear in the number of vertices eliminated. If
not, remove the cycle from the lemma. Charge each of the low degree ends a
multiple of `1 / degree^(1+1/b)`. Their combined charge pays for the cycle,
and the charges at any given vertex sum to a bounded amount.
-/

namespace EG
open Finset
universe u
variable {V : Type u} [DecidableEq V] {G F : ES V} {U W : Finset V}

/-- A sufficient local condition, imposed also on all subgraphs. -/
def Local (b K : ℕ) (G : ES V) : Prop :=
  ∀ ⦃F : ES V⦄, F ⊆ G → ∀ ⦃W X : Finset V⦄, On F W → X ⊆ W → W.card ≤ 6 * X.card →
    Covers X F → (∀ x ∈ X, W.card ^ b ≤ deg F x ^ (b+1)) → cost F ≤ K * W.card

variable {b K : ℕ}
lemma Local.sub (h : Local b K G) (hf : F ⊆ G) : Local b K F :=
  fun _ hs => h (hs.trans hf)

namespace Potential
noncomputable def exponent (b : ℕ) : ℝ := ((b:ℝ) + 1) / b
noncomputable def charge (b d : ℕ) : ℝ := 1 / (d:ℝ) ^ exponent b
noncomputable def vertex (b d : ℕ) := ∑ i ∈ range (d + 1), charge b i
noncomputable def total (b : ℕ) (G : ES V) (U : Finset V) := ∑ x ∈ U, vertex b (deg G x)

theorem summable (hb : 0 < b) : Summable (charge b) := by
  have h : 0 < (b:ℝ) := by exact_mod_cast hb
  apply Real.summable_one_div_nat_rpow.mpr
  unfold exponent
  rw [lt_div_iff₀ h]; linarith

lemma charge_nonneg (b d : ℕ) : 0 ≤ charge b d := by unfold charge; positivity
lemma vertex_nonneg (b d : ℕ) : 0 ≤ vertex b d :=
  sum_nonneg fun i _ => charge_nonneg b i
lemma vertex_mono (b : ℕ) : Monotone (vertex b) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
    (fun i _ _ => charge_nonneg b i)
lemma total_nonneg (b : ℕ) (G : ES V) (U : Finset V) : 0 ≤ total b G U :=
  sum_nonneg (fun _ _ => vertex_nonneg ..)
lemma total_mono (b : ℕ) (hf : F ⊆ G) (hw : W ⊆ U) : total b F W ≤ total b G U :=
  (sum_le_sum (s := W) (fun x _ => vertex_mono b (deg_mono hf x))).trans
    (sum_le_sum_of_subset_of_nonneg hw fun _ _ _ => vertex_nonneg ..)

lemma charge_ge (hb : 0 < b) {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (h : d ^ (b+1) ≤ n ^ b) : 1 / (n:ℝ) ≤ charge b d := by
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  apply one_div_le_one_div_of_le (by positivity)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hb.ne').mp
  rw [← Real.rpow_mul_natCast (by positivity), exponent, div_mul_cancel₀ _ hb',
    ← Nat.cast_succ, Real.rpow_natCast]
  exact_mod_cast h

lemma pay_vertex (hb : 0 < b) {d e n : ℕ} (he : e < d) (hn : 0 < n)
    (h : d ^ (b+1) ≤ n ^ b) : 1 / (n:ℝ) ≤ vertex b d - vertex b e := by
  refine (charge_ge hb (by omega : 0 < d) hn h).trans ?_
  unfold vertex
  rw [sum_range_succ]
  have t : ∑ i ∈ range (e + 1), charge b i ≤ ∑ i ∈ range d, charge b i :=
    sum_le_sum_of_subset_of_nonneg (range_mono he) (fun i _ _ => charge_nonneg ..)
  linarith

lemma pay_cycle (hb : 0 < b) {A L : Finset V} {n : ℕ} (c : Circuit A F)
    (hf : F ⊆ G) (g : On G U) (hl : L ⊆ A) (hn : 0 < n) (hs : n ≤ 6 * L.card)
    (hd : ∀ x ∈ L, deg G x ^ (b+1) ≤ n ^ b) :
    1 ≤ 6 * (total b G U - total b (G \ F) U) := by
  have pay : ∀ x ∈ L,
      1 / (n:ℝ) ≤ vertex b (deg G x) - vertex b (deg (G \ F) x) := by
    intro x hx
    have h := deg_pos_iff.mpr (c.incident (hl hx))
    exact pay_vertex hb (by have := deg_sdiff hf x; omega) hn (hd x hx)
  unfold total
  rw [← sum_sub_distrib]
  calc
    (1:ℝ) ≤ 6 * ∑ _ ∈ L, 1 / (n:ℝ) := by
      have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
      rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_div_assoc, mul_one, le_div_iff₀ hn', one_mul]
      exact_mod_cast hs
    _ ≤ 6 * ∑ x ∈ L, (vertex b (deg G x) - vertex b (deg (G \ F) x)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum pay) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (hl.trans (c.sub (g.sub hf))) (fun x _ _ => sub_nonneg.mpr
        (vertex_mono _ (deg_mono sdiff_subset x)))) (by norm_num)

/-- Either eliminate a set of vertices, or remove a cycle already paid for. -/
lemma step (hb : 0 < b) (loc : Local b K G) (g : On G U) (hu : U.Nonempty) :
    (∃ X ⊆ U, X.Nonempty ∧ cost (touch G X) ≤ 6 * (K+1) * X.card) ∨
    (∃ A C, Circuit A C ∧ C ⊆ G ∧ 1 ≤ 6 * (total b G U - total b (G \ C) U)) := by
  by_cases d : ∀ x ∈ U, 2 ≤ deg G x
  · obtain ⟨S,A,C,s,sa,c,hc,hs⟩ := posa g hu d
    let W := S ∪ S.biUnion (nb G)
    let X := S.filter (fun x => W.card^b ≤ deg G x^(b+1))
    have xs : X ⊆ S := filter_subset ..
    have sw : S ⊆ W := subset_union_left
    have xu : X ⊆ U := xs.trans (sa.trans (c.sub (g.sub hc)))
    have wn : 0 < W.card := card_pos.mpr (s.mono sw)
    change W.card ≤ _ at hs
    by_cases wx : W.card ≤ 6 * X.card
    · left
      refine ⟨X,xu,card_pos.mp (by omega),?_⟩
      have on : On (touch G X) W := by
        intro x y e
        obtain ⟨h,h'⟩ := mem_touch.mp e
        refine ⟨?_,?_,g.ne h⟩
        · rcases h' with hx|hy
          · exact sw (xs hx)
          · exact mem_union_right _ (mem_biUnion.mpr ⟨_,xs hy,mem_nb.mpr (flip h)⟩)
        · rcases h' with hx|hy
          · exact mem_union_right _ (mem_biUnion.mpr ⟨_,xs hx,mem_nb.mpr h⟩)
          · exact sw (xs hy)
      have l := loc (touch_sub G X) on (xs.trans sw) wx (covers_touch ..) (by
        intro x hx; rw [deg_touch G hx]; exact (mem_filter.mp hx).2)
      exact l.trans ((Nat.mul_le_mul_left K wx).trans (by nlinarith))
    · right
      refine ⟨A,C,c,hc,pay_cycle (L := S \ X) hb c hc g (sdiff_subset.trans sa) wn ?_ ?_⟩
      · have := card_sdiff_add_card_eq_card xs
        omega
      · intro x hx
        obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
        exact le_of_not_ge fun h => hx' (mem_filter.mpr ⟨hx,h⟩)
  · push Not at d
    obtain ⟨x,hx,h⟩ := d
    left
    refine ⟨{x},singleton_subset_iff.mpr hx,singleton_nonempty _,(cost_le_card _).trans ?_⟩
    simp; omega

lemma bound {G : ES V} {U : Finset V} (hb : 0 < b) (loc : Local b K G) (g : On G U) :
    (cost G : ℝ) ≤ 6 * (K + 1 : ℝ) * U.card + 6 * total b G U := by
  by_cases hu : U.Nonempty
  · rcases step hb loc g hu with ⟨X,xu,hx,hk⟩ | ⟨A,C,c,hc,hk⟩
    · have sub : G \ touch G X ⊆ G := sdiff_subset
      have hrec := bound (G := G \ touch G X) (U := U \ X) hb (loc.sub sub) (g.sdiff_touch X)
      have hcost : (cost G:ℝ) ≤ cost (touch G X) + (cost (G \ touch G X) : ℝ) :=
        by exact_mod_cast cost_split (touch_sub G X)
      have hk' : (cost (touch G X) : ℝ) ≤ 6 * (K + 1 : ℝ) * X.card := by exact_mod_cast hk
      have hw : ((U \ X).card:ℝ) + X.card = U.card := by
        exact_mod_cast card_sdiff_add_card_eq_card xu
      have ht := total_mono b sub (show U \ X ⊆ U from sdiff_subset)
      linarith [congrArg (6 * (K + 1 : ℝ) * ·) hw]
    · have sub : G \ C ⊆ G := sdiff_subset
      have hrec := bound (G := G \ C) (U := U) hb (loc.sub sub) (g.sub sub)
      have hcost : (cost G : ℝ) ≤ 1 + (cost (G \ C) : ℝ) := by exact_mod_cast c.pay hc
      linarith
  · have he : U = ∅ := not_nonempty_iff_eq_empty.mp hu
    have hg : G.card = 0 := by simpa [he] using g.card
    have hz : G = ∅ := card_eq_zero.mp hg
    simp [hz,he,total]
termination_by U.card + G.card
decreasing_by
  · have h := card_le_card sub
    have := card_sdiff_add_card_eq_card xu
    have := card_pos.mpr hx
    omega
  · have := card_sdiff_add_card_eq_card hc
    have := c.size
    have := c.card
    omega
end Potential

/-- Uniformly linear local estimates imply a uniformly linear estimate. -/
theorem local_to_global (b K : ℕ) (hb : 0 < b) :
    ∃ D : ℕ, ∀ {V : Type u} [DecidableEq V] {G : ES V} {U : Finset V},
      Local b K G → On G U → cost G ≤ D * U.card := by
  obtain ⟨D,hD⟩ := exists_nat_gt (6 * (K + 1 : ℝ) + 6 * ∑' i, Potential.charge b i)
  refine ⟨D, ?_⟩
  intro V inst G U loc g
  have hs : Potential.total b G U ≤ U.card * ∑' i, Potential.charge b i := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun _ _ => (Potential.summable hb).sum_le_tsum _
      fun _ _ => Potential.charge_nonneg ..
  have hd := mul_le_mul_of_nonneg_right hD.le (Nat.cast_nonneg (α := ℝ) U.card)
  have h : (cost G : ℝ) ≤ D * (U.card : ℝ) := by linarith [Potential.bound hb loc g]
  exact_mod_cast h

end EG
