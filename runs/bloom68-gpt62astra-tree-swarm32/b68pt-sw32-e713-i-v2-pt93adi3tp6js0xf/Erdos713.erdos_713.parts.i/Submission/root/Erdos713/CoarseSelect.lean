import Submission.Erdos713.Bridge
import Submission.Erdos713.WalkScale
import Submission.Erdos713.WeightedEnds
import Submission.Erdos713.Regularize

/-! # Extracting sufficiently many disjoint endpoints of robust walks -/
universe u
namespace Erdos713.BoolNet
open SimpleGraph Finset
open scoped Classical

/-- Any fixed macroscopic deficit from regularity is harmless once the graph is dense
at scale `n*sqrt n`. `B` may be arbitrarily large, but is independent of the graph. -/
theorem exists_coarse_regular {V : Type*} [Fintype V] (G : SimpleGraph V) (B : ℕ)
    (hn : 0 < Fintype.card V)
    (h : (32*((B:ℝ)+1)) * Fintype.card V * Real.sqrt (Fintype.card V) ≤
      2 * (G.edgeFinset.card:ℝ)) :
    ∃ s : Finset V, s.Nonempty ∧ ∃ d D : ℕ,
      D ≤ 131072*d ∧ B < d ∧ B*s.card < d^2 ∧
      ∀ v : s, d ≤ (G.induce (s : Set V)).degree v ∧ (G.induce (s : Set V)).degree v ≤ D := by
  classical
  have hne : (univ:Finset V).Nonempty := card_pos.mp (by simpa using hn)
  obtain ⟨s, -, r, hs, hr, -, hdeg⟩ := regularize_dense_set G univ hne (32*((B:ℝ)+1))
    (by positivity) (by rw [card_univ, arcCount_univ]; exact h)
  let d : ℕ := ⌊r/8⌋₊
  let D : ℕ := 131072*d
  have hm : 1 ≤ (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have hs1 := Real.one_le_sqrt.mpr hm
  have hr0 : 0 ≤ r := (by positivity : 0 ≤ (32*((B:ℝ)+1))*Real.sqrt (s.card:ℝ)).trans hr
  have hr1 : 32*((B:ℝ)+1) ≤ r := le_trans
    (by nlinarith [mul_nonneg (show 0 ≤ ((B:ℝ)+1) by positivity) (sub_nonneg.mpr hs1)]) hr
  have hdf : (d:ℝ) ≤ r/8 := Nat.floor_le (by positivity)
  have hr8 : r / 8 < (d:ℝ) + 1 := Nat.lt_floor_add_one _
  have hd1 : (1:ℝ) ≤ d := by linarith [show (0:ℝ) ≤ B by positivity]
  have hr16 : r ≤ 16*(d:ℝ) := by linarith
  have hbs : ((B:ℝ)+1)*Real.sqrt (s.card:ℝ) ≤ (d:ℝ) := by
    linarith [show 0 ≤ ((B:ℝ)+1)*Real.sqrt (s.card:ℝ) by positivity]
  have hbs2 := pow_le_pow_left₀ (by positivity) hbs 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hbs2
  refine ⟨s,hs,d,D,le_rfl,?_,?_,?_⟩
  · exact_mod_cast (by linarith [show (0:ℝ) ≤ B by positivity] : (B:ℝ)<(d:ℝ))
  · exact_mod_cast (lt_of_lt_of_le (mul_lt_mul_of_pos_right
        (show (B:ℝ) < ((B:ℝ)+1)^2 by nlinarith [sq_nonneg (B:ℝ),show (0:ℝ) ≤ B by positivity])
        (show (0:ℝ) < s.card by positivity)) hbs2)
  · intro v
    have hv := hdeg v v.prop
    rw [degreeIn_induce] at hv
    constructor
    · exact_mod_cast hdf.trans hv.1
    · dsimp [D]
      exact_mod_cast (by linarith : (((G.induce (s : Set V)).degree v):ℝ) ≤ 131072*(d:ℝ))

/-- A finite dense Cartesian family of endpoint pairs. The weak regularity loss `K`,
length `2*k+1`, required size `r` and exceptional constant `C` may be arbitrary fixed
parameters. Only `B` depends on them; no dependence on the graph size. -/
theorem exists_coarse_cartesian_threshold (K k r C : ℕ) (hk : 0 < k) :
    ∃ B : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (Bad : V → V → Prop) [DecidableRel Bad] (d D : ℕ),
      0 < Fintype.card V → D ≤ K*d → B < d → B*Fintype.card V < d^2 →
      (∀ x, d ≤ G.degree x) → (∀ x, G.degree x ≤ D) →
      (∑ x, ∑ y, (if Bad x y then 1 else 0) * (G.adjMatrix ℕ ^ (2*k+1)) x y) ≤
        C * ((Fintype.card V)^2 * D^(2*k-1) + Fintype.card V * D^(2*k)) →
      ∃ x y : Fin r ↪ V, (∀ i j, x i ≠ y j) ∧ ∀ i j, ¬ Bad (x i) (y j) := by
  classical
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let p := 2*j+1
  let a := 4*r*C
  let B := 2*(a*(K+1)^(p+1))+4*r*K^j
  refine ⟨B,?_⟩
  intro V _ _ G _ Bad _ d D hn hD hd hd2 hm hM hbad
  have h₀ : 2*(a*(K+1)^(p+1)) ≤ B := by dsimp [B]; omega
  have h₁ : 4*r*K^j ≤ B := by dsimp [B]; omega
  have dpos : 0 < d := Nat.zero_lt_of_lt hd
  have hl := coarse_exception_lt (K := K) (n := Fintype.card V) (j := p) hn dpos hD
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ h₀) hd2) (lt_of_le_of_lt h₀ hd)
  have hlen : 2 * (j + 1) + 1 = p + 2 := by dsimp [p]; omega
  have hlen' : 2 * (j + 1) - 1 = p := by dsimp [p]; omega
  have hlen'' : 2 * (j + 1) = p+1 := by dsimp [p]; omega
  rw [hlen', hlen''] at hbad
  have hmul := Nat.mul_le_mul_left (4*r) hbad
  have hmaster : 4*r*(∑ x, ∑ y, (if Bad x y then 1 else 0) * (G.adjMatrix ℕ ^ (2*(j+1)+1)) x y)
      < Fintype.card V * d^(2*(j+1)+1) := by
    rw [hlen'']
    exact lt_of_le_of_lt hmul (by dsimp [a] at hl; simpa only [Nat.mul_assoc] using hl)
  obtain ⟨u,v,-,he⟩ := exists_master_edge G (j+1) (4*r) d hm Bad hmaster
  have hm' := coarse_small_atom (a := 4*r) (j:=j) dpos hD (lt_of_le_of_lt h₁ hd)
  have hs (x : V) := hm'.trans_le (rowSum_pow_ge G hm (j+1) x)
  have hs' : 2*r*D^j < ∑ x, (G.adjMatrix ℕ^(j+1)) u x :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 2*r ≤ 4*r)) (hs u)
  have hsame (x y : V) (w t : ℕ) : (if Bad x y then 1 else 0) * w * t =
      (if Bad x y then w*t else 0) := by split <;> simp
  simp only [pairMass, hsame] at he
  obtain ⟨x,y,hxy,-,-,hb⟩ := Lac713.WeightedEnds.select_embeddings
    ((G.adjMatrix ℕ^(j+1)) u) ((G.adjMatrix ℕ^(j+1)) v) Bad r (D^j)
    (pointwise_pow_le G hM j u) (pointwise_pow_le G hM j v) hs' (hs v) he.le
  exact ⟨x,y,hxy,hb⟩

end Erdos713.BoolNet
