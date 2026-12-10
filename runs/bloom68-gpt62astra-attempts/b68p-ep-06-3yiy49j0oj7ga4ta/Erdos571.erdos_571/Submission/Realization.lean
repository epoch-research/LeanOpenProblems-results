import Submission.HubSeedUpper
import Submission.HubTransfer

/-!
# Rational single-graph Turán exponents

We maintain a rooted bipartite pattern with `a` interior vertices and `b` edges.
At excess exponent `x = 1 - a/b`, every positive clean power satisfies the desired
upper bound. The lower bound for sufficiently large clean powers comes from
`Pattern.rpow_isBigO_extremalNumber_powerGraph`.

A length-`m+1` replacement of each old edge, with hubs attached directly to the
old interiors, changes `(a,b)` to `(a+m*b,(m+1)*b+a)`. The corresponding map
`x ↦ 1/(m+2-x)` is the upper transfer in `Hub.transfer`. Its inverse at `p/q`
uses `k = (q-1)/p` and excess `((k+1)*p-q)/p`, with strictly smaller denominator.
-/

namespace Erdos571.Construction
open Filter SimpleGraph PowerAlgebra

private def Upper {I : Type} (H : SimpleGraph I) (x : ℝ) : Prop :=
  (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ)^(1+x)

private def Realizes (x : ℝ) : Prop :=
  ∃ (r a b : ℕ) (P : Pattern r a b), P.HubInvariant ∧ x = 1-(a:ℝ)/b ∧
    ∀ t : ℕ, 0 < t → Upper (P.powerGraph t) x

private theorem seed : Realizes 0 :=
  ⟨1,2,2,Pattern.hubSeed,Pattern.hubSeed_invariant, by norm_num, Pattern.hubSeed_upper⟩

private theorem lift_upper {r a b : ℕ} (P : Pattern r a b) (hi : P.HubInvariant)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) {t : ℕ} (ht : 0 < t)
    (u : Upper (P.powerGraph t) x) (m : ℕ) :
    Upper ((P.hubLift m).powerGraph t) (1/((m:ℝ)+2-x)) := by
  have hc := P.powerGraph_connected hi.connected hi.root_pos ht
  obtain ⟨C, hC⟩ := Hub.transfer (P.powerDiagram t) (by simpa using hc) m x hx hx'
    (by simpa only [Upper, P.powerDiagram_graph] using u)
  let B : ℝ := max C 0
  have hB : 0 ≤ B := le_max_right ..
  apply Asymptotics.IsBigO.of_bound B
  apply Filter.Eventually.of_forall
  intro n
  simp only [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  conv_lhs => rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg _ (by positivity)).mpr
  intro G _ hfree
  have hno : ¬ Nonempty (Hub.Placement G (P.powerDiagram t) m) :=
    fun h => hfree (P.hubLift_powerGraph_isContained_of_placement h)
  have h := hC G hno
  rw [Fintype.card_fin] at h
  exact h.trans
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private theorem lift {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (R : Realizes x) (m : ℕ) :
    Realizes (1/((m:ℝ)+2-x)) := by
  obtain ⟨r,a,b,P,hi,hr,u⟩ := R
  refine ⟨_,_,_,P.hubLift m, hi.hubLift m, ?_, fun t ht => lift_upper P hi hx hx' ht (u t ht) m⟩
  have hb : 0 < (b:ℝ) := Nat.cast_pos.mpr hi.edges_pos
  have ha : 0 < (a:ℝ) := Nat.cast_pos.mpr hi.inner_pos
  have heq : (m:ℝ)+2-x = (((m:ℝ)+1)*b+a)/b := by
    rw [hr]; field_simp; ring
  rw [heq, one_div_div]
  push_cast
  have hd : 0 < ((m:ℝ)+1)*b+a := by positivity
  field_simp
  ring

/-- Terminating negative continued-fraction recursion, including zero excess. -/
private theorem reaches (p q : ℕ) (hpq : p < q) : Realizes ((p:ℝ)/q) := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    by_cases hp : p = 0
    · simpa [hp] using seed
    have hp' : 0 < p := Nat.pos_of_ne_zero hp
    let k := (q-1)/p
    let v := (q-1)%p
    let s := p-(v+1)
    have hv : v < p := Nat.mod_lt _ hp'
    have hk : 1 ≤ k := Nat.div_pos (by omega : p ≤ q-1) hp'
    have hsum : v+p*k=q-1 := Nat.mod_add_div _ _
    have hs : s < p := by dsimp [s]; omega
    have hbudget : q+s=(k+1)*p := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k p]; dsimp [s]; omega
    have hprev := ih p hpq s hs
    have hpr : 0 < (p:ℝ) := Nat.cast_pos.mpr hp'
    have hqr : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hpq)
    have hsr : (s:ℝ)/p < 1 := (div_lt_one hpr).mpr (by exact_mod_cast hs)
    have hbudget' : (q:ℝ)+s=((k:ℝ)+1)*p := by exact_mod_cast hbudget
    have hden : (((k-1:ℕ):ℝ)+2-(s:ℝ)/p) = (q:ℝ)/p := by
      rw [Nat.cast_sub hk, Nat.cast_one]; field_simp; linarith only [hbudget']
    have hstep := lift (by positivity : 0 ≤ (s:ℝ)/p) hsr hprev (k-1)
    rwa [hden, one_div_div] at hstep

/-- Select a single sufficiently large fixed clean power and relabel it on `Fin`. -/
private theorem select {x : ℝ} (h : Realizes x) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      (fun n : ℕ => (extremalNumber n G : ℝ)) =Θ[atTop] fun n : ℕ => (n:ℝ)^(1+x) := by
  classical
  obtain ⟨r,a,b,P,hi,hx,upper⟩ := h
  obtain ⟨t₀, lower⟩ := P.rpow_isBigO_extremalNumber_powerGraph hi.connected hi.root_pos hi.not_isIsolated
  let t := max t₀ 1
  have ht : 0 < t := show 1 ≤ t from le_max_right t₀ 1
  have hpow : 1+x = (2:ℝ) - a/b := by rw [hx]; ring
  let e := Fintype.equivFin (PowerLabel r a t)
  let G := (P.powerGraph t).map e
  let i : P.powerGraph t ≃g G := Iso.map e _
  refine ⟨_, G, (P.powerGraph_isBipartite t).of_hom i.symm.toHom, ?_⟩
  simp_rw [← extremalNumber_congr_right i]
  exact ⟨upper t ht, by simpa only [hpow] using lower t (le_max_left ..)⟩

/-- The realization for each rational in the half-open interval. -/
theorem rational (α : ℚ) (h₁ : 1 ≤ α) (h₂ : α < 2) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  let x := α-1
  have hnon : 0 ≤ x := sub_nonneg.mpr h₁
  have hlt : x < 1 := by dsimp [x]; linarith
  have hn : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hnon)
  have hfrac : (x.num.natAbs : ℚ) / x.den = x := by rw [← Int.cast_natCast, hn, Rat.num_div_den]
  have hpq : x.num.natAbs < x.den := by
    exact_mod_cast (div_lt_one (Nat.cast_pos.mpr x.den_pos : (0:ℚ) < x.den)).mp (hfrac.trans_lt hlt)
  have hx : (x.num.natAbs : ℝ) / x.den = (x:ℝ) := by simpa using congrArg (fun z : ℚ => (z:ℝ)) hfrac
  have h := select (reaches _ _ hpq)
  have hα : 1 + (x.num.natAbs : ℝ)/x.den = (α:ℝ) := by rw [hx]; dsimp [x]; push_cast; ring
  simpa only [hα] using h

end Erdos571.Construction
