import Submission.Base
import Submission.Grow
import Submission.Lower
import Submission.Regular
import Submission.RouteBound

/-! # Iteration of the two-hub construction

The parameter here is the *slope*: slope `x` means growth as `n^(1+x)`.
For a template with `a` unrooted vertices and `b` edges, the algebraic lower
construction has slope `1 - a/b`. Subdividing each edge `m` times and adding
one root spoke at each old unrooted vertex changes `(a,b)` to
`(a + m*b, a + (m+1)*b)`. The upper routing estimate transforms the slope
by precisely the same rule, namely `x ↦ 1/(m+2-x)`.
-/
namespace E571
open SimpleGraph Asymptotics Filter

/-- One template gives upper bounds at all positive petal counts; the petal
count that works for the lower bound can thus be chosen afterwards. -/
private def Realizes (x : ℝ) : Prop := ∃ P : Rooted, 0 < P.a ∧ P.a ≤ P.b ∧
  x = 1 - (P.a : ℝ) / P.b ∧ ∀ t : ℕ, 0 < t → (P.power t).Upper x

private lemma realizes_zero : Realizes 0 := by
  refine ⟨seed, ?_, ?_, ?_, seed_upper⟩ <;> simp [seed_a, seed_b]

private lemma realizes_step {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (h : Realizes x) (m : ℕ) :
    Realizes (1 / ((m:ℝ)+2-x)) := by
  obtain ⟨P,ha,hab,hxP,hU⟩ := h
  have hb : 0 < P.b := ha.trans_le hab
  have hβ : 0 < 1 / ((m:ℝ)+2-x) := by
    apply one_div_pos.mpr; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hβ' : 1 / ((m:ℝ)+2-x) < 1 := by
    apply (div_lt_one (one_div_pos.mp hβ)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) m]
  refine ⟨P.grow m, ?_, ?_, ?_, ?_⟩
  · rw [P.a_grow]; omega
  · rw [P.a_grow, P.b_grow, Nat.add_mul, Nat.one_mul]; omega
  · have hb' : (0:ℝ) < P.b := by exact_mod_cast hb
    have ha' : (0:ℝ) < P.a := by exact_mod_cast ha
    have hz : (0:ℝ) < (P.a:ℝ) + ((m:ℝ)+1)*P.b := by positivity
    have hxz := (one_div_pos.mp hβ).ne'
    rw [P.a_grow, P.b_grow]
    push_cast
    field_simp [hxz, hz.ne']
    rw [hxP]; field_simp; ring
  · intro t ht
    apply regularize_upper _ hβ hβ'
    intro K
    obtain ⟨C,hC,h⟩ := routeBound (P.power t) m hx hx' (hU t ht) K
    refine ⟨C,hC,?_⟩
    intro W _ G _ c d hc hd hf
    exact h W G c d hc hd (fun hr => hf (P.fits_grow_of_routed ht hb hc hr))

/-- A negative continued fraction with partial denominators at least two.
If `p/q > 0`, its predecessor is `p'/p` where `(m+2)*p = q+p'` and
`p' < p < q`. No coprimality is required. -/
private theorem realizes_fraction (q : ℕ) : ∀ p : ℕ, p < q → Realizes ((p:ℝ)/q) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro p hpq
    rcases eq_or_ne p 0 with rfl|hp0
    · simpa using realizes_zero
    have hp : 0 < p := Nat.pos_of_ne_zero hp0
    let k := (q-1)/p
    let r := (q-1)%p
    let p' := p-1-r
    let m := k-1
    have hk : 1 ≤ k := (Nat.le_div_iff_mul_le hp).mpr (by simp; omega)
    have hr : r < p := Nat.mod_lt _ hp
    have hd : r + p*k = q-1 := Nat.mod_add_div (q-1) p
    have hsmall : p' < p := by dsimp [p']; omega
    have heq : (m+2)*p = q + p' := by
      rw [show m+2 = k+1 by dsimp [m]; omega, Nat.add_mul, Nat.one_mul, Nat.mul_comm k p]
      dsimp [p']; omega
    have hpR : (0:ℝ) < p := by exact_mod_cast hp
    have hqR : (0:ℝ) < q := by exact_mod_cast hp.trans hpq
    have hy : (p':ℝ)/p < 1 := (div_lt_one hpR).mpr (by exact_mod_cast hsmall)
    have hh := realizes_step (x := (p':ℝ)/p) (by positivity) hy (ih p hpq p' hsmall) m
    have heq' : ((m:ℝ)+2)*p = (q:ℝ)+p' := by exact_mod_cast heq
    have hden : 0 < (m:ℝ)+2-(p':ℝ)/p := by linarith [Nat.cast_nonneg (α := ℝ) m]
    convert hh using 1
    apply (div_eq_div_iff hqR.ne' hden.ne').mpr
    calc (p:ℝ) * ((m:ℝ)+2 - (p':ℝ)/p) = (m+2)*p - p' := by field_simp
         _ = 1 * q := by linarith

private lemma realizes_rat {u : ℚ} (hu : 0 ≤ u) (hu' : u < 1) : Realizes (u : ℝ) := by
  have hn : 0 ≤ u.num := Rat.num_nonneg.mpr hu
  have heq : (u : ℝ) = (u.num.toNat : ℝ)/u.den := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hn).symm
  have hd : 0 < (u.den : ℝ) := by exact_mod_cast u.den_pos
  have hp : (u.num.toNat : ℝ) < u.den := (div_lt_one hd).mp (heq ▸ (by exact_mod_cast hu' : (u:ℝ)<1))
  rw [heq]
  exact realizes_fraction _ _ (by exact_mod_cast hp)

/-- The finite bipartite witness, relabeled on a `Fin` type. -/
theorem solve (α : ℚ) (hα : 1 ≤ α) (hα' : α < 2) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  classical
  rcases hα.eq_or_lt with h|h
  · subst α; simpa using endpoint
  let u := α-1
  have hu : 0 < u := sub_pos.mpr h
  have hu' : u < 1 := by dsimp [u]; linarith
  have hx : 0 < (u:ℝ) := by exact_mod_cast hu
  have hαeq : (α:ℝ) = 1 + (u:ℝ) := by dsimp [u]; push_cast; ring
  obtain ⟨P,ha,hab,hxP,hU⟩ := realizes_rat hu.le hu'
  have hb : (0:ℝ) < P.b := by exact_mod_cast ha.trans_le hab
  have hab' : P.a < P.b := by
    exact lt_of_le_of_ne hab (fun he => by rw [hxP, he, div_self hb.ne', sub_self] at hx; exact (lt_irrefl _ hx))
  obtain ⟨t,ht,hL⟩ := rooted_lower P ha hab'
  let H := P.power t
  have he : (((P.b-P.a : ℕ) : ℝ)/P.b) = (u:ℝ) := by
    rw [Nat.cast_sub hab, sub_div, div_self hb.ne', hxP]
  rw [he] at hL
  have hT : IsTheta atTop (fun n : ℕ => (extremalNumber n H.graph : ℝ))
      (fun n : ℕ => (n:ℝ)^(1+(u:ℝ))) := ⟨upper_extremal_isBigO (hU t ht), hL⟩
  let f := Fintype.equivFin H.V
  let G := H.graph.map f
  have iso : H.graph ≃g G := SimpleGraph.Iso.map f H.graph
  have hbip : H.graph.IsBipartite := by
    refine ⟨⟨(fun v => if H.side v then (1 : Fin 2) else 0),?_⟩⟩
    rintro v w ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> simp
  refine ⟨_, G, hbip.map f.toEmbedding, ?_⟩
  simpa only [← extremalNumber_congr_right iso, hαeq] using hT

end E571
