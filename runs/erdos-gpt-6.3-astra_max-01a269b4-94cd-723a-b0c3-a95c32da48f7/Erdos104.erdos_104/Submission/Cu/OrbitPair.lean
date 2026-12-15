import Submission.Cu.OrbitAut

/-! Relations determining images of centers, with or without a fixed generic vertex. -/
noncomputable section
namespace Erdos104.Cu.Orbit
open Polynomial
open scoped Polynomial.Bivariate
attribute [local instance] countablePoly

variable {K : Type} [Field K] {k : Subfield K} {a b p : Pt K} {x y : K}

abbrev ev (k : Subfield K) (x y : K) : k[X][Y] →+* K := (aevalAeval x y).toRingHom
abbrev fiber (x : K) (F : k[X][Y]) : K[X] := F.map (aeval x).toRingHom

theorem ev_eval (F : k[X][Y]) : ev k x y F = eval y (fiber x F) := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG => rw [map_add, hF, hG]; simp only [fiber, Polynomial.map_add, eval_add]
  | monomial n r =>
    change aevalAeval x y (monomial n r) = eval y _
    rw [← C_mul_X_pow_eq_monomial, map_mul, aevalAeval_C, map_pow, aevalAeval_Y]
    simp only [fiber, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      eval_mul, eval_C, eval_pow, eval_X]
    rfl

theorem ev_eval₂ (F : k[X][Y]) : ev k x y F = eval₂ (aeval x).toRingHom y F := by
  rw [ev_eval, fiber, eval_map]

theorem ev_aut (σ : Aut k) (F : k[X][Y]) :
    σ (ev k x y F) = ev k (σ x) (σ y) F := by
  have h : σ.toAlgHom.comp (aevalAeval x y) = aevalAeval (σ x) (σ y) := by
    ext <;> simp
  exact AlgHom.congr_fun h F

theorem ev_swap (F : k[X][Y]) : ev k x y (Bivariate.swap F) = ev k y x F :=
  Bivariate.aevalAeval_swap x y F

theorem eval₂_mem {R : Type} [CommRing R] {f : R →+* K} {L : Subfield K}
    (hf : ∀ z, f z ∈ L) (hx : x ∈ L) (q : R[X]) : eval₂ f x q ∈ L := by
  induction q using Polynomial.induction_on' with
  | add _ _ ha hb => rw [eval₂_add]; exact L.add_mem ha hb
  | monomial n r => rw [eval₂_monomial]; exact L.mul_mem (hf _) (L.pow_mem hx _)

theorem eval_mem (P : k[X]) : aeval x P ∈ Adj k {x} := by
  rw [aeval_def]
  exact eval₂_mem (f := algebraMap k K) (x := x) (L := Adj k {x}) (fun r ↦ mem_k r.2) (mem_s rfl) _

theorem ev_mem (F : k[X][Y]) : ev k x y F ∈ Adj k {x,y} := by
  rw [ev_eval₂]
  apply eval₂_mem _ (mem_s (by simp))
  intro r
  change aeval x r ∈ _
  rw [aeval_def]
  exact eval₂_mem (f := algebraMap k K) (x := x) (fun r ↦ mem_k r.2) (mem_s (by simp)) _

theorem alg_root {P : K[X]} (h : ∀ n, P.coeff n ∈ k) (hne : P ≠ 0) (hy : eval y P = 0) :
    Alg k y := by
  obtain ⟨Q, hQ⟩ := (mem_lifts (f := algebraMap k K) P).mp ((lifts_iff_coeff_lifts _).mpr
    fun n ↦ ⟨⟨_, h n⟩, rfl⟩)
  refine ⟨Q, fun hz ↦ hne (hQ.symm.trans (by rw [hz, Polynomial.map_zero])), ?_⟩
  rwa [aeval_def, ← eval_map, hQ]

theorem dep {F : k[X][Y]} (hF : F ≠ 0) (hx : ¬ Alg k x) (hy : ev k x y F = 0) :
    Alg (Adj k {x}) y := by
  rw [ev_eval] at hy
  refine alg_root (P := fiber x F) ?_ ((Polynomial.map_ne_zero_iff (f := (aeval (R := k) x).toRingHom)
    (transcendental_iff_injective.mp hx)).mpr hF) hy
  intro n
  rw [fiber, coeff_map]
  exact eval_mem _

private theorem free_eval (h : ¬ Alg (Adj k {a.1, a.2}) x) (G : (k[X][Y])[X]) :
    eval₂ (ev k a.1 a.2) x G = 0 ↔ ∀ i, ev k a.1 a.2 (G.coeff i) = 0 := by
  rw [← eval_map]
  constructor
  · intro he
    have hz : G.map (ev k a.1 a.2) = 0 := by
      by_contra hn
      exact h (alg_root (fun i ↦ by rw [coeff_map]; exact ev_mem _) hn he)
    intro i
    rw [← coeff_map, hz, coeff_zero]
  · intro he
    have hz : G.map (ev k a.1 a.2) = 0 := by ext i; rw [coeff_map, he, coeff_zero]
    rw [hz, eval_zero]

theorem lift_pair {e : K ≃+* K} (h : ∀ F, e (ev k a.1 a.2 F) = ev k b.1 b.2 F) :
    ∃ σ : Aut k, (∀ z, σ z = e z) ∧ σ a.1 = b.1 ∧ σ a.2 = b.2 := by
  change ∀ F : k[X][Y], e (aevalAeval a.1 a.2 F) = aevalAeval b.1 b.2 F at h
  refine ⟨{ toRingEquiv := e, commutes' := fun r ↦ ?_ }, fun _ ↦ rfl, ?_, ?_⟩
  · change e (algebraMap k K r) = algebraMap k K r
    simpa only [aevalAeval_C, aeval_C] using h (C (C r))
  · change e a.1 = b.1
    simpa only [aevalAeval_X] using h (C X)
  · change e a.2 = b.2
    simpa only [aevalAeval_Y] using h Y

variable [Uncountable K] [IsAlgClosed K] [Countable k]

theorem pair_aut (h : ∀ F, ev k a.1 a.2 F = 0 ↔ ev k b.1 b.2 F = 0) :
    ∃ σ : Aut k, σ a.1 = b.1 ∧ σ a.2 = b.2 := by
  obtain ⟨e, he⟩ := extend_ker _ _ h
  obtain ⟨σ, -, hσ⟩ := lift_pair (a := a) (b := b) he
  exact ⟨σ, hσ⟩

theorem pair_sheet (hi : onC a p) (hj : onC b p)
    (ha : ¬ Alg (Adj k {a.1,a.2}) p.1) (hb : ¬ Alg (Adj k {b.1,b.2}) p.1)
    (h : ∀ F, ev k a.1 a.2 F = 0 ↔ ev k b.1 b.2 F = 0) : b ∈ sheet k p a := by
  have h' (G : (k[X][Y])[X]) : eval₂ (ev k a.1 a.2) p.1 G = 0 ↔
      eval₂ (ev k b.1 b.2) p.1 G = 0 := by
    rw [free_eval (a := a) ha, free_eval (a := b) hb]
    exact forall_congr' fun i ↦ h _
  obtain ⟨e, he⟩ := extend_ker (K := K) (R := (k[X][Y])[X]) (eval₂RingHom (ev k a.1 a.2) p.1)
    (eval₂RingHom (ev k b.1 b.2) p.1) h'
  simp only [coe_eval₂RingHom] at he
  obtain ⟨σ, hσ, h1, h2⟩ := lift_pair (k := k) (e := e) (a := a) (b := b)
    (fun F ↦ by simpa only [eval₂_C] using he (C F))
  have hp : σ p.1 = p.1 := by rw [hσ]; simpa only [eval₂_X] using he X
  refine ⟨σ, hp, ?_, h1, h2⟩
  conv_lhs => rw [inc_eq hi]
  rw [map_add, map_inv₀, map_sub, hp, h1, h2, ← inc_eq hj]

end Erdos104.Cu.Orbit
