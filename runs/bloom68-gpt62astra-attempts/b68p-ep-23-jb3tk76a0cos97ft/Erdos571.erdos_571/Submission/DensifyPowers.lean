import Submission.DensifyUpper
import Submission.Erdos571CleanLower

/-!
# Densification closes an eligible clean-power witness class

`Realizable a b` asks for a *single* eligible finite rooted graph with
exactly `a` nonroots and `b` edges, and only an **upper** bound for each
sufficiently large fixed clean power. Constants may depend on the power.
No local balance inequalities or lower bounds occur in this input.
-/

namespace E571.Densify
open SimpleGraph Finset Erdos571Clean Asymptotics Filter
noncomputable section

universe u
variable {V : Type u}

open scoped Classical in
/-- The ordinary-graph hypotheses of the clean lower, including exact counts. -/
structure Eligible [Fintype V] (a b : ℕ) (G : SimpleGraph V) (R : Finset V) : Prop where
  connected : G.Connected
  bipartite : G.IsBipartite
  independent : G.IsIndepSet R
  roots_nonempty : R.Nonempty
  roots_proper : R ≠ univ
  nonroots : Fintype.card V - #R = a
  edges : #G.edgeFinset = b

/-- Asymptotic upper for every sufficiently large **fixed** power, not a
bound uniform in the power and not an extremal number for a family. -/
def PowerUpper (a b : ℕ) (G : SimpleGraph V) (R : Finset V) : Prop :=
  ∃ t₀ : ℕ, ∀ t ≥ t₀, Upper (cleanPower G R t) (2 - (a:ℝ)/b)

/-- An existential over actual finite rooted graphs, with the indicated
numerator and denominator witnessed as counts (not just as a fraction). -/
def Realizable (a b : ℕ) : Prop := ∃ (V : Type u) (i : Fintype V) (G : SimpleGraph V) (R : Finset V),
    @Eligible V i a b G R ∧ PowerUpper a b G R

/-- The sparse-side input may itself be proved by forcing on almost regular
bipartite hosts. All regularization constants may depend on the fixed power. -/
theorem powerUpper_of_forces (reg : RegularizeBridge.{u}) {a b : ℕ} (ha : 0 < a) (hab : a < b)
    {G : SimpleGraph V} {R : Finset V}
    (h : ∃ t₀ : ℕ, ∀ t ≥ t₀, Forces (b-a) b (fun H => cleanPower G R t ⊑ H.G)) :
    PowerUpper a b G R := by
  obtain ⟨t₀, ht₀⟩ := h
  have hb : (b:ℝ) ≠ 0 := by exact_mod_cast (ha.trans hab).ne'
  have he : 1 + ((b-a:ℕ):ℝ)/b = 2 - (a:ℝ)/b := by rw [Nat.cast_sub hab.le]; field_simp; ring
  exact ⟨t₀, fun t ht => he ▸ reg (by omega : 0 < b-a) (by omega : b-a < b) _ (ht₀ t ht)⟩

/-- Introduce a clean witness using any concrete finite vertex type. -/
theorem Eligible.realizable [i : Fintype V] {a b : ℕ} {G : SimpleGraph V} {R : Finset V}
    (e : Eligible a b G R) (h : PowerUpper a b G R) : Realizable.{u} a b := ⟨V,i,G,R,e,h⟩

/-- Deleting unused new roots preserves connectedness and costs no edges or nonroots. -/
theorem Eligible.step [Fintype V] {a b : ℕ} {G : SimpleGraph V} {R : Finset V} (e : Eligible a b G R)
    {c : V → Bool} (hp : Proper G c) : Eligible a (a+b) (stepGraph G R c) (stepRoots R c) := by
  classical
  refine ⟨step_connected R c e.connected,step_bipartite R hp,step_independent c e.independent,
    step_roots_nonempty c e.roots_nonempty,?_,(step_nonroot_count R c).trans e.nonroots,?_⟩
  · intro hu
    exact e.roots_proper (eq_univ_of_forall fun v => inl_mem_disjSum.mp (show Sum.inl v ∈ stepRoots R c by rw [hu]; simp))
  · rw [step_edge_count, e.nonroots, e.edges]

/-- Upper bound for the *specific* transformed clean template. -/
theorem powerUpper_step (regularize : RegularizeBridge.{u}) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    {G : SimpleGraph V} {R : Finset V} {c : V → Bool} (hc : G.Connected) (hr : R.Nonempty)
    (hp : Proper G c) (h : PowerUpper a b G R) : PowerUpper a (a+b) (stepGraph G R c) (stepRoots R c) := by
  obtain ⟨t₀,ht₀⟩ := h
  refine ⟨max t₀ 1,fun t ht => ?_⟩
  have ht' : 0 < t := (le_max_right _ _).trans ht
  have hu := cone_upper regularize ha hab (connected_power hc hr ht') (proper_power hp R t)
    (ht₀ t ((le_max_left _ _).trans ht))
  exact upper_of_contained (step_power_contained ..) (by simpa only [Nat.cast_add] using hu)

/-- KKL closure on exact clean witnesses, with no balance assumption. -/
theorem densifies (regularize : RegularizeBridge.{u}) {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (h : Realizable.{u} a b) : Realizable.{u} a (a+b) := by
  classical
  obtain ⟨V,i,G,R,e,h⟩ := h
  obtain ⟨c,hp⟩ := exists_proper e.bipartite
  exact (e.step hp).realizable (powerUpper_step regularize ha hab.le e.connected e.roots_nonempty hp h)

/-- No new lower hypothesis: apply the generic clean lower to the very
same power as in the upper, taking the maximum of the two thresholds. -/
theorem Eligible.power_theta [Fintype V] {a b : ℕ} {G : SimpleGraph V} {R : Finset V}
    (e : Eligible a b G R) (ha : 0 < a) (hab : a < b) (h : PowerUpper a b G R) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, (fun n : ℕ => (extremalNumber n (cleanPower G R t) : ℝ)) =Θ[atTop]
      (fun n : ℕ => (n : ℝ)^(2 - (a:ℝ)/b)) := by
  classical
  have hb : (b:ℝ) ≠ 0 := by exact_mod_cast (ha.trans hab).ne'
  obtain ⟨l,hl⟩ := cleanPower_omega G R (B := b) (P := b-a) e.connected e.bipartite e.independent
    e.roots_nonempty e.roots_proper (by omega) (by omega) (by rw [e.nonroots,e.edges,Nat.sub_sub_self hab.le,mul_comm])
  have he : 1 + ((b-a:ℕ):ℝ)/b = 2 - (a:ℝ)/b := by rw [Nat.cast_sub hab.le]; field_simp; ring
  rw [he] at hl
  obtain ⟨u,hu⟩ := h
  exact ⟨max l u,fun t ht => ⟨hu t ((le_max_right _ _).trans ht),hl t ((le_max_left _ _).trans ht)⟩⟩

/-- The KKL template, not just some graph with the new exponent, has matching
bounds for every sufficiently large fixed power. -/
theorem Eligible.step_theta (reg : RegularizeBridge.{u}) [Fintype V] {a b : ℕ}
    {G : SimpleGraph V} {R : Finset V} (e : Eligible a b G R) (ha : 0 < a) (hab : a ≤ b)
    {c : V → Bool} (hp : Proper G c) (h : PowerUpper a b G R) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      (fun n : ℕ => (extremalNumber n (cleanPower (stepGraph G R c) (stepRoots R c) t) : ℝ)) =Θ[atTop]
        (fun n : ℕ => (n : ℝ)^(2 - (a:ℝ)/(a+b:ℕ))) :=
  (e.step hp).power_theta ha (by omega) (powerUpper_step reg ha hab e.connected e.roots_nonempty hp h)

/-- The output is a single ordinary bipartite graph on `Fin q`. -/
theorem Realizable.realized {a b : ℕ} (h : Realizable.{u} a b) (ha : 0 < a) (hab : a < b) :
    Erdos571Audit.Realized (2 - (a:ℚ)/b) := by
  classical
  obtain ⟨V,i,G,R,e,h⟩ := h
  obtain ⟨t₀,hθ⟩ := e.power_theta ha hab h
  apply Erdos571Audit.realized_of_fintype (cleanPower_bipartite G R t₀ e.bipartite)
  simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using hθ t₀ le_rfl

end
end E571.Densify
