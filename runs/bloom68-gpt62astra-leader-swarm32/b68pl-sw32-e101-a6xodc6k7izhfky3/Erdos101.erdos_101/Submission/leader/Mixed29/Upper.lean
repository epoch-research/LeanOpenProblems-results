import Submission.Mixed29.ValuedProfile

/-! Uniform equicharacteristic-zero mixed-hyperplane rarity in a genuine four-web.
The two geometric endpoints are isolated from the choice of field and valuation. -/
noncomputable section
namespace Erdos101.Mixed29
open Function Finset Matrix EuclideanGeometry Filter
open scoped EuclideanGeometry Topology

/-- The tight-pair endpoint for honest drawings, with its four elementary hypotheses
exposed. It is enough to ask for a non-strict counting bound. -/
def TightUpper : Prop := ∀ d : ℕ, 0 < d → ∃ τ : ℝ, 0 < τ ∧ ∃ N : ℕ,
  ∀ {E V : Type} [Fintype V] (S : Finset E) (p : Fin 4 → E → V) (a : V → Pt) (l : E → Pt),
    N ≤ Fintype.card V → (∀ i j : Fin 4, i ≠ j → Set.InjOn (fun e => (p i e,p j e)) ↑S) →
    Set.InjOn l ↑S → (∀ e ∈ S, ∀ i, (a (p i e)).2 = (l e).1 * (a (p i e)).1 + (l e).2) →
    (∀ e ∈ S, Function.Injective (fun i => a (p i e))) →
    ∀ (ρ : Perm4) (B : Finset E), B ⊆ S → (∀ e ∈ B, Tight τ (fun i => (a (p (ρ i) e)).1)) →
      d*B.card ≤ (Fintype.card V)^2

/-- Definitionally `Erdos101.PacketFamily.AntiBalanced`: no relationship between
    the real primary and the varying complex charts is imposed. -/
def NoBalanced : Prop := ∀ κ : ℝ, 0 < κ → ∀ d : ℕ, ∃ N : ℕ,
  ∀ {E V : Type} [Fintype V] (S : Finset E) (p : Fin 4 → E → V) (q : V → ℝ²),
    N ≤ Fintype.card V → Function.Injective q → NonCollinearFor 5 (Set.range q) →
    (∀ e ∈ S, Function.Injective (fun i => p i e)) →
    (∀ e ∈ S, Collinear ℝ (Set.range (fun i => q (p i e)))) →
    (∀ i j : Fin 4, i ≠ j → Set.InjOn (fun e => (p i e,p j e)) ↑S) →
    ¬(∀ G : ℝ, 0 < G → Balanced S p κ G d)

open Classical in
/-- The actual mixed events, not a count of mixed role-color pairs. -/
def mixed {E V : Type*} (S : Finset E) (p : Fin 4 → E → V) (b : V → Bool) : Finset E :=
  S.filter fun e => ∃ i j : Fin 4, b (p i e) ≠ b (p j e)

/-- For any fixed density, beyond a single size threshold, at most the requested
proportion of all label pairs can support retained marked quartets with exactly
two limiting classes distinguished by a binary mask. All constants are chosen
before seeing either drawing, the rank profile, label roles, or their mask. -/
theorem limit_sparse (ht : TightUpper) (ha : NoBalanced) (H : ℕ) :
    ∃ N : ℕ, ∀ {V E : Type} [Fintype V] (S : Finset E) (p : Fin 4 → E → V) (q : V → ℝ²)
        (X : Draws S p) (hit : V → Bool), N ≤ Fintype.card V → Injective q →
      NonCollinearFor 5 (Set.range q) → (∀ e ∈ S, Collinear ℝ (Set.range (fun i => q (p i e)))) →
      (∀ i j : Fin 4, i ≠ j → Set.InjOn (fun e => (p i e,p j e)) ↑S) →
      (∀ e ∈ S, (∃ i j, hit (p i e) ≠ hit (p j e)) →
        ∀ i j, X.xlim (p i e) = X.xlim (p j e) ↔ hit (p i e) = hit (p j e)) →
      H * (mixed S p hit).card ≤ (Fintype.card V)^2 := by
  classical
  by_cases hH : H = 0
  · subst H; exact ⟨0,by intros; simp⟩
  have hHpos := Nat.pos_iff_ne_zero.mpr hH
  obtain ⟨τ,hτ,n0,htiny⟩ := ht (2*24*48*H) (Nat.mul_pos (by decide) hHpos)
  obtain ⟨n1,hstop⟩ := ha (min τ 1/4) (by positivity) (96*H)
  refine ⟨max n0 n1 + 1,?_⟩
  intro V E _ S p q X hit hn hq hcap hcol hpair hb
  by_contra! hd
  let T := mixed S p hit
  have hT : T ⊆ S := filter_subset _ _
  have hm (e : E) (he : e ∈ T) : ∃ i j, hit (p i e) ≠ hit (p j e) := (mem_filter.mp he).2
  let X' : Draws T p := ⟨X.p,X.l,X.xlim,X.tend,fun n => (X.l_inj n).mono (by exact_mod_cast hT),
    fun n e he => X.meets n e (hT he),fun n e he => X.x_inj n e (hT he)⟩
  obtain ⟨σ,hσ⟩ := split X' hit hm (fun e he => hb e (hT he) (hm _ he)) H hHpos (by omega) hd.le τ hτ
    (fun n ρ B hB hDy => htiny S p (X.p n) (X.l n) (by omega) hpair (X.l_inj n) (X.meets n)
      (fun e he _ _ h => X.x_inj n e he (congrArg Prod.fst h)) ρ B (Subset.trans hB hT) hDy)
  apply hstop T (fun i => p (σ i)) q (by omega) hq hcap _ _ _ hσ
  · intro e he i j h
    apply σ.injective
    apply X.x_inj 0 e (hT he)
    exact congrArg (fun v => (X.p 0 v).1) h
  · intro e he
    apply (hcol e (hT he)).subset
    exact fun _ ⟨i,hi⟩ => ⟨σ i,hi⟩
  · intro i j h
    exact (hpair (σ i) (σ j) (σ.injective.ne h)).mono (by exact_mod_cast hT)

universe k g is
open Classical in
/-- Actual residue-hyperplane sparsity, uniformly in *all* valued fields and
frame/horizon data. The original real primary `P` need only be faithful on the
marked incidences; in particular it need not be a specialization of a minimizing
function-field chart. -/
theorem sparse (ht : TightUpper) (ha : NoBalanced) (H : ℕ) :
    ∃ N : ℕ, ∀ {K : Type k} {Γ : Type g} {I : Type is} {V E : Type} [Field K] [CharZero K]
      [LinearOrderedCommGroupWithZero Γ] [Fintype I] [DecidableEq I] [Nonempty I] [Fintype V]
      (S : Finset E) (p : Fin 4 → E → V) (q : V → I → K) (_W : Trace S p q) (P : V → ℝ²),
      N ≤ Fintype.card V → Injective P → NonCollinearFor 5 (Set.range P) →
      (∀ e ∈ S, Collinear ℝ (Set.range (fun i => P (p i e)))) → (∀ i, q i ≠ 0) →
      ∀ (v : Valuation K Γ) [CharZero (IsLocalRing.ResidueField v.integer)] (T : Matrix I I K), IsUnit T →
      ∀ u : I → IsLocalRing.ResidueField v.integer, u ≠ 0 →
      H * (mixed S p (fun i => decide (u ⬝ᵥ LocalGauge26.reduced v (T *ᵥ q i) = 0))).card ≤
        (Fintype.card V)^2 := by
  classical
  obtain ⟨N,hN⟩ := limit_sparse ht ha H
  refine ⟨N,?_⟩
  intro K Γ I V E _ _ _ _ _ _ _ S p q W P hn hP hcap hcol hq v _ T hT u hu
  obtain ⟨C⟩ := valued_profile W hq v T hT u hu
  exact hN S p P (C.draws W) _ hn hP hcap hcol (fun _ _ h => W.pair h) C.binary

end Erdos101.Mixed29
#print axioms Erdos101.Mixed29.sparse
