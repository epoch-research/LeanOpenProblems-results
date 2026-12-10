import FormalConjecturesUtil

/-! Complete bipartite homomorphism abundance and fixed-coordinate bad event counting. -/
namespace Erdos713.Biclique12
noncomputable section
open Finset Function
open scoped Classical

variable {A B : Type*} [Fintype A] [Fintype B]

/-- A relation's edge count. -/
def edges (R : A → B → Prop) : ℕ := ∑ b, (univ.filter fun a => R a b).card

/-- All ordered homomorphisms of a complete bipartite graph into a relation. -/
def grids (P T : Type*) [Fintype P] [Fintype T] (R : A → B → Prop) :
    Finset ((P → A) × (T → B)) := univ.filter fun (x,y) => ∀ p t, R (x p) (y t)

private lemma card_all {I X : Type*} [Fintype I] [Fintype X] (s : Finset X) :
    (univ.filter fun f : I → X => ∀ i, f i ∈ s).card = s.card ^ Fintype.card I := by
  rw [show (univ.filter fun f : I → X => ∀ i, f i ∈ s) = Fintype.piFinset (fun _ : I => s) by
    ext f; simp]
  simp

private lemma card_all' {I X : Type*} [Fintype I] [Fintype X] (p : X → Prop) :
    (univ.filter fun f : I → X => ∀ i, p (f i)).card = (univ.filter p).card ^ Fintype.card I := by
  simpa only [mem_filter_univ] using card_all (I:=I) (univ.filter p)

/-- Coordinates adjacent to an entire ordered tuple. -/
def common (R : A → B → Prop) {P : Type*} (x : P → A) : Finset B := univ.filter fun b => ∀ p, R (x p) b

lemma common_sum (P : Type*) [Fintype P] (R : A → B → Prop) :
    ∑ x : P → A, (common R x).card = ∑ b, (univ.filter fun a => R a b).card ^ Fintype.card P := by
  simp only [common, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  have hh := card_all' (I:=P) (R · b)
  simp only [card_filter] at hh
  convert hh using 1
  exact sum_congr rfl fun x _ => by split_ifs <;> rfl

lemma card_grids (P T : Type*) [Fintype P] [Fintype T] (R : A → B → Prop) :
    (grids P T R).card = ∑ x : P → A, (common R x).card ^ Fintype.card T := by
  simp only [grids, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  convert (card_all (I:=T) (common R x)) using 1
  simp only [card_filter, common, mem_filter_univ]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : ∀ p t, R (x p) (y t)
  · simp [h]
  · simp [h, forall_comm (α := T) (β := P)]

lemma mean_power {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) (hf : ∀ i, 0 ≤ f i)
    {u : ℝ} (hu : 0 ≤ u) (h : u * Fintype.card I ≤ ∑ i, f i) (k : ℕ) :
    u^k * Fintype.card I ≤ ∑ i, (f i)^k := by
  cases k with
  | zero => simp
  | succ k =>
    have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    have hh := pow_sum_le_card_mul_sum_pow (s := (univ : Finset I)) (fun i _ => hf i) k
    simp only [card_univ] at hh
    have hh' := (pow_le_pow_left₀ (mul_nonneg hu hn.le) h (k+1)).trans hh
    apply (mul_le_mul_iff_right₀ (pow_pos hn k)).mp
    calc _ = (u * Fintype.card I)^(k+1) := by ring
         _ ≤ _ := hh'

/-- Sidorenko's inequality for a complete bipartite graph, in unnormalized finite counting form.
There are at least `δ^(#P*#T) * #A^#P * #B^#T` ordered grids in any relation of density ≥δ.
The slot types may be empty, but the vertex sets must be nonempty here. -/
lemma abundant (P T : Type*) [Fintype P] [Fintype T] [Nonempty A] [Nonempty B]
    (R : A → B → Prop) {δ : ℝ} (hδ : 0 ≤ δ)
    (hR : δ * Fintype.card A * Fintype.card B ≤ (edges R : ℝ)) :
    δ ^ (Fintype.card P * Fintype.card T) * (Fintype.card A : ℝ) ^ Fintype.card P *
        (Fintype.card B : ℝ) ^ Fintype.card T ≤ (grids P T R).card := by
  let na := (Fintype.card A : ℝ)
  let nb := (Fintype.card B : ℝ)
  let p := Fintype.card P
  let t := Fintype.card T
  have hfirst : (δ*na)^p * nb ≤ ∑ x : P → A, ((common R x).card : ℝ) := by
    rw [← Nat.cast_sum, common_sum, Nat.cast_sum]
    push_cast
    apply mean_power (fun b : B => ((univ.filter fun a => R a b).card:ℝ)) (fun _ => Nat.cast_nonneg _) (by positivity)
    simpa [edges,na] using hR
  have hsecond : (δ^p * nb) * Fintype.card (P → A) ≤ ∑ x : P → A, ((common R x).card : ℝ) := by
    convert hfirst using 1
    simp [p,na,mul_pow]
    ring
  have hfinal := mean_power (fun x : P → A => ((common R x).card:ℝ)) (fun _ => Nat.cast_nonneg _) (show 0 ≤ δ^p*nb by positivity) hsecond t
  convert hfinal using 1
  · simp [p,t,nb,pow_mul,mul_pow]
    ring
  · rw [card_grids, Nat.cast_sum]
    simp [t]


variable {V : Type*} [Fintype V]
/-- Single vertex-sort version of the grid relation, convenient for uniform local updates. -/
def roots (P T : Type*) [Fintype P] [Fintype T] (R : V → V → Prop) : Finset ((P ⊕ T) → V) :=
  univ.filter fun f => ∀ p t, R (f (.inl p)) (f (.inr t))

lemma card_roots (P T : Type*) [Fintype P] [Fintype T] (R : V → V → Prop) :
    (roots P T R).card = (grids P T R).card := by
  let e := Equiv.sumArrowEquivProdArrow P T V
  refine card_equiv e ?_
  intro f
  simp [roots, grids, e]

lemma of_roots (P T : Type*) [Fintype P] [Fintype T] [Nonempty V]
    (R : V → V → Prop) {δ : ℝ} (hδ : 0 ≤ δ)
    (hR : δ * (Fintype.card V : ℝ)^2 ≤ (edges R : ℝ)) :
    δ ^ (Fintype.card P * Fintype.card T) * Fintype.card ((P ⊕ T) → V) ≤ (roots P T R).card := by
  have hR' : δ * Fintype.card V * Fintype.card V ≤ (edges R : ℝ) := by
    simpa [sq,mul_assoc] using hR
  rw [card_roots]
  simpa [Fintype.card_fun,pow_add, mul_assoc] using abundant P T R hδ hR'

/-- Update the value of a specified coordinate of a tuple. If every one-coordinate fiber
has size ≤u, the proportion of the entire tuple space covered by this event is at most u/#V. -/
lemma slice {I : Type*} [Fintype I] [DecidableEq I] (s : Finset (I → V)) (i : I) {u : ℕ}
    (h : ∀ f, (univ.filter fun z : V => update f i z ∈ s).card ≤ u) :
    s.card * Fintype.card V ≤ u * Fintype.card (I → V) := by
  let g : (I → V) × V → (I → V) × V := fun (f,z) => (update f i z, f i)
  have hg : Involutive g := by
    rintro ⟨f,z⟩
    simp [g]
  let e : (I → V) × V ≃ (I → V) × V := hg.toPerm _
  have hs : (s ×ˢ (univ : Finset V)).card = (univ.filter fun p : (I → V) × V => update p.1 i p.2 ∈ s).card := by
    refine card_equiv e ?_
    rintro ⟨f,z⟩
    change (_,_) ∈ _ ↔ (g (f,z)) ∈ _
    simp [g]
  calc s.card * Fintype.card V = (s ×ˢ (univ : Finset V)).card := by simp
    _ = _ := hs
    _ = ∑ f, (univ.filter fun z : V => update f i z ∈ s).card := by
      simp only [card_filter,Fintype.sum_prod_type]
    _ ≤ ∑ _f : I → V, u := sum_le_sum (fun f _ => h f)
    _ = _ := by simp [mul_comm]

/-- A family of locally small forbidden events cannot cover a large reservoir of tuples.
The exposed coordinate may be different at each event. -/
lemma exists_avoiding {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] (S : Finset (I → V))
    (E : J → (I → V) → Prop) (u : J → ℕ)
    (hslice : ∀ j, (univ.filter (E j)).card * Fintype.card V ≤ u j * Fintype.card (I → V))
    (hsmall : (∑ j, u j) * Fintype.card (I → V) < S.card * Fintype.card V) :
    ∃ f ∈ S, ∀ j, ¬ E j f := by
  by_contra! hc
  have hsub : S ⊆ univ.biUnion (fun j => univ.filter (E j)) := by
    intro f hf
    obtain ⟨j,hj⟩ := hc f hf
    exact mem_biUnion.mpr ⟨j, mem_univ _, (mem_filter_univ (p := E j) f).2 hj⟩
  have hsc : S.card ≤ ∑ j, (univ.filter (E j)).card := (card_le_card hsub).trans card_biUnion_le
  have hle := (Nat.mul_le_mul_right (Fintype.card V) hsc).trans (by
    rw [sum_mul, sum_mul]; exact sum_le_sum (fun j _ => hslice j) :
    (∑ j, (univ.filter (E j)).card) * Fintype.card V ≤ (∑ j, u j) * Fintype.card (I → V))
  exact hsmall.not_ge hle

end
end Erdos713.Biclique12
