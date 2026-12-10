import Submission.ComponentDescent

/-!
# Weighted descent with a concrete linear filtration

Use `κ` to pull back tests into ordinary polynomial space. At each proper
section we increase the allowable degree by a fixed factor, depending only on
the ambient dimension. There is no increase at a sibling redirection. A fixed
background ideal enforces any prescribed projection constraint at every node.
-/
namespace Erdos1083.WeightedDescent

open Finset MvPolynomial ComponentDescent

variable {K A σ τ : Type*} [Field K] [CommRing A] [Algebra K A]
variable (κ : A →ₐ[K] MvPolynomial σ K)

/-- Equations of weighted degree at most `L` as a vector space over the frame field. -/
noncomputable def window (L : ℕ) : Submodule K A := (restrictTotalDegree σ K L).comap κ.toLinearMap

@[simp] theorem mem_window (L : ℕ) (f : A) : f ∈ window κ L ↔ (κ f).totalDegree ≤ L :=
  mem_restrictTotalDegree ..

theorem window_mono : Monotone (window κ) := by
  intro a b hab f hf
  exact (mem_window ..).2 (((mem_window ..).1 hf).trans hab)

/-- A finite presentation by tests with the specified weight bound. -/
def Presented (L : ℕ) (I : Ideal A) : Prop :=
  ∃ E : Finset A, Ideal.span (E : Set A) = I ∧ ∀ f ∈ E, (κ f).totalDegree ≤ L

lemma Presented.mono {I : Ideal A} {a b : ℕ} (hi : Presented κ a I) (h : a ≤ b) :
    Presented κ b I := by
  obtain ⟨E,he,hv⟩ := hi
  exact ⟨E,he,fun f hf => (hv f hf).trans h⟩

lemma Presented.cut {I : Ideal A} {L : ℕ} (hi : Presented κ L I) {h : A}
    (hh : (κ h).totalDegree ≤ L) : Presented κ L (ComponentDescent.cut I h) := by
  classical
  obtain ⟨E,rfl,hE⟩ := hi
  refine ⟨insert h E,?_,?_⟩
  · simp [Ideal.span_insert, ComponentDescent.cut, sup_comm]
  · intro f hf
    rcases mem_insert.mp hf with rfl|hv
    · exact hh
    · exact hE _ hv

variable [IsNoetherianRing A]

/-- The same-dimensional siblings not distinguished from `P` by any weight-`L`
equation belonging to `P`. Includes inaccessible siblings if present. -/
noncomputable def alternatives (dim : Ideal A → ℕ) (I P : Ideal A) (L : ℕ) : Finset (Ideal A) := by
  classical
  exact (parts A I).filter fun Q => Q ≠ P ∧ dim Q = dim P ∧
    ∀ f ∈ window κ L, f ∈ P → f ∈ Q

@[simp] theorem mem_alternatives (dim : Ideal A → ℕ) (I P : Ideal A) (L : ℕ) (Q : Ideal A) :
    Q ∈ alternatives κ dim I P L ↔ Q ∈ I.minimalPrimes ∧ Q ≠ P ∧ dim Q = dim P ∧
        ∀ f ∈ window κ L, f ∈ P → f ∈ Q := by
  classical
  simp [alternatives]

/-- Degree and dimension facts about sections used by this integration. For the
frame application, `deg` sums ordinary degrees over the whole Kummer preimage. -/
structure Geometry (κ : A →ₐ[K] MvPolynomial σ K) where
  dim : Ideal A → ℕ
  deg : Ideal A → ℕ
  strict : ∀ ⦃P Q : Ideal A⦄, P.IsPrime → Q.IsPrime → P < Q → dim Q < dim P
  positive : ∀ P : Ideal A, P.IsPrime → 0 < deg P
  ambient : ℕ
  dim_le : ∀ P : Ideal A, P.IsPrime → dim P ≤ ambient
  section_dim : ∀ ⦃P : Ideal A⦄, P.IsPrime → ∀ ⦃f : A⦄, f ∉ P → ∀ ⦃Q : Ideal A⦄,
    Q ∈ (ComponentDescent.cut P f).minimalPrimes → dim Q + 1 = dim P
  section_deg : ∀ ⦃P : Ideal A⦄, P.IsPrime → ∀ ⦃f : A⦄, f ∉ P →
    ∑ Q ∈ parts A (ComponentDescent.cut P f), deg Q ≤ (κ f).totalDegree * deg P

/-- Samples have horizontal prime ideals. This formulation includes lines carried
by the zero set, not just closed points. -/
structure Samples (A τ : Type*) [CommRing A] where
  ideal : τ → Ideal A
  prime : ∀ z, (ideal z).IsPrime
  horizontal : Ideal A → Prop
  fixed : ∀ z, horizontal (ideal z)

/-- Engineering the schedule with a bounded exponent (`s=ambient`). -/
def level (s G D r : ℕ) : ℕ := G ^ (s-r) * D

private lemma level_le (s G D r : ℕ) (hg : 1 ≤ G) : level s G D r ≤ G^s * D :=
  Nat.mul_le_mul_right D (Nat.pow_le_pow_right hg (Nat.sub_le ..))

private lemma level_succ {s G D r : ℕ} (hr : 0 < r) (hs : r ≤ s) :
    level s G D (r-1) = G * level s G D r := by
  unfold level
  rw [show s - (r - 1) = (s-r)+1 from by omega, pow_succ]
  ring

/-- A preserving sample ideal must equal an owning component if the latter
has dimension zero. Hence nontrivial bags on nonhorizontal components have
positive parent dimension; this avoids a fictitious level below dimension zero. -/
lemma dim_pos_of_nonhorizontal (γ : Geometry κ) (s : Samples A τ) {P : Ideal A}
    (hP : P.IsPrime) (hX : ¬ s.horizontal P) (z : τ) (hz : P ≤ s.ideal z) : 0 < γ.dim P := by
  have hs : P < s.ideal z := hz.lt_of_ne fun he => hX (he ▸ s.fixed z)
  exact (Nat.zero_le _).trans_lt (γ.strict hP (s.prime z) hs)

/-- Descent data for one fixed starting system, with level schedule. The extra
terminal disjunct says that a component misses *every* allowed sample. Such a
component has an empty bag and requires no transverse certificate. -/
def model (γ : Geometry κ) (s : Samples A τ) (seed : Ideal A) (G D : ℕ) : Data A τ where
  dim := γ.dim
  degree := γ.deg
  dim_lt := γ.strict
  degree_pos := γ.positive
  sample := s.ideal
  prime := s.prime
  legal r I := seed ≤ I ∧ Presented κ (level γ.ambient G D r) I
  invariant P := s.horizontal P ∨ ∀ z : τ, ¬ P ≤ s.ideal z

/-- The two effective algebraic certificates needed above the ordinary
hypersurface section calculus: few indistinguishable same-dimensional siblings,
and one derivative test vanishing on horizontal samples inside `P`. Both use
only components over systems with explicitly bounded presentations. -/
structure Certificates (γ : Geometry κ) (s : Samples A τ) (G D : ℕ) : Prop where
  redirects : ∀ {I P : Ideal A}, P ∈ I.minimalPrimes → ∀ {L : ℕ},
    D ≤ L → Presented κ L I → (∃ z, P ≤ s.ideal z) →
      2 * (∑ Q ∈ alternatives κ γ.dim I P (G*L), γ.deg Q) ≤ γ.deg P
  transverse : ∀ {I P : Ideal A}, P ∈ I.minimalPrimes → ∀ {L : ℕ},
    D ≤ L → Presented κ L I → ¬ s.horizontal P → (∃ z, P ≤ s.ideal z) →
      ∃ h ∈ window κ (G*L), h ∉ P ∧ ∀ z, P ≤ s.ideal z → h ∈ s.ideal z

/-- Assemble a full descent cut from the bounded-degree derivative witness and
Hilbert-separation estimates, without trying to force one derivative to avoid
all the other minimal primes. -/
theorem Certificates.bundle (γ : Geometry κ) (s : Samples A τ) {G D : ℕ} (hg : 1 ≤ G)
    (cc : Certificates κ γ s G D) (seed : Ideal A) (N : Node (model κ γ s seed G D))
    (hn : ¬ (model κ γ s seed G D).invariant N.comp) :
    Nonempty (CutBundle K (model κ γ s seed G D) N (G^(γ.ambient+1)) D) := by
  classical
  change ¬ (s.horizontal N.comp ∨ ∀ z, ¬ N.comp ≤ s.ideal z) at hn
  obtain ⟨hnh,hpoint⟩ := not_or.mp hn
  push Not at hpoint
  let L := level γ.ambient G D (γ.dim N.comp)
  have hpres : Presented κ L N.sys := N.valid.2
  have hbase : D ≤ L := Nat.le_mul_of_pos_left D (pow_pos hg _)
  let T := alternatives κ γ.dim N.sys N.comp (G*L)
  let W := window κ (G*L) ⊓ ⨅ z : N.bag, ((s.ideal z).restrictScalars K)
  have hW (f : A) : f ∈ W ↔ f ∈ window κ (G*L) ∧ ∀ z ∈ N.bag, f ∈ s.ideal z := by
    simp [W, Submodule.mem_inf, Submodule.mem_iInf]
  obtain ⟨f,hf,hfP,hfx⟩ := cc.transverse N.isolated hbase hpres hnh hpoint
  have hdn := dim_pos_of_nonhorizontal κ γ s N.isolated.isPrime hnh hpoint.choose hpoint.choose_spec
  have hscale : G*L ≤ G^(γ.ambient+1) * D := calc
    _ ≤ G * (G ^ γ.ambient * D) := Nat.mul_le_mul_left _ (level_le _ _ _ _ hg)
    _ = _ := by rw [pow_succ]; ring
  refine ⟨{
    alternatives := T
    siblings := ?_
    parent_not := ?_
    redir_cost := cc.redirects N.isolated hbase hpres hpoint
    equations := W
    vanishes := fun _ hh => ((hW _).1 hh).2
    escapes := ?_
    preserves := ?_
    pure := fun _ _ hn _ hm => γ.section_dim N.isolated.isPrime hn hm
    cut_cost := fun h hh hn => (γ.section_deg N.isolated.isPrime hn).trans
      (Nat.mul_le_mul_right _ (((mem_window ..).1 ((hW h).1 hh).1).trans hscale))}⟩
  · intro Q hQ
    have hx := (mem_alternatives ..).1 hQ
    exact ⟨hx.1,hx.2.2.1⟩
  · intro h
    exact ((mem_alternatives ..).1 h).2.1 rfl
  · intro Q hQ hd hb
    by_cases he : Q = N.comp
    · subst Q
      exact ⟨f,(hW f).2 ⟨hf,fun z hz => hfx z (N.owns z hz).1⟩,hfP⟩
    · have : ¬ (∀ g ∈ window κ (G*L), g ∈ N.comp → g ∈ Q) := fun hh =>
        hb ((mem_alternatives ..).2 ⟨hQ,he,hd,hh⟩)
      push Not at this
      obtain ⟨g,hg',hgP,hgQ⟩ := this
      exact ⟨g,(hW g).2 ⟨hg',fun z hz => (N.owns z hz).1 hgP⟩,hgQ⟩
  · intro h hh _
    refine ⟨N.valid.1.trans le_sup_left,?_⟩
    change Presented κ (level γ.ambient G D (γ.dim N.comp-1)) _
    rw [level_succ hdn (γ.dim_le _ N.isolated.isPrime)]
    exact ((hpres.mono κ (Nat.le_mul_of_pos_left _ hg)).cut κ ((mem_window ..).1 <| ((hW h).1 hh).1))

/-- Charge an arbitrary owned label bag to one possibly noninvariant component.

Input `ht` is now only a terminal statement on horizontal primes containing the
fixed seed. Its label condition is plain containment and does not refer to the
history of the recursive decomposition. -/
theorem charge [Infinite K] (γ : Geometry κ) (s : Samples A τ) (seed : Ideal A)
    {G D M coeff : ℕ} (hg : 1 ≤ G) (cc : Certificates κ γ s G D)
    (ht : ∀ P : Ideal A, P.IsPrime → seed ≤ P → s.horizontal P → ∀ U : Finset τ,
      (∀ z ∈ U, P ≤ s.ideal z) → M * U.card ≤ coeff * D ^ γ.dim P * γ.deg P)
    {I P : Ideal A} (hPI : P ∈ I.minimalPrimes) (hseed : seed ≤ I)
    (hI : Presented κ (level γ.ambient G D (γ.dim P)) I) (E : Finset τ)
    (hown : ∀ z ∈ E, Owns γ.dim I P (s.ideal z)) :
    M * E.card ≤ coeff * (2 * G^(γ.ambient+1)) ^ γ.ambient * γ.deg P * D ^ γ.dim P := by
  let N : Node (model κ γ s seed G D) := ⟨I,P,hPI,⟨hseed,hI⟩,E,hown⟩
  have hterm (N' : Node (model κ γ s seed G D)) (hh : (model κ γ s seed G D).invariant N'.comp) :
      M * N'.bag.card ≤ coeff * D ^ γ.dim N'.comp * γ.deg N'.comp := by
    obtain h | h := hh
    · exact ht _ N'.isolated.isPrime (N'.valid.1.trans N'.isolated.le) h _ fun z hz => (N'.owns z hz).1
    · have he : N'.bag = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => h z (N'.owns z hz).1
      simp [he]
  have hB : 1 ≤ G^(γ.ambient+1) := one_le_pow_of_one_le' hg _
  have h := ComponentDescent.bound_card K (G^(γ.ambient+1)) D M coeff hterm
    (cc.bundle κ γ s hg seed) hB N
  change M * E.card ≤ coeff * (2 * G^(γ.ambient+1) * D) ^ γ.dim P * γ.deg P at h
  rw [mul_pow] at h
  have hpow := Nat.pow_le_pow_right (n := 2 * G^(γ.ambient+1)) (by omega) (γ.dim_le _ hPI.isPrime)
  exact h.trans (by calc
    _ ≤ coeff * ((2 * G^(γ.ambient+1)) ^ γ.ambient * D ^ γ.dim P) * γ.deg P := by gcongr
    _ = _ := by ring)

end Erdos1083.WeightedDescent
