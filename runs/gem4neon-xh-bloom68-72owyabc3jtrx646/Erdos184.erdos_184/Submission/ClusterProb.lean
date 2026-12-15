import Submission.Basic
import Submission.CutDense
import Submission.ProbTools
import Submission.TopDownCut

/-!
# Cluster Probabilistic Constructions: Vertex Partition and Reservoir Edge Splitting

This module provides the two probabilistic constructions for processing a cluster `(U_a, W_a)`
obtained from the top-down cut decomposition:

1. **Product-space pushforward, restriction, reindexing, and disjoint-groups Chernoff**
   (`ProdProb.map`, `ProdProb.prob_map`, `ProdProb.restrict`, `ProdProb.prob_restrict`,
   `ProdProb.reindex`, `ProdProb.prob_reindex`, `ProdProb.comap`, `ProdProb.prob_comap`,
   `ProdProb.expect_mul_of_disjoint_support`, `ProdProb.expect_prod_of_disjoint_support`,
   `chernoff_lower_disjoint_groups`).
2. **Canonical cluster constants and parameter bundle** (`clusterQ`, `clusterDeltaStar`,
   `clusterDTilde`, `clusterDeltaR`, `clusterSMin`, `clusterLStep`, `cdiFailBoundThird`,
   `ClusterParamsOk`).
3. **Random Choice 1 + Deterministic Step A** (`exists_cluster_vertex_partition`):
   partitions `U_a = ⨆ r : Fin 3, A r` and `W_a = C 0 ⊔ C 1` so every `A r` has size `≥ N_min / 4`,
   every vertex in `U_a ∪ W_a` has `≥ (1/6) m^(9/10)` neighbors in each `A r`, and every
   `X ⊆ A r` has virtual cut `virtCut G_a (A r) (C s) X ≥ clusterDeltaStar m * |X| * |A r \ X|`.
4. **Random Choice 2** (`exists_reservoir_edge_split`):
   splits `G_a = G_minus ⊔ ⨆ j : Fin 6, R_star j` into edge-disjoint subgraphs such that
   `⨆ j, R_star j` is `(1/25, 50)`-sparse on `U_a ∪ W_a`, each `R_star j` has max degree
   `≤ clusterDeltaR m`, preserves `≥ (1/12) m^(17/20)` neighbors in each `A r`, and preserves
   virtual cut-density `clusterDTilde m` across every `(A r, C s)`.
-/

open SimpleGraph Finset

namespace Erdos184

section ProdProbTools

/-- A product probability space `ProdProb ι α` always has a nonempty sample space `ι → α`. -/
lemma ProdProb.nonempty_space {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) : Nonempty (ι → α) := by
  by_cases hι : Nonempty ι
  · obtain ⟨i⟩ := hι
    have hα : Nonempty α := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have h1 := P.sum_one i
      simp at h1
    exact ⟨fun _ => Classical.choice hα⟩
  · rw [not_nonempty_iff] at hι
    exact ⟨fun i => isEmptyElim i⟩

/-- Two `ProdProb` distributions with identical per-coordinate `pmf` have equal weights. -/
lemma ProdProb.weight_congr_pmf {ι α : Type*} [Fintype ι] [Fintype α]
    {P Q : ProdProb ι α} (h : ∀ i a, P.pmf i a = Q.pmf i a) (ω : ι → α) :
    P.weight ω = Q.weight ω := by
  unfold ProdProb.weight
  exact Finset.prod_congr rfl fun i _ => h i (ω i)

/-- Two `ProdProb` distributions with identical per-coordinate `pmf` have equal expectations. -/
lemma ProdProb.expect_congr_pmf {ι α : Type*} [Fintype ι] [Fintype α]
    {P Q : ProdProb ι α} (h : ∀ i a, P.pmf i a = Q.pmf i a) (X : (ι → α) → ℝ) :
    P.expect X = Q.expect X := by
  unfold ProdProb.expect
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [ProdProb.weight_congr_pmf h ω]

/-- Two `ProdProb` distributions with identical per-coordinate `pmf` assign equal probabilities. -/
lemma ProdProb.prob_congr_pmf {ι α : Type*} [Fintype ι] [Fintype α]
    {P Q : ProdProb ι α} (h : ∀ i a, P.pmf i a = Q.pmf i a) (E : (ι → α) → Prop) :
    P.prob E = Q.prob E := by
  classical
  rw [P.prob_eq_expect_indicator, Q.prob_eq_expect_indicator]
  exact ProdProb.expect_congr_pmf h _

/-- Coordinate-wise pushforward of `P : ProdProb ι α` along `f : α → β`. -/
def ProdProb.map {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β] [DecidableEq β]
    (P : ProdProb ι α) (f : α → β) : ProdProb ι β where
  pmf i b := ∑ a ∈ Finset.univ.filter (fun a => f a = b), P.pmf i a
  nonneg i b := Finset.sum_nonneg fun a _ => P.nonneg i a
  sum_one i := by
    have h := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset α))
      (t := (Finset.univ : Finset β)) (g := f) (f := fun a => P.pmf i a)
      (fun _ _ => Finset.mem_univ _)
    exact h.trans (P.sum_one i)

/-- Expectation of a function factored through coordinate-wise pushforward `f : α → β`. -/
lemma ProdProb.expect_map {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β] [DecidableEq β]
    (P : ProdProb ι α) (f : α → β) (F : (ι → β) → ℝ) :
    P.expect (fun ω => F (fun i => f (ω i))) = (P.map f).expect F := by
  classical
  unfold ProdProb.expect
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (ι → α)))
    (t := (Finset.univ : Finset (ι → β))) (g := fun ω i => f (ω i))
    (f := fun ω => P.weight ω * F (fun i => f (ω i)))
    (fun _ _ => Finset.mem_univ _)
  rw [← hfib]
  refine Finset.sum_congr rfl fun η _ => ?_
  have hfactor :
      ∑ ω ∈ Finset.univ.filter (fun ω : ι → α => (fun i => f (ω i)) = η),
        P.weight ω * F (fun i => f (ω i)) =
      (∑ ω ∈ Finset.univ.filter (fun ω : ι → α => (fun i => f (ω i)) = η),
        P.weight ω) * F η := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω hω => ?_
    have heq : (fun i => f (ω i)) = η := (Finset.mem_filter.mp hω).2
    rw [heq]
  rw [hfactor]
  congr 1
  have hwt : (P.map f).weight η =
      ∑ ω : ι → α, ∏ i : ι, (if f (ω i) = η i then P.pmf i (ω i) else 0) := by
    unfold ProdProb.weight ProdProb.map
    dsimp only
    have hfilt : ∀ i : ι,
        ∑ a ∈ Finset.univ.filter (fun a => f a = η i), P.pmf i a =
        ∑ a : α, if f a = η i then P.pmf i a else 0 := fun i => Finset.sum_filter _ _
    simp_rw [hfilt]
    exact Fintype.prod_sum (fun i a => if f a = η i then P.pmf i a else 0)
  rw [hwt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : (fun i => f (ω i)) = η
  · rw [if_pos hω]
    unfold ProdProb.weight
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : f (ω i) = η i := congrFun hω i
    rw [if_pos hi]
  · rw [if_neg hω]
    have hex : ∃ i : ι, f (ω i) ≠ η i := by
      by_contra hall
      push Not at hall
      exact hω (funext hall)
    rcases hex with ⟨i, hi⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

/-- Event probability under coordinate-wise pushforward `f : α → β`. -/
lemma ProdProb.prob_map {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β] [DecidableEq β]
    (P : ProdProb ι α) (f : α → β) (E : (ι → β) → Prop) :
    P.prob (fun ω => E (fun i => f (ω i))) = (P.map f).prob E := by
  classical
  rw [P.prob_eq_expect_indicator, (P.map f).prob_eq_expect_indicator]
  exact P.expect_map f (fun η => if E η then (1 : ℝ) else 0)

/-- Reindex a `ProdProb` distribution along an equivalence `e : ι₁ ≃ ι₂`. -/
def ProdProb.reindex {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype α]
    (P : ProdProb ι₂ α) (e : ι₁ ≃ ι₂) : ProdProb ι₁ α where
  pmf i a := P.pmf (e i) a
  nonneg i a := P.nonneg (e i) a
  sum_one i := P.sum_one (e i)

/-- Expectation under reindexing `e : ι₁ ≃ ι₂`. -/
lemma ProdProb.expect_reindex {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype α]
    (P : ProdProb ι₂ α) (e : ι₁ ≃ ι₂) (F : (ι₁ → α) → ℝ) :
    P.expect (fun ω => F (fun i => ω (e i))) = (P.reindex e).expect F := by
  classical
  unfold ProdProb.expect
  let eqv : (ι₂ → α) ≃ (ι₁ → α) :=
    { toFun := fun ω i => ω (e i)
      invFun := fun η j => η (e.symm j)
      left_inv := fun ω => funext fun j => by simp
      right_inv := fun η => funext fun i => by simp }
  refine Fintype.sum_equiv eqv _ _ fun ω => ?_
  congr 1
  unfold ProdProb.weight ProdProb.reindex
  dsimp only [eqv]
  exact (Fintype.prod_equiv e (fun i => P.pmf (e i) (ω (e i))) (fun j => P.pmf j (ω j))
    (fun _ => rfl)).symm

/-- Event probability under reindexing `e : ι₁ ≃ ι₂`. -/
lemma ProdProb.prob_reindex {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype α]
    (P : ProdProb ι₂ α) (e : ι₁ ≃ ι₂) (E : (ι₁ → α) → Prop) :
    P.prob (fun ω => E (fun i => ω (e i))) = (P.reindex e).prob E := by
  classical
  rw [P.prob_eq_expect_indicator, (P.reindex e).prob_eq_expect_indicator]
  exact P.expect_reindex e (fun η => if E η then (1 : ℝ) else 0)

/-- Restrict `P : ProdProb ι α` to coordinates in a finset `S : Finset ι`. -/
def ProdProb.restrict {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ProdProb ι α) (S : Finset ι) : ProdProb S α where
  pmf i a := P.pmf i.1 a
  nonneg i a := P.nonneg i.1 a
  sum_one i := P.sum_one i.1

/-- Restrict `P : ProdProb ι α` to coordinates outside a finset `S : Finset ι`. -/
def ProdProb.restrictCompl {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : ProdProb ι α) (S : Finset ι) : ProdProb {i : ι // i ∉ S} α where
  pmf i a := P.pmf i.1 a
  nonneg i a := P.nonneg i.1 a
  sum_one i := P.sum_one i.1

/-- Split `P : ProdProb ι α` into an independent pair on `S` and `{i // i ∉ S}`. -/
private lemma ProdProb.expect_split_finset {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : ProdProb ι α) (S : Finset ι) (X : (ι → α) → ℝ) :
    let e := Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ S) (fun _ : ι => α)
    P.expect X = ((P.restrict S).prod (P.restrictCompl S)).expect (fun q => X (e.symm q)) := by
  intro e
  unfold ProdProb.expect ProdProbPair.expect
  have hsum :
      ∑ ω : ι → α, P.weight ω * X ω =
      ∑ q : (S → α) × ({i : ι // i ∉ S} → α),
        ((P.restrict S).prod (P.restrictCompl S)).weight q * X (e.symm q) := by
    refine Fintype.sum_equiv e _ _ fun ω => ?_
    have heq : e.symm (e ω) = ω := e.symm_apply_apply ω
    rw [heq]
    congr 1
    unfold ProdProbPair.weight ProdProb.prod ProdProb.weight ProdProb.restrict ProdProb.restrictCompl
    dsimp only
    have hsplit := Fintype.prod_subtype_mul_prod_subtype (fun i : ι => i ∈ S)
      (fun i : ι => P.pmf i (ω i))
    convert hsplit.symm <;> rfl
  convert hsum

/-- Expectation of a function depending only on coordinates in `S : Finset ι`. -/
lemma ProdProb.expect_restrict {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : ProdProb ι α) (S : Finset ι) (F : (S → α) → ℝ) :
    P.expect (fun ω => F (fun i : S => ω i.1)) = (P.restrict S).expect F := by
  have hsplit := P.expect_split_finset S (fun ω => F (fun i : S => ω i.1))
  dsimp only at hsplit
  rw [hsplit]
  have hfun :
      (fun q : (S → α) × ({i : ι // i ∉ S} → α) =>
        F (fun i : S =>
          (Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ S) (fun _ => α)).symm q i.1)) =
      (fun q => F q.1 * (1 : ℝ)) := by
    funext q
    rw [mul_one]
    congr 1
    funext i
    simp [Equiv.piEquivPiSubtypeProd, i.2]
  rw [hfun, ((P.restrict S).prod (P.restrictCompl S)).expect_mul F (fun _ => (1 : ℝ))]
  dsimp only [ProdProb.prod]
  rw [(P.restrictCompl S).expect_const, mul_one]

/-- Event probability depending only on coordinates in `S : Finset ι`. -/
lemma ProdProb.prob_restrict {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : ProdProb ι α) (S : Finset ι) (E : (S → α) → Prop) :
    P.prob (fun ω => E (fun i : S => ω i.1)) = (P.restrict S).prob E := by
  classical
  rw [P.prob_eq_expect_indicator, (P.restrict S).prob_eq_expect_indicator]
  exact P.expect_restrict S (fun η => if E η then (1 : ℝ) else 0)

/-- Pull back `P : ProdProb ι α` along an injection `f : ι' ↪ ι`. -/
def ProdProb.comap {ι ι' α : Type*} [Fintype ι] [Fintype ι'] [Fintype α]
    (P : ProdProb ι α) (f : ι' ↪ ι) : ProdProb ι' α where
  pmf j a := P.pmf (f j) a
  nonneg j a := P.nonneg (f j) a
  sum_one j := P.sum_one (f j)

/-- Expectation of a function depending only on coordinates in the image of `f : ι' ↪ ι`. -/
lemma ProdProb.expect_comap {ι ι' α : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [Fintype α]
    (P : ProdProb ι α) (f : ι' ↪ ι) (F : (ι' → α) → ℝ) :
    P.expect (fun ω => F (fun j => ω (f j))) = (P.comap f).expect F := by
  classical
  let S : Finset ι := Finset.univ.image f
  let e : ι' ≃ S :=
    { toFun := fun j => ⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ j)⟩
      invFun := fun s => Classical.choose (Finset.mem_image.mp s.2)
      left_inv := fun j => by
        have hspec := Classical.choose_spec
          (Finset.mem_image.mp (Finset.mem_image_of_mem f (Finset.mem_univ j)))
        exact f.injective hspec.2
      right_inv := fun s => by
        have hspec := Classical.choose_spec (Finset.mem_image.mp s.2)
        exact Subtype.ext hspec.2 }
  have h1 : P.expect (fun ω => F (fun j => ω (f j))) =
      (P.restrict S).expect (fun η => F (fun j => η (e j))) :=
    P.expect_restrict S (fun η => F (fun j => η (e j)))
  rw [h1, (P.restrict S).expect_reindex e F]
  exact ProdProb.expect_congr_pmf (fun _ _ => rfl) F

/-- Event probability depending only on coordinates in the image of `f : ι' ↪ ι`. -/
lemma ProdProb.prob_comap {ι ι' α : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [Fintype α]
    (P : ProdProb ι α) (f : ι' ↪ ι) (E : (ι' → α) → Prop) :
    P.prob (fun ω => E (fun j => ω (f j))) = (P.comap f).prob E := by
  classical
  rw [P.prob_eq_expect_indicator, (P.comap f).prob_eq_expect_indicator]
  exact P.expect_comap f (fun η => if E η then (1 : ℝ) else 0)

/-- **Independence of functions with disjoint coordinate supports**:
if `f` depends only on coordinates in `S` and `g` depends only on coordinates outside `S`,
then `E[f * g] = E[f] * E[g]`. -/
lemma ProdProb.expect_mul_of_disjoint_support {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : ProdProb ι α) (S : Finset ι) (f g : (ι → α) → ℝ)
    (hf : ∀ ω₁ ω₂, (∀ i ∈ S, ω₁ i = ω₂ i) → f ω₁ = f ω₂)
    (hg : ∀ ω₁ ω₂, (∀ i ∉ S, ω₁ i = ω₂ i) → g ω₁ = g ω₂) :
    P.expect (fun ω => f ω * g ω) = P.expect f * P.expect g := by
  let e := Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ S) (fun _ : ι => α)
  obtain ⟨ω₁₀⟩ := (P.restrict S).nonempty_space
  obtain ⟨ω₂₀⟩ := (P.restrictCompl S).nonempty_space
  let f' : (S → α) → ℝ := fun ω₁ => f (e.symm (ω₁, ω₂₀))
  let g' : ({i : ι // i ∉ S} → α) → ℝ := fun ω₂ => g (e.symm (ω₁₀, ω₂))
  have hf_eq : ∀ q : (S → α) × ({i : ι // i ∉ S} → α), f (e.symm q) = f' q.1 := by
    intro ⟨ω₁, ω₂⟩
    refine hf _ _ fun i hi => ?_
    simp [e, Equiv.piEquivPiSubtypeProd, hi]
  have hg_eq : ∀ q : (S → α) × ({i : ι // i ∉ S} → α), g (e.symm q) = g' q.2 := by
    intro ⟨ω₁, ω₂⟩
    refine hg _ _ fun i hi => ?_
    simp [e, Equiv.piEquivPiSubtypeProd, hi]
  have hfg : P.expect (fun ω => f ω * g ω) =
      (P.restrict S).expect f' * (P.restrictCompl S).expect g' := by
    rw [P.expect_split_finset S (fun ω => f ω * g ω)]
    have hrewrite : (fun q => f (e.symm q) * g (e.symm q)) = (fun q => f' q.1 * g' q.2) :=
      funext fun q => by rw [hf_eq q, hg_eq q]
    rw [show (fun q => f ((Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ S) (fun _ => α)).symm q) *
        g ((Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ S) (fun _ => α)).symm q)) =
        (fun q => f' q.1 * g' q.2) from hrewrite]
    exact ((P.restrict S).prod (P.restrictCompl S)).expect_mul f' g'
  have hf_exp : P.expect f = (P.restrict S).expect f' := by
    rw [P.expect_split_finset S f]
    have hrewrite : (fun q => f (e.symm q)) = (fun q => f' q.1 * (1 : ℝ)) :=
      funext fun q => by rw [hf_eq q, mul_one]
    rw [show (fun q => f ((Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ S) (fun _ => α)).symm q)) =
        (fun q => f' q.1 * (1 : ℝ)) from hrewrite]
    rw [((P.restrict S).prod (P.restrictCompl S)).expect_mul f' (fun _ => (1 : ℝ))]
    dsimp only [ProdProb.prod]
    rw [(P.restrictCompl S).expect_const, mul_one]
  have hg_exp : P.expect g = (P.restrictCompl S).expect g' := by
    rw [P.expect_split_finset S g]
    have hrewrite : (fun q => g (e.symm q)) = (fun q => (1 : ℝ) * g' q.2) :=
      funext fun q => by rw [hg_eq q, one_mul]
    rw [show (fun q => g ((Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ S) (fun _ => α)).symm q)) =
        (fun q => (1 : ℝ) * g' q.2) from hrewrite]
    rw [((P.restrict S).prod (P.restrictCompl S)).expect_mul (fun _ => (1 : ℝ)) g']
    dsimp only [ProdProb.prod]
    rw [(P.restrict S).expect_const, one_mul]
  rw [hfg, hf_exp, hg_exp]

/-- Expectation of a finite product of functions with pairwise disjoint coordinate supports. -/
lemma ProdProb.expect_prod_of_disjoint_support {ι α γ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq γ]
    (P : ProdProb ι α) (G : Finset γ) (supp : γ → Finset ι)
    (hdisj : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint (supp g₁) (supp g₂))
    (f : γ → (ι → α) → ℝ)
    (hdep : ∀ g ∈ G, ∀ ω₁ ω₂, (∀ i ∈ supp g, ω₁ i = ω₂ i) → f g ω₁ = f g ω₂) :
    P.expect (fun ω => ∏ g ∈ G, f g ω) = ∏ g ∈ G, P.expect (f g) := by
  induction G using Finset.induction_on with
  | empty =>
    simp [P.expect_const]
  | @insert a s has ih =>
    have hprod_eq : (fun ω => ∏ g ∈ insert a s, f g ω) =
        (fun ω => f a ω * ∏ g ∈ s, f g ω) :=
      funext fun ω => Finset.prod_insert has
    rw [hprod_eq, Finset.prod_insert has]
    have hdep_a : ∀ ω₁ ω₂, (∀ i ∈ supp a, ω₁ i = ω₂ i) → f a ω₁ = f a ω₂ :=
      hdep a (Finset.mem_insert_self a s)
    have hdep_s : ∀ ω₁ ω₂, (∀ i ∉ supp a, ω₁ i = ω₂ i) →
        (∏ g ∈ s, f g ω₁) = (∏ g ∈ s, f g ω₂) := by
      intro ω₁ ω₂ hω
      refine Finset.prod_congr rfl fun g hg => ?_
      refine hdep g (Finset.mem_insert_of_mem hg) ω₁ ω₂ fun i hi => ?_
      have hne : a ≠ g := fun h => has (h ▸ hg)
      have hda := hdisj a (Finset.mem_insert_self a s) g (Finset.mem_insert_of_mem hg) hne
      exact hω i (Finset.disjoint_right.mp hda hi)
    rw [P.expect_mul_of_disjoint_support (supp a) (f a) (fun ω => ∏ g ∈ s, f g ω) hdep_a hdep_s]
    congr 1
    refine ih (fun g₁ hg₁ g₂ hg₂ hne =>
      hdisj g₁ (Finset.mem_insert_of_mem hg₁) g₂ (Finset.mem_insert_of_mem hg₂) hne)
      (fun g hg => hdep g (Finset.mem_insert_of_mem hg))

open Classical in
/-- **Disjoint-Groups Lower-Tail Chernoff Bound**:
for events `ev g` (`g ∈ G`) supported on pairwise disjoint coordinate sets `supp g`,
letting `μ = ∑ g ∈ G, P.prob (ev g)` and `Z ω = ∑ g ∈ G, 1[ev g ω]`, we have
`P(Z ≤ μ / 2) ≤ exp(-μ / 10)`. -/
theorem chernoff_lower_disjoint_groups {ι α γ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq γ]
    (P : ProdProb ι α) (G : Finset γ) (supp : γ → Finset ι)
    (hdisj : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint (supp g₁) (supp g₂))
    (ev : γ → (ι → α) → Prop)
    (hdep : ∀ g ∈ G, ∀ ω₁ ω₂, (∀ i ∈ supp g, ω₁ i = ω₂ i) → (ev g ω₁ ↔ ev g ω₂)) :
    let μ := ∑ g ∈ G, P.prob (ev g)
    let Z : (ι → α) → ℝ := fun ω => ∑ g ∈ G, if ev g ω then (1 : ℝ) else 0
    P.prob (fun ω => Z ω ≤ μ / 2) ≤ Real.exp (-μ / 10) := by
  intro μ Z
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun g _ => P.prob_nonneg (ev g)
  have hmgf := P.chernoff_mgf_lower Z (μ / 2) (lam := (1 / 2 : ℝ)) (by norm_num)
  let f : γ → (ι → α) → ℝ := fun g ω =>
    Real.exp (-(1 / 2 : ℝ) * (if ev g ω then (1 : ℝ) else 0))
  have hexp_eq : (fun ω => Real.exp (-(1 / 2 : ℝ) * Z ω)) = (fun ω => ∏ g ∈ G, f g ω) := by
    funext ω
    dsimp only [Z, f]
    rw [Finset.mul_sum, Real.exp_sum]
  have hf_dep : ∀ g ∈ G, ∀ ω₁ ω₂, (∀ i ∈ supp g, ω₁ i = ω₂ i) → f g ω₁ = f g ω₂ := by
    intro g hg ω₁ ω₂ hω
    dsimp only [f]
    have hiff := hdep g hg ω₁ ω₂ hω
    by_cases h1 : ev g ω₁
    · rw [if_pos h1, if_pos (hiff.mp h1)]
    · rw [if_neg h1, if_neg (mt hiff.mpr h1)]
  have hexp_prod : P.expect (fun ω => Real.exp (-(1 / 2 : ℝ) * Z ω)) =
      ∏ g ∈ G, P.expect (f g) := by
    rw [hexp_eq]
    exact P.expect_prod_of_disjoint_support G supp hdisj f hf_dep
  have hfg_le : ∀ g ∈ G,
      P.expect (f g) ≤ Real.exp (-(1 - Real.exp (-(1 / 2 : ℝ))) * P.prob (ev g)) := by
    intro g _
    have hlin : f g = fun ω =>
        (1 : ℝ) - (1 - Real.exp (-(1 / 2 : ℝ))) * (if ev g ω then (1 : ℝ) else 0) := by
      funext ω
      dsimp only [f]
      by_cases h : ev g ω <;> simp [h]
    rw [hlin, P.expect_sub, P.expect_const, P.expect_const_mul, ← P.prob_eq_expect_indicator]
    have hadd := Real.add_one_le_exp (-(1 - Real.exp (-(1 / 2 : ℝ))) * P.prob (ev g))
    linarith
  have hprod_le : (∏ g ∈ G, P.expect (f g)) ≤
      Real.exp (-(1 - Real.exp (-(1 / 2 : ℝ))) * μ) := by
    calc ∏ g ∈ G, P.expect (f g)
        ≤ ∏ g ∈ G, Real.exp (-(1 - Real.exp (-(1 / 2 : ℝ))) * P.prob (ev g)) :=
          Finset.prod_le_prod
            (fun g _ => P.expect_nonneg fun ω => le_of_lt (Real.exp_pos _))
            hfg_le
      _ = Real.exp (∑ g ∈ G, -(1 - Real.exp (-(1 / 2 : ℝ))) * P.prob (ev g)) :=
          (Real.exp_sum _ _).symm
      _ = Real.exp (-(1 - Real.exp (-(1 / 2 : ℝ))) * μ) := by
          rw [← Finset.mul_sum]
  have hexp_half : Real.exp (-(1 / 2 : ℝ)) ≤ 16 / 25 := by
    have h14 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
    have h12 : (25 / 16 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      have heq : Real.exp (1 / 2 : ℝ) = Real.exp (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      rw [heq]
      nlinarith
    rw [Real.exp_neg]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 25 / 16) h12
    linarith [show ((25 / 16 : ℝ))⁻¹ = 16 / 25 by norm_num]
  calc P.prob (fun ω => Z ω ≤ μ / 2)
      ≤ Real.exp ((1 / 2 : ℝ) * (μ / 2)) * Real.exp (-(1 - Real.exp (-(1 / 2 : ℝ))) * μ) :=
        le_trans hmgf (mul_le_mul_of_nonneg_left (hexp_prod ▸ hprod_le)
          (le_of_lt (Real.exp_pos _)))
    _ = Real.exp ((1 / 2 : ℝ) * (μ / 2) + -(1 - Real.exp (-(1 / 2 : ℝ))) * μ) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (-μ / 10) := by
        apply Real.exp_le_exp.mpr
        nlinarith

end ProdProbTools

section ClusterConstants

/-- Edge sampling probability `q = m^(-1/20)` for each of the 6 reservoirs. -/
noncomputable def clusterQ (m : ℕ) : ℝ := (m : ℝ) ^ (-(1 : ℝ) / 20)

/-- Target virtual cut-density `δ* = m^(-1/20)` after Random Choice 1 + Step A. -/
noncomputable def clusterDeltaStar (m : ℕ) : ℝ := (m : ℝ) ^ (-(1 : ℝ) / 20)

/-- Target reservoir virtual cut-density `d̃ = (1/2) m^(-3/20)` after Random Choice 2. -/
noncomputable def clusterDTilde (m : ℕ) : ℝ := (1 / 2 : ℝ) * (m : ℝ) ^ (-(3 : ℝ) / 20)

/-- Maximum degree bound `Δ_R = 6 m^(19/20)` for each reservoir `R_star j`. -/
noncomputable def clusterDeltaR (m : ℕ) : ℝ := 6 * (m : ℝ) ^ ((19 : ℝ) / 20)

/-- Minimum subset size `s_min = ⌊(1/32) m^(17/20)⌋` for virtual cut-density expansion. -/
noncomputable def clusterSMin (m : ℕ) : ℕ :=
  Nat.floor ((1 / 32 : ℝ) * (m : ℝ) ^ ((17 : ℝ) / 20))

/-- Expansion step bound `L_step` for short paths in virtual cut-dense reservoirs. -/
noncomputable def clusterLStep (m : ℕ) (N_min : ℝ) : ℕ :=
  Nat.ceil (2 * Real.log (m : ℝ) / (clusterDTilde m * (N_min / 4) / (4 * clusterDeltaR m))) + 1

/-- Upper bound on the failure probability of `prob_cut_density_inheritance` at `p = 1/3`,
`d = d_b`, and `N_min ≤ |B| ≤ m`. -/
noncomputable def cdiFailBoundThird (m : ℕ) (d_b N_min : ℝ) : ℝ :=
  let ε := (1 / 3 : ℝ) ^ 2 * d_b ^ 2 / 100
  let k_max : ℕ := Nat.ceil (1 / ε ^ 2)
  let D : ℕ := 2 * k_max + 1
  let τ := ε ^ 2 * d_b ^ 2 / 400
  let M : ℕ := Nat.ceil (12 * (D : ℝ) / τ)
  (m : ℝ) * Real.exp (-(1 / 3 : ℝ) * d_b * (N_min - 1) / 32) +
  2 * Real.exp (-(1 / 3 : ℝ) * N_min / 48) +
  ((M + 1 : ℝ) ^ D + (D : ℝ)) * 2 * Real.exp (-(1 / 3 : ℝ) ^ 2 * τ ^ 2 * N_min / (2 * (D : ℝ)))

/-- Numeric parameter bundle collecting all explicit inequalities required by Random Choice 1,
deterministic Step A, Random Choice 2, and the 6-phase absorption stage. -/
structure ClusterParamsOk (m k_a : ℕ) (d_b γ_b N_min : ℝ) : Prop where
  hm150 : 150 ≤ m
  hka_pos : 0 < k_a
  hd_pos : 0 < d_b
  hd_le : d_b ≤ 1
  hγ_pos : 0 < γ_b
  hγ_le : γ_b ≤ 1
  hN_pos : 0 < N_min
  hN10 : (10 : ℝ) ≤ N_min
  hNd : 25 / d_b ≤ N_min
  hdeg_U : (m : ℝ) ^ ((9 : ℝ) / 10) ≤ γ_b * N_min
  hq6 : 6 * clusterQ m ≤ (m : ℝ) ^ (-(1 : ℝ) / 25)
  hrc1_size : 3 * (k_a : ℝ) * (2 * Real.exp (-N_min / 72)) < 1 / 4
  hrc1_cdi : 3 * (k_a : ℝ) * cdiFailBoundThird m d_b N_min < 1 / 4
  hrc1_nbr : 3 * (m : ℝ) * Real.exp (-(m : ℝ) ^ ((9 : ℝ) / 10) / 24) < 1 / 4
  hrc1_mcd : 6 * (2 : ℝ) ^ k_a * Real.exp (-(m : ℝ) ^ ((23 : ℝ) / 25) / 2592) < 1 / 4
  hstepA_small : clusterDeltaStar m ≤ (d_b / 32) * N_min / (m : ℝ)
  hstepA_close : clusterDeltaStar m * (m : ℝ) ^ 2 ≤ (1 / 144 : ℝ) * (m : ℝ) ^ ((49 : ℝ) / 25)
  hstepA_far : clusterDeltaStar m * (m : ℝ) ^ 2 ≤
    (d_b / 32) * N_min * ((1 / 144 : ℝ) * (m : ℝ) ^ ((24 : ℝ) / 25))
  hrc2_sparse : N_min ^ (-(1 : ℝ) / 2) + (m : ℝ) * Real.exp (-Real.sqrt N_min) < 1 / 4
  hrc2_deg : 6 * (m : ℝ) * Real.exp (-4 * (m : ℝ) ^ ((19 : ℝ) / 20)) < 1 / 4
  hrc2_nbr : 18 * (m : ℝ) * Real.exp (-(m : ℝ) ^ ((17 : ℝ) / 20) / 48) < 1 / 4
  hrc2_vcut : 3 * Real.log (m : ℝ) ≤ (m : ℝ) ^ (-(3 : ℝ) / 20) * N_min / 80
  hs_pos : 0 < clusterSMin m
  hnbr_absorb : ((2 * clusterSMin m + Nat.sqrt (2 * m) : ℕ) : ℝ) ≤
    (1 / 12 : ℝ) * (m : ℝ) ^ ((17 : ℝ) / 20)
  hdel_absorb : ((m * (4 * clusterLStep m N_min + 2) : ℕ) : ℝ) ≤
    clusterDTilde m * (N_min / 4) * (clusterSMin m : ℝ) / 4
  hbeta_le : clusterDTilde m * (N_min / 4) / (4 * clusterDeltaR m) ≤ 1

end ClusterConstants

section RandomChoice1

private lemma sum_fin6_mod3 (r : Fin 3) :
    ∑ c : Fin 6, (1 / 6 : ℝ) * (if c.1 % 3 = r.1 then (1 : ℝ) else 0) = 1 / 3 := by
  fin_cases r <;> simp [Fin.sum_univ_six] <;> norm_num

private lemma sum_fin6_mod2 (s : Fin 2) :
    ∑ c : Fin 6, (1 / 6 : ℝ) * (if c.1 % 2 = s.1 then (1 : ℝ) else 0) = 1 / 2 := by
  fin_cases s <;> simp [Fin.sum_univ_six] <;> norm_num

private lemma sum_fin6_filter_mod3 (r : Fin 3) (b : Bool) :
    ∑ _c ∈ Finset.univ.filter (fun c : Fin 6 => decide (c.1 % 3 = r.1) = b), (1 / 6 : ℝ) =
      if b then 1 / 3 else 1 - 1 / 3 := by
  rw [Finset.sum_filter]
  fin_cases r <;> cases b <;> simp [Fin.sum_univ_six] <;> norm_num

private lemma expect_coord_triple {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : ProdProb ι α) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f g h : α → ℝ) :
    P.expect (fun ω => f (ω i) * g (ω j) * h (ω k)) =
      (∑ a : α, P.pmf i a * f a) * (∑ b : α, P.pmf j b * g b) * (∑ c : α, P.pmf k c * h c) := by
  have h1 := P.expect_mul_of_disjoint_support ({i, j} : Finset ι)
    (fun ω => f (ω i) * g (ω j)) (fun ω => h (ω k))
    (fun ω₁ ω₂ hω => by
      rw [hω i (by simp), hω j (by simp)])
    (fun ω₁ ω₂ hω => by
      have hk : k ∉ ({i, j} : Finset ι) := by
        simp [hik.symm, hjk.symm]
      rw [hω k hk])
  rw [h1, P.expect_coord_pair hij f g, P.expect_coord k h]

open Classical in
/-- Pairing the first `min |X| |Y|` elements of `X.toList` and `Y.toList`, the number of pairs
with both elements satisfying `p` is at most `min |X.filter p| |Y.filter p|`. -/
private lemma sum_paired_le_min_card_filter {V : Type*} [DecidableEq V]
    (X Y : Finset V) (p : V → Prop) :
    let k := min X.card Y.card
    have hX : k ≤ X.toList.length := by rw [Finset.length_toList]; exact min_le_left _ _
    have hY : k ≤ Y.toList.length := by rw [Finset.length_toList]; exact min_le_right _ _
    (∑ t : Fin k, if p (X.toList[t.1]'(lt_of_lt_of_le t.2 hX)) ∧
        p (Y.toList[t.1]'(lt_of_lt_of_le t.2 hY)) then (1 : ℝ) else 0) ≤
      (min (X.filter p).card (Y.filter p).card : ℝ) := by
  intro k hX hY
  set I : Finset (Fin k) := Finset.univ.filter (fun t : Fin k =>
    p (X.toList[t.1]'(lt_of_lt_of_le t.2 hX)) ∧ p (Y.toList[t.1]'(lt_of_lt_of_le t.2 hY)))
  have hsum_eq : (∑ t : Fin k, if p (X.toList[t.1]'(lt_of_lt_of_le t.2 hX)) ∧
        p (Y.toList[t.1]'(lt_of_lt_of_le t.2 hY)) then (1 : ℝ) else 0) = (I.card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [hsum_eq]
  have hleX : I.card ≤ (X.filter p).card := by
    refine Finset.card_le_card_of_injOn (fun t : Fin k => X.toList[t.1]'(lt_of_lt_of_le t.2 hX))
      ?_ ?_
    · intro t ht
      have htp := (Finset.mem_filter.mp ht).2
      refine Finset.mem_filter.mpr ⟨?_, htp.1⟩
      exact Finset.mem_toList.mp (List.getElem_mem _)
    · intro t₁ _ t₂ _ heq
      have hnd := X.nodup_toList
      have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
      exact Fin.ext hidx
  have hleY : I.card ≤ (Y.filter p).card := by
    refine Finset.card_le_card_of_injOn (fun t : Fin k => Y.toList[t.1]'(lt_of_lt_of_le t.2 hY))
      ?_ ?_
    · intro t ht
      have htp := (Finset.mem_filter.mp ht).2
      refine Finset.mem_filter.mpr ⟨?_, htp.2⟩
      exact Finset.mem_toList.mp (List.getElem_mem _)
    · intro t₁ _ t₂ _ heq
      have hnd := Y.nodup_toList
      have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
      exact Fin.ext hidx
  exact_mod_cast le_min hleX hleY

open Classical in
/-- Inserting one vertex `v ∉ X` into `X` increases `cutEdges G X Y + ∑ w ∈ C, min |N(w) ∩ X| |N(w) ∩ Y|`
by at most `Y.card + C.card` (and never decreases it). -/
private lemma virtCut_parts_insert_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X Y C : Finset V) {v : V} (hv : v ∉ X) :
    let f (Z : Finset V) : ℕ :=
      cutEdges G Z Y + ∑ w ∈ C, min (G.neighborFinset w ∩ Z).card (G.neighborFinset w ∩ Y).card
    f X ≤ f (insert v X) ∧ f (insert v X) ≤ f X + Y.card + C.card := by
  intro f
  have hcut : cutEdges G (insert v X) Y = cutEdges G X Y + cutEdges G {v} Y := by
    rw [← Finset.union_singleton, cutEdges_union_left G (by simp [hv])]
  have hcut_v : cutEdges G {v} Y ≤ Y.card := by
    rw [cutEdges_singleton_left]
    exact Finset.card_le_card Finset.inter_subset_right
  have hmin_le : ∀ w ∈ C,
      min (G.neighborFinset w ∩ X).card (G.neighborFinset w ∩ Y).card ≤
        min (G.neighborFinset w ∩ insert v X).card (G.neighborFinset w ∩ Y).card := by
    intro w _
    exact min_le_min_right _ (Finset.card_le_card fun u hu =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1, Finset.subset_insert v X (Finset.mem_inter.mp hu).2⟩)
  have hmin_ub : ∀ w ∈ C,
      min (G.neighborFinset w ∩ insert v X).card (G.neighborFinset w ∩ Y).card ≤
        min (G.neighborFinset w ∩ X).card (G.neighborFinset w ∩ Y).card + 1 := by
    intro w _
    have hcard : (G.neighborFinset w ∩ insert v X).card ≤ (G.neighborFinset w ∩ X).card + 1 := by
      have hsub : G.neighborFinset w ∩ insert v X ⊆ insert v (G.neighborFinset w ∩ X) := by
        intro u hu
        simp only [Finset.mem_inter, Finset.mem_insert] at hu ⊢
        rcases hu.2 with rfl | huX
        · exact Or.inl rfl
        · exact Or.inr ⟨hu.1, huX⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  have hsum_le : ∑ w ∈ C, min (G.neighborFinset w ∩ X).card (G.neighborFinset w ∩ Y).card ≤
      ∑ w ∈ C, min (G.neighborFinset w ∩ insert v X).card (G.neighborFinset w ∩ Y).card :=
    Finset.sum_le_sum hmin_le
  have hsum_ub : ∑ w ∈ C, min (G.neighborFinset w ∩ insert v X).card (G.neighborFinset w ∩ Y).card ≤
      (∑ w ∈ C, min (G.neighborFinset w ∩ X).card (G.neighborFinset w ∩ Y).card) + C.card := by
    calc ∑ w ∈ C, min (G.neighborFinset w ∩ insert v X).card (G.neighborFinset w ∩ Y).card
        ≤ ∑ w ∈ C, (min (G.neighborFinset w ∩ X).card (G.neighborFinset w ∩ Y).card + 1) :=
          Finset.sum_le_sum hmin_ub
      _ = (∑ w ∈ C, min (G.neighborFinset w ∩ X).card (G.neighborFinset w ∩ Y).card) + C.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  dsimp only [f]
  omega

open Classical in
/-- Monotonicity of the `prob_cut_density_inheritance` bound in `N_min ≤ |B| ≤ m`. -/
private lemma cdi_bound_le_cdiFailBoundThird {m : ℕ} {d_b N_min : ℝ} {bcard : ℕ}
    (hd : 0 < d_b) (hN_le : N_min ≤ (bcard : ℝ)) (hb_le : (bcard : ℝ) ≤ (m : ℝ)) :
    let ε := (1 / 3 : ℝ) ^ 2 * d_b ^ 2 / 100
    let k_max : ℕ := Nat.ceil (1 / ε ^ 2)
    let D : ℕ := 2 * k_max + 1
    let τ := ε ^ 2 * d_b ^ 2 / 400
    let M : ℕ := Nat.ceil (12 * (D : ℝ) / τ)
    (bcard : ℝ) * Real.exp (-(1 / 3 : ℝ) * d_b * ((bcard : ℝ) - 1) / 32) +
    2 * Real.exp (-(1 / 3 : ℝ) * (bcard : ℝ) / 48) +
    ((M + 1 : ℝ) ^ D + (D : ℝ)) * 2 * Real.exp (-(1 / 3 : ℝ) ^ 2 * τ ^ 2 * (bcard : ℝ) / (2 * (D : ℝ))) ≤
    cdiFailBoundThird m d_b N_min := by
  intro ε k_max D τ M
  unfold cdiFailBoundThird
  have h1 : (bcard : ℝ) * Real.exp (-(1 / 3 : ℝ) * d_b * ((bcard : ℝ) - 1) / 32) ≤
      (m : ℝ) * Real.exp (-(1 / 3 : ℝ) * d_b * (N_min - 1) / 32) := by
    have hexp : Real.exp (-(1 / 3 : ℝ) * d_b * ((bcard : ℝ) - 1) / 32) ≤
        Real.exp (-(1 / 3 : ℝ) * d_b * (N_min - 1) / 32) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    exact mul_le_mul hb_le hexp (le_of_lt (Real.exp_pos _)) (Nat.cast_nonneg m)
  have h2 : 2 * Real.exp (-(1 / 3 : ℝ) * (bcard : ℝ) / 48) ≤
      2 * Real.exp (-(1 / 3 : ℝ) * N_min / 48) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    linarith
  have h3 : ((M + 1 : ℝ) ^ D + (D : ℝ)) * 2 *
        Real.exp (-(1 / 3 : ℝ) ^ 2 * τ ^ 2 * (bcard : ℝ) / (2 * (D : ℝ))) ≤
      ((M + 1 : ℝ) ^ D + (D : ℝ)) * 2 *
        Real.exp (-(1 / 3 : ℝ) ^ 2 * τ ^ 2 * N_min / (2 * (D : ℝ))) := by
    have hcoeff : 0 ≤ ((M + 1 : ℝ) ^ D + (D : ℝ)) * 2 := by positivity
    have hDpos : (0 : ℝ) < 2 * (D : ℝ) := by
      have : 0 < D := by dsimp [D]; omega
      positivity
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hcoeff
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg τ]) (le_of_lt hDpos)
  exact add_le_add (add_le_add h1 h2) h3

open Classical in
/-- **Deterministic Step A**: if every piece `A_r ∩ B i` has size `≥ N_min / 4` and is
`(d_b / 4)`-cut-dense, and every nontrivial union of pieces has virtual cut `≥ (1/72) m^(49/25)`,
then every subset `X ⊆ A_r` has `virtCut G_a A_r C_s X ≥ clusterDeltaStar m * |X| * |A_r \ X|`. -/
private lemma stepA_virtCut_of_good {V : Type*} [Fintype V] [DecidableEq V]
    {m k_a : ℕ} {d_b γ_b N_min : ℝ}
    {G_a : SimpleGraph V} {B : Fin k_a → Finset V} {W_a A_r C_s : Finset V}
    (hp : ClusterParamsOk m k_a d_b γ_b N_min)
    (hB_disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hM_le : (Finset.univ.biUnion B).card + W_a.card ≤ m)
    (hA_sub : A_r ⊆ Finset.univ.biUnion B)
    (hC_sub : C_s ⊆ W_a)
    (hsize_block : ∀ i : Fin k_a, N_min / 4 ≤ ((A_r ∩ B i).card : ℝ))
    (hcd_block : ∀ i : Fin k_a, IsCutDense G_a (A_r ∩ B i) (d_b / 4))
    (hvcut_S : ∀ S : Finset (Fin k_a), S.Nonempty → S ≠ Finset.univ →
      (1 / 72 : ℝ) * (m : ℝ) ^ ((49 : ℝ) / 25) ≤
        (virtCut G_a A_r C_s (S.biUnion (fun i => A_r ∩ B i)) : ℝ))
    {X : Finset V} (hX : X ⊆ A_r) :
    clusterDeltaStar m * (X.card : ℝ) * ((A_r \ X).card : ℝ) ≤
      (virtCut G_a A_r C_s X : ℝ) := by
  set U_a := Finset.univ.biUnion B
  set Y := A_r \ X
  set S : Finset (Fin k_a) := Finset.univ.filter (fun i => (A_r ∩ B i).card ≤ 2 * (X ∩ B i).card)
  set X_0 : Finset V := S.biUnion (fun i => A_r ∩ B i)
  set Δ_X : ℕ := (X \ X_0).card + (X_0 \ X).card
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by have := hp.hm150; omega
    exact Nat.cast_pos.mpr this
  have hδ_nn : 0 ≤ clusterDeltaStar m := Real.rpow_nonneg (le_of_lt hm_pos) _
  have hX0_sub : X_0 ⊆ A_r := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨i, _, hui⟩
    exact (Finset.mem_inter.mp hui).1
  have hAC_le : ((A_r.card + C_s.card : ℕ) : ℝ) ≤ (m : ℝ) := by
    have h1 : A_r.card ≤ U_a.card := Finset.card_le_card hA_sub
    have h2 : C_s.card ≤ W_a.card := Finset.card_le_card hC_sub
    exact_mod_cast (by omega : A_r.card + C_s.card ≤ m)
  have hX_le_m : (X.card : ℝ) ≤ (m : ℝ) := by
    have h1 : X.card ≤ U_a.card := Finset.card_le_card (hX.trans hA_sub)
    exact_mod_cast (by omega : X.card ≤ m)
  have hY_le_m : (Y.card : ℝ) ≤ (m : ℝ) := by
    have h1 : Y.card ≤ U_a.card := Finset.card_le_card (Finset.sdiff_subset.trans hA_sub)
    exact_mod_cast (by omega : Y.card ≤ m)
  -- Intra-block cut-density bound: `((d_b / 32) * N_min) * Δ_X ≤ cutEdges G_a X Y ≤ virtCut`.
  have hpd_X : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin k_a)) : Set (Fin k_a))
      (fun i => X ∩ B i) := by
    intro i _ j _ hij
    exact (hB_disj hij).mono Finset.inter_subset_right Finset.inter_subset_right
  have hpd_Y : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin k_a)) : Set (Fin k_a))
      (fun i => Y ∩ B i) := by
    intro i _ j _ hij
    exact (hB_disj hij).mono Finset.inter_subset_right Finset.inter_subset_right
  have hX_biUnion : X = Finset.univ.biUnion (fun i => X ∩ B i) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · intro hu
      have huU : u ∈ U_a := hA_sub (hX hu)
      rcases Finset.mem_biUnion.mp huU with ⟨i, _, hui⟩
      exact ⟨i, hu, hui⟩
    · rintro ⟨_, hu, _⟩; exact hu
  have hX_sdiff_X0 : X \ X_0 = Sᶜ.biUnion (fun i => X ∩ B i) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_compl, Finset.mem_inter, X_0]
    constructor
    · rintro ⟨huX, huNot⟩
      have huU : u ∈ U_a := hA_sub (hX huX)
      rcases Finset.mem_biUnion.mp huU with ⟨i, _, hui⟩
      refine ⟨i, ?_, huX, hui⟩
      intro hiS
      exact huNot ⟨i, hiS, hX huX, hui⟩
    · rintro ⟨i, hiSc, huX, hui⟩
      refine ⟨huX, ?_⟩
      rintro ⟨j, hjS, _, huj⟩
      have hij : i = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (hB_disj hne) hui huj
      exact hiSc (hij ▸ hjS)
  have hX0_sdiff_X : X_0 \ X = S.biUnion (fun i => Y ∩ B i) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_inter, X_0, Y]
    constructor
    · rintro ⟨⟨i, hiS, huA, hui⟩, huNotX⟩
      exact ⟨i, hiS, ⟨huA, huNotX⟩, hui⟩
    · rintro ⟨i, hiS, ⟨huA, huNotX⟩, hui⟩
      exact ⟨⟨i, hiS, huA, hui⟩, huNotX⟩
  have hΔ_eq : (Δ_X : ℝ) =
      ∑ i : Fin k_a, if i ∈ S then ((Y ∩ B i).card : ℝ) else ((X ∩ B i).card : ℝ) := by
    have h1 : (X \ X_0).card = ∑ i ∈ Sᶜ, (X ∩ B i).card := by
      rw [hX_sdiff_X0, Finset.card_biUnion]
      intro i _ j _ hij
      exact hpd_X (Finset.mem_coe.mpr (Finset.mem_univ i))
        (Finset.mem_coe.mpr (Finset.mem_univ j)) hij
    have h2 : (X_0 \ X).card = ∑ i ∈ S, (Y ∩ B i).card := by
      rw [hX0_sdiff_X, Finset.card_biUnion]
      intro i _ j _ hij
      exact hpd_Y (Finset.mem_coe.mpr (Finset.mem_univ i))
        (Finset.mem_coe.mpr (Finset.mem_univ j)) hij
    have hsplit : ∑ i : Fin k_a, (if i ∈ S then (Y ∩ B i).card else (X ∩ B i).card) =
        (∑ i ∈ S, (Y ∩ B i).card) + (∑ i ∈ Sᶜ, (X ∩ B i).card) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k_a => i ∈ S)]
      congr 1
      · have hf : Finset.univ.filter (fun i : Fin k_a => i ∈ S) = S := by ext i; simp
        rw [hf]
        exact Finset.sum_congr rfl fun i hi => if_pos hi
      · have hf : Finset.univ.filter (fun i : Fin k_a => i ∉ S) = Sᶜ := by ext i; simp
        rw [hf]
        exact Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_compl.mp hi)
    have hnat : Δ_X = ∑ i : Fin k_a, if i ∈ S then (Y ∩ B i).card else (X ∩ B i).card := by
      dsimp only [Δ_X]; omega
    rw [hnat]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> rfl
  have hintra : ((d_b / 32) * N_min) * (Δ_X : ℝ) ≤ (virtCut G_a A_r C_s X : ℝ) := by
    have hcut_ge_sum :
        (∑ i : Fin k_a, (cutEdges G_a (X ∩ B i) (Y ∩ B i) : ℝ)) ≤ (cutEdges G_a X Y : ℝ) := by
      have hcut_eq : cutEdges G_a X Y = ∑ i : Fin k_a, cutEdges G_a (X ∩ B i) Y := by
        conv_lhs => rw [hX_biUnion]
        exact cutEdges_biUnion_left G_a Finset.univ (fun i => X ∩ B i) Y hpd_X
      rw [hcut_eq]
      push_cast
      refine Finset.sum_le_sum fun i _ => ?_
      exact_mod_cast cutEdges_mono_right G_a Finset.inter_subset_left
    have hterm_ge : ∀ i : Fin k_a,
        ((d_b / 32) * N_min) * (if i ∈ S then ((Y ∩ B i).card : ℝ) else ((X ∩ B i).card : ℝ)) ≤
        (cutEdges G_a (X ∩ B i) (Y ∩ B i) : ℝ) := by
      intro i
      have hsub_i : X ∩ B i ⊆ A_r ∩ B i :=
        Finset.inter_subset_inter_right hX
      have hsdiff_i : (A_r ∩ B i) \ (X ∩ B i) = Y ∩ B i := by
        ext u; simp only [Finset.mem_sdiff, Finset.mem_inter, Y]; tauto
      have hcd_i := hcd_block i (X ∩ B i) hsub_i
      rw [hsdiff_i] at hcd_i
      have hcard_add : (X ∩ B i).card + (Y ∩ B i).card = (A_r ∩ B i).card := by
        rw [← hsdiff_i, add_comm]
        exact Finset.card_sdiff_add_card_eq_card hsub_i
      have hsz := hsize_block i
      have hd_pos := hp.hd_pos
      by_cases hiS : i ∈ S
      · rw [if_pos hiS]
        have hmaj : (A_r ∩ B i).card ≤ 2 * (X ∩ B i).card := (Finset.mem_filter.mp hiS).2
        have hX_ge : N_min / 8 ≤ ((X ∩ B i).card : ℝ) := by
          have hmajR : ((A_r ∩ B i).card : ℝ) ≤ 2 * ((X ∩ B i).card : ℝ) := by exact_mod_cast hmaj
          linarith
        have hmul : ((d_b / 32) * N_min) * ((Y ∩ B i).card : ℝ) ≤
            (d_b / 4) * ((X ∩ B i).card : ℝ) * ((Y ∩ B i).card : ℝ) := by
          have hYnn : (0 : ℝ) ≤ ((Y ∩ B i).card : ℝ) := Nat.cast_nonneg _
          have h1 : (d_b / 32) * N_min ≤ (d_b / 4) * ((X ∩ B i).card : ℝ) := by nlinarith
          exact mul_le_mul_of_nonneg_right h1 hYnn
        exact le_trans hmul hcd_i
      · rw [if_neg hiS]
        have hlt : 2 * (X ∩ B i).card < (A_r ∩ B i).card := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hiS
          exact hiS
        have hY_ge : N_min / 8 ≤ ((Y ∩ B i).card : ℝ) := by
          have hmaj : (A_r ∩ B i).card ≤ 2 * (Y ∩ B i).card := by omega
          have hmajR : ((A_r ∩ B i).card : ℝ) ≤ 2 * ((Y ∩ B i).card : ℝ) := by exact_mod_cast hmaj
          linarith
        have hmul : ((d_b / 32) * N_min) * ((X ∩ B i).card : ℝ) ≤
            (d_b / 4) * ((X ∩ B i).card : ℝ) * ((Y ∩ B i).card : ℝ) := by
          have hXnn : (0 : ℝ) ≤ ((X ∩ B i).card : ℝ) := Nat.cast_nonneg _
          have h1 : (d_b / 32) * N_min ≤ (d_b / 4) * ((Y ∩ B i).card : ℝ) := by nlinarith
          calc ((d_b / 32) * N_min) * ((X ∩ B i).card : ℝ)
              ≤ ((d_b / 4) * ((Y ∩ B i).card : ℝ)) * ((X ∩ B i).card : ℝ) :=
                mul_le_mul_of_nonneg_right h1 hXnn
            _ = (d_b / 4) * ((X ∩ B i).card : ℝ) * ((Y ∩ B i).card : ℝ) := by ring
        exact le_trans hmul hcd_i
    have hcut_le_vcut : (cutEdges G_a X Y : ℝ) ≤ (virtCut G_a A_r C_s X : ℝ) := by
      unfold virtCut
      exact_mod_cast Nat.le_add_right _ _
    calc ((d_b / 32) * N_min) * (Δ_X : ℝ)
        = ∑ i : Fin k_a, ((d_b / 32) * N_min) *
            (if i ∈ S then ((Y ∩ B i).card : ℝ) else ((X ∩ B i).card : ℝ)) := by
          rw [hΔ_eq, Finset.mul_sum]
      _ ≤ ∑ i : Fin k_a, (cutEdges G_a (X ∩ B i) (Y ∩ B i) : ℝ) :=
          Finset.sum_le_sum fun i _ => hterm_ge i
      _ ≤ (cutEdges G_a X Y : ℝ) := hcut_ge_sum
      _ ≤ (virtCut G_a A_r C_s X : ℝ) := hcut_le_vcut
  -- Three cases for `S`: empty, full, or nontrivial.
  by_cases hSe : S = ∅
  · have hX0_empty : X_0 = ∅ := by simp [X_0, hSe]
    have hΔ_X_eq : Δ_X = X.card := by simp [Δ_X, hX0_empty]
    have hsmall : clusterDeltaStar m * (m : ℝ) ≤ (d_b / 32) * N_min := by
      have := hp.hstepA_small
      rwa [le_div_iff₀ hm_pos] at this
    calc clusterDeltaStar m * (X.card : ℝ) * (Y.card : ℝ)
        ≤ clusterDeltaStar m * (X.card : ℝ) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hY_le_m (mul_nonneg hδ_nn (Nat.cast_nonneg _))
      _ = (clusterDeltaStar m * (m : ℝ)) * (X.card : ℝ) := by ring
      _ ≤ ((d_b / 32) * N_min) * (X.card : ℝ) :=
          mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg _)
      _ = ((d_b / 32) * N_min) * (Δ_X : ℝ) := by rw [hΔ_X_eq]
      _ ≤ (virtCut G_a A_r C_s X : ℝ) := hintra
  · by_cases hSu : S = Finset.univ
    · have hX0_eq : X_0 = A_r := by
        ext u
        simp only [X_0, hSu, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        constructor
        · rintro ⟨_, hu, _⟩; exact hu
        · intro hu
          rcases Finset.mem_biUnion.mp (hA_sub hu) with ⟨i, _, hui⟩
          exact ⟨i, hu, hui⟩
      have hΔ_Y_eq : Δ_X = Y.card := by
        simp [Δ_X, hX0_eq, Finset.sdiff_eq_empty_iff_subset.mpr hX, Y]
      have hsmall : clusterDeltaStar m * (m : ℝ) ≤ (d_b / 32) * N_min := by
        have := hp.hstepA_small
        rwa [le_div_iff₀ hm_pos] at this
      calc clusterDeltaStar m * (X.card : ℝ) * (Y.card : ℝ)
          ≤ clusterDeltaStar m * (m : ℝ) * (Y.card : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX_le_m hδ_nn) (Nat.cast_nonneg _)
        _ ≤ ((d_b / 32) * N_min) * (Y.card : ℝ) :=
            mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg _)
        _ = ((d_b / 32) * N_min) * (Δ_X : ℝ) := by rw [hΔ_Y_eq]
        _ ≤ (virtCut G_a A_r C_s X : ℝ) := hintra
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
      have hXY_le : (X.card : ℝ) * (Y.card : ℝ) ≤ (m : ℝ) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) X.card, Nat.cast_nonneg (α := ℝ) Y.card]
      by_cases hclose : (Δ_X : ℝ) ≤ (1 / 144 : ℝ) * (m : ℝ) ^ ((24 : ℝ) / 25)
      · have hsym := virtCut_symmDiff_bound G_a (C := C_s) hX hX0_sub
        have hsymR : (virtCut G_a A_r C_s X_0 : ℝ) ≤
            (virtCut G_a A_r C_s X : ℝ) + ((A_r.card + C_s.card : ℕ) : ℝ) * (Δ_X : ℝ) := by
          exact_mod_cast hsym
        have hvcut0 := hvcut_S S hSne hSu
        have hm_pow : (m : ℝ) * (m : ℝ) ^ ((24 : ℝ) / 25) = (m : ℝ) ^ ((49 : ℝ) / 25) := by
          calc (m : ℝ) * (m : ℝ) ^ ((24 : ℝ) / 25)
              = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ ((24 : ℝ) / 25) := by rw [Real.rpow_one]
            _ = (m : ℝ) ^ ((1 : ℝ) + (24 : ℝ) / 25) := (Real.rpow_add hm_pos _ _).symm
            _ = (m : ℝ) ^ ((49 : ℝ) / 25) := by norm_num
        have hprod_le : ((A_r.card + C_s.card : ℕ) : ℝ) * (Δ_X : ℝ) ≤
            (1 / 144 : ℝ) * (m : ℝ) ^ ((49 : ℝ) / 25) := by
          calc ((A_r.card + C_s.card : ℕ) : ℝ) * (Δ_X : ℝ)
              ≤ (m : ℝ) * ((1 / 144 : ℝ) * (m : ℝ) ^ ((24 : ℝ) / 25)) :=
                mul_le_mul hAC_le hclose (Nat.cast_nonneg _) (le_of_lt hm_pos)
            _ = (1 / 144 : ℝ) * ((m : ℝ) * (m : ℝ) ^ ((24 : ℝ) / 25)) := by ring
            _ = (1 / 144 : ℝ) * (m : ℝ) ^ ((49 : ℝ) / 25) := by rw [hm_pow]
        have hclose_bd := hp.hstepA_close
        calc clusterDeltaStar m * (X.card : ℝ) * (Y.card : ℝ)
            = clusterDeltaStar m * ((X.card : ℝ) * (Y.card : ℝ)) := by ring
          _ ≤ clusterDeltaStar m * (m : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hXY_le hδ_nn
          _ ≤ (1 / 144 : ℝ) * (m : ℝ) ^ ((49 : ℝ) / 25) := hclose_bd
          _ ≤ (virtCut G_a A_r C_s X : ℝ) := by linarith
      · push Not at hclose
        have hdN_nn : 0 ≤ (d_b / 32) * N_min := by
          have := hp.hd_pos; have := hp.hN_pos; positivity
        have hfar_bd := hp.hstepA_far
        calc clusterDeltaStar m * (X.card : ℝ) * (Y.card : ℝ)
            = clusterDeltaStar m * ((X.card : ℝ) * (Y.card : ℝ)) := by ring
          _ ≤ clusterDeltaStar m * (m : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hXY_le hδ_nn
          _ ≤ ((d_b / 32) * N_min) * ((1 / 144 : ℝ) * (m : ℝ) ^ ((24 : ℝ) / 25)) := hfar_bd
          _ ≤ ((d_b / 32) * N_min) * (Δ_X : ℝ) :=
              mul_le_mul_of_nonneg_left (le_of_lt hclose) hdN_nn
          _ ≤ (virtCut G_a A_r C_s X : ℝ) := hintra

/-- Random 3-way partition `A_r ⊆ U_a` induced by `ω : (U_a ⊕ W_a) → Fin 6` via `c % 3`. -/
private def rc1A {V : Type*} [DecidableEq V] (U_a W_a : Finset V)
    (ω : (U_a ⊕ W_a) → Fin 6) (r : Fin 3) : Finset V :=
  U_a.filter (fun v => if h : v ∈ U_a then (ω (Sum.inl ⟨v, h⟩)).1 % 3 = r.1 else False)

/-- Random 2-way partition `C_s ⊆ W_a` induced by `ω : (U_a ⊕ W_a) → Fin 6` via `c % 2`. -/
private def rc1C {V : Type*} [DecidableEq V] (U_a W_a : Finset V)
    (ω : (U_a ⊕ W_a) → Fin 6) (s : Fin 2) : Finset V :=
  W_a.filter (fun w => if h : w ∈ W_a then (ω (Sum.inr ⟨w, h⟩)).1 % 2 = s.1 else False)

/-- Uniform product probability space on `(U_a ⊕ W_a) → Fin 6`. -/
private noncomputable def rc1P {V : Type*} [DecidableEq V] (U_a W_a : Finset V) :
    ProdProb (U_a ⊕ W_a) (Fin 6) :=
  unifFinProb (U_a ⊕ W_a) 6 (by omega)

private lemma rc1A_subset {V : Type*} [DecidableEq V] (U_a W_a : Finset V)
    (ω : (U_a ⊕ W_a) → Fin 6) (r : Fin 3) : rc1A U_a W_a ω r ⊆ U_a :=
  Finset.filter_subset _ _

private lemma rc1C_subset {V : Type*} [DecidableEq V] (U_a W_a : Finset V)
    (ω : (U_a ⊕ W_a) → Fin 6) (s : Fin 2) : rc1C U_a W_a ω s ⊆ W_a :=
  Finset.filter_subset _ _

/-- Single-block size deviation bound in Random Choice 1 via Hoeffding's inequality. -/
private lemma rc1_prob_size_single {V : Type*} [DecidableEq V]
    {U_a W_a Bi : Finset V} {N_min : ℝ}
    (hN_pos : 0 < N_min) (hBi_sub : Bi ⊆ U_a) (hBi_size : N_min ≤ (Bi.card : ℝ)) (r : Fin 3) :
    (rc1P U_a W_a).prob (fun ω =>
      (Bi.card : ℝ) / 12 ≤ |((rc1A U_a W_a ω r ∩ Bi).card : ℝ) - (Bi.card : ℝ) / 3|) ≤
    2 * Real.exp (-N_min / 72) := by
  let emb : Bi ↪ U_a ⊕ W_a :=
    ⟨fun v => Sum.inl ⟨v.1, hBi_sub v.2⟩, fun v₁ v₂ h =>
      Subtype.ext (congrArg (Subtype.val : U_a → V) (Sum.inl.inj h))⟩
  let X : Bi → Fin 6 → ℝ := fun _ c => if c.1 % 3 = r.1 then (1 : ℝ) else 0
  have hcard_eq : ∀ ω : (U_a ⊕ W_a) → Fin 6,
      ((rc1A U_a W_a ω r ∩ Bi).card : ℝ) = ∑ v : Bi, X v (ω (emb v)) := by
    intro ω
    have hset : rc1A U_a W_a ω r ∩ Bi =
        Bi.filter (fun v => if h : v ∈ U_a then (ω (Sum.inl ⟨v, h⟩)).1 % 3 = r.1 else False) := by
      ext v
      simp only [rc1A, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h3, h2⟩ => ⟨⟨hBi_sub h3, h2⟩, h3⟩⟩
    rw [hset, Finset.card_filter, ← Finset.sum_coe_sort Bi]
    push_cast
    refine Finset.sum_congr rfl fun v _ => ?_
    have hvU : v.1 ∈ U_a := hBi_sub v.2
    dsimp only [X, emb]
    by_cases h : (ω (Sum.inl ⟨v.1, hvU⟩)).1 % 3 = r.1 <;> (simp [hvU, h]; exact h)
  have hμ : ∑ v : Bi, ∑ c : Fin 6, ((rc1P U_a W_a).comap emb).pmf v c * X v c =
      (Bi.card : ℝ) / 3 := by
    have hinner : ∀ v : Bi, ∑ c : Fin 6, ((rc1P U_a W_a).comap emb).pmf v c * X v c = 1 / 3 :=
      fun _ => sum_fin6_mod3 r
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    ring
  have hBpos : (0 : ℝ) < (Bi.card : ℝ) := lt_of_lt_of_le hN_pos hBi_size
  have hVval : ∑ _v : Bi, ((1 : ℝ) - 0) ^ 2 = (Bi.card : ℝ) := by simp
  have hV : (0 : ℝ) < ∑ _v : Bi, ((1 : ℝ) - 0) ^ 2 := by rw [hVval]; exact hBpos
  have hhoef := ((rc1P U_a W_a).comap emb).hoeffding_two_sided X (fun _ => 0) (fun _ => 1)
    (fun _ c => by dsimp only [X]; split_ifs <;> norm_num)
    (t := (Bi.card : ℝ) / 12) (by positivity) hV
  dsimp only at hhoef
  rw [hμ, hVval] at hhoef
  let E_sub : (Bi → Fin 6) → Prop := fun η =>
    (Bi.card : ℝ) / 12 ≤ |(∑ v : Bi, X v (η v)) - (Bi.card : ℝ) / 3|
  have hprob_eq : (rc1P U_a W_a).prob (fun ω =>
      (Bi.card : ℝ) / 12 ≤ |((rc1A U_a W_a ω r ∩ Bi).card : ℝ) - (Bi.card : ℝ) / 3|) =
      ((rc1P U_a W_a).comap emb).prob E_sub := by
    have hrew : (fun ω : (U_a ⊕ W_a) → Fin 6 =>
        (Bi.card : ℝ) / 12 ≤ |((rc1A U_a W_a ω r ∩ Bi).card : ℝ) - (Bi.card : ℝ) / 3|) =
        (fun ω => E_sub (fun v => ω (emb v))) := by
      funext ω; simp only [E_sub, hcard_eq ω]
    rw [hrew]
    exact (rc1P U_a W_a).prob_comap emb E_sub
  rw [hprob_eq]
  calc ((rc1P U_a W_a).comap emb).prob E_sub
      ≤ 2 * Real.exp (-2 * ((Bi.card : ℝ) / 12) ^ 2 / (Bi.card : ℝ)) := hhoef
    _ ≤ 2 * Real.exp (-N_min / 72) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have hsimp : -2 * ((Bi.card : ℝ) / 12) ^ 2 / (Bi.card : ℝ) = -(Bi.card : ℝ) / 72 := by
          have hne : (Bi.card : ℝ) ≠ 0 := ne_of_gt hBpos
          field_simp; ring
        rw [hsimp]
        linarith

open Classical in
/-- Single-block cut-density inheritance failure bound in Random Choice 1. -/
private lemma rc1_prob_cdi_single {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} {d_b N_min : ℝ} {G_a : SimpleGraph V} {U_a W_a Bi : Finset V}
    (hd_pos : 0 < d_b) (hd_le : d_b ≤ 1) (hN10 : (10 : ℝ) ≤ N_min) (hNd : 25 / d_b ≤ N_min)
    (hBi_sub : Bi ⊆ U_a) (hU_le : U_a.card ≤ m) (hBi_size : N_min ≤ (Bi.card : ℝ))
    (hcd : IsCutDense G_a Bi d_b) (r : Fin 3) :
    (rc1P U_a W_a).prob (fun ω => ¬ IsCutDense G_a (rc1A U_a W_a ω r ∩ Bi) (d_b / 4)) ≤
      cdiFailBoundThird m d_b N_min := by
  let emb : Bi ↪ U_a ⊕ W_a :=
    ⟨fun v => Sum.inl ⟨v.1, hBi_sub v.2⟩, fun v₁ v₂ h =>
      Subtype.ext (congrArg (Subtype.val : U_a → V) (Sum.inl.inj h))⟩
  let f : Fin 6 → Bool := fun c => decide (c.1 % 3 = r.1)
  have hset_eq : ∀ ω : (U_a ⊕ W_a) → Fin 6,
      rc1A U_a W_a ω r ∩ Bi =
      Bi.filter (fun v => if h : v ∈ Bi then f (ω (emb ⟨v, h⟩)) = true else false) := by
    intro ω
    ext v
    simp only [rc1A, f, emb, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨_, hmod⟩, hvB⟩
      refine ⟨hvB, ?_⟩
      have hvU : v ∈ U_a := hBi_sub hvB
      rw [dif_pos hvB]
      rw [dif_pos hvU] at hmod
      exact decide_eq_true hmod
    · rintro ⟨hvB, hdec⟩
      have hvU : v ∈ U_a := hBi_sub hvB
      rw [dif_pos hvB] at hdec
      exact ⟨⟨hvU, by rw [dif_pos hvU]; exact of_decide_eq_true hdec⟩, hvB⟩
  let E_bool : (Bi → Bool) → Prop := fun η =>
    ¬ IsCutDense G_a (Bi.filter (fun v => if h : v ∈ Bi then η ⟨v, h⟩ = true else false)) (d_b / 4)
  have hrew : (rc1P U_a W_a).prob (fun ω => ¬ IsCutDense G_a (rc1A U_a W_a ω r ∩ Bi) (d_b / 4)) =
      (((rc1P U_a W_a).comap emb).map f).prob E_bool := by
    have h1 : (fun ω : (U_a ⊕ W_a) → Fin 6 => ¬ IsCutDense G_a (rc1A U_a W_a ω r ∩ Bi) (d_b / 4)) =
        (fun ω => E_bool (fun v => f (ω (emb v)))) := by
      funext ω; simp only [E_bool, hset_eq ω]
    rw [h1, (rc1P U_a W_a).prob_comap emb (fun η => E_bool (fun v => f (η v))),
      ((rc1P U_a W_a).comap emb).prob_map f E_bool]
  let P_bern := bernProb Bi (fun _ => (1 / 3 : ℝ)) (fun _ => by norm_num) (fun _ => by norm_num)
  have hpmf : ∀ (v : Bi) (b : Bool), (((rc1P U_a W_a).comap emb).map f).pmf v b = P_bern.pmf v b := by
    intro v b
    change ∑ _c ∈ Finset.univ.filter (fun c : Fin 6 => decide (c.1 % 3 = r.1) = b),
        (1 / 6 : ℝ) = if b then (1 / 3 : ℝ) else 1 - 1 / 3
    exact sum_fin6_filter_mod3 r b
  rw [hrew, ProdProb.prob_congr_pmf hpmf]
  have hN10' : 10 ≤ Bi.card := by
    have h : (10 : ℝ) ≤ (Bi.card : ℝ) := le_trans hN10 hBi_size
    exact_mod_cast h
  have hNd' : 25 / d_b ≤ (Bi.card : ℝ) := le_trans hNd hBi_size
  have hcdi := prob_cut_density_inheritance G_a Bi d_b (1 / 3 : ℝ)
    hd_pos hd_le (by norm_num) (by norm_num) hcd hN10' hNd'
  have hb_le_m : (Bi.card : ℝ) ≤ (m : ℝ) := by
    have h1 : Bi.card ≤ U_a.card := Finset.card_le_card hBi_sub
    exact_mod_cast (le_trans h1 hU_le)
  exact le_trans hcdi (cdi_bound_le_cdiFailBoundThird hd_pos hBi_size hb_le_m)

open Classical in
/-- Single-vertex neighbor-degree lower tail in Random Choice 1 via multiplicative Chernoff. -/
private lemma rc1_prob_nbr_single {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} {G_a : SimpleGraph V} {U_a W_a : Finset V}
    (v : V) (hdeg : (m : ℝ) ^ ((9 : ℝ) / 10) ≤ ((G_a.neighborFinset v ∩ U_a).card : ℝ))
    (r : Fin 3) :
    (rc1P U_a W_a).prob (fun ω =>
      ((G_a.neighborFinset v ∩ rc1A U_a W_a ω r).card : ℝ) <
        (1 / 6 : ℝ) * (m : ℝ) ^ ((9 : ℝ) / 10)) ≤
    Real.exp (-(m : ℝ) ^ ((9 : ℝ) / 10) / 24) := by
  set S_v := G_a.neighborFinset v ∩ U_a
  let emb : S_v ↪ U_a ⊕ W_a :=
    ⟨fun u => Sum.inl ⟨u.1, (Finset.mem_inter.mp u.2).2⟩, fun u₁ u₂ h =>
      Subtype.ext (congrArg (Subtype.val : U_a → V) (Sum.inl.inj h))⟩
  let X : S_v → Fin 6 → ℝ := fun _ c => if c.1 % 3 = r.1 then (1 : ℝ) else 0
  have hcard_eq : ∀ ω : (U_a ⊕ W_a) → Fin 6,
      ((G_a.neighborFinset v ∩ rc1A U_a W_a ω r).card : ℝ) = ∑ u : S_v, X u (ω (emb u)) := by
    intro ω
    have hset : G_a.neighborFinset v ∩ rc1A U_a W_a ω r =
        S_v.filter (fun u => if h : u ∈ U_a then (ω (Sum.inl ⟨u, h⟩)).1 % 3 = r.1 else False) := by
      ext u
      simp only [rc1A, S_v, Finset.mem_inter, Finset.mem_filter]
      tauto
    rw [hset, Finset.card_filter, ← Finset.sum_coe_sort S_v]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    have huU : u.1 ∈ U_a := (Finset.mem_inter.mp u.2).2
    dsimp only [X, emb]
    by_cases h : (ω (Sum.inl ⟨u.1, huU⟩)).1 % 3 = r.1 <;> (simp [huU, h]; exact h)
  have hμ : ∑ u : S_v, ∑ c : Fin 6, ((rc1P U_a W_a).comap emb).pmf u c * X u c =
      (1 / 3 : ℝ) * (S_v.card : ℝ) := by
    have hinner : ∀ u : S_v, ∑ c : Fin 6, ((rc1P U_a W_a).comap emb).pmf u c * X u c = 1 / 3 :=
      fun _ => sum_fin6_mod3 r
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    ring
  have hch := ((rc1P U_a W_a).comap emb).chernoff_lower X
    (fun _ c => by dsimp only [X]; split_ifs <;> norm_num)
    (δ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  dsimp only at hch
  rw [hμ] at hch
  let E_sub : (S_v → Fin 6) → Prop := fun η =>
    ∑ u : S_v, X u (η u) ≤ (1 - 1 / 2 : ℝ) * ((1 / 3 : ℝ) * (S_v.card : ℝ))
  calc (rc1P U_a W_a).prob (fun ω =>
        ((G_a.neighborFinset v ∩ rc1A U_a W_a ω r).card : ℝ) <
          (1 / 6 : ℝ) * (m : ℝ) ^ ((9 : ℝ) / 10))
      ≤ (rc1P U_a W_a).prob (fun ω => E_sub (fun u => ω (emb u))) := by
        refine (rc1P U_a W_a).prob_mono fun ω hω => ?_
        dsimp only [E_sub]
        rw [← hcard_eq ω]
        linarith
    _ = ((rc1P U_a W_a).comap emb).prob E_sub := (rc1P U_a W_a).prob_comap emb E_sub
    _ ≤ Real.exp (-(1 / 2 : ℝ) ^ 2 * ((1 / 3 : ℝ) * (S_v.card : ℝ)) / 2) := hch
    _ ≤ Real.exp (-(m : ℝ) ^ ((9 : ℝ) / 10) / 24) := by
        apply Real.exp_le_exp.mpr
        linarith

open Classical in
/-- Expected virtual cut of a fixed bipartition `(U_S, U_a \ U_S)` in Random Choice 1 is at least
`(1 / 18) * virtCut G_a U_a W_a U_S`. -/
private lemma rc1_mcd_expect_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G_a : SimpleGraph V) (U_a W_a U_S : Finset V) (hUS_sub : U_S ⊆ U_a)
    (r : Fin 3) (s : Fin 2) :
    (1 / 18 : ℝ) * (virtCut G_a U_a W_a U_S : ℝ) ≤
      (rc1P U_a W_a).expect (fun ω => (virtCut G_a (rc1A U_a W_a ω r) (rc1C U_a W_a ω s)
        (rc1A U_a W_a ω r ∩ U_S) : ℝ)) := by
  set U_T : Finset V := U_a \ U_S
  have hUT_sub : U_T ⊆ U_a := Finset.sdiff_subset
  have hUST_disj : Disjoint U_S U_T := Finset.disjoint_sdiff
  have hY_eq : ∀ ω, rc1A U_a W_a ω r \ (rc1A U_a W_a ω r ∩ U_S) = rc1A U_a W_a ω r ∩ U_T := by
    intro ω
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_inter, U_T]
    constructor
    · rintro ⟨huA, huNot⟩
      exact ⟨huA, rc1A_subset U_a W_a ω r huA, fun huS => huNot ⟨huA, huS⟩⟩
    · rintro ⟨huA, _, huNotS⟩
      exact ⟨huA, fun ⟨_, huS⟩ => huNotS huS⟩
  have hf_eq : ∀ ω,
      (virtCut G_a (rc1A U_a W_a ω r) (rc1C U_a W_a ω s) (rc1A U_a W_a ω r ∩ U_S) : ℝ) =
      (cutEdges G_a (rc1A U_a W_a ω r ∩ U_S) (rc1A U_a W_a ω r ∩ U_T) : ℝ) +
      ∑ w ∈ rc1C U_a W_a ω s,
        (min (G_a.neighborFinset w ∩ (rc1A U_a W_a ω r ∩ U_S)).card
          (G_a.neighborFinset w ∩ (rc1A U_a W_a ω r ∩ U_T)).card : ℝ) := by
    intro ω
    unfold virtCut
    rw [hY_eq ω]
    push_cast
    rfl
  -- Direct cut edges expectation.
  have hexp_dir : (1 / 18 : ℝ) * (cutEdges G_a U_S U_T : ℝ) ≤
      (rc1P U_a W_a).expect (fun ω =>
        (cutEdges G_a (rc1A U_a W_a ω r ∩ U_S) (rc1A U_a W_a ω r ∩ U_T) : ℝ)) := by
    set E_dir := (U_S ×ˢ U_T).filter (fun p => G_a.Adj p.1 p.2)
    have hdir_eq : ∀ ω,
        (cutEdges G_a (rc1A U_a W_a ω r ∩ U_S) (rc1A U_a W_a ω r ∩ U_T) : ℝ) =
        ∑ p ∈ E_dir,
          (if p.1 ∈ rc1A U_a W_a ω r then (1 : ℝ) else 0) *
          (if p.2 ∈ rc1A U_a W_a ω r then (1 : ℝ) else 0) := by
      intro ω
      rw [cutEdges_eq_card_filter]
      have hfilt : ((rc1A U_a W_a ω r ∩ U_S) ×ˢ (rc1A U_a W_a ω r ∩ U_T)).filter
            (fun p => G_a.Adj p.1 p.2) =
          E_dir.filter (fun p => p.1 ∈ rc1A U_a W_a ω r ∧ p.2 ∈ rc1A U_a W_a ω r) := by
        ext ⟨u, v⟩
        simp only [E_dir, Finset.mem_filter, Finset.mem_product, Finset.mem_inter]
        tauto
      rw [hfilt, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h1 : p.1 ∈ rc1A U_a W_a ω r <;> by_cases h2 : p.2 ∈ rc1A U_a W_a ω r <;> simp [h1, h2]
    simp_rw [hdir_eq]
    rw [(rc1P U_a W_a).expect_sum]
    have hterm : ∀ p ∈ E_dir,
        (rc1P U_a W_a).expect (fun ω =>
          (if p.1 ∈ rc1A U_a W_a ω r then (1 : ℝ) else 0) *
          (if p.2 ∈ rc1A U_a W_a ω r then (1 : ℝ) else 0)) = 1 / 9 := by
      intro p hp'
      have hp_mem := Finset.mem_filter.mp hp'
      have hp1S : p.1 ∈ U_S := (Finset.mem_product.mp hp_mem.1).1
      have hp2T : p.2 ∈ U_T := (Finset.mem_product.mp hp_mem.1).2
      have hp1U : p.1 ∈ U_a := hUS_sub hp1S
      have hp2U : p.2 ∈ U_a := hUT_sub hp2T
      have hne : p.1 ≠ p.2 := fun h => Finset.disjoint_left.mp hUST_disj hp1S (h ▸ hp2T)
      have hne_idx : (Sum.inl ⟨p.1, hp1U⟩ : U_a ⊕ W_a) ≠ Sum.inl ⟨p.2, hp2U⟩ := fun h =>
        hne (congrArg (Subtype.val : U_a → V) (Sum.inl.inj h))
      have hind : (fun ω : (U_a ⊕ W_a) → Fin 6 =>
          (if p.1 ∈ rc1A U_a W_a ω r then (1 : ℝ) else 0) *
          (if p.2 ∈ rc1A U_a W_a ω r then (1 : ℝ) else 0)) =
          (fun ω =>
            (if (ω (Sum.inl ⟨p.1, hp1U⟩)).1 % 3 = r.1 then (1 : ℝ) else 0) *
            (if (ω (Sum.inl ⟨p.2, hp2U⟩)).1 % 3 = r.1 then (1 : ℝ) else 0)) := by
        funext ω
        simp only [rc1A, Finset.mem_filter, hp1U, hp2U, true_and, dif_pos]
      rw [hind, (rc1P U_a W_a).expect_coord_pair hne_idx
        (fun c : Fin 6 => if c.1 % 3 = r.1 then (1 : ℝ) else 0)
        (fun c : Fin 6 => if c.1 % 3 = r.1 then (1 : ℝ) else 0)]
      change (∑ c : Fin 6, (1 / 6 : ℝ) * (if c.1 % 3 = r.1 then (1 : ℝ) else 0)) *
        (∑ c : Fin 6, (1 / 6 : ℝ) * (if c.1 % 3 = r.1 then (1 : ℝ) else 0)) = 1 / 9
      rw [sum_fin6_mod3 r]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hEdir_card : E_dir.card = cutEdges G_a U_S U_T := (cutEdges_eq_card_filter G_a U_S U_T).symm
    rw [hEdir_card]
    have hnn : (0 : ℝ) ≤ (cutEdges G_a U_S U_T : ℝ) := Nat.cast_nonneg _
    linarith
  -- 2-paths expectation.
  have hexp_2p :
      (1 / 18 : ℝ) *
        (∑ w ∈ W_a, (min (G_a.neighborFinset w ∩ U_S).card (G_a.neighborFinset w ∩ U_T).card : ℝ)) ≤
      (rc1P U_a W_a).expect (fun ω =>
        ∑ w ∈ rc1C U_a W_a ω s,
          (min (G_a.neighborFinset w ∩ (rc1A U_a W_a ω r ∩ U_S)).card
            (G_a.neighborFinset w ∩ (rc1A U_a W_a ω r ∩ U_T)).card : ℝ)) := by
    have hrew_sum : ∀ ω,
        ∑ w ∈ rc1C U_a W_a ω s,
          (min (G_a.neighborFinset w ∩ (rc1A U_a W_a ω r ∩ U_S)).card
            (G_a.neighborFinset w ∩ (rc1A U_a W_a ω r ∩ U_T)).card : ℝ) =
        ∑ w ∈ W_a,
          (if w ∈ rc1C U_a W_a ω s then (1 : ℝ) else 0) *
          (min (G_a.neighborFinset w ∩ (rc1A U_a W_a ω r ∩ U_S)).card
            (G_a.neighborFinset w ∩ (rc1A U_a W_a ω r ∩ U_T)).card : ℝ) := by
      intro ω
      dsimp only [rc1C]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w hw => ?_
      simp only [Finset.mem_filter, hw, true_and]
      split_ifs <;> simp
    simp_rw [hrew_sum]
    rw [(rc1P U_a W_a).expect_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    set Xw := G_a.neighborFinset w ∩ U_S
    set Yw := G_a.neighborFinset w ∩ U_T
    set kw := min Xw.card Yw.card
    have hXw : kw ≤ Xw.toList.length := by rw [Finset.length_toList]; exact min_le_left _ _
    have hYw : kw ≤ Yw.toList.length := by rw [Finset.length_toList]; exact min_le_right _ _
    have hdet_w : ∀ ω,
        (∑ t : Fin kw,
          (if w ∈ rc1C U_a W_a ω s then (1 : ℝ) else 0) *
          (if (Xw.toList[t.1]'(lt_of_lt_of_le t.2 hXw)) ∈ rc1A U_a W_a ω r then (1 : ℝ) else 0) *
          (if (Yw.toList[t.1]'(lt_of_lt_of_le t.2 hYw)) ∈ rc1A U_a W_a ω r then (1 : ℝ) else 0)) ≤
        (if w ∈ rc1C U_a W_a ω s then (1 : ℝ) else 0) *
          (min (G_a.neighborFinset w ∩ (rc1A U_a W_a ω r ∩ U_S)).card
            (G_a.neighborFinset w ∩ (rc1A U_a W_a ω r ∩ U_T)).card : ℝ) := by
      intro ω
      have hpair :
          (∑ t : Fin kw,
            if (Xw.toList[t.1]'(lt_of_lt_of_le t.2 hXw)) ∈ rc1A U_a W_a ω r ∧
               (Yw.toList[t.1]'(lt_of_lt_of_le t.2 hYw)) ∈ rc1A U_a W_a ω r then (1 : ℝ) else 0) ≤
          (min (G_a.neighborFinset w ∩ (rc1A U_a W_a ω r ∩ U_S)).card
            (G_a.neighborFinset w ∩ (rc1A U_a W_a ω r ∩ U_T)).card : ℝ) := by
        have hp0 := sum_paired_le_min_card_filter Xw Yw (fun u => u ∈ rc1A U_a W_a ω r)
        dsimp only at hp0
        refine le_trans (le_of_eq ?_) (le_trans hp0 (le_of_eq ?_))
        · refine Finset.sum_congr rfl fun t _ => ?_
          split_ifs <;> rfl
        · congr 1
          · congr 1; congr 1; ext u; simp only [Xw, Finset.mem_filter, Finset.mem_inter]; tauto
          · congr 1; congr 1; ext u; simp only [Yw, Finset.mem_filter, Finset.mem_inter]; tauto
      have hsum_eq' :
          (∑ t : Fin kw,
            (if (Xw.toList[t.1]'(lt_of_lt_of_le t.2 hXw)) ∈ rc1A U_a W_a ω r then (1 : ℝ) else 0) *
            (if (Yw.toList[t.1]'(lt_of_lt_of_le t.2 hYw)) ∈ rc1A U_a W_a ω r then (1 : ℝ) else 0)) =
          (∑ t : Fin kw,
            if (Xw.toList[t.1]'(lt_of_lt_of_le t.2 hXw)) ∈ rc1A U_a W_a ω r ∧
               (Yw.toList[t.1]'(lt_of_lt_of_le t.2 hYw)) ∈ rc1A U_a W_a ω r then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases h1 : (Xw.toList[t.1]'(lt_of_lt_of_le t.2 hXw)) ∈ rc1A U_a W_a ω r <;>
          by_cases h2 : (Yw.toList[t.1]'(lt_of_lt_of_le t.2 hYw)) ∈ rc1A U_a W_a ω r <;>
          simp [h1, h2]
      have hpull : (∑ t : Fin kw,
          (if w ∈ rc1C U_a W_a ω s then (1 : ℝ) else 0) *
          (if (Xw.toList[t.1]'(lt_of_lt_of_le t.2 hXw)) ∈ rc1A U_a W_a ω r then (1 : ℝ) else 0) *
          (if (Yw.toList[t.1]'(lt_of_lt_of_le t.2 hYw)) ∈ rc1A U_a W_a ω r then (1 : ℝ) else 0)) =
          (if w ∈ rc1C U_a W_a ω s then (1 : ℝ) else 0) *
          (∑ t : Fin kw,
            (if (Xw.toList[t.1]'(lt_of_lt_of_le t.2 hXw)) ∈ rc1A U_a W_a ω r then (1 : ℝ) else 0) *
            (if (Yw.toList[t.1]'(lt_of_lt_of_le t.2 hYw)) ∈ rc1A U_a W_a ω r then (1 : ℝ) else 0)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [hpull, hsum_eq']
      refine mul_le_mul_of_nonneg_left hpair ?_
      split_ifs <;> norm_num
    have hexp_t : ∀ t : Fin kw,
        (rc1P U_a W_a).expect (fun ω =>
          (if w ∈ rc1C U_a W_a ω s then (1 : ℝ) else 0) *
          (if (Xw.toList[t.1]'(lt_of_lt_of_le t.2 hXw)) ∈ rc1A U_a W_a ω r then (1 : ℝ) else 0) *
          (if (Yw.toList[t.1]'(lt_of_lt_of_le t.2 hYw)) ∈ rc1A U_a W_a ω r then (1 : ℝ) else 0)) =
        1 / 18 := by
      intro t
      set ut := Xw.toList[t.1]'(lt_of_lt_of_le t.2 hXw)
      set vt := Yw.toList[t.1]'(lt_of_lt_of_le t.2 hYw)
      have hutS : ut ∈ U_S := (Finset.mem_inter.mp (Finset.mem_toList.mp (List.getElem_mem _))).2
      have hvtT : vt ∈ U_T := (Finset.mem_inter.mp (Finset.mem_toList.mp (List.getElem_mem _))).2
      have hutU : ut ∈ U_a := hUS_sub hutS
      have hvtU : vt ∈ U_a := hUT_sub hvtT
      have huv : ut ≠ vt := fun h => Finset.disjoint_left.mp hUST_disj hutS (h ▸ hvtT)
      have h12 : (Sum.inr ⟨w, hw⟩ : U_a ⊕ W_a) ≠ Sum.inl ⟨ut, hutU⟩ := by simp
      have h13 : (Sum.inr ⟨w, hw⟩ : U_a ⊕ W_a) ≠ Sum.inl ⟨vt, hvtU⟩ := by simp
      have h23 : (Sum.inl ⟨ut, hutU⟩ : U_a ⊕ W_a) ≠ Sum.inl ⟨vt, hvtU⟩ := fun h =>
        huv (congrArg (Subtype.val : U_a → V) (Sum.inl.inj h))
      have hind : (fun ω : (U_a ⊕ W_a) → Fin 6 =>
          (if w ∈ rc1C U_a W_a ω s then (1 : ℝ) else 0) *
          (if ut ∈ rc1A U_a W_a ω r then (1 : ℝ) else 0) *
          (if vt ∈ rc1A U_a W_a ω r then (1 : ℝ) else 0)) =
          (fun ω =>
            (if (ω (Sum.inr ⟨w, hw⟩)).1 % 2 = s.1 then (1 : ℝ) else 0) *
            (if (ω (Sum.inl ⟨ut, hutU⟩)).1 % 3 = r.1 then (1 : ℝ) else 0) *
            (if (ω (Sum.inl ⟨vt, hvtU⟩)).1 % 3 = r.1 then (1 : ℝ) else 0)) := by
        funext ω
        simp only [rc1C, rc1A, Finset.mem_filter, hw, hutU, hvtU, true_and, dif_pos]
      rw [hind, expect_coord_triple (rc1P U_a W_a) h12 h13 h23
        (fun c : Fin 6 => if c.1 % 2 = s.1 then (1 : ℝ) else 0)
        (fun c : Fin 6 => if c.1 % 3 = r.1 then (1 : ℝ) else 0)
        (fun c : Fin 6 => if c.1 % 3 = r.1 then (1 : ℝ) else 0)]
      change (∑ c : Fin 6, (1 / 6 : ℝ) * (if c.1 % 2 = s.1 then (1 : ℝ) else 0)) *
        (∑ c : Fin 6, (1 / 6 : ℝ) * (if c.1 % 3 = r.1 then (1 : ℝ) else 0)) *
        (∑ c : Fin 6, (1 / 6 : ℝ) * (if c.1 % 3 = r.1 then (1 : ℝ) else 0)) = 1 / 18
      rw [sum_fin6_mod2 s, sum_fin6_mod3 r]
      norm_num
    rw [← Nat.cast_min]
    calc (1 / 18 : ℝ) * (kw : ℝ)
        = ∑ _t : Fin kw, (1 / 18 : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ = ∑ t : Fin kw, (rc1P U_a W_a).expect (fun ω =>
            (if w ∈ rc1C U_a W_a ω s then (1 : ℝ) else 0) *
            (if (Xw.toList[t.1]'(lt_of_lt_of_le t.2 hXw)) ∈ rc1A U_a W_a ω r then (1 : ℝ) else 0) *
            (if (Yw.toList[t.1]'(lt_of_lt_of_le t.2 hYw)) ∈ rc1A U_a W_a ω r then (1 : ℝ) else 0)) :=
          (Finset.sum_congr rfl fun t _ => hexp_t t).symm
      _ = (rc1P U_a W_a).expect (fun ω => ∑ t : Fin kw,
            (if w ∈ rc1C U_a W_a ω s then (1 : ℝ) else 0) *
            (if (Xw.toList[t.1]'(lt_of_lt_of_le t.2 hXw)) ∈ rc1A U_a W_a ω r then (1 : ℝ) else 0) *
            (if (Yw.toList[t.1]'(lt_of_lt_of_le t.2 hYw)) ∈ rc1A U_a W_a ω r then (1 : ℝ) else 0)) :=
          ((rc1P U_a W_a).expect_sum Finset.univ _).symm
      _ ≤ (rc1P U_a W_a).expect (fun ω =>
            (if w ∈ rc1C U_a W_a ω s then (1 : ℝ) else 0) *
            (min (G_a.neighborFinset w ∩ (rc1A U_a W_a ω r ∩ U_S)).card
              (G_a.neighborFinset w ∩ (rc1A U_a W_a ω r ∩ U_T)).card : ℝ)) :=
          (rc1P U_a W_a).expect_mono hdet_w
  have hEf_split : (rc1P U_a W_a).expect (fun ω =>
        (virtCut G_a (rc1A U_a W_a ω r) (rc1C U_a W_a ω s) (rc1A U_a W_a ω r ∩ U_S) : ℝ)) =
      (rc1P U_a W_a).expect (fun ω =>
        (cutEdges G_a (rc1A U_a W_a ω r ∩ U_S) (rc1A U_a W_a ω r ∩ U_T) : ℝ)) +
      (rc1P U_a W_a).expect (fun ω => ∑ w ∈ rc1C U_a W_a ω s,
        (min (G_a.neighborFinset w ∩ (rc1A U_a W_a ω r ∩ U_S)).card
          (G_a.neighborFinset w ∩ (rc1A U_a W_a ω r ∩ U_T)).card : ℝ)) := by
    rw [← (rc1P U_a W_a).expect_add]
    congr 1
    exact funext hf_eq
  have hvcut_split : (virtCut G_a U_a W_a U_S : ℝ) =
      (cutEdges G_a U_S U_T : ℝ) +
      ∑ w ∈ W_a, (min (G_a.neighborFinset w ∩ U_S).card (G_a.neighborFinset w ∩ U_T).card : ℝ) := by
    unfold virtCut
    push_cast
    rfl
  rw [hEf_split, hvcut_split]
  linarith

open Classical in
/-- Helper: changing `X₁` to `X₂` where `X₁` and `X₂` differ by at most a single element `v`
changes `cutEdges G X Y + ∑ w ∈ C, min |N(w) ∩ X| |N(w) ∩ Y|` by at most `Y.card + C.card`. -/
private lemma virtCut_parts_abs_diff_single {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X₁ X₂ Y C : Finset V) (v : V)
    (hother : ∀ u : V, u ≠ v → (u ∈ X₁ ↔ u ∈ X₂)) :
    let val (Z : Finset V) : ℝ :=
      (cutEdges G Z Y : ℝ) +
      ∑ w ∈ C, (min (G.neighborFinset w ∩ Z).card (G.neighborFinset w ∩ Y).card : ℝ)
    |val X₂ - val X₁| ≤ ((Y.card + C.card : ℕ) : ℝ) := by
  intro val
  have hcast : ∀ Z : Finset V, val Z =
      ((cutEdges G Z Y + ∑ w ∈ C, min (G.neighborFinset w ∩ Z).card
        (G.neighborFinset w ∩ Y).card : ℕ) : ℝ) := by
    intro Z; dsimp only [val]; push_cast; rfl
  by_cases h1 : v ∈ X₁ <;> by_cases h2 : v ∈ X₂
  · have heq : X₂ = X₁ := by
      ext u; by_cases huv : u = v
      · subst huv; simp [h1, h2]
      · exact (hother u huv).symm
    rw [heq, sub_self, abs_zero]; exact Nat.cast_nonneg _
  · have hins : X₁ = insert v X₂ := by
      ext u; simp only [Finset.mem_insert]
      by_cases huv : u = v
      · subst huv; simp [h1]
      · simp [huv, hother u huv]
    have hbd := virtCut_parts_insert_left G X₂ Y C h2
    dsimp only at hbd
    rw [← hins] at hbd
    rw [hcast X₁, hcast X₂]
    have h1R : ((cutEdges G X₂ Y + ∑ w ∈ C, min (G.neighborFinset w ∩ X₂).card
        (G.neighborFinset w ∩ Y).card : ℕ) : ℝ) ≤
        ((cutEdges G X₁ Y + ∑ w ∈ C, min (G.neighborFinset w ∩ X₁).card
        (G.neighborFinset w ∩ Y).card : ℕ) : ℝ) := by exact_mod_cast hbd.1
    have h2R : ((cutEdges G X₁ Y + ∑ w ∈ C, min (G.neighborFinset w ∩ X₁).card
        (G.neighborFinset w ∩ Y).card : ℕ) : ℝ) ≤
        ((cutEdges G X₂ Y + ∑ w ∈ C, min (G.neighborFinset w ∩ X₂).card
        (G.neighborFinset w ∩ Y).card : ℕ) : ℝ) + ((Y.card + C.card : ℕ) : ℝ) := by
      have : cutEdges G X₁ Y + ∑ w ∈ C, min (G.neighborFinset w ∩ X₁).card
          (G.neighborFinset w ∩ Y).card ≤
          (cutEdges G X₂ Y + ∑ w ∈ C, min (G.neighborFinset w ∩ X₂).card
          (G.neighborFinset w ∩ Y).card) + (Y.card + C.card) := by
        have := hbd.2; omega
      exact_mod_cast this
    rw [abs_le]; constructor <;> linarith
  · have hins : X₂ = insert v X₁ := by
      ext u; simp only [Finset.mem_insert]
      by_cases huv : u = v
      · subst huv; simp [h2]
      · simp [huv, (hother u huv).symm]
    have hbd := virtCut_parts_insert_left G X₁ Y C h1
    dsimp only at hbd
    rw [← hins] at hbd
    rw [hcast X₁, hcast X₂]
    have h1R : ((cutEdges G X₁ Y + ∑ w ∈ C, min (G.neighborFinset w ∩ X₁).card
        (G.neighborFinset w ∩ Y).card : ℕ) : ℝ) ≤
        ((cutEdges G X₂ Y + ∑ w ∈ C, min (G.neighborFinset w ∩ X₂).card
        (G.neighborFinset w ∩ Y).card : ℕ) : ℝ) := by exact_mod_cast hbd.1
    have h2R : ((cutEdges G X₂ Y + ∑ w ∈ C, min (G.neighborFinset w ∩ X₂).card
        (G.neighborFinset w ∩ Y).card : ℕ) : ℝ) ≤
        ((cutEdges G X₁ Y + ∑ w ∈ C, min (G.neighborFinset w ∩ X₁).card
        (G.neighborFinset w ∩ Y).card : ℕ) : ℝ) + ((Y.card + C.card : ℕ) : ℝ) := by
      have : cutEdges G X₂ Y + ∑ w ∈ C, min (G.neighborFinset w ∩ X₂).card
          (G.neighborFinset w ∩ Y).card ≤
          (cutEdges G X₁ Y + ∑ w ∈ C, min (G.neighborFinset w ∩ X₁).card
          (G.neighborFinset w ∩ Y).card) + (Y.card + C.card) := by
        have := hbd.2; omega
      exact_mod_cast this
    rw [abs_le]; constructor <;> linarith
  · have heq : X₂ = X₁ := by
      ext u; by_cases huv : u = v
      · subst huv; simp [h1, h2]
      · exact (hother u huv).symm
    rw [heq, sub_self, abs_zero]; exact Nat.cast_nonneg _

open Classical in
/-- Bounded coordinate differences (`≤ m`) for the virtual cut random variable in Random Choice 1. -/
private lemma rc1_mcd_diff_le {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (G_a : SimpleGraph V) (U_a W_a U_S : Finset V)
    (hM_le : U_a.card + W_a.card ≤ m) (r : Fin 3) (s : Fin 2)
    (i : U_a ⊕ W_a) (ω : (U_a ⊕ W_a) → Fin 6) (a : Fin 6) :
    |(virtCut G_a (rc1A U_a W_a (Function.update ω i a) r) (rc1C U_a W_a (Function.update ω i a) s)
        (rc1A U_a W_a (Function.update ω i a) r ∩ U_S) : ℝ) -
     (virtCut G_a (rc1A U_a W_a ω r) (rc1C U_a W_a ω s)
        (rc1A U_a W_a ω r ∩ U_S) : ℝ)| ≤ (m : ℝ) := by
  set U_T : Finset V := U_a \ U_S
  set ω' := Function.update ω i a
  have hY_eq : ∀ η, rc1A U_a W_a η r \ (rc1A U_a W_a η r ∩ U_S) = rc1A U_a W_a η r ∩ U_T := by
    intro η; ext u
    simp only [Finset.mem_sdiff, Finset.mem_inter, U_T]
    constructor
    · rintro ⟨huA, huNot⟩
      exact ⟨huA, rc1A_subset U_a W_a η r huA, fun huS => huNot ⟨huA, huS⟩⟩
    · rintro ⟨huA, _, huNotS⟩
      exact ⟨huA, fun ⟨_, huS⟩ => huNotS huS⟩
  have hf_eq : ∀ η,
      (virtCut G_a (rc1A U_a W_a η r) (rc1C U_a W_a η s) (rc1A U_a W_a η r ∩ U_S) : ℝ) =
      (cutEdges G_a (rc1A U_a W_a η r ∩ U_S) (rc1A U_a W_a η r ∩ U_T) : ℝ) +
      ∑ w ∈ rc1C U_a W_a η s,
        (min (G_a.neighborFinset w ∩ (rc1A U_a W_a η r ∩ U_S)).card
          (G_a.neighborFinset w ∩ (rc1A U_a W_a η r ∩ U_T)).card : ℝ) := by
    intro η; unfold virtCut; rw [hY_eq η]; push_cast; rfl
  rw [hf_eq ω', hf_eq ω]
  cases i with
  | inl v =>
    have hC_eq : rc1C U_a W_a ω' s = rc1C U_a W_a ω s := by
      ext w
      simp only [rc1C, ω', Finset.mem_filter]
      refine and_congr_right fun hw => ?_
      simp [hw]
    have hA_other : ∀ u : V, u ≠ v.1 → (u ∈ rc1A U_a W_a ω r ↔ u ∈ rc1A U_a W_a ω' r) := by
      intro u huv
      simp only [rc1A, ω', Finset.mem_filter]
      refine and_congr_right fun huU => ?_
      have hne : (Sum.inl ⟨u, huU⟩ : U_a ⊕ W_a) ≠ Sum.inl v := fun h =>
        huv (congrArg (Subtype.val : U_a → V) (Sum.inl.inj h))
      simp [huU, hne]
    rw [hC_eq]
    have hC_le : (rc1C U_a W_a ω s).card ≤ W_a.card := Finset.card_le_card (rc1C_subset _ _ _ _)
    by_cases hvS : v.1 ∈ U_S
    · have hY_same : rc1A U_a W_a ω' r ∩ U_T = rc1A U_a W_a ω r ∩ U_T := by
        ext u; simp only [Finset.mem_inter]
        refine and_congr_left fun huT => ?_
        have huv : u ≠ v.1 := fun h => Finset.disjoint_left.mp Finset.disjoint_sdiff hvS (h ▸ huT)
        exact (hA_other u huv).symm
      rw [hY_same]
      have hX_other : ∀ u : V, u ≠ v.1 →
          (u ∈ rc1A U_a W_a ω r ∩ U_S ↔ u ∈ rc1A U_a W_a ω' r ∩ U_S) := by
        intro u huv; simp only [Finset.mem_inter]; exact and_congr_left fun _ => hA_other u huv
      have hbd := virtCut_parts_abs_diff_single G_a (rc1A U_a W_a ω r ∩ U_S)
        (rc1A U_a W_a ω' r ∩ U_S) (rc1A U_a W_a ω r ∩ U_T) (rc1C U_a W_a ω s) v.1 hX_other
      have hY_le : (rc1A U_a W_a ω r ∩ U_T).card ≤ U_a.card :=
        Finset.card_le_card (Finset.inter_subset_left.trans (rc1A_subset _ _ _ _))
      have hle_m : (((rc1A U_a W_a ω r ∩ U_T).card + (rc1C U_a W_a ω s).card : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (by omega : (rc1A U_a W_a ω r ∩ U_T).card + (rc1C U_a W_a ω s).card ≤ m)
      exact le_trans hbd hle_m
    · have hX_same : rc1A U_a W_a ω' r ∩ U_S = rc1A U_a W_a ω r ∩ U_S := by
        ext u; simp only [Finset.mem_inter]
        refine and_congr_left fun huS => ?_
        have huv : u ≠ v.1 := fun h => hvS (h ▸ huS)
        exact (hA_other u huv).symm
      rw [hX_same]
      have hswap : ∀ Z : Finset V,
          (cutEdges G_a (rc1A U_a W_a ω r ∩ U_S) Z : ℝ) +
          ∑ w ∈ rc1C U_a W_a ω s, (min (G_a.neighborFinset w ∩ (rc1A U_a W_a ω r ∩ U_S)).card
            (G_a.neighborFinset w ∩ Z).card : ℝ) =
          (cutEdges G_a Z (rc1A U_a W_a ω r ∩ U_S) : ℝ) +
          ∑ w ∈ rc1C U_a W_a ω s, (min (G_a.neighborFinset w ∩ Z).card
            (G_a.neighborFinset w ∩ (rc1A U_a W_a ω r ∩ U_S)).card : ℝ) := by
        intro Z
        rw [cutEdges_comm]
        congr 1
        refine Finset.sum_congr rfl fun w _ => by rw [min_comm]
      rw [hswap (rc1A U_a W_a ω' r ∩ U_T), hswap (rc1A U_a W_a ω r ∩ U_T)]
      have hY_other : ∀ u : V, u ≠ v.1 →
          (u ∈ rc1A U_a W_a ω r ∩ U_T ↔ u ∈ rc1A U_a W_a ω' r ∩ U_T) := by
        intro u huv; simp only [Finset.mem_inter]; exact and_congr_left fun _ => hA_other u huv
      have hbd := virtCut_parts_abs_diff_single G_a (rc1A U_a W_a ω r ∩ U_T)
        (rc1A U_a W_a ω' r ∩ U_T) (rc1A U_a W_a ω r ∩ U_S) (rc1C U_a W_a ω s) v.1 hY_other
      have hX_le : (rc1A U_a W_a ω r ∩ U_S).card ≤ U_a.card :=
        Finset.card_le_card (Finset.inter_subset_left.trans (rc1A_subset _ _ _ _))
      have hle_m : (((rc1A U_a W_a ω r ∩ U_S).card + (rc1C U_a W_a ω s).card : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (by omega : (rc1A U_a W_a ω r ∩ U_S).card + (rc1C U_a W_a ω s).card ≤ m)
      exact le_trans hbd hle_m
  | inr w =>
    have hA_eq : rc1A U_a W_a ω' r = rc1A U_a W_a ω r := by
      ext u; simp only [rc1A, ω', Finset.mem_filter]
      refine and_congr_right fun hu => ?_; simp [hu]
    have hC_other : ∀ u : V, u ≠ w.1 → (u ∈ rc1C U_a W_a ω' s ↔ u ∈ rc1C U_a W_a ω s) := by
      intro u huw; simp only [rc1C, ω', Finset.mem_filter]
      refine and_congr_right fun huW => ?_
      have hne : (Sum.inr ⟨u, huW⟩ : U_a ⊕ W_a) ≠ Sum.inr w := fun h =>
        huw (congrArg (Subtype.val : W_a → V) (Sum.inr.inj h))
      simp [huW, hne]
    rw [hA_eq]
    set term : V → ℝ := fun u =>
      (min (G_a.neighborFinset u ∩ (rc1A U_a W_a ω r ∩ U_S)).card
        (G_a.neighborFinset u ∩ (rc1A U_a W_a ω r ∩ U_T)).card : ℝ)
    have hterm_le : term w.1 ≤ (m : ℝ) := by
      dsimp only [term]
      have h1 : min (G_a.neighborFinset w.1 ∩ (rc1A U_a W_a ω r ∩ U_S)).card
          (G_a.neighborFinset w.1 ∩ (rc1A U_a W_a ω r ∩ U_T)).card ≤ U_a.card :=
        le_trans (min_le_left _ _) (Finset.card_le_card
          (Finset.inter_subset_right.trans (Finset.inter_subset_left.trans (rc1A_subset _ _ _ _))))
      exact_mod_cast (by omega : min (G_a.neighborFinset w.1 ∩ (rc1A U_a W_a ω r ∩ U_S)).card
          (G_a.neighborFinset w.1 ∩ (rc1A U_a W_a ω r ∩ U_T)).card ≤ m)
    have hterm_nn : 0 ≤ term w.1 := by
      dsimp only [term]
      exact le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    by_cases h1 : w.1 ∈ rc1C U_a W_a ω s <;> by_cases h2 : w.1 ∈ rc1C U_a W_a ω' s
    · have hC_same : rc1C U_a W_a ω' s = rc1C U_a W_a ω s := by
        ext u; by_cases huw : u = w.1
        · subst huw; simp [h1, h2]
        · exact hC_other u huw
      rw [hC_same, sub_self, abs_zero]; exact Nat.cast_nonneg m
    · have hC_ins : rc1C U_a W_a ω s = insert w.1 (rc1C U_a W_a ω' s) := by
        ext u; simp only [Finset.mem_insert]
        by_cases huw : u = w.1
        · subst huw; simp [h1]
        · simp [huw, hC_other u huw]
      rw [hC_ins, Finset.sum_insert h2]
      have hsub : ((cutEdges G_a (rc1A U_a W_a ω r ∩ U_S) (rc1A U_a W_a ω r ∩ U_T) : ℝ) +
          ∑ u ∈ rc1C U_a W_a ω' s, term u) -
          ((cutEdges G_a (rc1A U_a W_a ω r ∩ U_S) (rc1A U_a W_a ω r ∩ U_T) : ℝ) +
            (term w.1 + ∑ u ∈ rc1C U_a W_a ω' s, term u)) = -term w.1 := by ring
      change |_ - _| ≤ (m : ℝ)
      rw [hsub, abs_neg, abs_of_nonneg hterm_nn]
      exact hterm_le
    · have hC_ins : rc1C U_a W_a ω' s = insert w.1 (rc1C U_a W_a ω s) := by
        ext u; simp only [Finset.mem_insert]
        by_cases huw : u = w.1
        · subst huw; simp [h2]
        · simp [huw, hC_other u huw]
      rw [hC_ins, Finset.sum_insert h1]
      have hsub : ((cutEdges G_a (rc1A U_a W_a ω r ∩ U_S) (rc1A U_a W_a ω r ∩ U_T) : ℝ) +
          (term w.1 + ∑ u ∈ rc1C U_a W_a ω s, term u)) -
          ((cutEdges G_a (rc1A U_a W_a ω r ∩ U_S) (rc1A U_a W_a ω r ∩ U_T) : ℝ) +
            ∑ u ∈ rc1C U_a W_a ω s, term u) = term w.1 := by ring
      change |_ - _| ≤ (m : ℝ)
      rw [hsub, abs_of_nonneg hterm_nn]
      exact hterm_le
    · have hC_same : rc1C U_a W_a ω' s = rc1C U_a W_a ω s := by
        ext u; by_cases huw : u = w.1
        · subst huw; simp [h1, h2]
        · exact hC_other u huw
      rw [hC_same, sub_self, abs_zero]; exact Nat.cast_nonneg m

open Classical in
/-- Single-bipartition McDiarmid tail bound for Random Choice 1. -/
private lemma rc1_prob_mcd_single {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 0 < m) (G_a : SimpleGraph V) (U_a W_a U_S : Finset V)
    (hUS_sub : U_S ⊆ U_a) (hU_pos : 0 < U_a.card) (hM_le : U_a.card + W_a.card ≤ m)
    (hvcut_blk : (1 / 2 : ℝ) * (m : ℝ) ^ ((49 : ℝ) / 25) ≤ (virtCut G_a U_a W_a U_S : ℝ))
    (r : Fin 3) (s : Fin 2) :
    (rc1P U_a W_a).prob (fun ω =>
      (virtCut G_a (rc1A U_a W_a ω r) (rc1C U_a W_a ω s) (rc1A U_a W_a ω r ∩ U_S) : ℝ) <
        (1 / 72 : ℝ) * (m : ℝ) ^ ((49 : ℝ) / 25)) ≤
    Real.exp (-(m : ℝ) ^ ((23 : ℝ) / 25) / 2592) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let f : ((U_a ⊕ W_a) → Fin 6) → ℝ := fun ω =>
    (virtCut G_a (rc1A U_a W_a ω r) (rc1C U_a W_a ω s) (rc1A U_a W_a ω r ∩ U_S) : ℝ)
  have hexp_ge : (1 / 36 : ℝ) * (m : ℝ) ^ ((49 : ℝ) / 25) ≤ (rc1P U_a W_a).expect f := by
    have h1 := rc1_mcd_expect_ge G_a U_a W_a U_S hUS_sub r s
    linarith
  let c : (U_a ⊕ W_a) → ℝ := fun _ => (m : ℝ)
  have hV_eq : ∑ i : U_a ⊕ W_a, (c i) ^ 2 = ((U_a.card + W_a.card : ℕ) : ℝ) * (m : ℝ) ^ 2 := by
    simp [c, Fintype.card_sum, Fintype.card_coe]
  have hV_pos : 0 < ∑ i : U_a ⊕ W_a, (c i) ^ 2 := by
    rw [hV_eq]
    have : (0 : ℝ) < ((U_a.card + W_a.card : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < U_a.card + W_a.card)
    positivity
  have hV_le : ∑ i : U_a ⊕ W_a, (c i) ^ 2 ≤ (m : ℝ) ^ 3 := by
    rw [hV_eq]
    have hM_leR : ((U_a.card + W_a.card : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM_le
    calc ((U_a.card + W_a.card : ℕ) : ℝ) * (m : ℝ) ^ 2
        ≤ (m : ℝ) * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hM_leR (sq_nonneg _)
      _ = (m : ℝ) ^ 3 := by ring
  set t : ℝ := (1 / 72 : ℝ) * (m : ℝ) ^ ((49 : ℝ) / 25)
  have ht_nn : 0 ≤ t := by
    have := Real.rpow_nonneg (le_of_lt hm_pos) ((49 : ℝ) / 25)
    positivity
  have hmcd := (rc1P U_a W_a).mcdiarmid_lower f c (fun _ => le_of_lt hm_pos)
    (fun i ω a => rc1_mcd_diff_le G_a U_a W_a U_S hM_le r s i ω a) ht_nn hV_pos
  have hexp_bound : -2 * t ^ 2 / (∑ i : U_a ⊕ W_a, (c i) ^ 2) ≤
      -(m : ℝ) ^ ((23 : ℝ) / 25) / 2592 := by
    have hstep1 : -2 * t ^ 2 / (∑ i : U_a ⊕ W_a, (c i) ^ 2) ≤ -2 * t ^ 2 / (m : ℝ) ^ 3 := by
      have h2t2 : 0 ≤ 2 * t ^ 2 := by positivity
      have hdiv := div_le_div_of_nonneg_left h2t2 hV_pos hV_le
      have h1 : -2 * t ^ 2 / (∑ i : U_a ⊕ W_a, (c i) ^ 2) = -(2 * t ^ 2 / ∑ i : U_a ⊕ W_a, (c i) ^ 2) := by ring
      have h2 : -2 * t ^ 2 / (m : ℝ) ^ 3 = -(2 * t ^ 2 / (m : ℝ) ^ 3) := by ring
      linarith
    have hstep2 : -2 * t ^ 2 / (m : ℝ) ^ 3 = -(m : ℝ) ^ ((23 : ℝ) / 25) / 2592 := by
      have hpow1 : ((m : ℝ) ^ ((49 : ℝ) / 25)) ^ 2 = (m : ℝ) ^ ((98 : ℝ) / 25) := by
        rw [← Real.rpow_natCast ((m : ℝ) ^ ((49 : ℝ) / 25)) 2, ← Real.rpow_mul (le_of_lt hm_pos)]
        norm_num
      have hpow2 : (m : ℝ) ^ ((98 : ℝ) / 25) / (m : ℝ) ^ 3 = (m : ℝ) ^ ((23 : ℝ) / 25) := by
        rw [← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_sub hm_pos]
        norm_num
      calc -2 * t ^ 2 / (m : ℝ) ^ 3
          = -(1 / 2592 : ℝ) * (((m : ℝ) ^ ((49 : ℝ) / 25)) ^ 2 / (m : ℝ) ^ 3) := by
            dsimp only [t]; ring
        _ = -(1 / 2592 : ℝ) * (m : ℝ) ^ ((23 : ℝ) / 25) := by rw [hpow1, hpow2]
        _ = -(m : ℝ) ^ ((23 : ℝ) / 25) / 2592 := by ring
    linarith
  calc (rc1P U_a W_a).prob (fun ω => f ω < (1 / 72 : ℝ) * (m : ℝ) ^ ((49 : ℝ) / 25))
      ≤ (rc1P U_a W_a).prob (fun ω => f ω ≤ (rc1P U_a W_a).expect f - t) := by
        refine (rc1P U_a W_a).prob_mono fun ω hω => ?_
        dsimp only [t] at *
        linarith
    _ ≤ Real.exp (-2 * t ^ 2 / ∑ i : U_a ⊕ W_a, (c i) ^ 2) := hmcd
    _ ≤ Real.exp (-(m : ℝ) ^ ((23 : ℝ) / 25) / 2592) := Real.exp_le_exp.mpr hexp_bound

open Classical in
/-- **Random Choice 1 + Deterministic Step A**:
Given a cluster `(U_a = ⨆ i, B i, W_a)` with cut-dense blocks `B i`, minimum internal degrees
`γ_b |B i|`, external degrees `≥ m^(9/10)`, and block-bipartition virtual cuts `≥ (1/2) m^(49/25)`,
there exist partitions `U_a = A 0 ⊔ A 1 ⊔ A 2` and `W_a = C 0 ⊔ C 1` such that:
- `|A r| ≥ N_min / 4` for all `r : Fin 3`,
- every `v ∈ U_a ∪ W_a` has `≥ (1/6) m^(9/10)` neighbors in each `A r`, and
- every `X ⊆ A r` has `virtCut G_a (A r) (C s) X ≥ clusterDeltaStar m * |X| * |A r \ X|`. -/
theorem exists_cluster_vertex_partition {V : Type*} [Fintype V] [DecidableEq V]
    {m k_a : ℕ} {d_b γ_b N_min : ℝ}
    {G_a : SimpleGraph V} {B : Fin k_a → Finset V} {W_a : Finset V}
    (hp : ClusterParamsOk m k_a d_b γ_b N_min)
    (hB_disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hUW_disj : Disjoint (Finset.univ.biUnion B) W_a)
    (hM_le : (Finset.univ.biUnion B).card + W_a.card ≤ m)
    (hB_size : ∀ i : Fin k_a, N_min ≤ ((B i).card : ℝ))
    (hG_supp : ∀ u v, G_a.Adj u v →
      (u ∈ Finset.univ.biUnion B ∧ v ∈ Finset.univ.biUnion B) ∨
      (u ∈ Finset.univ.biUnion B ∧ v ∈ W_a) ∨
      (u ∈ W_a ∧ v ∈ Finset.univ.biUnion B))
    (hcd : ∀ i : Fin k_a, IsCutDense G_a (B i) d_b)
    (hdeg_B : ∀ i : Fin k_a, ∀ v ∈ B i, γ_b * ((B i).card : ℝ) ≤ ((G_a.neighborFinset v ∩ B i).card : ℝ))
    (hdeg_W : ∀ w ∈ W_a, (m : ℝ) ^ ((9 : ℝ) / 10) ≤ ((G_a.neighborFinset w ∩ Finset.univ.biUnion B).card : ℝ))
    (hvcut_block : ∀ S : Finset (Fin k_a), S.Nonempty → S ≠ Finset.univ →
      (1 / 2 : ℝ) * (m : ℝ) ^ ((49 : ℝ) / 25) ≤
        (virtCut G_a (Finset.univ.biUnion B) W_a (S.biUnion B) : ℝ)) :
    ∃ (A : Fin 3 → Finset V) (C : Fin 2 → Finset V),
      Pairwise (fun r₁ r₂ => Disjoint (A r₁) (A r₂)) ∧
      Finset.univ.biUnion A = Finset.univ.biUnion B ∧
      Disjoint (C 0) (C 1) ∧
      C 0 ∪ C 1 = W_a ∧
      (∀ r : Fin 3, N_min / 4 ≤ ((A r).card : ℝ)) ∧
      (∀ r : Fin 3, ∀ v ∈ Finset.univ.biUnion B ∪ W_a,
        (1 / 6 : ℝ) * (m : ℝ) ^ ((9 : ℝ) / 10) ≤ ((G_a.neighborFinset v ∩ A r).card : ℝ)) ∧
      (∀ (r : Fin 3) (s : Fin 2) (X : Finset V), X ⊆ A r →
        clusterDeltaStar m * (X.card : ℝ) * ((A r \ X).card : ℝ) ≤
          (virtCut G_a (A r) (C s) X : ℝ)) := by
  have _ := hG_supp
  set U_a : Finset V := Finset.univ.biUnion B
  have hm_pos : 0 < m := by have := hp.hm150; omega
  have hB_sub_U : ∀ i : Fin k_a, B i ⊆ U_a := fun i =>
    Finset.subset_biUnion_of_mem B (Finset.mem_univ i)
  have hU_le_m : U_a.card ≤ m := by omega
  have hU_pos : 0 < U_a.card := by
    let i₀ : Fin k_a := ⟨0, hp.hka_pos⟩
    have hBi_pos : 0 < (B i₀).card := by
      have : (0 : ℝ) < ((B i₀).card : ℝ) := lt_of_lt_of_le hp.hN_pos (hB_size i₀)
      exact_mod_cast this
    exact lt_of_lt_of_le hBi_pos (Finset.card_le_card (hB_sub_U i₀))
  let bad_size : ((U_a ⊕ W_a) → Fin 6) → Prop := fun ω =>
    ∃ r : Fin 3, ∃ i : Fin k_a,
      ((B i).card : ℝ) / 12 ≤ |((rc1A U_a W_a ω r ∩ B i).card : ℝ) - ((B i).card : ℝ) / 3|
  let bad_cdi : ((U_a ⊕ W_a) → Fin 6) → Prop := fun ω =>
    ∃ r : Fin 3, ∃ i : Fin k_a, ¬ IsCutDense G_a (rc1A U_a W_a ω r ∩ B i) (d_b / 4)
  let bad_nbr : ((U_a ⊕ W_a) → Fin 6) → Prop := fun ω =>
    ∃ r : Fin 3, ∃ v ∈ U_a ∪ W_a,
      ((G_a.neighborFinset v ∩ rc1A U_a W_a ω r).card : ℝ) <
        (1 / 6 : ℝ) * (m : ℝ) ^ ((9 : ℝ) / 10)
  let bad_mcd : ((U_a ⊕ W_a) → Fin 6) → Prop := fun ω =>
    ∃ r : Fin 3, ∃ s : Fin 2, ∃ S : Finset (Fin k_a),
      S.Nonempty ∧ S ≠ Finset.univ ∧
      (virtCut G_a (rc1A U_a W_a ω r) (rc1C U_a W_a ω s)
        (S.biUnion (fun i => rc1A U_a W_a ω r ∩ B i)) : ℝ) <
      (1 / 72 : ℝ) * (m : ℝ) ^ ((49 : ℝ) / 25)
  have hprob_size : (rc1P U_a W_a).prob bad_size < 1 / 4 := by
    let idx := (Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin k_a))
    calc (rc1P U_a W_a).prob bad_size
        ≤ (rc1P U_a W_a).prob (fun ω => ∃ p ∈ idx,
            ((B p.2).card : ℝ) / 12 ≤
              |((rc1A U_a W_a ω p.1 ∩ B p.2).card : ℝ) - ((B p.2).card : ℝ) / 3|) :=
          (rc1P U_a W_a).prob_mono fun ω ⟨r, i, h⟩ => ⟨(r, i), by simp [idx], h⟩
      _ ≤ ∑ p ∈ idx, (rc1P U_a W_a).prob (fun ω =>
            ((B p.2).card : ℝ) / 12 ≤
              |((rc1A U_a W_a ω p.1 ∩ B p.2).card : ℝ) - ((B p.2).card : ℝ) / 3|) :=
          (rc1P U_a W_a).prob_exists_finset_le _ _
      _ ≤ ∑ _p ∈ idx, (2 * Real.exp (-N_min / 72)) :=
          Finset.sum_le_sum fun p _ =>
            rc1_prob_size_single hp.hN_pos (hB_sub_U p.2) (hB_size p.2) p.1
      _ = 3 * (k_a : ℝ) * (2 * Real.exp (-N_min / 72)) := by
          simp [idx]
      _ < 1 / 4 := hp.hrc1_size
  have hprob_cdi : (rc1P U_a W_a).prob bad_cdi < 1 / 4 := by
    let idx := (Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin k_a))
    calc (rc1P U_a W_a).prob bad_cdi
        ≤ (rc1P U_a W_a).prob (fun ω => ∃ p ∈ idx,
            ¬ IsCutDense G_a (rc1A U_a W_a ω p.1 ∩ B p.2) (d_b / 4)) :=
          (rc1P U_a W_a).prob_mono fun ω ⟨r, i, h⟩ => ⟨(r, i), by simp [idx], h⟩
      _ ≤ ∑ p ∈ idx, (rc1P U_a W_a).prob (fun ω =>
            ¬ IsCutDense G_a (rc1A U_a W_a ω p.1 ∩ B p.2) (d_b / 4)) :=
          (rc1P U_a W_a).prob_exists_finset_le _ _
      _ ≤ ∑ _p ∈ idx, cdiFailBoundThird m d_b N_min :=
          Finset.sum_le_sum fun p _ =>
            rc1_prob_cdi_single hp.hd_pos hp.hd_le hp.hN10 hp.hNd
              (hB_sub_U p.2) hU_le_m (hB_size p.2) (hcd p.2) p.1
      _ = 3 * (k_a : ℝ) * cdiFailBoundThird m d_b N_min := by
          simp [idx]
      _ < 1 / 4 := hp.hrc1_cdi
  have hprob_nbr : (rc1P U_a W_a).prob bad_nbr < 1 / 4 := by
    have hdeg_all : ∀ v ∈ U_a ∪ W_a,
        (m : ℝ) ^ ((9 : ℝ) / 10) ≤ ((G_a.neighborFinset v ∩ U_a).card : ℝ) := by
      intro v hv
      rcases Finset.mem_union.mp hv with hvU | hvW
      · rcases Finset.mem_biUnion.mp hvU with ⟨i, _, hvi⟩
        have hsub : G_a.neighborFinset v ∩ B i ⊆ G_a.neighborFinset v ∩ U_a :=
          Finset.inter_subset_inter_left (hB_sub_U i)
        calc (m : ℝ) ^ ((9 : ℝ) / 10)
            ≤ γ_b * N_min := hp.hdeg_U
          _ ≤ γ_b * ((B i).card : ℝ) :=
              mul_le_mul_of_nonneg_left (hB_size i) (le_of_lt hp.hγ_pos)
          _ ≤ ((G_a.neighborFinset v ∩ B i).card : ℝ) := hdeg_B i v hvi
          _ ≤ ((G_a.neighborFinset v ∩ U_a).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
      · exact hdeg_W v hvW
    have hUW_card : ((U_a ∪ W_a).card : ℝ) ≤ (m : ℝ) := by
      rw [Finset.card_union_of_disjoint hUW_disj]
      exact_mod_cast hM_le
    let idx := (Finset.univ : Finset (Fin 3)) ×ˢ (U_a ∪ W_a)
    calc (rc1P U_a W_a).prob bad_nbr
        ≤ (rc1P U_a W_a).prob (fun ω => ∃ p ∈ idx,
            ((G_a.neighborFinset p.2 ∩ rc1A U_a W_a ω p.1).card : ℝ) <
              (1 / 6 : ℝ) * (m : ℝ) ^ ((9 : ℝ) / 10)) :=
          (rc1P U_a W_a).prob_mono fun ω ⟨r, v, hv, h⟩ =>
            ⟨(r, v), Finset.mem_product.mpr ⟨Finset.mem_univ r, hv⟩, h⟩
      _ ≤ ∑ p ∈ idx, (rc1P U_a W_a).prob (fun ω =>
            ((G_a.neighborFinset p.2 ∩ rc1A U_a W_a ω p.1).card : ℝ) <
              (1 / 6 : ℝ) * (m : ℝ) ^ ((9 : ℝ) / 10)) :=
          (rc1P U_a W_a).prob_exists_finset_le _ _
      _ ≤ ∑ _p ∈ idx, Real.exp (-(m : ℝ) ^ ((9 : ℝ) / 10) / 24) :=
          Finset.sum_le_sum fun p hp' =>
            rc1_prob_nbr_single p.2 (hdeg_all p.2 (Finset.mem_product.mp hp').2) p.1
      _ = 3 * ((U_a ∪ W_a).card : ℝ) * Real.exp (-(m : ℝ) ^ ((9 : ℝ) / 10) / 24) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_univ, Fintype.card_fin]
          push_cast; ring
      _ ≤ 3 * (m : ℝ) * Real.exp (-(m : ℝ) ^ ((9 : ℝ) / 10) / 24) := by
          gcongr
      _ < 1 / 4 := hp.hrc1_nbr
  have hprob_mcd : (rc1P U_a W_a).prob bad_mcd < 1 / 4 := by
    let idx := ((Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin 2))) ×ˢ
      (Finset.univ : Finset (Finset (Fin k_a)))
    have hX_biUnion_eq : ∀ (ω : (U_a ⊕ W_a) → Fin 6) (r : Fin 3) (S : Finset (Fin k_a)),
        S.biUnion (fun i => rc1A U_a W_a ω r ∩ B i) = rc1A U_a W_a ω r ∩ S.biUnion B := by
      intro ω r S; ext u
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · rintro ⟨i, hi, huA, hui⟩; exact ⟨huA, i, hi, hui⟩
      · rintro ⟨huA, i, hi, hui⟩; exact ⟨i, hi, huA, hui⟩
    have hterm_le : ∀ x ∈ idx,
        (rc1P U_a W_a).prob (fun ω => x.2.Nonempty ∧ x.2 ≠ Finset.univ ∧
          (virtCut G_a (rc1A U_a W_a ω x.1.1) (rc1C U_a W_a ω x.1.2)
            (x.2.biUnion (fun i => rc1A U_a W_a ω x.1.1 ∩ B i)) : ℝ) <
          (1 / 72 : ℝ) * (m : ℝ) ^ ((49 : ℝ) / 25)) ≤
        Real.exp (-(m : ℝ) ^ ((23 : ℝ) / 25) / 2592) := by
      intro x _
      by_cases hx : x.2.Nonempty ∧ x.2 ≠ Finset.univ
      · have hUS_sub : x.2.biUnion B ⊆ U_a :=
          Finset.biUnion_subset_biUnion_of_subset_left B (Finset.subset_univ x.2)
        refine le_trans ((rc1P U_a W_a).prob_mono fun ω hω => ?_)
          (rc1_prob_mcd_single hm_pos G_a U_a W_a (x.2.biUnion B) hUS_sub hU_pos hM_le
            (hvcut_block x.2 hx.1 hx.2) x.1.1 x.1.2)
        rw [← hX_biUnion_eq ω x.1.1 x.2]
        exact hω.2.2
      · calc (rc1P U_a W_a).prob _
            ≤ (rc1P U_a W_a).prob (fun _ => False) :=
              (rc1P U_a W_a).prob_mono fun _ hω => hx ⟨hω.1, hω.2.1⟩
          _ = 0 := (rc1P U_a W_a).prob_false
          _ ≤ Real.exp _ := le_of_lt (Real.exp_pos _)
    calc (rc1P U_a W_a).prob bad_mcd
        ≤ (rc1P U_a W_a).prob (fun ω => ∃ x ∈ idx, x.2.Nonempty ∧ x.2 ≠ Finset.univ ∧
            (virtCut G_a (rc1A U_a W_a ω x.1.1) (rc1C U_a W_a ω x.1.2)
              (x.2.biUnion (fun i => rc1A U_a W_a ω x.1.1 ∩ B i)) : ℝ) <
            (1 / 72 : ℝ) * (m : ℝ) ^ ((49 : ℝ) / 25)) :=
          (rc1P U_a W_a).prob_mono fun ω ⟨r, s, S, h1, h2, h3⟩ =>
            ⟨((r, s), S), by simp [idx], h1, h2, h3⟩
      _ ≤ ∑ x ∈ idx, (rc1P U_a W_a).prob (fun ω => x.2.Nonempty ∧ x.2 ≠ Finset.univ ∧
            (virtCut G_a (rc1A U_a W_a ω x.1.1) (rc1C U_a W_a ω x.1.2)
              (x.2.biUnion (fun i => rc1A U_a W_a ω x.1.1 ∩ B i)) : ℝ) <
            (1 / 72 : ℝ) * (m : ℝ) ^ ((49 : ℝ) / 25)) :=
          (rc1P U_a W_a).prob_exists_finset_le _ _
      _ ≤ ∑ _x ∈ idx, Real.exp (-(m : ℝ) ^ ((23 : ℝ) / 25) / 2592) :=
          Finset.sum_le_sum hterm_le
      _ = 6 * (2 : ℝ) ^ k_a * Real.exp (-(m : ℝ) ^ ((23 : ℝ) / 25) / 2592) := by
          simp only [idx, Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
            Fintype.card_finset, nsmul_eq_mul]
          push_cast
          ring
      _ < 1 / 4 := hp.hrc1_mcd
  -- Combine all 4 bad events (< 1) and extract a good sample `ω`.
  have hprob_total :
      (rc1P U_a W_a).prob (fun ω => bad_size ω ∨ bad_cdi ω ∨ bad_nbr ω ∨ bad_mcd ω) < 1 := by
    have h1 := (rc1P U_a W_a).prob_or_le bad_size (fun ω => bad_cdi ω ∨ bad_nbr ω ∨ bad_mcd ω)
    have h2 := (rc1P U_a W_a).prob_or_le bad_cdi (fun ω => bad_nbr ω ∨ bad_mcd ω)
    have h3 := (rc1P U_a W_a).prob_or_le bad_nbr bad_mcd
    linarith
  obtain ⟨ω, hω⟩ := (rc1P U_a W_a).exists_not_of_prob_lt_one hprob_total
  push Not at hω
  rcases hω with ⟨hgood_size, hgood_cdi, hgood_nbr, hgood_mcd⟩
  refine ⟨rc1A U_a W_a ω, rc1C U_a W_a ω, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r₁ r₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have h1 := Finset.mem_filter.mp hv₁
    have h2 := Finset.mem_filter.mp hv₂
    rw [dif_pos h1.1] at h1
    rw [dif_pos h2.1] at h2
    exact hne (Fin.ext (h1.2.symm.trans h2.2))
  · ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, rc1A, Finset.mem_filter]
    constructor
    · rintro ⟨_, hvU, _⟩; exact hvU
    · intro hvU
      refine ⟨⟨(ω (Sum.inl ⟨v, hvU⟩)).1 % 3, Nat.mod_lt _ (by omega)⟩, hvU, ?_⟩
      simp [hvU]
  · rw [Finset.disjoint_left]
    intro w hw₀ hw₁
    have h0 := Finset.mem_filter.mp hw₀
    have h1 := Finset.mem_filter.mp hw₁
    rw [dif_pos h0.1] at h0
    rw [dif_pos h1.1] at h1
    have : (0 : ℕ) = 1 := h0.2.symm.trans h1.2
    omega
  · ext w
    simp only [Finset.mem_union, rc1C, Finset.mem_filter]
    constructor
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    · intro hw
      have hlt : (ω (Sum.inr ⟨w, hw⟩)).1 % 2 < 2 := Nat.mod_lt _ (by omega)
      have hcases : (ω (Sum.inr ⟨w, hw⟩)).1 % 2 = 0 ∨ (ω (Sum.inr ⟨w, hw⟩)).1 % 2 = 1 := by omega
      rcases hcases with h0 | h1
      · exact Or.inl ⟨hw, by simp [hw, h0]⟩
      · exact Or.inr ⟨hw, by simp [hw, h1]⟩
  · intro r
    let i₀ : Fin k_a := ⟨0, hp.hka_pos⟩
    have hgs : |((rc1A U_a W_a ω r ∩ B i₀).card : ℝ) - ((B i₀).card : ℝ) / 3| <
        ((B i₀).card : ℝ) / 12 := by
      by_contra h; push Not at h; exact hgood_size ⟨r, i₀, h⟩
    have hge_block : N_min / 4 ≤ ((rc1A U_a W_a ω r ∩ B i₀).card : ℝ) := by
      linarith [(abs_lt.mp hgs).1, hB_size i₀]
    calc N_min / 4 ≤ ((rc1A U_a W_a ω r ∩ B i₀).card : ℝ) := hge_block
      _ ≤ ((rc1A U_a W_a ω r).card : ℝ) := by
          exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  · intro r v hv
    by_contra hlt; push Not at hlt; exact hgood_nbr ⟨r, v, hv, hlt⟩
  · intro r s X hX
    refine stepA_virtCut_of_good hp hB_disj hM_le (rc1A_subset U_a W_a ω r)
      (rc1C_subset U_a W_a ω s) ?_ ?_ ?_ hX
    · intro i
      have hgs : |((rc1A U_a W_a ω r ∩ B i).card : ℝ) - ((B i).card : ℝ) / 3| <
          ((B i).card : ℝ) / 12 := by
        by_contra h; push Not at h; exact hgood_size ⟨r, i, h⟩
      linarith [(abs_lt.mp hgs).1, hB_size i]
    · intro i
      by_contra hnot; exact hgood_cdi ⟨r, i, hnot⟩
    · intro S hSne hSnu
      by_contra hlt; push Not at hlt; exact hgood_mcd ⟨r, s, S, hSne, hSnu, hlt⟩

end RandomChoice1

section RandomChoice2

open Classical in
/-- Edge-splitting probability space for Random Choice 2: each edge of `G_a` independently
receives color `j.castSucc` (`j : Fin 6`, i.e., reservoir `R_star j`) with probability `q`,
or color `Fin.last 6` (i.e., `G_minus`) with probability `1 - 6 * q`. -/
private noncomputable def rc2P {V : Type*} [Fintype V]
    (G_a : SimpleGraph V) (q : ℝ) (hq0 : 0 ≤ q) (hq6 : 6 * q ≤ 1) :
    ProdProb G_a.edgeFinset (Fin 7) where
  pmf _ c := if c = Fin.last 6 then 1 - 6 * q else q
  nonneg _ c := by split_ifs <;> linarith
  sum_one _ := by
    rw [Fin.sum_univ_castSucc]
    have hfirst : ∑ j : Fin 6, (if j.castSucc = Fin.last 6 then 1 - 6 * q else q) = 6 * q := by
      have hne : ∀ j : Fin 6, (if j.castSucc = Fin.last 6 then 1 - 6 * q else q) = q := by
        intro j
        rw [if_neg (Fin.castSucc_ne_last j)]
      simp_rw [hne, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [hfirst, if_pos rfl]
    ring

open Classical in
/-- Reservoir subgraph `R_star j` (`j : Fin 6`) from an edge coloring `ω : G_a.edgeFinset → Fin 7`. -/
private def rc2RStar {V : Type*} [Fintype V] (G_a : SimpleGraph V)
    (ω : G_a.edgeFinset → Fin 7) (j : Fin 6) : SimpleGraph V where
  Adj u v := ∃ h : s(u, v) ∈ G_a.edgeFinset, ω ⟨s(u, v), h⟩ = j.castSucc
  symm := ⟨fun _ _ ⟨h, hω⟩ => by
    refine ⟨by rwa [Sym2.eq_swap], ?_⟩
    convert hω using 2
    exact Subtype.ext Sym2.eq_swap⟩
  loopless := ⟨fun v ⟨h, _⟩ => by
    rw [SimpleGraph.mem_edgeFinset] at h
    exact G_a.loopless.irrefl v h⟩

open Classical in
/-- Remaining subgraph `G_minus` from an edge coloring `ω : G_a.edgeFinset → Fin 7`. -/
private def rc2GMinus {V : Type*} [Fintype V] (G_a : SimpleGraph V)
    (ω : G_a.edgeFinset → Fin 7) : SimpleGraph V where
  Adj u v := ∃ h : s(u, v) ∈ G_a.edgeFinset, ω ⟨s(u, v), h⟩ = Fin.last 6
  symm := ⟨fun _ _ ⟨h, hω⟩ => by
    refine ⟨by rwa [Sym2.eq_swap], ?_⟩
    convert hω using 2
    exact Subtype.ext Sym2.eq_swap⟩
  loopless := ⟨fun v ⟨h, _⟩ => by
    rw [SimpleGraph.mem_edgeFinset] at h
    exact G_a.loopless.irrefl v h⟩

open Classical in
private lemma rc2RStar_le {V : Type*} [Fintype V] (G_a : SimpleGraph V)
    (ω : G_a.edgeFinset → Fin 7) (j : Fin 6) : rc2RStar G_a ω j ≤ G_a :=
  fun _ _ ⟨h, _⟩ => (SimpleGraph.mem_edgeFinset).mp h

open Classical in
private lemma rc2GMinus_le {V : Type*} [Fintype V] (G_a : SimpleGraph V)
    (ω : G_a.edgeFinset → Fin 7) : rc2GMinus G_a ω ≤ G_a :=
  fun _ _ ⟨h, _⟩ => (SimpleGraph.mem_edgeFinset).mp h

open Classical in
private lemma rc2_iSup_adj_iff {V : Type*} [Fintype V] (G_a : SimpleGraph V)
    (ω : G_a.edgeFinset → Fin 7) (u v : V) :
    (⨆ j : Fin 6, rc2RStar G_a ω j).Adj u v ↔
      ∃ h : s(u, v) ∈ G_a.edgeFinset, ω ⟨s(u, v), h⟩ ≠ Fin.last 6 := by
  let U : SimpleGraph V := {
    Adj := fun a b => ∃ h : s(a, b) ∈ G_a.edgeFinset, ω ⟨s(a, b), h⟩ ≠ Fin.last 6
    symm := ⟨fun _ _ ⟨h, hω⟩ => by
      refine ⟨by rwa [Sym2.eq_swap], ?_⟩
      convert hω using 2
      exact Subtype.ext Sym2.eq_swap⟩
    loopless := ⟨fun a ⟨h, _⟩ => G_a.loopless.irrefl a ((SimpleGraph.mem_edgeFinset).mp h)⟩
  }
  constructor
  · intro hadj
    have hle : (⨆ j : Fin 6, rc2RStar G_a ω j) ≤ U := by
      refine iSup_le fun j a b ⟨h, hω⟩ => ⟨h, ?_⟩
      rw [hω]
      exact Fin.castSucc_ne_last j
    exact hle hadj
  · rintro ⟨h, hne⟩
    have hlt : (ω ⟨s(u, v), h⟩).1 < 6 := by
      have hle : (ω ⟨s(u, v), h⟩).1 ≤ 6 := Nat.le_of_lt_succ (ω ⟨s(u, v), h⟩).2
      have hne' : (ω ⟨s(u, v), h⟩).1 ≠ 6 := fun he => hne (Fin.ext he)
      omega
    let j : Fin 6 := ⟨(ω ⟨s(u, v), h⟩).1, hlt⟩
    have hj : ω ⟨s(u, v), h⟩ = j.castSucc := Fin.ext rfl
    exact (le_iSup (fun j : Fin 6 => rc2RStar G_a ω j) j) ⟨h, hj⟩

open Classical in
private lemma rc2_disjoint_RStar {V : Type*} [Fintype V] (G_a : SimpleGraph V)
    (ω : G_a.edgeFinset → Fin 7) :
    Pairwise (fun j₁ j₂ => Disjoint (rc2RStar G_a ω j₁) (rc2RStar G_a ω j₂)) := by
  intro j₁ j₂ hne
  rw [disjoint_iff]
  ext u v
  simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
  rintro ⟨h₁, hω₁⟩ ⟨h₂, hω₂⟩
  have heq : j₁.castSucc = j₂.castSucc := hω₁.symm.trans hω₂
  exact hne (Fin.castSucc_inj.mp heq)

open Classical in
private lemma rc2_disjoint_GMinus_RStar {V : Type*} [Fintype V] (G_a : SimpleGraph V)
    (ω : G_a.edgeFinset → Fin 7) (j : Fin 6) :
    Disjoint (rc2GMinus G_a ω) (rc2RStar G_a ω j) := by
  rw [disjoint_iff]
  ext u v
  simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
  rintro ⟨h₁, hω₁⟩ ⟨h₂, hω₂⟩
  exact Fin.castSucc_ne_last j (hω₂.symm.trans hω₁)

open Classical in
private lemma rc2_eq_sup_iSup {V : Type*} [Fintype V] (G_a : SimpleGraph V)
    (ω : G_a.edgeFinset → Fin 7) :
    G_a = rc2GMinus G_a ω ⊔ ⨆ j : Fin 6, rc2RStar G_a ω j := by
  ext u v
  simp only [SimpleGraph.sup_adj, rc2_iSup_adj_iff]
  constructor
  · intro huv
    have hmem : s(u, v) ∈ G_a.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
    by_cases hlast : ω ⟨s(u, v), hmem⟩ = Fin.last 6
    · exact Or.inl ⟨hmem, hlast⟩
    · exact Or.inr ⟨hmem, hlast⟩
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact SimpleGraph.mem_edgeFinset.mp h

open Classical in
private lemma rc2_sum_pmf_ind {V : Type*} [Fintype V]
    (G_a : SimpleGraph V) (q : ℝ) (hq0 : 0 ≤ q) (hq6 : 6 * q ≤ 1)
    (e : G_a.edgeFinset) (j : Fin 6) :
    ∑ c : Fin 7, (rc2P G_a q hq0 hq6).pmf e c *
      (if c = j.castSucc then (1 : ℝ) else 0) = q := by
  rw [Finset.sum_eq_single j.castSucc]
  · dsimp only [rc2P]
    rw [if_neg (Fin.castSucc_ne_last j), if_pos rfl, mul_one]
  · intro c _ hc; simp [hc]
  · intro h; exact (h (Finset.mem_univ _)).elim

open Classical in
private lemma rc2_sum_pmf_exp {V : Type*} [Fintype V]
    (G_a : SimpleGraph V) (q : ℝ) (hq0 : 0 ≤ q) (hq6 : 6 * q ≤ 1)
    (e : G_a.edgeFinset) (j : Fin 6) :
    ∑ c : Fin 7, (rc2P G_a q hq0 hq6).pmf e c *
      Real.exp (if c = j.castSucc then (1 : ℝ) else 0) ≤ Real.exp (2 * q) := by
  have hlin : ∀ c : Fin 7,
      Real.exp (if c = j.castSucc then (1 : ℝ) else 0) =
      1 + (Real.exp 1 - 1) * (if c = j.castSucc then (1 : ℝ) else 0) := by
    intro c
    by_cases h : c = j.castSucc <;> simp [h]
  have hsum :
      ∑ c : Fin 7, (rc2P G_a q hq0 hq6).pmf e c *
        Real.exp (if c = j.castSucc then (1 : ℝ) else 0) =
      1 + (Real.exp 1 - 1) * q := by
    simp_rw [hlin, mul_add, mul_one, Finset.sum_add_distrib, (rc2P G_a q hq0 hq6).sum_one]
    congr 1
    have hmul : ∀ c : Fin 7,
        (rc2P G_a q hq0 hq6).pmf e c *
          ((Real.exp 1 - 1) * (if c = j.castSucc then (1 : ℝ) else 0)) =
        (Real.exp 1 - 1) * ((rc2P G_a q hq0 hq6).pmf e c *
          (if c = j.castSucc then (1 : ℝ) else 0)) := fun _ => by ring
    simp_rw [hmul, ← Finset.mul_sum, rc2_sum_pmf_ind]
  rw [hsum]
  have he1 : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
  calc 1 + (Real.exp 1 - 1) * q
      ≤ 1 + 2 * q := by nlinarith
    _ ≤ Real.exp (2 * q) := by linarith [Real.add_one_le_exp (2 * q)]

open Classical in
/-- Helper for Event 1 with opaque vertex type `W` (preventing `DecidableEq`/`Fintype` instance
mismatches on `H.edgeFinset` between `edgeSampleGraph` and `G_a.induce`). -/
private lemma rc2_prob_sparse_of_emb {V W : Type*} [Fintype V] [Fintype W]
    {m k_a : ℕ} {d_b γ_b N_min : ℝ}
    {G_a : SimpleGraph V} {H : SimpleGraph W}
    (emb : W ↪ V)
    (hp : ClusterParamsOk m k_a d_b γ_b N_min)
    (hW_le : Fintype.card W ≤ m)
    (hW_ge : N_min ≤ (Fintype.card W : ℝ))
    (hadj : ∀ x y : W, H.Adj x y ↔ G_a.Adj (emb x) (emb y))
    (hG_range : ∀ u v : V, G_a.Adj u v → (∃ x : W, emb x = u) ∧ (∃ y : W, emb y = v))
    (hq0 : 0 ≤ clusterQ m) (hq6 : 6 * clusterQ m ≤ 1) :
    (rc2P G_a (clusterQ m) hq0 hq6).prob (fun ω =>
      ∃ X : Finset V, (∀ v ∈ X, ∃ x : W, emb x = v) ∧ X.Nonempty ∧
        50 * (X.card : ℝ) ^ (2 - (1 : ℝ) / 25) <
          ((inducedSubgraph (⨆ j : Fin 6, rc2RStar G_a ω j) (X : Set V)).edgeFinset.card : ℝ)) <
      1 / 4 := by
  have hM_pos_nat : 0 < Fintype.card W := by
    have : (0 : ℝ) < (Fintype.card W : ℝ) := lt_of_lt_of_le hp.hN_pos hW_ge
    exact_mod_cast this
  have hM_pos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr hM_pos_nat
  have hM_le_m : (Fintype.card W : ℝ) ≤ (m : ℝ) := by exact_mod_cast hW_le
  have hq6_le_M : 6 * clusterQ m ≤ (Fintype.card W : ℝ) ^ (-(1 : ℝ) / 25) := by
    refine le_trans hp.hq6 ?_
    exact Real.rpow_le_rpow_of_nonpos hM_pos hM_le_m (by norm_num)
  -- Bijection `eEdge : H.edgeFinset ≃ G_a.edgeFinset`.
  have hmap_mem : ∀ e : H.edgeFinset, Sym2.map emb e.1 ∈ G_a.edgeFinset := by
    intro ⟨e, he⟩
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet] at he ⊢
      exact (hadj x y).mp he
  have hbij : Function.Bijective (fun e : H.edgeFinset =>
      (⟨Sym2.map emb e.1, hmap_mem e⟩ : G_a.edgeFinset)) := by
    constructor
    · intro e₁ e₂ heq
      have hval : Sym2.map emb e₁.1 = Sym2.map emb e₂.1 := congrArg Subtype.val heq
      exact Subtype.ext (Sym2.map.injective emb.injective hval)
    · intro ⟨e, he⟩
      have he' : e ∈ G_a.edgeSet := SimpleGraph.mem_edgeFinset.mp he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G_a.Adj u v := he'
        rcases (hG_range u v huv).1 with ⟨x, rfl⟩
        rcases (hG_range (emb x) v huv).2 with ⟨y, rfl⟩
        have hmemH : s(x, y) ∈ H.edgeFinset := by
          rw [SimpleGraph.mem_edgeFinset]
          exact (hadj x y).mpr huv
        refine ⟨⟨s(x, y), hmemH⟩, ?_⟩
        apply Subtype.ext
        simp [Sym2.map_mk]
  let eEdge : H.edgeFinset ≃ G_a.edgeFinset := Equiv.ofBijective _ hbij
  let fBool : Fin 7 → Bool := fun c => decide (c ≠ Fin.last 6)
  let P_bern := bernProb H.edgeFinset (fun _ => 6 * clusterQ m)
    (fun _ => by linarith) (fun _ => hq6)
  -- Relate induced edge counts in `⨆ j, rc2RStar G_a ω j` to `edgeSampleGraph H ω_H`.
  have hbad_imp : ∀ ω : G_a.edgeFinset → Fin 7,
      (∃ X : Finset V, (∀ v ∈ X, ∃ x : W, emb x = v) ∧ X.Nonempty ∧
        50 * (X.card : ℝ) ^ (2 - (1 : ℝ) / 25) <
          ((inducedSubgraph (⨆ j : Fin 6, rc2RStar G_a ω j) (X : Set V)).edgeFinset.card : ℝ)) →
      ¬ IsEpsGammaSparse (edgeSampleGraph H (fun eH => fBool (ω (eEdge eH)))) (1 / 25) 50 := by
    intro ω ⟨X, hXrange, hXne, hXgt⟩ hsparse
    let X' : Finset W := Finset.univ.filter (fun x : W => emb x ∈ X)
    have hX'_card : X'.card = X.card := by
      refine Finset.card_bij (fun x _ => emb x) ?_ ?_ ?_
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · intro x₁ _ x₂ _ h; exact emb.injective h
      · intro v hv
        rcases hXrange v hv with ⟨x, rfl⟩
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    have hX'_ne : X'.Nonempty := by
      rcases hXne with ⟨v, hv⟩
      rcases hXrange v hv with ⟨x, rfl⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    have hedge_card :
        (inducedSubgraph (⨆ j : Fin 6, rc2RStar G_a ω j) (X : Set V)).edgeFinset.card =
        (inducedSubgraph (edgeSampleGraph H (fun eH => fBool (ω (eEdge eH))))
          (X' : Set W)).edgeFinset.card := by
      symm
      refine Finset.card_bij (fun e _ => Sym2.map emb e) ?_ ?_ ?_
      · intro e he
        rw [SimpleGraph.mem_edgeFinset] at he ⊢
        induction e using Sym2.ind with
        | _ x y =>
          simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet, inducedSubgraph, edgeSampleGraph,
            Finset.mem_coe, X', Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          rcases he with ⟨hx, hy, heH, hω⟩
          have hval : (eEdge ⟨s(x, y), heH⟩).1 = s(emb x, emb y) := by
            simp [eEdge, Sym2.map_mk]
          have hmemG : s(emb x, emb y) ∈ G_a.edgeFinset := by
            rw [← hval]; exact (eEdge ⟨s(x, y), heH⟩).2
          refine ⟨hx, hy, (rc2_iSup_adj_iff G_a ω (emb x) (emb y)).mpr ⟨hmemG, ?_⟩⟩
          have hsub : (⟨s(emb x, emb y), hmemG⟩ : G_a.edgeFinset) = eEdge ⟨s(x, y), heH⟩ :=
            Subtype.ext hval.symm
          rw [hsub]
          simpa [fBool] using hω
      · intro e₁ _ e₂ _ heq
        exact Sym2.map.injective emb.injective heq
      · intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ u v =>
          simp only [SimpleGraph.mem_edgeSet, inducedSubgraph, Finset.mem_coe] at he
          rcases he with ⟨huX, hvX, hadj_sup⟩
          rcases (rc2_iSup_adj_iff G_a ω u v).mp hadj_sup with ⟨hmemG, hne⟩
          rcases hXrange u huX with ⟨x, rfl⟩
          rcases hXrange v hvX with ⟨y, rfl⟩
          have huvG : G_a.Adj (emb x) (emb y) := (SimpleGraph.mem_edgeFinset (G := G_a)).mp hmemG
          have hmemH : s(x, y) ∈ H.edgeFinset :=
            (SimpleGraph.mem_edgeFinset (G := H)).mpr ((hadj x y).mpr huvG)
          refine ⟨s(x, y), ?_, by simp [Sym2.map_mk]⟩
          rw [SimpleGraph.mem_edgeFinset]
          simp only [SimpleGraph.mem_edgeSet, inducedSubgraph, edgeSampleGraph, Finset.mem_coe,
            X', Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨huX, hvX, hmemH, ?_⟩
          have hsub : eEdge ⟨s(x, y), hmemH⟩ = ⟨s(emb x, emb y), hmemG⟩ := by
            apply Subtype.ext; simp [eEdge, Sym2.map_mk]
          rw [hsub]
          simpa [fBool] using hne
    have hsp := hsparse X' hX'_ne
    rw [hX'_card, ← hedge_card] at hsp
    linarith
  -- Transfer probability via `prob_map`, `prob_reindex`, and `prob_congr_pmf`.
  have hprob_eq :
      (rc2P G_a (clusterQ m) hq0 hq6).prob
        (fun ω => ¬ IsEpsGammaSparse (edgeSampleGraph H (fun eH => fBool (ω (eEdge eH))))
          (1 / 25) 50) =
      P_bern.prob (fun ωH => ¬ IsEpsGammaSparse (edgeSampleGraph H ωH) (1 / 25) 50) := by
    rw [(rc2P G_a (clusterQ m) hq0 hq6).prob_map fBool
      (fun ω' => ¬ IsEpsGammaSparse (edgeSampleGraph H (fun eH => ω' (eEdge eH))) (1 / 25) 50)]
    rw [((rc2P G_a (clusterQ m) hq0 hq6).map fBool).prob_reindex eEdge
      (fun ωH => ¬ IsEpsGammaSparse (edgeSampleGraph H ωH) (1 / 25) 50)]
    refine ProdProb.prob_congr_pmf ?_ _
    intro eH b
    simp only [ProdProb.reindex, ProdProb.map, rc2P, P_bern, bernProb, fBool]
    cases b
    · rw [Finset.sum_eq_single (Fin.last 6)]
      · simp
      · intro c hc hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not,
          not_not] at hc
        exact (hne hc).elim
      · intro h; simp at h
    · have hfilt : Finset.univ.filter (fun c : Fin 7 => decide (c ≠ Fin.last 6) = true) =
          Finset.univ.erase (Fin.last 6) := by
        ext c; simp [Finset.mem_erase]
      rw [hfilt]
      have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin 7))
        (fun c : Fin 7 => if c = Fin.last 6 then 1 - 6 * clusterQ m else clusterQ m)
        (Finset.mem_univ (Fin.last 6))
      have htot := (rc2P G_a (clusterQ m) hq0 hq6).sum_one (eEdge eH)
      dsimp only [rc2P] at htot
      rw [if_pos rfl] at hadd
      rw [if_pos rfl]
      linarith
  have hgnq := prob_gnq_sparse H hM_pos_nat (q := 6 * clusterQ m) (by linarith) hq6 hq6_le_M
  -- Bound the RHS of `prob_gnq_sparse` using `N_min ≤ |W| ≤ m`.
  have hrhs_le :
      (Fintype.card W : ℝ) *
        ((Fintype.card W : ℝ) ^ (-(3 : ℝ) / 2) + Real.exp (-Real.sqrt (Fintype.card W : ℝ))) ≤
      N_min ^ (-(1 : ℝ) / 2) + (m : ℝ) * Real.exp (-Real.sqrt N_min) := by
    rw [mul_add]
    have h1 : (Fintype.card W : ℝ) * (Fintype.card W : ℝ) ^ (-(3 : ℝ) / 2) ≤
        N_min ^ (-(1 : ℝ) / 2) := by
      have hpow : (Fintype.card W : ℝ) * (Fintype.card W : ℝ) ^ (-(3 : ℝ) / 2) =
          (Fintype.card W : ℝ) ^ (-(1 : ℝ) / 2) := by
        calc (Fintype.card W : ℝ) * (Fintype.card W : ℝ) ^ (-(3 : ℝ) / 2)
            = (Fintype.card W : ℝ) ^ (1 : ℝ) * (Fintype.card W : ℝ) ^ (-(3 : ℝ) / 2) := by
              rw [Real.rpow_one]
          _ = (Fintype.card W : ℝ) ^ ((1 : ℝ) + -(3 : ℝ) / 2) :=
              (Real.rpow_add hM_pos _ _).symm
          _ = (Fintype.card W : ℝ) ^ (-(1 : ℝ) / 2) := by norm_num
      rw [hpow]
      exact Real.rpow_le_rpow_of_nonpos hp.hN_pos hW_ge (by norm_num)
    have h2 : (Fintype.card W : ℝ) * Real.exp (-Real.sqrt (Fintype.card W : ℝ)) ≤
        (m : ℝ) * Real.exp (-Real.sqrt N_min) := by
      have hexp : Real.exp (-Real.sqrt (Fintype.card W : ℝ)) ≤ Real.exp (-Real.sqrt N_min) := by
        apply Real.exp_le_exp.mpr
        linarith [Real.sqrt_le_sqrt hW_ge]
      calc (Fintype.card W : ℝ) * Real.exp (-Real.sqrt (Fintype.card W : ℝ))
          ≤ (m : ℝ) * Real.exp (-Real.sqrt (Fintype.card W : ℝ)) :=
            mul_le_mul_of_nonneg_right hM_le_m (le_of_lt (Real.exp_pos _))
        _ ≤ (m : ℝ) * Real.exp (-Real.sqrt N_min) :=
            mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg m)
    linarith
  calc (rc2P G_a (clusterQ m) hq0 hq6).prob _
      ≤ (rc2P G_a (clusterQ m) hq0 hq6).prob
          (fun ω => ¬ IsEpsGammaSparse
            (edgeSampleGraph H (fun eH => fBool (ω (eEdge eH)))) (1 / 25) 50) :=
        (rc2P G_a (clusterQ m) hq0 hq6).prob_mono hbad_imp
    _ = P_bern.prob (fun ωH => ¬ IsEpsGammaSparse (edgeSampleGraph H ωH) (1 / 25) 50) := hprob_eq
    _ ≤ (Fintype.card W : ℝ) *
          ((Fintype.card W : ℝ) ^ (-(3 : ℝ) / 2) + Real.exp (-Real.sqrt (Fintype.card W : ℝ))) :=
        hgnq
    _ ≤ N_min ^ (-(1 : ℝ) / 2) + (m : ℝ) * Real.exp (-Real.sqrt N_min) := hrhs_le
    _ < 1 / 4 := hp.hrc2_sparse

open Classical in
/-- Event 1 of Random Choice 2: the union of all 6 reservoirs is `(1/25, 50)`-sparse on `S`
except with probability `< 1/4`. -/
private lemma rc2_prob_sparse_lt {V : Type*} [Fintype V]
    {m k_a : ℕ} {d_b γ_b N_min : ℝ}
    {G_a : SimpleGraph V} {S : Finset V}
    (hp : ClusterParamsOk m k_a d_b γ_b N_min)
    (hS_le : S.card ≤ m)
    (hS_ge : N_min ≤ (S.card : ℝ))
    (hG_supp : ∀ u v, G_a.Adj u v → u ∈ S ∧ v ∈ S)
    (hq0 : 0 ≤ clusterQ m) (hq6 : 6 * clusterQ m ≤ 1) :
    (rc2P G_a (clusterQ m) hq0 hq6).prob (fun ω =>
      ∃ X : Finset V, X ⊆ S ∧ X.Nonempty ∧
        50 * (X.card : ℝ) ^ (2 - (1 : ℝ) / 25) <
          ((inducedSubgraph (⨆ j : Fin 6, rc2RStar G_a ω j) (X : Set V)).edgeFinset.card : ℝ)) <
      1 / 4 := by
  let emb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hlt := rc2_prob_sparse_of_emb (H := G_a.induce (S : Set V)) emb hp
    (by simpa [Fintype.card_coe] using hS_le)
    (by simpa [Fintype.card_coe] using hS_ge)
    (fun _ _ => Iff.rfl)
    (fun u v huv => ⟨⟨⟨u, (hG_supp u v huv).1⟩, rfl⟩, ⟨⟨v, (hG_supp u v huv).2⟩, rfl⟩⟩)
    hq0 hq6
  refine lt_of_le_of_lt ((rc2P G_a (clusterQ m) hq0 hq6).prob_mono fun ω hω => ?_) hlt
  rcases hω with ⟨X, hXS, hXne, hXgt⟩
  exact ⟨X, fun v hv => ⟨⟨v, hXS hv⟩, rfl⟩, hXne, hXgt⟩

open Classical in
/-- Event 2 of Random Choice 2 (single `(j, v)`): degree upper tail via MGF at `λ = 1`. -/
private lemma rc2_prob_deg_single {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm_pos : (0 : ℝ) < (m : ℝ))
    {G_a : SimpleGraph V} {U_a W_a : Finset V}
    (hUW_disj : Disjoint U_a W_a)
    (hM_le : U_a.card + W_a.card ≤ m)
    (hG_supp : ∀ u v, G_a.Adj u v →
      (u ∈ U_a ∧ v ∈ U_a) ∨ (u ∈ U_a ∧ v ∈ W_a) ∨ (u ∈ W_a ∧ v ∈ U_a))
    (hq0 : 0 ≤ clusterQ m) (hq6 : 6 * clusterQ m ≤ 1)
    (j : Fin 6) (v : V) :
    (rc2P G_a (clusterQ m) hq0 hq6).prob (fun ω =>
      clusterDeltaR m < ((rc2RStar G_a ω j).degree v : ℝ)) ≤
      Real.exp (-4 * (m : ℝ) ^ ((19 : ℝ) / 20)) := by
  set N_v : Finset V := G_a.neighborFinset v
  have hNv_le : (N_v.card : ℝ) ≤ (m : ℝ) := by
    have hsub : N_v ⊆ U_a ∪ W_a := by
      intro u hu
      have huv : G_a.Adj v u := (SimpleGraph.mem_neighborFinset G_a v u).mp hu
      rcases hG_supp v u huv with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [h2]
    have hcard : N_v.card ≤ m :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_of_disjoint hUW_disj).le.trans hM_le)
    exact_mod_cast hcard
  let emb : N_v ↪ G_a.edgeFinset :=
    ⟨fun u => ⟨s(v, u.1), SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G_a v u.1).mp u.2)⟩,
      fun u₁ u₂ heq => by
        have hs : s(v, u₁.1) = s(v, u₂.1) := congrArg Subtype.val heq
        rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Subtype.ext h2
        · have huv : G_a.Adj v u₁.1 := (SimpleGraph.mem_neighborFinset G_a v u₁.1).mp u₁.2
          exact (G_a.ne_of_adj huv h2.symm).elim⟩
  let X : N_v → Fin 7 → ℝ := fun _ c => if c = j.castSucc then (1 : ℝ) else 0
  have hdeg_eq : ∀ ω : G_a.edgeFinset → Fin 7,
      ((rc2RStar G_a ω j).degree v : ℝ) = ∑ u : N_v, X u (ω (emb u)) := by
    intro ω
    have hset : (rc2RStar G_a ω j).neighborFinset v =
        N_v.filter (fun u => ∃ h : s(v, u) ∈ G_a.edgeFinset, ω ⟨s(v, u), h⟩ = j.castSucc) := by
      ext u
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      simp only [N_v, SimpleGraph.mem_neighborFinset, rc2RStar]
      exact ⟨fun ⟨h, hω⟩ => ⟨SimpleGraph.mem_edgeFinset.mp h, h, hω⟩, fun ⟨_, h, hω⟩ => ⟨h, hω⟩⟩
    rw [SimpleGraph.degree, hset, Finset.card_filter, ← Finset.sum_coe_sort N_v]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    have hmem : s(v, u.1) ∈ G_a.edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G_a v u.1).mp u.2)
    dsimp only [X]
    by_cases h : ω ⟨s(v, u.1), hmem⟩ = j.castSucc
    · rw [if_pos ⟨hmem, h⟩, if_pos (show ω (emb u) = j.castSucc from h)]
    · rw [if_neg (fun ⟨_, h'⟩ => h h'), if_neg (show ω (emb u) ≠ j.castSucc from h)]
  let Q := (rc2P G_a (clusterQ m) hq0 hq6).comap emb
  have hmgf := Q.chernoff_mgf_upper (fun ω' => ∑ u : N_v, X u (ω' u)) (clusterDeltaR m)
    (lam := (1 : ℝ)) (by norm_num)
  have hexp_le : Q.expect (fun ω' => Real.exp ((1 : ℝ) * ∑ u : N_v, X u (ω' u))) ≤
      Real.exp (2 * clusterQ m * (m : ℝ)) := by
    have hprod_eq : (fun ω' : N_v → Fin 7 => Real.exp ((1 : ℝ) * ∑ u : N_v, X u (ω' u))) =
        (fun ω' => ∏ u : N_v, Real.exp (X u (ω' u))) := by
      funext ω'
      rw [one_mul, Real.exp_sum]
    rw [hprod_eq, Q.expect_prod (fun u c => Real.exp (X u c))]
    calc ∏ u : N_v, ∑ c : Fin 7, Q.pmf u c * Real.exp (X u c)
        ≤ ∏ _u : N_v, Real.exp (2 * clusterQ m) := by
          refine Finset.prod_le_prod (fun u _ => Finset.sum_nonneg fun c _ =>
            mul_nonneg (Q.nonneg u c) (le_of_lt (Real.exp_pos _))) ?_
          intro u _
          exact rc2_sum_pmf_exp G_a (clusterQ m) hq0 hq6 (emb u) j
      _ = Real.exp ((N_v.card : ℝ) * (2 * clusterQ m)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← Real.exp_nat_mul]
      _ ≤ Real.exp (2 * clusterQ m * (m : ℝ)) := by
          apply Real.exp_le_exp.mpr
          nlinarith
  have hqm : clusterQ m * (m : ℝ) = (m : ℝ) ^ ((19 : ℝ) / 20) := by
    calc clusterQ m * (m : ℝ)
        = (m : ℝ) ^ (-(1 : ℝ) / 20) * (m : ℝ) ^ (1 : ℝ) := by
          rw [clusterQ, Real.rpow_one]
      _ = (m : ℝ) ^ (-(1 : ℝ) / 20 + 1) := (Real.rpow_add hm_pos _ _).symm
      _ = (m : ℝ) ^ ((19 : ℝ) / 20) := by norm_num
  calc (rc2P G_a (clusterQ m) hq0 hq6).prob (fun ω =>
        clusterDeltaR m < ((rc2RStar G_a ω j).degree v : ℝ))
      ≤ (rc2P G_a (clusterQ m) hq0 hq6).prob (fun ω =>
          clusterDeltaR m ≤ ∑ u : N_v, X u (ω (emb u))) := by
        refine (rc2P G_a (clusterQ m) hq0 hq6).prob_mono fun ω hω => ?_
        rw [← hdeg_eq ω]; exact le_of_lt hω
    _ = Q.prob (fun ω' => clusterDeltaR m ≤ ∑ u : N_v, X u (ω' u)) :=
        (rc2P G_a (clusterQ m) hq0 hq6).prob_comap emb
          (fun ω' => clusterDeltaR m ≤ ∑ u : N_v, X u (ω' u))
    _ ≤ Real.exp (-(1 : ℝ) * clusterDeltaR m) *
          Q.expect (fun ω' => Real.exp ((1 : ℝ) * ∑ u : N_v, X u (ω' u))) := hmgf
    _ ≤ Real.exp (-(1 : ℝ) * clusterDeltaR m) * Real.exp (2 * clusterQ m * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_le (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-(1 : ℝ) * clusterDeltaR m + 2 * clusterQ m * (m : ℝ)) :=
        (Real.exp_add _ _).symm
    _ = Real.exp (-4 * (m : ℝ) ^ ((19 : ℝ) / 20)) := by
        congr 1
        rw [clusterDeltaR]
        nlinarith [hqm]

open Classical in
/-- Event 3 of Random Choice 2 (single `(j, r, v)`): neighborhood lower tail via Chernoff. -/
private lemma rc2_prob_nbr_single {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm_pos : (0 : ℝ) < (m : ℝ))
    {G_a : SimpleGraph V} {Ar : Finset V}
    (hq0 : 0 ≤ clusterQ m) (hq6 : 6 * clusterQ m ≤ 1)
    (j : Fin 6) (v : V)
    (hdeg : (1 / 6 : ℝ) * (m : ℝ) ^ ((9 : ℝ) / 10) ≤ ((G_a.neighborFinset v ∩ Ar).card : ℝ)) :
    (rc2P G_a (clusterQ m) hq0 hq6).prob (fun ω =>
      (((rc2RStar G_a ω j).neighborFinset v ∩ Ar).card : ℝ) <
        (1 / 12 : ℝ) * (m : ℝ) ^ ((17 : ℝ) / 20)) ≤
      Real.exp (-(m : ℝ) ^ ((17 : ℝ) / 20) / 48) := by
  set S_v : Finset V := G_a.neighborFinset v ∩ Ar
  let emb : S_v ↪ G_a.edgeFinset :=
    ⟨fun u => ⟨s(v, u.1),
        SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G_a v u.1).mp (Finset.mem_inter.mp u.2).1)⟩,
      fun u₁ u₂ heq => by
        have hs : s(v, u₁.1) = s(v, u₂.1) := congrArg Subtype.val heq
        rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Subtype.ext h2
        · have huv : G_a.Adj v u₁.1 :=
            (SimpleGraph.mem_neighborFinset G_a v u₁.1).mp (Finset.mem_inter.mp u₁.2).1
          exact (G_a.ne_of_adj huv h2.symm).elim⟩
  let X : S_v → Fin 7 → ℝ := fun _ c => if c = j.castSucc then (1 : ℝ) else 0
  have hcard_eq : ∀ ω : G_a.edgeFinset → Fin 7,
      (((rc2RStar G_a ω j).neighborFinset v ∩ Ar).card : ℝ) = ∑ u : S_v, X u (ω (emb u)) := by
    intro ω
    have hset : (rc2RStar G_a ω j).neighborFinset v ∩ Ar =
        S_v.filter (fun u => ∃ h : s(v, u) ∈ G_a.edgeFinset, ω ⟨s(v, u), h⟩ = j.castSucc) := by
      ext u
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      simp only [S_v, Finset.mem_inter, SimpleGraph.mem_neighborFinset, rc2RStar]
      exact ⟨fun ⟨⟨h, hω⟩, huA⟩ => ⟨⟨SimpleGraph.mem_edgeFinset.mp h, huA⟩, h, hω⟩,
        fun ⟨⟨_, huA⟩, h, hω⟩ => ⟨⟨h, hω⟩, huA⟩⟩
    rw [hset, Finset.card_filter, ← Finset.sum_coe_sort S_v]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    have hmem : s(v, u.1) ∈ G_a.edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G_a v u.1).mp (Finset.mem_inter.mp u.2).1)
    dsimp only [X]
    by_cases h : ω ⟨s(v, u.1), hmem⟩ = j.castSucc
    · rw [if_pos ⟨hmem, h⟩, if_pos (show ω (emb u) = j.castSucc from h)]
    · rw [if_neg (fun ⟨_, h'⟩ => h h'), if_neg (show ω (emb u) ≠ j.castSucc from h)]
  let Q := (rc2P G_a (clusterQ m) hq0 hq6).comap emb
  have hμ : ∑ u : S_v, ∑ c : Fin 7, Q.pmf u c * X u c = clusterQ m * (S_v.card : ℝ) := by
    have hinner : ∀ u : S_v, ∑ c : Fin 7, Q.pmf u c * X u c = clusterQ m :=
      fun u => rc2_sum_pmf_ind G_a (clusterQ m) hq0 hq6 (emb u) j
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    ring
  have hqpow : clusterQ m * (m : ℝ) ^ ((9 : ℝ) / 10) = (m : ℝ) ^ ((17 : ℝ) / 20) := by
    calc clusterQ m * (m : ℝ) ^ ((9 : ℝ) / 10)
        = (m : ℝ) ^ (-(1 : ℝ) / 20 + (9 : ℝ) / 10) := by
          rw [clusterQ, ← Real.rpow_add hm_pos]
      _ = (m : ℝ) ^ ((17 : ℝ) / 20) := by norm_num
  have hμ_ge : (1 / 6 : ℝ) * (m : ℝ) ^ ((17 : ℝ) / 20) ≤ clusterQ m * (S_v.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hdeg hq0
    nlinarith [hqpow]
  have hch := Q.chernoff_lower X
    (fun _ c => by dsimp only [X]; split_ifs <;> norm_num)
    (δ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  dsimp only at hch
  rw [hμ] at hch
  calc (rc2P G_a (clusterQ m) hq0 hq6).prob (fun ω =>
        (((rc2RStar G_a ω j).neighborFinset v ∩ Ar).card : ℝ) <
          (1 / 12 : ℝ) * (m : ℝ) ^ ((17 : ℝ) / 20))
      ≤ (rc2P G_a (clusterQ m) hq0 hq6).prob (fun ω =>
          ∑ u : S_v, X u (ω (emb u)) ≤ (1 - 1 / 2) * (clusterQ m * (S_v.card : ℝ))) := by
        refine (rc2P G_a (clusterQ m) hq0 hq6).prob_mono fun ω hω => ?_
        rw [← hcard_eq ω]
        linarith
    _ = Q.prob (fun ω' => ∑ u : S_v, X u (ω' u) ≤ (1 - 1 / 2) * (clusterQ m * (S_v.card : ℝ))) :=
        (rc2P G_a (clusterQ m) hq0 hq6).prob_comap emb
          (fun ω' => ∑ u : S_v, X u (ω' u) ≤ (1 - 1 / 2) * (clusterQ m * (S_v.card : ℝ)))
    _ ≤ Real.exp (-(1 / 2 : ℝ) ^ 2 * (clusterQ m * (S_v.card : ℝ)) / 2) := hch
    _ ≤ Real.exp (-(m : ℝ) ^ ((17 : ℝ) / 20) / 48) := by
        apply Real.exp_le_exp.mpr
        linarith

open Classical in
/-- Event 4 of Random Choice 2 (single `(j, r, s, X)`): virtual cut lower tail via
`chernoff_lower_disjoint_groups`. -/
private lemma rc2_prob_vcut_single {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} {N_min : ℝ}
    (hm_pos : (0 : ℝ) < (m : ℝ))
    {G_a : SimpleGraph V} {Ar Cs X : Finset V}
    (hAC_disj : Disjoint Ar Cs)
    (hX_sub : X ⊆ Ar)
    (hAr_size : N_min / 4 ≤ (Ar.card : ℝ))
    (hX_half : X.card ≤ Ar.card / 2)
    (hvcut : clusterDeltaStar m * (X.card : ℝ) * ((Ar \ X).card : ℝ) ≤
      (virtCut G_a Ar Cs X : ℝ))
    (hq0 : 0 ≤ clusterQ m) (hq6 : 6 * clusterQ m ≤ 1)
    (j : Fin 6) :
    (rc2P G_a (clusterQ m) hq0 hq6).prob (fun ω =>
      (virtCut (rc2RStar G_a ω j) Ar Cs X : ℝ) <
        clusterDTilde m * (X.card : ℝ) * ((Ar \ X).card : ℝ)) ≤
      Real.exp (-(X.card : ℝ) * (m : ℝ) ^ (-(3 : ℝ) / 20) * N_min / 80) := by
  set P := rc2P G_a (clusterQ m) hq0 hq6
  set q := clusterQ m
  set Y : Finset V := Ar \ X
  have hXY_disj : Disjoint X Y := Finset.disjoint_sdiff
  have hY_sub : Y ⊆ Ar := Finset.sdiff_subset
  -- Direct edges between `X` and `Y`.
  set G_dir : Finset G_a.edgeFinset :=
    Finset.univ.filter (fun e : G_a.edgeFinset =>
      e.1 ∈ (bipSubgraph G_a (X : Set V) (Y : Set V)).edgeFinset)
  -- Paired 2-paths through `Cs`.
  let Xw : V → Finset V := fun w => G_a.neighborFinset w ∩ X
  let Yw : V → Finset V := fun w => G_a.neighborFinset w ∩ Y
  let kw : V → ℕ := fun w => min (Xw w).card (Yw w).card
  set G_two : Finset (V × ℕ) :=
    Cs.biUnion (fun w => (Finset.range (kw w)).image (fun p => (w, p)))
  have hXw_len : ∀ w p, p < kw w → p < (Xw w).toList.length := fun w p hp => by
    rw [Finset.length_toList]; exact lt_of_lt_of_le hp (min_le_left _ _)
  have hYw_len : ∀ w p, p < kw w → p < (Yw w).toList.length := fun w p hp => by
    rw [Finset.length_toList]; exact lt_of_lt_of_le hp (min_le_right _ _)
  -- Helper edge endpoints for `(w, p)` with `p < kw w`.
  let e1 : ∀ (w : V) (p : ℕ), p < kw w → G_a.edgeFinset := fun w p hp =>
    let u := (Xw w).toList[p]'(hXw_len w p hp)
    ⟨s(w, u), SimpleGraph.mem_edgeFinset.mpr
      ((SimpleGraph.mem_neighborFinset G_a w u).mp
        (Finset.mem_inter.mp (Finset.mem_toList.mp (List.getElem_mem _))).1)⟩
  let e2 : ∀ (w : V) (p : ℕ), p < kw w → G_a.edgeFinset := fun w p hp =>
    let v := (Yw w).toList[p]'(hYw_len w p hp)
    ⟨s(w, v), SimpleGraph.mem_edgeFinset.mpr
      ((SimpleGraph.mem_neighborFinset G_a w v).mp
        (Finset.mem_inter.mp (Finset.mem_toList.mp (List.getElem_mem _))).1)⟩
  have hu_mem : ∀ w p (hp : p < kw w), ((Xw w).toList[p]'(hXw_len w p hp)) ∈ X := fun w p hp =>
    (Finset.mem_inter.mp (Finset.mem_toList.mp (List.getElem_mem _))).2
  have hv_mem : ∀ w p (hp : p < kw w), ((Yw w).toList[p]'(hYw_len w p hp)) ∈ Y := fun w p hp =>
    (Finset.mem_inter.mp (Finset.mem_toList.mp (List.getElem_mem _))).2
  -- Combined group set `G : Finset (G_a.edgeFinset ⊕ (V × ℕ))`.
  let inlEmb : G_a.edgeFinset ↪ G_a.edgeFinset ⊕ (V × ℕ) := ⟨Sum.inl, Sum.inl_injective⟩
  let inrEmb : V × ℕ ↪ G_a.edgeFinset ⊕ (V × ℕ) := ⟨Sum.inr, Sum.inr_injective⟩
  set G : Finset (G_a.edgeFinset ⊕ (V × ℕ)) := G_dir.map inlEmb ∪ G_two.map inrEmb
  let supp : G_a.edgeFinset ⊕ (V × ℕ) → Finset G_a.edgeFinset
    | Sum.inl e => {e}
    | Sum.inr (w, p) => if h : w ∈ Cs ∧ p < kw w then {e1 w p h.2, e2 w p h.2} else ∅
  let ev : G_a.edgeFinset ⊕ (V × ℕ) → (G_a.edgeFinset → Fin 7) → Prop
    | Sum.inl e, ω => ω e = j.castSucc
    | Sum.inr (w, p), ω =>
        if h : w ∈ Cs ∧ p < kw w then ω (e1 w p h.2) = j.castSucc ∧ ω (e2 w p h.2) = j.castSucc
        else False
  -- Check that `G_dir` edges have both endpoints in `Ar`, while `e1`/`e2` have endpoint `w ∈ Cs`.
  have hGdir_mem_Ar : ∀ e ∈ G_dir, ∀ x ∈ e.1, x ∈ Ar := by
    intro ⟨e, he⟩ hdir
    have hbip : e ∈ (bipSubgraph G_a (X : Set V) (Y : Set V)).edgeSet :=
      SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp hdir).2
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, bipSubgraph, Finset.mem_coe] at hbip
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · rcases hbip.2 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hX_sub h1
        · exact hY_sub h1
      · rcases hbip.2 with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hY_sub h2
        · exact hX_sub h2
  have hGtwo_mem : ∀ wp ∈ G_two, wp.1 ∈ Cs ∧ wp.2 < kw wp.1 := by
    intro ⟨w, p⟩ hwp
    rcases Finset.mem_biUnion.mp hwp with ⟨w', hw', hmem⟩
    rcases Finset.mem_image.mp hmem with ⟨p', hp', heq⟩
    have h1 : w' = w := congrArg Prod.fst heq
    have h2 : p' = p := congrArg Prod.snd heq
    subst h1; subst h2
    exact ⟨hw', Finset.mem_range.mp hp'⟩
  -- Pairwise disjointness of `supp` on `G`.
  have hdisj : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint (supp g₁) (supp g₂) := by
    have hpair_eq : ∀ {w₁ w₂ x₁ x₂ : V}, w₁ ∈ Cs → w₂ ∈ Cs → x₁ ∈ Ar → x₂ ∈ Ar →
        s(w₁, x₁) = s(w₂, x₂) → w₁ = w₂ ∧ x₁ = x₂ := by
      intro w₁ w₂ x₁ x₂ hw₁ hw₂ hx₁ hx₂ hs
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact ⟨h1, h2⟩
      · exact (Finset.disjoint_left.mp hAC_disj hx₂ (h1 ▸ hw₁)).elim
    have hdir_two : ∀ e ∈ G_dir, ∀ wp ∈ G_two, Disjoint (supp (Sum.inl e)) (supp (Sum.inr wp)) := by
      intro e he ⟨w, p⟩ hwp
      have hcond := hGtwo_mem (w, p) hwp
      rw [Finset.disjoint_left]
      intro e' he1 he2
      have he' : e' = e := Finset.mem_singleton.mp he1
      rw [he'] at he2
      dsimp only [supp] at he2
      rw [dif_pos hcond] at he2
      simp only [Finset.mem_insert, Finset.mem_singleton] at he2
      have hw_in : w ∈ e.1 := by
        rcases he2 with h | h <;> (rw [h]; exact Sym2.mem_mk_left w _)
      exact Finset.disjoint_left.mp hAC_disj (hGdir_mem_Ar e he w hw_in) hcond.1
    intro g₁ hg₁ g₂ hg₂ hne
    rcases Finset.mem_union.mp hg₁ with h1 | h1 <;> rcases Finset.mem_union.mp hg₂ with h2 | h2
    · rcases Finset.mem_map.mp h1 with ⟨e₁, _, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨e₂, _, rfl⟩
      have hene : e₁ ≠ e₂ := fun h => hne (by rw [h])
      dsimp only [supp]
      exact Finset.disjoint_singleton.mpr hene
    · rcases Finset.mem_map.mp h1 with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨wp₂, hwp₂, rfl⟩
      exact hdir_two e₁ he₁ wp₂ hwp₂
    · rcases Finset.mem_map.mp h1 with ⟨wp₁, hwp₁, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨e₂, he₂, rfl⟩
      exact (hdir_two e₂ he₂ wp₁ hwp₁).symm
    · rcases Finset.mem_map.mp h1 with ⟨⟨w₁, p₁⟩, hwp₁, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨⟨w₂, p₂⟩, hwp₂, rfl⟩
      have hc1 := hGtwo_mem (w₁, p₁) hwp₁
      have hc2 := hGtwo_mem (w₂, p₂) hwp₂
      have hne_wp : (w₁, p₁) ≠ (w₂, p₂) := fun h => hne (by rw [h])
      rw [Finset.disjoint_left]
      intro e he1 he2
      change e ∈ supp (Sum.inr (w₁, p₁)) at he1
      change e ∈ supp (Sum.inr (w₂, p₂)) at he2
      dsimp only [supp] at he1 he2
      rw [dif_pos hc1] at he1
      rw [dif_pos hc2] at he2
      simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
      rcases he1 with rfl | rfl <;> rcases he2 with h | h
      · have hs := congrArg Subtype.val h
        rcases hpair_eq hc1.1 hc2.1 (hX_sub (hu_mem w₁ p₁ hc1.2))
          (hX_sub (hu_mem w₂ p₂ hc2.2)) hs with ⟨rfl, hu⟩
        have hp : p₁ = p₂ := (List.Nodup.getElem_inj_iff (Xw w₁).nodup_toList).mp hu
        exact hne_wp (by rw [hp])
      · have hs := congrArg Subtype.val h
        rcases hpair_eq hc1.1 hc2.1 (hX_sub (hu_mem w₁ p₁ hc1.2))
          (hY_sub (hv_mem w₂ p₂ hc2.2)) hs with ⟨rfl, huv⟩
        exact Finset.disjoint_left.mp hXY_disj (hu_mem w₁ p₁ hc1.2) (huv ▸ hv_mem w₁ p₂ hc2.2)
      · have hs := congrArg Subtype.val h
        rcases hpair_eq hc1.1 hc2.1 (hY_sub (hv_mem w₁ p₁ hc1.2))
          (hX_sub (hu_mem w₂ p₂ hc2.2)) hs with ⟨rfl, hvu⟩
        exact Finset.disjoint_left.mp hXY_disj (hvu ▸ hu_mem w₁ p₂ hc2.2) (hv_mem w₁ p₁ hc1.2)
      · have hs := congrArg Subtype.val h
        rcases hpair_eq hc1.1 hc2.1 (hY_sub (hv_mem w₁ p₁ hc1.2))
          (hY_sub (hv_mem w₂ p₂ hc2.2)) hs with ⟨rfl, hv⟩
        have hp : p₁ = p₂ := (List.Nodup.getElem_inj_iff (Yw w₁).nodup_toList).mp hv
        exact hne_wp (by rw [hp])
  -- Each `ev g` depends only on `supp g`.
  have hdep : ∀ g ∈ G, ∀ ω₁ ω₂, (∀ i ∈ supp g, ω₁ i = ω₂ i) → (ev g ω₁ ↔ ev g ω₂) := by
    intro g _ ω₁ ω₂ hω
    cases g with
    | inl e =>
      have he : ω₁ e = ω₂ e := hω e (Finset.mem_singleton_self e)
      simp [ev, he]
    | inr wp =>
      rcases wp with ⟨w, p⟩
      dsimp only [ev]
      split_ifs with h
      · have he1 : ω₁ (e1 w p h.2) = ω₂ (e1 w p h.2) :=
          hω (e1 w p h.2) (by simp [supp, h])
        have he2 : ω₁ (e2 w p h.2) = ω₂ (e2 w p h.2) :=
          hω (e2 w p h.2) (by simp [supp, h])
        rw [he1, he2]
      · rfl
  -- Compute lower bound on `μ = ∑ g ∈ G, P.prob (ev g)`.
  have hdisj_G : Disjoint (G_dir.map inlEmb) (G_two.map inrEmb) := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩
    cases h
  have hprob_dir : ∀ e ∈ G_dir, P.prob (ev (Sum.inl e)) = q := by
    intro e _
    rw [P.prob_eq_expect_indicator]
    refine Eq.trans (b := P.expect (fun ω => if ω e = j.castSucc then (1 : ℝ) else 0)) ?_ ?_
    · congr 1; funext ω
      by_cases h : ω e = j.castSucc
      · rw [if_pos (show ev (Sum.inl e) ω from h), if_pos h]
      · rw [if_neg (show ¬ ev (Sum.inl e) ω from h), if_neg h]
    · rw [P.expect_coord e (fun c => if c = j.castSucc then (1 : ℝ) else 0)]
      exact rc2_sum_pmf_ind G_a q hq0 hq6 e j
  have hprob_two : ∀ wp ∈ G_two, P.prob (ev (Sum.inr wp)) = q ^ 2 := by
    intro ⟨w, p⟩ hwp
    have hc := hGtwo_mem (w, p) hwp
    have hene : e1 w p hc.2 ≠ e2 w p hc.2 := by
      intro heq
      have hs := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hs with ⟨_, huv⟩ | ⟨hwv, _⟩
      · exact Finset.disjoint_left.mp hXY_disj (hu_mem w p hc.2) (huv ▸ hv_mem w p hc.2)
      · exact Finset.disjoint_left.mp hAC_disj (hY_sub (hv_mem w p hc.2)) (hwv ▸ hc.1)
    rw [P.prob_eq_expect_indicator]
    refine Eq.trans
      (b := P.expect (fun ω => (if ω (e1 w p hc.2) = j.castSucc then (1 : ℝ) else 0) *
        (if ω (e2 w p hc.2) = j.castSucc then (1 : ℝ) else 0))) ?_ ?_
    · congr 1; funext ω
      have hev : ev (Sum.inr (w, p)) ω ↔
          ω (e1 w p hc.2) = j.castSucc ∧ ω (e2 w p hc.2) = j.castSucc := by
        dsimp only [ev]
        rw [dif_pos hc]
      by_cases h1 : ω (e1 w p hc.2) = j.castSucc <;>
        by_cases h2 : ω (e2 w p hc.2) = j.castSucc
      · rw [if_pos (hev.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2, mul_one]
      · rw [if_neg (fun h => h2 (hev.mp h).2), if_pos h1, if_neg h2, mul_zero]
      · rw [if_neg (fun h => h1 (hev.mp h).1), if_neg h1, zero_mul]
      · rw [if_neg (fun h => h1 (hev.mp h).1), if_neg h1, zero_mul]
    · rw [P.expect_coord_pair hene
        (fun c => if c = j.castSucc then (1 : ℝ) else 0)
        (fun c => if c = j.castSucc then (1 : ℝ) else 0),
        rc2_sum_pmf_ind G_a q hq0 hq6 (e1 w p hc.2) j,
        rc2_sum_pmf_ind G_a q hq0 hq6 (e2 w p hc.2) j, sq]
  have hGdir_card : G_dir.card = cutEdges G_a X Y := by
    rw [cutEdges_eq_bipSubgraph_edgeFinset_card G_a hXY_disj]
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he; exact (Finset.mem_filter.mp he).2
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro e he
      have hG : e ∈ G_a.edgeFinset :=
        SimpleGraph.mem_edgeFinset.mpr
          (SimpleGraph.edgeSet_mono (bipSubgraph_le G_a (X : Set V) (Y : Set V))
            (SimpleGraph.mem_edgeFinset.mp he))
      exact ⟨⟨e, hG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
  have hGtwo_card : G_two.card = ∑ w ∈ Cs, kw w := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), Finset.card_range]
    · intro w₁ _ w₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro wp h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
      exact hne (congrArg Prod.fst h).symm
  set μ : ℝ := ∑ g ∈ G, P.prob (ev g)
  have hq2_le_q : q ^ 2 ≤ q := by nlinarith
  have hμ_ge_vcut : q ^ 2 * (virtCut G_a Ar Cs X : ℝ) ≤ μ := by
    have hμ_eq : μ = (G_dir.card : ℝ) * q + (G_two.card : ℝ) * q ^ 2 := by
      dsimp only [μ]
      rw [Finset.sum_union hdisj_G, Finset.sum_map, Finset.sum_map]
      have s1 : ∑ e ∈ G_dir, P.prob (ev (inlEmb e)) = (G_dir.card : ℝ) * q := by
        calc ∑ e ∈ G_dir, P.prob (ev (inlEmb e))
            = ∑ _e ∈ G_dir, q := Finset.sum_congr rfl fun e he => hprob_dir e he
          _ = (G_dir.card : ℝ) * q := by rw [Finset.sum_const, nsmul_eq_mul]
      have s2 : ∑ wp ∈ G_two, P.prob (ev (inrEmb wp)) = (G_two.card : ℝ) * q ^ 2 := by
        calc ∑ wp ∈ G_two, P.prob (ev (inrEmb wp))
            = ∑ _wp ∈ G_two, q ^ 2 := Finset.sum_congr rfl fun wp hwp => hprob_two wp hwp
          _ = (G_two.card : ℝ) * q ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [s1, s2]
    rw [hμ_eq]
    have hv_nat : virtCut G_a Ar Cs X = G_dir.card + G_two.card := by
      unfold virtCut
      rw [hGdir_card, hGtwo_card]
    have hv_eq : (virtCut G_a Ar Cs X : ℝ) = (G_dir.card : ℝ) + (G_two.card : ℝ) := by
      exact_mod_cast hv_nat
    rw [hv_eq]
    have hnn : (0 : ℝ) ≤ (G_dir.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  -- Deterministic lower bound `Z ω ≤ virtCut (rc2RStar G_a ω j) Ar Cs X`.
  let Z : (G_a.edgeFinset → Fin 7) → ℝ := fun ω => ∑ g ∈ G, if ev g ω then (1 : ℝ) else 0
  have hZ_le_vcut : ∀ ω, Z ω ≤ (virtCut (rc2RStar G_a ω j) Ar Cs X : ℝ) := by
    intro ω
    dsimp only [Z]
    rw [Finset.sum_union hdisj_G, Finset.sum_map, Finset.sum_map]
    unfold virtCut
    push_cast
    have hdir_le : (∑ e ∈ G_dir, if ev (inlEmb e) ω then (1 : ℝ) else 0) =
        (cutEdges (rc2RStar G_a ω j) X Y : ℝ) := by
      rw [cutEdges_eq_bipSubgraph_edgeFinset_card (rc2RStar G_a ω j) hXY_disj]
      have hfilt_sum : (∑ e ∈ G_dir, if ev (inlEmb e) ω then (1 : ℝ) else 0) =
          ((G_dir.filter (fun e => ω e = j.castSucc)).card : ℝ) := by
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases h : ω e = j.castSucc
        · rw [if_pos (show ev (inlEmb e) ω from h), if_pos h]
        · rw [if_neg (show ¬ ev (inlEmb e) ω from h), if_neg h]
      rw [hfilt_sum]
      congr 1
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro ⟨e, he⟩ hmem
        rcases Finset.mem_filter.mp hmem with ⟨hdir, hω⟩
        have hbip : e ∈ (bipSubgraph G_a (X : Set V) (Y : Set V)).edgeSet :=
          SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp hdir).2
        rw [SimpleGraph.mem_edgeFinset]
        induction e using Sym2.ind with
        | _ u v =>
          simp only [SimpleGraph.mem_edgeSet, bipSubgraph] at hbip ⊢
          exact ⟨⟨he, hω⟩, hbip.2⟩
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ u v =>
          simp only [SimpleGraph.mem_edgeSet, bipSubgraph] at he
          rcases he with ⟨⟨hmemG, hω⟩, hside⟩
          refine ⟨⟨s(u, v), hmemG⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, SimpleGraph.mem_edgeFinset.mpr ⟨SimpleGraph.mem_edgeFinset.mp hmemG,
              hside⟩⟩, hω⟩, rfl⟩
    have htwo_le : (∑ wp ∈ G_two, if ev (inrEmb wp) ω then (1 : ℝ) else 0) ≤
        ∑ w ∈ Cs, (min ((rc2RStar G_a ω j).neighborFinset w ∩ X).card
          ((rc2RStar G_a ω j).neighborFinset w ∩ Y).card : ℝ) := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_le_sum fun w hw => ?_
        rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
        rw [← Fin.sum_univ_eq_sum_range]
        have hp0 := sum_paired_le_min_card_filter (Xw w) (Yw w)
          (fun u => (rc2RStar G_a ω j).Adj w u)
        dsimp only at hp0
        refine le_trans (le_of_eq ?_) (le_trans hp0 (le_of_eq ?_))
        · refine Finset.sum_congr rfl fun t _ => ?_
          have hc : w ∈ Cs ∧ t.1 < kw w := ⟨hw, t.2⟩
          have hev_iff : ev (inrEmb (w, t.1)) ω ↔
              ω (e1 w t.1 t.2) = j.castSucc ∧ ω (e2 w t.1 t.2) = j.castSucc := by
            change ev (Sum.inr (w, t.1)) ω ↔ _
            dsimp only [ev]
            rw [dif_pos hc]
          have h1_iff : ω (e1 w t.1 t.2) = j.castSucc ↔
              (rc2RStar G_a ω j).Adj w ((Xw w).toList[t.1]'(hXw_len w t.1 t.2)) := by
            constructor
            · intro h; exact ⟨(e1 w t.1 t.2).2, h⟩
            · rintro ⟨_, h⟩; exact h
          have h2_iff : ω (e2 w t.1 t.2) = j.castSucc ↔
              (rc2RStar G_a ω j).Adj w ((Yw w).toList[t.1]'(hYw_len w t.1 t.2)) := by
            constructor
            · intro h; exact ⟨(e2 w t.1 t.2).2, h⟩
            · rintro ⟨_, h⟩; exact h
          by_cases h1 : ω (e1 w t.1 t.2) = j.castSucc <;>
            by_cases h2 : ω (e2 w t.1 t.2) = j.castSucc
          · rw [if_pos (hev_iff.mpr ⟨h1, h2⟩), if_pos ⟨h1_iff.mp h1, h2_iff.mp h2⟩]
          · rw [if_neg (fun h => h2 (hev_iff.mp h).2), if_neg (fun h => h2 (h2_iff.mpr h.2))]
          · rw [if_neg (fun h => h1 (hev_iff.mp h).1), if_neg (fun h => h1 (h1_iff.mpr h.1))]
          · rw [if_neg (fun h => h1 (hev_iff.mp h).1), if_neg (fun h => h1 (h1_iff.mpr h.1))]
        · congr 1
          · congr 1; congr 1; ext u
            simp only [Xw, Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
            exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩,
              fun ⟨h3, h2⟩ => ⟨⟨rc2RStar_le G_a ω j h3, h2⟩, h3⟩⟩
          · congr 1; congr 1; ext u
            simp only [Yw, Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
            exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩,
              fun ⟨h3, h2⟩ => ⟨⟨rc2RStar_le G_a ω j h3, h2⟩, h3⟩⟩
      · intro w₁ _ w₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro wp h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
        exact hne (congrArg Prod.fst h).symm
    linarith
  -- Relate `q^2 * δ* = m^(-3/20)` and apply `chernoff_lower_disjoint_groups`.
  have hq3 : q ^ 2 * clusterDeltaStar m = (m : ℝ) ^ (-(3 : ℝ) / 20) := by
    calc q ^ 2 * clusterDeltaStar m
        = (m : ℝ) ^ (-(1 : ℝ) / 20) * (m : ℝ) ^ (-(1 : ℝ) / 20) * (m : ℝ) ^ (-(1 : ℝ) / 20) := by
          rw [sq]; rfl
      _ = (m : ℝ) ^ (-(1 : ℝ) / 20 + -(1 : ℝ) / 20) * (m : ℝ) ^ (-(1 : ℝ) / 20) := by
          rw [← Real.rpow_add hm_pos]
      _ = (m : ℝ) ^ (-(1 : ℝ) / 20 + -(1 : ℝ) / 20 + -(1 : ℝ) / 20) := by
          rw [← Real.rpow_add hm_pos]
      _ = (m : ℝ) ^ (-(3 : ℝ) / 20) := by norm_num
  have hμ_ge_XY : (m : ℝ) ^ (-(3 : ℝ) / 20) * (X.card : ℝ) * (Y.card : ℝ) ≤ μ := by
    have h1 := mul_le_mul_of_nonneg_left hvcut (sq_nonneg q)
    calc (m : ℝ) ^ (-(3 : ℝ) / 20) * (X.card : ℝ) * (Y.card : ℝ)
        = q ^ 2 * (clusterDeltaStar m * (X.card : ℝ) * (Y.card : ℝ)) := by
          rw [← hq3]; ring
      _ ≤ q ^ 2 * (virtCut G_a Ar Cs X : ℝ) := h1
      _ ≤ μ := hμ_ge_vcut
  have hY_ge : N_min / 8 ≤ (Y.card : ℝ) := by
    have hY_card : Y.card = Ar.card - X.card := Finset.card_sdiff_of_subset hX_sub
    have h2Y : Ar.card ≤ 2 * Y.card := by omega
    have h2YR : (Ar.card : ℝ) ≤ 2 * (Y.card : ℝ) := by exact_mod_cast h2Y
    linarith
  have hμ_ge_N : (X.card : ℝ) * (m : ℝ) ^ (-(3 : ℝ) / 20) * N_min / 8 ≤ μ := by
    have hpow_nn : 0 ≤ (m : ℝ) ^ (-(3 : ℝ) / 20) := Real.rpow_nonneg (le_of_lt hm_pos) _
    have hX_nn : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
    have hstep : (m : ℝ) ^ (-(3 : ℝ) / 20) * (X.card : ℝ) * (N_min / 8) ≤
        (m : ℝ) ^ (-(3 : ℝ) / 20) * (X.card : ℝ) * (Y.card : ℝ) :=
      mul_le_mul_of_nonneg_left hY_ge (mul_nonneg hpow_nn hX_nn)
    linarith
  have hch := chernoff_lower_disjoint_groups P G supp hdisj ev hdep
  dsimp only at hch
  calc P.prob (fun ω => (virtCut (rc2RStar G_a ω j) Ar Cs X : ℝ) <
        clusterDTilde m * (X.card : ℝ) * (Y.card : ℝ))
      ≤ P.prob (fun ω => Z ω ≤ μ / 2) := by
        refine P.prob_mono fun ω hω => ?_
        have hdt : clusterDTilde m * (X.card : ℝ) * (Y.card : ℝ) ≤ μ / 2 := by
          rw [clusterDTilde]; linarith
        linarith [hZ_le_vcut ω]
    _ ≤ Real.exp (-μ / 10) := hch
    _ ≤ Real.exp (-(X.card : ℝ) * (m : ℝ) ^ (-(3 : ℝ) / 20) * N_min / 80) := by
        apply Real.exp_le_exp.mpr
        linarith

open Classical in
/-- Event 4 of Random Choice 2 (union bound over all `X ⊆ A r` of size `1 ≤ |X| ≤ |A r|/2`
for fixed `(j, r, s)`): total probability `≤ 1 / m`. -/
private lemma rc2_prob_vcut_jrs {V : Type*} [Fintype V] [DecidableEq V]
    {m k_a : ℕ} {d_b γ_b N_min : ℝ}
    {G_a : SimpleGraph V} {Ar Cs : Finset V}
    (hp : ClusterParamsOk m k_a d_b γ_b N_min)
    (hAC_disj : Disjoint Ar Cs)
    (hAr_le : Ar.card ≤ m)
    (hAr_size : N_min / 4 ≤ (Ar.card : ℝ))
    (hvcut : ∀ X : Finset V, X ⊆ Ar →
      clusterDeltaStar m * (X.card : ℝ) * ((Ar \ X).card : ℝ) ≤ (virtCut G_a Ar Cs X : ℝ))
    (hq0 : 0 ≤ clusterQ m) (hq6 : 6 * clusterQ m ≤ 1)
    (j : Fin 6) :
    (rc2P G_a (clusterQ m) hq0 hq6).prob (fun ω =>
      ∃ t ∈ Finset.Icc 1 (Ar.card / 2), ∃ X ∈ Finset.powersetCard t Ar,
        (virtCut (rc2RStar G_a ω j) Ar Cs X : ℝ) <
          clusterDTilde m * (X.card : ℝ) * ((Ar \ X).card : ℝ)) ≤
      (m : ℝ)⁻¹ := by
  set P := rc2P G_a (clusterQ m) hq0 hq6
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by
    have : 1 ≤ m := by have := hp.hm150; omega
    exact_mod_cast this
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by norm_num) hm_ge1
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_ge1
  have hterm_t : ∀ t ∈ Finset.Icc 1 (Ar.card / 2),
      P.prob (fun ω => ∃ X ∈ Finset.powersetCard t Ar,
        (virtCut (rc2RStar G_a ω j) Ar Cs X : ℝ) <
          clusterDTilde m * (X.card : ℝ) * ((Ar \ X).card : ℝ)) ≤
      ((m : ℝ) ^ 2)⁻¹ := by
    intro t ht
    rcases Finset.mem_Icc.mp ht with ⟨ht1, hthalf⟩
    have hchoose_le : ((Ar.card.choose t : ℕ) : ℝ) ≤ (m : ℝ) ^ t := by
      have hnat : Ar.card.choose t ≤ m ^ t := by
        have h1 : Ar.card.choose t ≤ Ar.card.choose t * t.factorial :=
          Nat.le_mul_of_pos_right _ (Nat.factorial_pos t)
        have h2 : Ar.card.choose t * t.factorial ≤ Ar.card ^ t := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow _ _
        exact h1.trans (h2.trans (Nat.pow_le_pow_left hAr_le t))
      exact_mod_cast hnat
    have hpow_exp : (m : ℝ) ^ t = Real.exp ((t : ℝ) * Real.log (m : ℝ)) := by
      rw [Real.exp_nat_mul, Real.exp_log hm_pos]
    have hexp_inv : Real.exp (-2 * Real.log (m : ℝ)) = ((m : ℝ) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) * Real.log (m : ℝ) = -((2 : ℕ) * Real.log (m : ℝ)) by push_cast; ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log hm_pos]
    calc P.prob (fun ω => ∃ X ∈ Finset.powersetCard t Ar,
          (virtCut (rc2RStar G_a ω j) Ar Cs X : ℝ) <
            clusterDTilde m * (X.card : ℝ) * ((Ar \ X).card : ℝ))
        ≤ ∑ X ∈ Finset.powersetCard t Ar,
            P.prob (fun ω => (virtCut (rc2RStar G_a ω j) Ar Cs X : ℝ) <
              clusterDTilde m * (X.card : ℝ) * ((Ar \ X).card : ℝ)) :=
          P.prob_exists_finset_le _ _
      _ ≤ ∑ _X ∈ Finset.powersetCard t Ar,
            Real.exp (-(t : ℝ) * (m : ℝ) ^ (-(3 : ℝ) / 20) * N_min / 80) := by
          refine Finset.sum_le_sum fun X hX => ?_
          rcases Finset.mem_powersetCard.mp hX with ⟨hXsub, hXcard⟩
          have h1 := rc2_prob_vcut_single hm_pos hAC_disj hXsub hAr_size (hXcard ▸ hthalf)
            (hvcut X hXsub) hq0 hq6 j
          simpa [hXcard] using h1
      _ = ((Ar.card.choose t : ℕ) : ℝ) *
            Real.exp (-(t : ℝ) * (m : ℝ) ^ (-(3 : ℝ) / 20) * N_min / 80) := by
          rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      _ ≤ Real.exp ((t : ℝ) * Real.log (m : ℝ)) *
            Real.exp (-(t : ℝ) * (m : ℝ) ^ (-(3 : ℝ) / 20) * N_min / 80) := by
          rw [← hpow_exp]
          exact mul_le_mul_of_nonneg_right hchoose_le (le_of_lt (Real.exp_pos _))
      _ = Real.exp ((t : ℝ) * (Real.log (m : ℝ) - (m : ℝ) ^ (-(3 : ℝ) / 20) * N_min / 80)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-2 * Real.log (m : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have ht1R : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
          have hdiff : Real.log (m : ℝ) - (m : ℝ) ^ (-(3 : ℝ) / 20) * N_min / 80 ≤
              -2 * Real.log (m : ℝ) := by linarith [hp.hrc2_vcut]
          calc (t : ℝ) * (Real.log (m : ℝ) - (m : ℝ) ^ (-(3 : ℝ) / 20) * N_min / 80)
              ≤ (t : ℝ) * (-2 * Real.log (m : ℝ)) :=
                mul_le_mul_of_nonneg_left hdiff (by linarith)
            _ ≤ 1 * (-2 * Real.log (m : ℝ)) := by nlinarith
            _ = -2 * Real.log (m : ℝ) := one_mul _
      _ = ((m : ℝ) ^ 2)⁻¹ := hexp_inv
  have hcard_Icc : ((Finset.Icc 1 (Ar.card / 2)).card : ℝ) ≤ (m : ℝ) := by
    have hnat : (Finset.Icc 1 (Ar.card / 2)).card ≤ m := by
      rw [Nat.card_Icc]
      omega
    exact_mod_cast hnat
  calc P.prob (fun ω => ∃ t ∈ Finset.Icc 1 (Ar.card / 2), ∃ X ∈ Finset.powersetCard t Ar,
        (virtCut (rc2RStar G_a ω j) Ar Cs X : ℝ) <
          clusterDTilde m * (X.card : ℝ) * ((Ar \ X).card : ℝ))
      ≤ ∑ t ∈ Finset.Icc 1 (Ar.card / 2),
          P.prob (fun ω => ∃ X ∈ Finset.powersetCard t Ar,
            (virtCut (rc2RStar G_a ω j) Ar Cs X : ℝ) <
              clusterDTilde m * (X.card : ℝ) * ((Ar \ X).card : ℝ)) :=
        P.prob_exists_finset_le _ _
    _ ≤ ∑ _t ∈ Finset.Icc 1 (Ar.card / 2), ((m : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum hterm_t
    _ = ((Finset.Icc 1 (Ar.card / 2)).card : ℝ) * ((m : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) * ((m : ℝ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hcard_Icc (inv_nonneg.mpr (sq_nonneg _))
    _ = (m : ℝ)⁻¹ := by field_simp [ne_of_gt hm_pos]

open Classical in
/-- **Random Choice 2 (Reservoir Edge Split)**:
Splits the edges of `G_a` into a remainder `G_minus` and 6 pairwise edge-disjoint sparse
reservoirs `R_star : Fin 6 → SimpleGraph V` whose union is `(1/25, 50)`-sparse on `U_a ∪ W_a`
and each of which has bounded maximum degree `≤ clusterDeltaR m`, preserved neighborhoods
`≥ (1/12) m^(17/20)` into every `A r`, and preserved virtual cut-density `≥ clusterDTilde m`
on every pair `(A r, C s)`. -/
theorem exists_reservoir_edge_split {V : Type*} [Fintype V] [DecidableEq V]
    {m k_a : ℕ} {d_b γ_b N_min : ℝ}
    {G_a : SimpleGraph V} {U_a W_a : Finset V} {A : Fin 3 → Finset V} {C : Fin 2 → Finset V}
    (hp : ClusterParamsOk m k_a d_b γ_b N_min)
    (hUW_disj : Disjoint U_a W_a)
    (hA_disj : Pairwise (fun r₁ r₂ => Disjoint (A r₁) (A r₂)))
    (hA_union : Finset.univ.biUnion A = U_a)
    (hC_disj : Disjoint (C 0) (C 1))
    (hC_union : C 0 ∪ C 1 = W_a)
    (hM_le : U_a.card + W_a.card ≤ m)
    (hU_ge : N_min ≤ (U_a.card : ℝ))
    (hG_supp : ∀ u v, G_a.Adj u v →
      (u ∈ U_a ∧ v ∈ U_a) ∨ (u ∈ U_a ∧ v ∈ W_a) ∨ (u ∈ W_a ∧ v ∈ U_a))
    (hA_size : ∀ r : Fin 3, N_min / 4 ≤ ((A r).card : ℝ))
    (hG_nbr : ∀ r : Fin 3, ∀ v ∈ U_a ∪ W_a,
      (1 / 6 : ℝ) * (m : ℝ) ^ ((9 : ℝ) / 10) ≤ ((G_a.neighborFinset v ∩ A r).card : ℝ))
    (hG_vcut : ∀ (r : Fin 3) (s : Fin 2) (X : Finset V), X ⊆ A r →
      clusterDeltaStar m * (X.card : ℝ) * ((A r \ X).card : ℝ) ≤
        (virtCut G_a (A r) (C s) X : ℝ)) :
    ∃ (G_minus : SimpleGraph V) (R_star : Fin 6 → SimpleGraph V),
      Pairwise (fun j₁ j₂ => Disjoint (R_star j₁) (R_star j₂)) ∧
      (∀ j : Fin 6, Disjoint G_minus (R_star j)) ∧
      G_a = G_minus ⊔ ⨆ j : Fin 6, R_star j ∧
      (∀ X : Finset V, X ⊆ U_a ∪ W_a → X.Nonempty →
        ((inducedSubgraph (⨆ j : Fin 6, R_star j) (X : Set V)).edgeFinset.card : ℝ) ≤
          50 * (X.card : ℝ) ^ (2 - (1 : ℝ) / 25)) ∧
      (∀ j : Fin 6, ∀ v ∈ U_a ∪ W_a, ((R_star j).degree v : ℝ) ≤ clusterDeltaR m) ∧
      (∀ j : Fin 6, ∀ r : Fin 3, ∀ v ∈ U_a ∪ W_a,
        (1 / 12 : ℝ) * (m : ℝ) ^ ((17 : ℝ) / 20) ≤ (((R_star j).neighborFinset v ∩ A r).card : ℝ)) ∧
      (∀ (j : Fin 6) (r : Fin 3) (s : Fin 2) (X : Finset V), X ⊆ A r →
        clusterDTilde m * (X.card : ℝ) * ((A r \ X).card : ℝ) ≤
          (virtCut (R_star j) (A r) (C s) X : ℝ)) := by
  have _ := hA_disj
  have _ := hC_disj
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by
    have : 1 ≤ m := by have := hp.hm150; omega
    exact_mod_cast this
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by norm_num) hm_ge1
  have hq0 : 0 ≤ clusterQ m := Real.rpow_nonneg (le_of_lt hm_pos) _
  have hq6 : 6 * clusterQ m ≤ 1 := by
    refine le_trans hp.hq6 ?_
    calc (m : ℝ) ^ (-(1 : ℝ) / 25)
        ≤ (m : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
      _ = 1 := Real.rpow_zero _
  set P := rc2P G_a (clusterQ m) hq0 hq6
  have hA_sub : ∀ r : Fin 3, A r ⊆ U_a := fun r => by
    rw [← hA_union]
    exact Finset.subset_biUnion_of_mem A (Finset.mem_univ r)
  have hC_sub : ∀ s : Fin 2, C s ⊆ W_a := fun s => by
    rw [← hC_union]
    fin_cases s
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  have hS_card : ((U_a ∪ W_a).card : ℝ) ≤ (m : ℝ) := by
    rw [Finset.card_union_of_disjoint hUW_disj]
    exact_mod_cast hM_le
  -- Define the 4 bad events.
  let bad_sparse : (G_a.edgeFinset → Fin 7) → Prop := fun ω =>
    ∃ X : Finset V, X ⊆ U_a ∪ W_a ∧ X.Nonempty ∧
      50 * (X.card : ℝ) ^ (2 - (1 : ℝ) / 25) <
        ((inducedSubgraph (⨆ j : Fin 6, rc2RStar G_a ω j) (X : Set V)).edgeFinset.card : ℝ)
  let bad_deg : (G_a.edgeFinset → Fin 7) → Prop := fun ω =>
    ∃ j : Fin 6, ∃ v ∈ U_a ∪ W_a, clusterDeltaR m < ((rc2RStar G_a ω j).degree v : ℝ)
  let bad_nbr : (G_a.edgeFinset → Fin 7) → Prop := fun ω =>
    ∃ j : Fin 6, ∃ r : Fin 3, ∃ v ∈ U_a ∪ W_a,
      (((rc2RStar G_a ω j).neighborFinset v ∩ A r).card : ℝ) <
        (1 / 12 : ℝ) * (m : ℝ) ^ ((17 : ℝ) / 20)
  let bad_vcut : (G_a.edgeFinset → Fin 7) → Prop := fun ω =>
    ∃ (j : Fin 6) (r : Fin 3) (s : Fin 2),
      ∃ t ∈ Finset.Icc 1 ((A r).card / 2), ∃ X ∈ Finset.powersetCard t (A r),
        (virtCut (rc2RStar G_a ω j) (A r) (C s) X : ℝ) <
          clusterDTilde m * (X.card : ℝ) * ((A r \ X).card : ℝ)
  -- Bound 1: sparsity `< 1/4`.
  have hprob_sparse : P.prob bad_sparse < 1 / 4 := by
    have hS_le : (U_a ∪ W_a).card ≤ m := by
      rw [Finset.card_union_of_disjoint hUW_disj]; exact hM_le
    have hS_ge : N_min ≤ ((U_a ∪ W_a).card : ℝ) := by
      rw [Finset.card_union_of_disjoint hUW_disj]
      have hle : (U_a.card : ℝ) ≤ ((U_a.card + W_a.card : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_right U_a.card W_a.card
      linarith
    have hG_suppS : ∀ u v, G_a.Adj u v → u ∈ U_a ∪ W_a ∧ v ∈ U_a ∪ W_a := by
      intro u v huv
      rcases hG_supp u v huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    exact rc2_prob_sparse_lt hp hS_le hS_ge hG_suppS hq0 hq6
  -- Bound 2: max degree `< 1/4`.
  have hprob_deg : P.prob bad_deg < 1 / 4 := by
    let idx : Finset (Fin 6 × V) := Finset.univ ×ˢ (U_a ∪ W_a)
    calc P.prob bad_deg
        ≤ P.prob (fun ω => ∃ x ∈ idx, clusterDeltaR m < ((rc2RStar G_a ω x.1).degree x.2 : ℝ)) :=
          P.prob_mono fun ω ⟨j, v, hv, hlt⟩ => ⟨(j, v), Finset.mem_product.mpr ⟨Finset.mem_univ _, hv⟩, hlt⟩
      _ ≤ ∑ x ∈ idx, P.prob (fun ω => clusterDeltaR m < ((rc2RStar G_a ω x.1).degree x.2 : ℝ)) :=
          P.prob_exists_finset_le _ _
      _ ≤ ∑ _x ∈ idx, Real.exp (-4 * (m : ℝ) ^ ((19 : ℝ) / 20)) :=
          Finset.sum_le_sum fun x _ =>
            rc2_prob_deg_single hm_pos hUW_disj hM_le hG_supp hq0 hq6 x.1 x.2
      _ = 6 * ((U_a ∪ W_a).card : ℝ) * Real.exp (-4 * (m : ℝ) ^ ((19 : ℝ) / 20)) := by
          simp only [idx, Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast; ring
      _ ≤ 6 * (m : ℝ) * Real.exp (-4 * (m : ℝ) ^ ((19 : ℝ) / 20)) := by
          have hexp := le_of_lt (Real.exp_pos (-4 * (m : ℝ) ^ ((19 : ℝ) / 20)))
          nlinarith
      _ < 1 / 4 := hp.hrc2_deg
  -- Bound 3: neighborhood `< 1/4`.
  have hprob_nbr : P.prob bad_nbr < 1 / 4 := by
    let idx : Finset ((Fin 6 × Fin 3) × V) := (Finset.univ ×ˢ Finset.univ) ×ˢ (U_a ∪ W_a)
    calc P.prob bad_nbr
        ≤ P.prob (fun ω => ∃ x ∈ idx,
            (((rc2RStar G_a ω x.1.1).neighborFinset x.2 ∩ A x.1.2).card : ℝ) <
              (1 / 12 : ℝ) * (m : ℝ) ^ ((17 : ℝ) / 20)) :=
          P.prob_mono fun ω ⟨j, r, v, hv, hlt⟩ =>
            ⟨((j, r), v), Finset.mem_product.mpr ⟨Finset.mem_univ _, hv⟩, hlt⟩
      _ ≤ ∑ x ∈ idx, P.prob (fun ω =>
            (((rc2RStar G_a ω x.1.1).neighborFinset x.2 ∩ A x.1.2).card : ℝ) <
              (1 / 12 : ℝ) * (m : ℝ) ^ ((17 : ℝ) / 20)) :=
          P.prob_exists_finset_le _ _
      _ ≤ ∑ _x ∈ idx, Real.exp (-(m : ℝ) ^ ((17 : ℝ) / 20) / 48) :=
          Finset.sum_le_sum fun x hx =>
            rc2_prob_nbr_single hm_pos hq0 hq6 x.1.1 x.2
              (hG_nbr x.1.2 x.2 (Finset.mem_product.mp hx).2)
      _ = 18 * ((U_a ∪ W_a).card : ℝ) * Real.exp (-(m : ℝ) ^ ((17 : ℝ) / 20) / 48) := by
          simp only [idx, Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast; ring
      _ ≤ 18 * (m : ℝ) * Real.exp (-(m : ℝ) ^ ((17 : ℝ) / 20) / 48) := by
          have hexp := le_of_lt (Real.exp_pos (-(m : ℝ) ^ ((17 : ℝ) / 20) / 48))
          nlinarith
      _ < 1 / 4 := hp.hrc2_nbr
  -- Bound 4: virtual cut `< 1/4`.
  have hprob_vcut : P.prob bad_vcut < 1 / 4 := by
    let idx : Finset ((Fin 6 × Fin 3) × Fin 2) := (Finset.univ ×ˢ Finset.univ) ×ˢ Finset.univ
    calc P.prob bad_vcut
        ≤ P.prob (fun ω => ∃ x ∈ idx,
            ∃ t ∈ Finset.Icc 1 ((A x.1.2).card / 2), ∃ X ∈ Finset.powersetCard t (A x.1.2),
              (virtCut (rc2RStar G_a ω x.1.1) (A x.1.2) (C x.2) X : ℝ) <
                clusterDTilde m * (X.card : ℝ) * ((A x.1.2 \ X).card : ℝ)) :=
          P.prob_mono fun ω ⟨j, r, s, t, ht, X, hX, hlt⟩ =>
            ⟨((j, r), s), by simp [idx], t, ht, X, hX, hlt⟩
      _ ≤ ∑ x ∈ idx, P.prob (fun ω =>
            ∃ t ∈ Finset.Icc 1 ((A x.1.2).card / 2), ∃ X ∈ Finset.powersetCard t (A x.1.2),
              (virtCut (rc2RStar G_a ω x.1.1) (A x.1.2) (C x.2) X : ℝ) <
                clusterDTilde m * (X.card : ℝ) * ((A x.1.2 \ X).card : ℝ)) :=
          P.prob_exists_finset_le _ _
      _ ≤ ∑ _x ∈ idx, (m : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hAC : Disjoint (A x.1.2) (C x.2) :=
            hUW_disj.mono (hA_sub x.1.2) (hC_sub x.2)
          have hAr_le : (A x.1.2).card ≤ m :=
            (Finset.card_le_card (hA_sub x.1.2)).trans ((Nat.le_add_right _ _).trans hM_le)
          exact rc2_prob_vcut_jrs hp hAC hAr_le (hA_size x.1.2) (hG_vcut x.1.2 x.2) hq0 hq6 x.1.1
      _ = 36 * (m : ℝ)⁻¹ := by
          simp only [idx, Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast; ring
      _ < 1 / 4 := by
          have hm150 : (150 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hp.hm150
          rw [show (36 : ℝ) * (m : ℝ)⁻¹ = 36 / (m : ℝ) by ring, div_lt_iff₀ hm_pos]
          linarith
  -- Combine all 4 bad events (< 1) and extract a good sample `ω`.
  have hprob_total : P.prob (fun ω => bad_sparse ω ∨ bad_deg ω ∨ bad_nbr ω ∨ bad_vcut ω) < 1 := by
    have h1 := P.prob_or_le bad_sparse (fun ω => bad_deg ω ∨ bad_nbr ω ∨ bad_vcut ω)
    have h2 := P.prob_or_le bad_deg (fun ω => bad_nbr ω ∨ bad_vcut ω)
    have h3 := P.prob_or_le bad_nbr bad_vcut
    linarith
  obtain ⟨ω, hω⟩ := P.exists_not_of_prob_lt_one hprob_total
  push Not at hω
  rcases hω with ⟨hgood_sparse, hgood_deg, hgood_nbr, hgood_vcut⟩
  refine ⟨rc2GMinus G_a ω, rc2RStar G_a ω, rc2_disjoint_RStar G_a ω,
    rc2_disjoint_GMinus_RStar G_a ω, rc2_eq_sup_iSup G_a ω, ?_, ?_, ?_, ?_⟩
  · intro X hXsub hXne
    by_contra hlt; push Not at hlt; exact hgood_sparse ⟨X, hXsub, hXne, hlt⟩
  · intro j v hv
    by_contra hlt; push Not at hlt; exact hgood_deg ⟨j, v, hv, hlt⟩
  · intro j r v hv
    by_contra hlt; push Not at hlt; exact hgood_nbr ⟨j, r, v, hv, hlt⟩
  · intro j r s X hX
    have hX_le : X.card ≤ (A r).card := Finset.card_le_card hX
    by_cases hX0 : X.card = 0
    · simp only [hX0, Nat.cast_zero, mul_zero, zero_mul]
      exact Nat.cast_nonneg _
    · by_cases hXall : X.card = (A r).card
      · have hY0 : (A r \ X).card = 0 := by
          rw [Finset.card_sdiff_of_subset hX]; omega
        simp only [hY0, Nat.cast_zero, mul_zero]
        exact Nat.cast_nonneg _
      · by_cases hhalf : X.card ≤ (A r).card / 2
        · by_contra hlt; push Not at hlt
          exact hgood_vcut ⟨j, r, s, X.card, Finset.mem_Icc.mpr ⟨by omega, hhalf⟩, X,
            Finset.mem_powersetCard.mpr ⟨hX, rfl⟩, hlt⟩
        · let Y := A r \ X
          have hY_sub : Y ⊆ A r := Finset.sdiff_subset
          have hY_card : Y.card = (A r).card - X.card := Finset.card_sdiff_of_subset hX
          have hY_ge1 : 1 ≤ Y.card := by omega
          have hY_half : Y.card ≤ (A r).card / 2 := by omega
          have hgoodY : clusterDTilde m * (Y.card : ℝ) * ((A r \ Y).card : ℝ) ≤
              (virtCut (rc2RStar G_a ω j) (A r) (C s) Y : ℝ) := by
            by_contra hlt; push Not at hlt
            exact hgood_vcut ⟨j, r, s, Y.card, Finset.mem_Icc.mpr ⟨hY_ge1, hY_half⟩, Y,
              Finset.mem_powersetCard.mpr ⟨hY_sub, rfl⟩, hlt⟩
          have hvcomm : virtCut (rc2RStar G_a ω j) (A r) (C s) Y =
              virtCut (rc2RStar G_a ω j) (A r) (C s) X :=
            virtCut_comm (rc2RStar G_a ω j) (A r) (C s) X hX
          have hss : A r \ Y = X := Finset.sdiff_sdiff_eq_self hX
          rw [hvcomm, hss] at hgoodY
          linarith

end RandomChoice2

end Erdos184
