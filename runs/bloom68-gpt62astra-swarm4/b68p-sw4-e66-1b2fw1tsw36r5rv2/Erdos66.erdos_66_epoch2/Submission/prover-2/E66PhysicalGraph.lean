import Submission.E66PhysicalUniform

/-!
# Deterministic far incidence bound on ordinary sites

Fix the target `n`, a left and a right macro/tag/table row, a width-`w` common grid of
`N` slots, and erased old tests `del`. `Comparison.candidates` is a set of **natural first
summands**, with actual `P.allowedAt` on `n-a` and every nonerased physical test on `a`.

`Cover` is a geometric path/cycle certificate, not a count or a peeling oracle. It can
be supplied for arbitrary partial matchings. An optional edge per path may be entirely
absent; the two sides propagate from opposite ends. Old pairs of small tests can form one
path edge; halves of an inverted new wide input can anchor different paths. Every cycle
must consist of actual nonerased uniform-width field tests satisfying the signed product
condition. Only grid slots below the old top require coverage.

`Cover.ncard_candidates` has no dependence on the macro values, target, tags, offsets,
field sizes or cut positions other than the displayed wrapper cap `U`. -/
noncomputable section
namespace E66PhysicalGraph.Comparison
open E66Layout
variable {G : Comparison}

inductive Block (G : Comparison) where
  | path (A : G.Path)
  | cycle (C : G.Cycle)

namespace Block

def Position : G.Block → Type
  | .path A => Fin (A.len+1)
  | .cycle C => Fin C.len ⊕ Fin C.len

instance positionFintype (B : G.Block) : Fintype B.Position := by
  cases B <;> unfold Position <;> infer_instance

def loc (B : G.Block) : B.Position → G.V := match B with
  | .path A => A.v
  | .cycle C => Sum.elim C.x C.y

def Data : G.Block → Type
  | .path A => A.Labels
  | .cycle C => Fin C.len → G.K

instance dataFinite (B : G.Block) : Finite B.Data := by cases B <;> unfold Data <;> infer_instance

def obs (B : G.Block) : ℕ → B.Data := match B with
  | .path A => A.obs
  | .cycle C => C.obs

def Good (U : ℕ) : G.Block → Prop
  | .path A => A.Good U
  | .cycle C => C.Good

theorem recover (B : G.Block) {U : ℕ} (g : B.Good U) {c : G.Chart} {a b}
    (ha : a ∈ G.fiber c) (hb : b ∈ G.fiber c) (he : B.obs a = B.obs b) (p : B.Position) :
    (G.pair (B.loc p) a).1 = (G.pair (B.loc p) b).1 := by
  cases B with
  | path A => exact congrArg Prod.fst (congrFun he p)
  | cycle C => cases p with
    | inl i => exact (C.recover g ha hb he i).1
    | inr i => exact (C.recover g ha hb he i).2

theorem count (B : G.Block) {U : ℕ} (hu : 0 < U) (g : B.Good U) (c : G.Chart) :
    (B.obs '' G.fiber c).ncard ≤ (2*U)^(4*Fintype.card B.Position) := by
  cases B with
  | path A =>
    apply (A.count hu g c).trans
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by omega)
    change 2*(A.len+2) ≤ 4*Fintype.card (Fin (A.len+1)); simp; omega
  | cycle C =>
    apply (C.count g c).trans
    apply (Nat.pow_le_pow_left (by omega : 2 ≤ 2*U) _).trans
    apply Nat.pow_le_pow_right (by omega)
    change C.len ≤ 4*Fintype.card (Fin C.len ⊕ Fin C.len); simp; omega

end Block

/-- Incidence positions may have arbitrary finite component names. Injection is just absence
of repeated vertices (not an assumption about solutions); `cover` need not visit high slots. -/
structure Cover (G : Comparison) (J : Type*) where
  part : J → G.Block
  disjoint : Function.Injective (fun z : (Σ i, (part i).Position) => (part z.1).loc z.2)
  cover : ∀ j : G.V, G.top ≤ (G.slot j).start ∨ ∃ i p, (part i).loc p = j

namespace Cover
variable {J : Type*} [Fintype J] (D : G.Cover J)

theorem slots_le : (∑ j, Fintype.card (D.part j).Position) ≤ G.N := by
  simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_le_of_injective _ D.disjoint

theorem fiber_count {U : ℕ} (hu : 0 < U) (hfit : G.top ≤ G.N*G.w) (g : ∀ j, (D.part j).Good U)
    (c : G.Chart) : (G.fiber c).ncard ≤ (2*U)^(4*G.N) := by
  calc
    _ ≤ ∏ j, ((D.part j).obs '' G.fiber c).ncard := by
      apply E66LinkCount.ncard_le_component_prod (G.fiber c) (fun j => (D.part j).obs)
        (fun j => (D.part j).obs '' G.fiber c) (fun j _ ha => ⟨_,ha,rfl⟩)
      intro a ha b hb he
      apply eq_of_grid hfit ha.1 hb.1
      intro v
      obtain hi | ⟨j,p,rfl⟩ := D.cover v
      · exact (fiber_above ha hb _ hi).1
      · exact (D.part j).recover (g j) ha hb (he j) p
    _ ≤ ∏ j, (2*U)^(4*Fintype.card (D.part j).Position) := Finset.prod_le_prod' (fun j _ => (D.part j).count hu (g j) c)
    _ ≤ _ := by
      rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
      exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 4 D.slots_le)

/-- The unsimplified physical bound exposes the two chart costs. `U` need only bound
wrappers at tested path/anchor widths; the width-`w` grid wrapper factor is displayed. -/
theorem raw_bound {U : ℕ} (hu : 0 < U) (hfit : G.top ≤ G.N*G.w) (g : ∀ j, (D.part j).Good U) :
    G.candidates.ncard ≤ 2*(16*wrappers G.P G.w)^G.N * (2*U)^(4*G.N) := by
  have h := E66LinkCount.ncard_le_image_mul_fiber G.candidates G.chart _
    (fun c _ => D.fiber_count hu hfit g c) G.candidates_finite
  apply h.trans
  apply Nat.mul_le_mul_right
  simpa only [Nat.card_eq_fintype_card, card_chart] using (G.chart '' G.candidates).ncard_le_card

/-- Uniform ordinary-incidence count, *including erased old tests*. In particular there
is no cost for a raw field digit at a deleted monitor. `U` is a cap on pads times repeats. -/
theorem ncard_candidates {U : ℕ} (hu : 0 < U) (hw : wrappers G.P G.w ≤ U)
    (hfit : G.top ≤ G.N*G.w) (g : ∀ j, (D.part j).Good U) :
    G.candidates.ncard ≤ (2*U)^(8*G.N+1) := by
  have hW : 16*wrappers G.P G.w ≤ (2*U)^4 := calc
    _ ≤ 16*U := Nat.mul_le_mul_left _ hw
    _ ≤ 16*U^4 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
    _ = _ := by ring
  apply (D.raw_bound hu hfit g).trans
  calc
    _ ≤ ((2*U)*((2*U)^4)^G.N) * (2*U)^(4*G.N) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hW _))
    _ = _ := by rw [← pow_mul, Nat.mul_assoc, ← pow_add, mul_comm (2*U), ← pow_succ]; congr 1; omega

/-- Direct finset version for arbitrary spans/cuts: only the actual passing sites in `S`
are counted. `Pass` at the old end checks physical links in `links \\ del`, not `allowedAt`
with a guessed replacement offset. -/
theorem card_span {U : ℕ} (hu : 0 < U) (hw : wrappers G.P G.w ≤ U)
    (hfit : G.top ≤ G.N*G.w) (g : ∀ j, (D.part j).Good U) (S : Finset ℕ)
    (hS : ∀ a ∈ S, G.Pass a) : S.card ≤ (2*U)^(8*G.N+1) := by
  simpa only [Set.ncard_coe_finset] using (Set.ncard_le_ncard (s := (S : Set ℕ)) hS G.candidates_finite).trans
    (D.ncard_candidates hu hw hfit g)

/-- In particular, filter any supplied span by the two literal `P.allowedAt` predicates,
including the macro addresses and the `a ≤ n` guard on ordinary subtraction. -/
theorem card_allowedAt {U : ℕ} (hu : 0 < U) (hw : wrappers G.P G.w ≤ U)
    (hfit : G.top ≤ G.N*G.w) (g : ∀ j, (D.part j).Good U) (span : Finset ℕ) :
    letI := Classical.propDecidable
    (span.filter fun a => a ≤ G.n ∧ G.old.atAddr G.P a ∧ G.new.atAddr G.P (G.n-a) ∧
      G.P.allowedAt G.old.τ G.old.t a ∧ G.P.allowedAt G.new.τ G.new.t (G.n-a)).card ≤ (2*U)^(8*G.N+1) := by
  classical
  apply D.card_span hu hw hfit g
  intro a ha
  simp only [Finset.mem_filter] at ha
  obtain ⟨_,hl,ho,hn,h,h'⟩ := ha
  exact G.pass_of_allowedAt hl ho hn h h'

/-- Literal erased-row version for a finite interval or any subset of an interval. On old
links the tested expression uses the site's *own* macro and tag, exactly as in `allowedAt`.
Fixed addresses are used by the proof, not substituted in the site predicate. -/
theorem card_erasedAt {U : ℕ} (hu : 0 < U) (hw : wrappers G.P G.w ≤ U)
    (hfit : G.top ≤ G.N*G.w) (g : ∀ j, (D.part j).Good U) (span : Finset ℕ) :
    letI := Classical.propDecidable
    (span.filter fun a => a ≤ G.n ∧ G.old.atAddr G.P a ∧ G.new.atAddr G.P (G.n-a) ∧
      (∀ e ∈ G.kept, G.P.curve G.old.τ G.old.t (G.P.idx G.old.t a)
        (G.P.tag G.old.t a) e (G.P.dat e.xs a) (G.P.dat e.ys a)) ∧
      G.P.allowedAt G.new.τ G.new.t (G.n-a)).card ≤ (2*U)^(8*G.N+1) := by
  classical
  apply D.card_span hu hw hfit g
  intro a ha
  simp only [Finset.mem_filter] at ha
  obtain ⟨_,hl,ho,hn,h,h'⟩ := ha
  rw [ho.1, ho.2] at h
  exact ⟨hl,ho,hn,(fun e he => h e he),h'⟩

end Cover

end E66PhysicalGraph.Comparison
