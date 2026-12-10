import Submission.HouseholderScale
import Submission.CloudInputs
import Submission.ExceptionalCover

/-! # The physical input to the projected-distance incidence bound

The fixed red label `(a,b)` has as its blue labels `(x,y)` those for which
`(a,x),(b,y)` are retained physical segments of equal length. In dimension
three we additionally require that no high motion contains both labels.
The exceptional term counts every pair removed in this second test.

The four hereditary physical tests use unscaled raw split secants, in
(target,source) order, and for points only the constant target reflection.
The two quantitative projection estimates below are independent of the
physical chart/metric. No finite graph or closure estimates need to be
supplied by a model-specific producer.
-/
noncomputable section
namespace Erdos1083.HouseholderRows
open MvPolynomial HouseholderWalls HouseholderEnergy HouseholderScale CloudCharge ExceptionalCover
open scoped Finset BigOperators Matrix

abbrev Label (X : Type*) := X × X
abbrev PairVar (m : ℕ) := Fin (m+1) ⊕ Fin (m+1)

variable {X γ ι : Type*} {k K : Type} [Field k] [Field K] [Algebra k K] {m : ℕ}

/-- A candidate blue label is a physical collision, not every split-null pair. -/
def candidates [Dist X] (Q : Finset X) (S : Finset (Label X)) (p : Label X) : Finset (Label X) := by
  classical exact (Q ×ˢ Q).filter fun q => (p.1,q.1) ∈ S ∧ (p.2,q.2) ∈ S ∧ dist p.1 q.1 = dist p.2 q.2

@[simp] theorem mem_candidates [Dist X] (Q : Finset X) (S : Finset (Label X)) (p q : Label X) :
    q ∈ candidates Q S p ↔ q ∈ Q ×ˢ Q ∧ (p.1,q.1) ∈ S ∧ (p.2,q.2) ∈ S ∧ dist p.1 q.1 = dist p.2 q.2 := by
  classical exact Finset.mem_filter

/-- True `unhit` quantifies over the full motion space, never only a sampled list. -/
def accepted [Dist X] (Q : Finset X) (S : Finset (Label X)) (act : γ → X → X) (High : γ → Prop)
    (p : Label X) : Finset (Label X) := by classical exact candidates Q S p ∩ unhit Q act High p

@[simp] theorem mem_accepted [Dist X] (Q : Finset X) (S : Finset (Label X))
    (act : γ → X → X) (High : γ → Prop) (p q : Label X) : q ∈ accepted Q S act High p ↔
    q ∈ unhit Q act High p ∧ (p.1,q.1) ∈ S ∧ (p.2,q.2) ∈ S ∧ dist p.1 q.1 = dist p.2 q.2 := by
  classical
  simp only [accepted,Finset.mem_inter,mem_candidates,mem_unhit]
  tauto

lemma accepted_unhit [Dist X] (Q : Finset X) (S : Finset (Label X))
    (act : γ → X → X) (High : γ → Prop) (p : Label X) : accepted Q S act High p ⊆ unhit Q act High p :=
  fun _ hq => ((mem_accepted _ _ _ _ _ _).mp hq).1

lemma accepted_subset [Dist X] (Q : Finset X) (S : Finset (Label X))
    (act : γ → X → X) (High : γ → Prop) (p : Label X) : accepted Q S act High p ⊆ candidates Q S p := by
  classical exact Finset.inter_subset_left

@[simp] lemma accepted_false [Dist X] (Q : Finset X) (S : Finset (Label X))
    (act : γ → X → X) (p : Label X) : accepted Q S act (fun _ => False) p = candidates Q S p := by
  ext q
  simp

/-- Full paired physical difference (target first). -/
abbrev raw (a b : ι → Site m k) (p z : ι) : PairVar m → k := Sum.elim (b z - b p) (a z - a p)

abbrev up (K : Type) [Field K] [Algebra k K] (a : Site m k) : Site m K := algebraMap k K ∘ a

abbrev visible (M : Matrix (Fin (m+1)) (Fin (m+1)) K) (a b : Site m k) : Site m K :=
  up K b - M *ᵥ (up K a)

abbrev projectedRay (M : Matrix (Fin (m+1)) (Fin (m+1)) K) (u : PairVar m → k) : Site m K :=
  visible M (u ∘ Sum.inr) (u ∘ Sum.inl)

theorem up_flip (b : Site m k) : up K (HouseholderWalls.flip b) = HouseholderWalls.flip (up K b) := by
  funext i
  refine Fin.cases ?_ (fun j => rfl) i
  exact map_neg _ _

theorem up_sub (a b : Site m k) : up K (a-b) = up K a - up K b := by
  funext i; exact map_sub _ _ _

theorem projectedRay_raw (M : Matrix (Fin (m+1)) (Fin (m+1)) K) (a b : ι → Site m k) (p z : ι) :
    projectedRay M (raw a b p z) = (up K (b z)-up K (b p)) - M *ᵥ (up K (a z)-up K (a p)) := by
  change up K (b z-b p) - M *ᵥ (up K (a z-a p)) = _
  rw [up_sub,up_sub]

/-- Projected point and *whole-line* estimates from the common-frame theorem.
The fixed type of physical tags `ι` avoids heterogeneous universe bookkeeping;
only finite subsets of tags occur in either estimate. -/
structure Projector (ι : Type*) (k : Type) [Field k] {K : Type} [Field K] [Algebra k K]
    (m q fee : ℕ) (M : Matrix (Fin (m+1)) (Fin (m+1)) K) : Prop where
  orth : Mᵀ * M = 1
  point : ∀ (E : Finset ι) (a b : ι → Site m k) (D s : ℕ), 0 < D → E.card ≤ D^(m+1) →
    s ≤ q*D → PointReg (K:=K) E a b s 1 → PointClip E a b D 1 →
    E.card ≤ fee * WallBasis.rankOn (fun i => visible M (a i) (b i)) E D
  ray : ∀ (E : Finset ι) (u : ι → PairVar m → k) (D s mult : ℕ), 0 < D → s ≤ q*D →
    RayReg (K:=K) E u s D mult → RayClip E u D mult → ∀ f : MvPolynomial (Fin (m+1)) K,
    f ≠ 0 → f.totalDegree ≤ D → (∀ i ∈ E, onRay (projectedRay M (u i)) f = 0) →
    E.card ≤ (fee*mult)*D^m

/-- The common physical hypotheses at the *one* test scale. These only
involve the algebraic presentation of the real constants; in particular they
have no generic prime/jet assumptions and mention no orientation matrix. -/
structure Tests (K : Type) [Field K] [Algebra k K]
    (U : Finset ι) (R : ι → Finset ι) (a b : ι → Site m k) (D q mult : ℕ) : Prop where
  ptReg : ∃ s ≤ q*D, PointReg (K:=K) U a (HouseholderWalls.flip ∘ b) s 1
  ptClip : PointClip U a (HouseholderWalls.flip ∘ b) D 1
  rayReg : ∀ p ∈ U, ∃ s ≤ q*(2*D+1), RayReg (K:=K) (R p) (raw a b p) s (2*D+1) mult
  rayClip : ∀ p ∈ U, RayClip (R p) (raw a b p) (2*D+1) mult

/-- Heredity of the physical hypotheses lets the projector be run anew on
an arbitrary target set, *after* the wall has been chosen. -/
theorem Tests.bounds {U : Finset ι} {R : ι → Finset ι} {a b : ι → Site m k} {D q mult fee : ℕ}
    {M : Matrix (Fin (m+1)) (Fin (m+1)) K} (h : Tests K U R a b D q mult)
    (law : Projector ι k m q fee M) (hD : 0 < D) (size : U.card ≤ D^(m+1)) :
    PointRanks U M (up K ∘ a) (up K ∘ b) fee D ∧
      AngularCap U M (up K ∘ a) (up K ∘ b) (fun z t => t ∈ R z) (2*D+1) ((fee*mult)*(2*D+1)^m) := by
  constructor
  · intro E hE
    obtain ⟨s,hs,hr⟩ := h.ptReg
    have h1 : PointReg (K:=K) E a (HouseholderWalls.flip ∘ b) s 1 :=
      fun V hV => hr V (hV.trans hE)
    have h2 : PointClip E a (HouseholderWalls.flip ∘ b) D 1 := fun V hV => h.ptClip V (hV.trans hE)
    have H := law.point E a (HouseholderWalls.flip ∘ b) D s hD ((Finset.card_le_card hE).trans size) hs h1 h2
    change E.card ≤ fee * WallBasis.rankOn (fun i => HouseholderWalls.flip (up K (b i)) - M *ᵥ (up K (a i))) E D
    simpa only [Function.comp_apply,visible,up_flip] using H
  · intro p hp E _hE hR f hf hd hz
    have hER : E ⊆ R p := fun t ht => hR t ht
    obtain ⟨s,hs,hr⟩ := h.rayReg p hp
    apply law.ray E (raw a b p) (2*D+1) s mult (by omega) hs
      (fun V hV => hr V (hV.trans hER)) (fun V hV => h.rayClip p hp V (hV.trans hER)) f hf hd
    intro i hi
    simpa only [projectedRay_raw,Function.comp_apply] using hz i hi

/-- The costed list produced by `FilteredTail.cover`; a high predicate can be
identically false even when the motion type itself is nonempty. -/
def Cover (Q : Finset X) (act : γ → X → X) (High : γ → Prop) (B : ℝ) : Prop :=
  ∃ G : Finset γ, (∑ g ∈ G, ((matchLabels Q act g).card:ℝ)^2) ≤ B ∧
    ∀ p ∈ Q ×ˢ Q, ∀ t ∈ Q ×ˢ Q, t ∈ unhit Q act High p ∨
      ∃ g ∈ G, p ∈ matchLabels Q act g ∧ t ∈ matchLabels Q act g

lemma Cover.of_list {Q : Finset X} {act : γ → X → X} {High : γ → Prop} {B : ℝ}
    (h : ∃ G : Finset γ, (∀ g ∈ G, High g) ∧ (∑ g ∈ G, ((matchLabels Q act g).card:ℝ)^2) ≤ B ∧
      ∀ p ∈ Q ×ˢ Q, ∀ t ∈ Q ×ˢ Q, t ∈ unhit Q act High p ∨
        ∃ g ∈ G, p ∈ matchLabels Q act g ∧ t ∈ matchLabels Q act g) : Cover Q act High B := by
  obtain ⟨G,_,h⟩ := h; exact ⟨G,h⟩

lemma Cover.of_moment (Q : Finset X) (act : γ → X → X) (T B : ℝ)
    (hm : ∀ G : Finset γ, (∑ g ∈ G with T ≤ (mass Q Q (act g):ℝ), (mass Q Q (act g):ℝ)^2) ≤ B) :
    Cover Q act (highAt Q act T) B := .of_list (cover_at Q act T B hm)

lemma Cover.no_high (Q : Finset X) (act : γ → X → X) (B : ℝ) (hB : 0 ≤ B) : Cover Q act (fun _ => False) B := by
  refine ⟨∅,by simpa using hB,?_⟩
  intro p _ t ht
  exact Or.inl (by simpa using ht)

private theorem normSq_up (v : Site m k) : normSq (up K v) = algebraMap k K (normSq v) := by
  simp [up,normSq,map_sum,map_pow]

lemma normSq_up_of_eqDist {a b a' b' : Site m k} (h : EqDist a b a' b') :
    normSq (up K b' - up K b) = normSq (up K a' - up K a) := by
  have he : normSq (b'-b) = normSq (a'-a) := by
    unfold normSq
    simpa only [Pi.sub_apply,sub_sq_comm (b' _) (b _),sub_sq_comm (a' _) (a _)] using h.symm
  rw [← up_sub,← up_sub,normSq_up,normSq_up,he]

section Physical
variable [MetricSpace X]

/-- Full conversion on a fixed subcloud, retaining the exact cost of the
exceptional graph list. No compatibility between the two kinds of geometric
deletions needs to be assumed: collisions of `S` are automatically candidates. -/
theorem exists_ranked {m q fee mult D : ℕ} {Q : Finset X} {S : Finset (Label X)}
    {M : Matrix (Fin (m+1)) (Fin (m+1)) K} (law : Projector (Label X) k m q fee M)
    (hD : 0 < D) (size : Q.card^2 ≤ D^(m+1))
    (act : γ → X → X) (High : γ → Prop) (a b : Label X → Site m k)
    (h : Tests K (Q ×ˢ Q) (accepted Q S act High) a b D q mult)
    (hS : S ⊆ Q.offDiag)
    (eqd : ∀ p ∈ Q ×ˢ Q, ∀ t ∈ Q ×ˢ Q, dist p.1 t.1 = dist p.2 t.2 → EqDist (a p) (b p) (a t) (b t))
    {B : ℝ} (ev : Cover Q act High B) :
    ∃ w : Ranked Q γ K m D, w.S = S ∧ w.k = fee ∧ w.b = (fee*mult)*(2*D+1)^m ∧
      ((∑ g ∈ w.E, (w.C g).card^2 : ℕ):ℝ) ≤ B := by
  classical
  obtain ⟨G,hcost,hcover⟩ := ev
  obtain ⟨hpt,hra⟩ := h.bounds law hD (by simpa only [Finset.card_product,← sq] using size)
  let w : Ranked Q γ K m D :=
    { S := S, hS := hS, R := accepted Q S act High, E := G, C := matchLabels Q act,
      M := M, hM := law.orth, x := up K ∘ a, y := up K ∘ b,
      k := fee, b := (fee*mult)*(2*D+1)^m, points := hpt, rays := hra,
      equal := by
        intro p hp t ht hpt
        exact normSq_up_of_eqDist (eqd p hp t ht ((mem_accepted ..).mp hpt).2.2.2),
      cover := by
        intro p hp t ht he
        have hpQ := Finset.mem_offDiag.mp (hS hp)
        have htQ := Finset.mem_offDiag.mp (hS ht)
        have H := hcover (p.1,t.1) (Finset.mem_product.mpr ⟨hpQ.1,htQ.1⟩)
          (p.2,t.2) (Finset.mem_product.mpr ⟨hpQ.2.1,htQ.2.1⟩)
        rcases H with h|h
        · left; exact (mem_accepted ..).mpr ⟨h,hp,ht,he⟩
        · exact Or.inr h }
  exact ⟨w,rfl,rfl,rfl,by dsimp [w]; exact_mod_cast hcost⟩

/-- A uniform numerical allowance, independent of the cloud size or the degree. -/
def allowance (A fee mult : ℕ) : ℝ := 4*(A:ℝ)^2 + (fee:ℝ)*((mult:ℝ)+1) + 1

lemma allowance_nonneg (A fee mult : ℕ) : 0 ≤ allowance A fee mult := by
  unfold allowance; positivity

/-- The true high/low dichotomy plus `|Q|² ≤ 4|S|` on the retained cloud
suffice at the original size `n`. This supplies the existential payload
in `HouseholderScale.RankProfile`, using only the fixed constant `allowance`.
For dimensions ≥4 use `High := fun _ => False`, `Cover.no_high`. -/
theorem exists_control {m q fee mult n A : ℕ} {ξ : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hξ : 0 ≤ ξ)
    {Q : Finset X} {S : Finset (Label X)} {M : Matrix (Fin (m+1)) (Fin (m+1)) K}
    (law : Projector (Label X) k m q fee M) (act : γ → X → X) (High : γ → Prop)
    (a b : Label X → Site m k) (h : Tests K (Q ×ˢ Q) (accepted Q S act High) a b (degree m n ξ) q mult)
    (hS : S ⊆ Q.offDiag) (dense : Q.card^2 ≤ 4*S.card) (hli : n ≤ A*Q.card) (hle : Q.card ≤ n)
    (eqd : ∀ p ∈ Q ×ˢ Q, ∀ t ∈ Q ×ˢ Q, dist p.1 t.1 = dist p.2 t.2 → EqDist (a p) (b p) (a t) (b t))
    (ev : Cover Q act High ((n:ℝ)^(4-alpha m+ξ))) :
    ∃ w : Ranked Q γ K m (degree m n ξ), Control w n ξ (allowance A fee mult) := by
  have size : Q.card^2 ≤ (degree m n ξ)^(m+1) :=
    (Nat.pow_le_pow_left hle 2).trans (size_le_degree hm hn hξ).1
  have hD : 0 < degree m n ξ := (degree_bounds hn hξ).1
  obtain ⟨w,hws,hwk,hwb,hcost⟩ := exists_ranked law hD size act High a b h hS eqd ev
  have hd : n^2 ≤ (4*A^2)*S.card := calc
    _ ≤ (A*Q.card)^2 := Nat.pow_le_pow_left hli _
    _ = A^2 * Q.card^2 := mul_pow ..
    _ ≤ A^2*(4*S.card) := Nat.mul_le_mul_left _ dense
    _ = _ := by ring
  have hd' : (n:ℝ)^2 ≤ (S.card:ℝ)*(4*(A:ℝ)^2) := by
    rw [mul_comm]; exact_mod_cast hd
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hco : allowance A fee mult ≤ allowance A fee mult*(n:ℝ)^ξ :=
    le_mul_of_one_le_right (allowance_nonneg ..) (Real.one_le_rpow hn1 hξ)
  have hd0 : 4*(A:ℝ)^2 ≤ allowance A fee mult := by
    unfold allowance; linarith only [show 0 ≤ (fee:ℝ)*((mult:ℝ)+1) by positivity, sq_nonneg (A:ℝ)]
  have hf0 : (fee:ℝ) ≤ allowance A fee mult := by
    unfold allowance; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) fee) (Nat.cast_nonneg (α:=ℝ) mult)]
  have hfm : (fee:ℝ)*(mult:ℝ) ≤ allowance A fee mult := by
    unfold allowance; nlinarith [sq_nonneg (A:ℝ)]
  have h1 : (1:ℝ) ≤ allowance A fee mult := by
    unfold allowance; linarith only [show 0 ≤ (fee:ℝ)*((mult:ℝ)+1) by positivity, sq_nonneg (A:ℝ)]
  refine ⟨w,⟨?_,?_,?_,?_⟩⟩
  · rw [hws]
    exact hd'.trans (mul_le_mul_of_nonneg_left (hd0.trans hco) (by positivity))
  · rw [hwk]; exact hf0.trans hco
  · rw [hwb]; push_cast
    exact mul_le_mul_of_nonneg_right (hfm.trans hco) (by positivity)
  · exact hcost.trans (le_mul_of_one_le_left (by positivity) h1)

end Physical
end Erdos1083.HouseholderRows
