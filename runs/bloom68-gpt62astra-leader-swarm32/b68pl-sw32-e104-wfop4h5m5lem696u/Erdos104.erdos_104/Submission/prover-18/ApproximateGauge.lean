import FormalConjecturesUtil

/-!
# Approximate valuation-vector differences and short multiplicative gauges

A positive-density family of three-site marks need not have bounded shadow
*diameter*. A dense subfamily nevertheless lies within distance two of a
single root. The gauges below are explicit products of two observed ratios.
-/

namespace Erdos104.ApproximateGauge

open Finset

/-- Many genuine records share a common two-step root through the second site.
This is a pair-codegree statement, not a hypothesis on all graph triangles. -/
theorem pivot {I E : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (A B : E → I) (J : Finset E) (K : ℕ)
    (cap : ∀ a b : I, (J.filter (fun e ↦ B e = b ∧ A e = a)).card ≤ K) :
    ∃ r : I, ∃ F ⊆ J, J.card^2 ≤ K * (Fintype.card I)^2 * F.card ∧
      ∀ e ∈ F, ∃ d ∈ J, A d = r ∧ B d = B e := by
  classical
  let S (b : I) := J.filter (fun e ↦ B e = b)
  let N (b : I) := (S b).image A
  let F (r : I) := J.filter (fun e ↦ r ∈ N (B e))
  let n := Fintype.card I
  have hdeg (b : I) : (S b).card ≤ K * (N b).card := by
    refine Finset.card_le_mul_card_image (S b) K ?_
    intro a _
    simpa [S, Finset.filter_filter] using cap a b
  have hsum : ∑ b, (S b).card = J.card := by
    simpa [S] using Finset.sum_card_fiberwise_eq_card_filter J Finset.univ B
  have hcount : ∑ b, (S b).card * (N b).card = ∑ e ∈ J, (N (B e)).card := by
    have ht := Finset.sum_fiberwise J B (fun e => (N (B e)).card)
    rw [← ht]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [show (J.filter fun e ↦ B e = b) = S b by rfl]
    have he : ∀ e ∈ S b, (N (B e)).card = (N b).card := fun e h ↦ by
      rw [(Finset.mem_filter.mp h).2]
    rw [Finset.sum_congr rfl he]
    simp
  have hF : ∑ r, (F r).card = ∑ e ∈ J, (N (B e)).card := by
    simp only [F, Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  obtain ⟨r,_,hr⟩ := Finset.exists_max_image Finset.univ (fun r ↦ (F r).card) Finset.univ_nonempty
  refine ⟨r, F r, Finset.filter_subset .., ?_, ?_⟩
  · calc
      J.card^2 = (∑ b, (S b).card)^2 := by rw [hsum]
      _ ≤ n * ∑ b, (S b).card^2 := by simpa [n] using
        (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun b ↦ (S b).card))
      _ ≤ n * ∑ b, (S b).card * (K * (N b).card) := by
        gcongr with b
        rw [pow_two]
        gcongr
        exact hdeg _
      _ = n*K*∑ r, (F r).card := by
        rw [hF, ← hcount]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun b _ ↦ by ring)
      _ ≤ n*K*∑ _ : I, (F r).card := by
        exact Nat.mul_le_mul_left _ (Finset.sum_le_sum hr)
      _ = K*(Fintype.card I)^2*(F r).card := by simp [n]; ring
  · intro e he
    have h := (Finset.mem_filter.mp he).2
    have h' := Finset.mem_image.mp h
    obtain ⟨d,hd,hda⟩ := h'
    exact ⟨d, (Finset.mem_filter.mp hd).1, hda, (Finset.mem_filter.mp hd).2⟩

/-- Markov trimming of poor records while keeping at least half of all marks. -/
theorem filter_half {E : Type*} (J : Finset E) (cost : E → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hc : ∀ e ∈ J, 0 ≤ cost e)
    (h : 2 * ∑ e ∈ J, cost e ≤ ρ * J.card) :
    J.card ≤ 2 * (J.filter fun e ↦ cost e ≤ ρ).card := by
  classical
  let bad := J.filter fun e ↦ ρ < cost e
  have hbad : (bad.card:ℝ)*ρ ≤ ∑ e ∈ J, cost e := by
    calc
      _ = ∑ _ ∈ bad, ρ := by simp
      _ ≤ ∑ e ∈ bad, cost e := Finset.sum_le_sum fun _ he => (Finset.mem_filter.mp he).2.le
      _ ≤ ∑ e ∈ J, cost e := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        fun e he _ ↦ hc e he
  have hb : 2*bad.card ≤ J.card := by
    exact_mod_cast (le_of_mul_le_mul_right
      (show (2*(bad.card:ℝ))*ρ ≤ (J.card:ℝ)*ρ by linarith) hρ)
  have hj := Finset.card_filter_add_card_filter_not (s:=J) (p:=fun e ↦ ρ < cost e)
  simp only [not_lt] at hj
  change 2*(J.filter fun e ↦ ρ < cost e).card ≤ _ at hb
  omega

section Gain

variable {P G : Type*} [CommGroup G]

/-- Finite total error of an additive valuation-vector prediction for a gain.
`v` is supplied with the additive-on-products law in the theorems below. -/
def error (S : Finset P) (v : P → G → ℝ) (x : G) (d : P → ℝ) : ℝ :=
  ∑ s ∈ S, |v s x - d s|

lemma error_mul (S : Finset P) (v : P → G → ℝ) (hmul : ∀ s x y, v s (x*y) = v s x + v s y)
    (x y : G) (a b : P → ℝ) : error S v (x*y) (a+b) ≤ error S v x a + error S v y b := by
  simp only [error, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [hmul, Pi.add_apply, show v s x+v s y-(a s+b s) = (v s x-a s)+(v s y-b s) by ring]
  exact abs_add_le ..

private lemma vdiv (v : P → G → ℝ) (hmul : ∀ s x y, v s (x*y)=v s x+v s y)
    (s : P) (x y : G) : v s (x/y) = v s x - v s y := by
  have h := hmul s (x/y) y
  rw [div_mul_cancel] at h
  linarith

lemma error_div (S : Finset P) (v : P → G → ℝ) (hmul : ∀ s x y, v s (x*y) = v s x + v s y)
    (x y : G) (a b : P → ℝ) : error S v (x/y) (a-b) ≤ error S v x a + error S v y b := by
  simp only [error, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [vdiv v hmul, Pi.sub_apply, show v s x-v s y-(a s-b s) = (v s x-a s)-(v s y-b s) by ring]
  exact abs_sub _ _

/-- The output gauges in the two-step pocket belong to the original group,
not to its possibly much bigger group of all valuation vectors. They can be
chosen among products of just two observed gains. -/
theorem actual_gauges {I E : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (site : E → Fin 3 → I) (u : E → Fin 3 → G) (J : Finset E) (K : ℕ)
    (S : Finset P) (v : P → G → ℝ) (hmul : ∀ s x y, v s (x*y)=v s x+v s y)
    (d : I → P → ℝ) {ρ : ℝ}
    (cap : ∀ a b : I, (J.filter (fun e ↦ site e 1 = b ∧ site e 0 = a)).card ≤ K)
    (good : ∀ e ∈ J, ∀ a b : Fin 3,
      error S v (u e a/u e b) (d (site e a)-d (site e b)) ≤ ρ) :
    ∃ F ⊆ J, J.card^2 ≤ K * (Fintype.card I)^2 * F.card ∧
      ∃ γ : I → G, (∀ i, γ i = 1 ∨ ∃ e ∈ J, ∃ f ∈ J, ∃ s : Fin 3,
        γ i = (u e s/u e 1)*(u f 1/u f 0)) ∧
      ∀ e ∈ F, ∀ s t : Fin 3, error S v ((u e s/u e t)/(γ (site e s)/γ (site e t))) 0 ≤ 5*ρ := by
  classical
  obtain ⟨r,F,hF,hcard,hp⟩ := pivot (fun e ↦ site e 0) (fun e ↦ site e 1) J K cap
  let Active (i : I) := ∃ e ∈ F, ∃ s : Fin 3, site e s = i
  let Rep (i : I) (g : G) := g = 1 ∨ ∃ e ∈ J, ∃ f ∈ J, ∃ s : Fin 3,
    g=(u e s/u e 1)*(u f 1/u f 0)
  have ex (i : I) : ∃ g : G, Rep i g ∧ (Active i → error S v g (d i-d r) ≤ 2*ρ) := by
    by_cases hi : Active i
    · obtain ⟨e,he,s,hs⟩ := hi
      obtain ⟨f,hf,hr,hb⟩ := hp e he
      refine ⟨_, Or.inr ⟨e,hF he,f,hf,s,rfl⟩, fun _ ↦ ?_⟩
      have h := error_mul S v hmul (u e s/u e 1) (u f 1/u f 0)
        (d (site e s)-d (site e 1)) (d (site f 1)-d (site f 0))
      apply (show _ ≤ error S v (u e s/u e 1) (d (site e s)-d (site e 1)) +
        error S v (u f 1/u f 0) (d (site f 1)-d (site f 0)) from ?_).trans
        (by linarith [good e (hF he) s 1, good f hf 1 0])
      convert h using 2
      rw [hs,hr,hb]
      abel
    · exact ⟨1, Or.inl rfl, fun h ↦ (hi h).elim⟩
  choose γ hγ hg using ex
  refine ⟨F,hF,hcard,γ,hγ,?_⟩
  intro e he s t
  have hsg := hg (site e s) ⟨e,he,s,rfl⟩
  have htg := hg (site e t) ⟨e,he,t,rfl⟩
  have hdiv := error_div S v hmul (γ (site e s)) (γ (site e t))
    (d (site e s)-d r) (d (site e t)-d r)
  rw [show (d (site e s)-d r)-(d (site e t)-d r) = d (site e s)-d (site e t) by abel] at hdiv
  have hout := error_div S v hmul (u e s/u e t) (γ (site e s)/γ (site e t))
    (d (site e s)-d (site e t)) (d (site e s)-d (site e t))
  rw [sub_self] at hout
  linarith [good e (hF he) s t]

/-- Combined trimming and gauge theorem, from a sum of nonnegative per-record
budgets. Keeping just high intrinsic-height records before this operation is
allowed: every output record belongs to the input family. -/
theorem from_total {I E : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (site : E → Fin 3 → I) (u : E → Fin 3 → G) (J : Finset E) (K : ℕ)
    (S : Finset P) (v : P → G → ℝ) (hmul : ∀ s x y, v s (x*y)=v s x+v s y)
    (d : I → P → ℝ) (cost : E → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (cap : ∀ a b : I, (J.filter (fun e ↦ site e 1 = b ∧ site e 0 = a)).card ≤ K)
    (total : 2*∑ e ∈ J, cost e ≤ ρ*J.card)
    (dom : ∀ e ∈ J, ∀ a b : Fin 3,
      error S v (u e a/u e b) (d (site e a)-d (site e b)) ≤ cost e) :
    ∃ F ⊆ J, J.card^2 ≤ 4*K*(Fintype.card I)^2*F.card ∧
      ∃ γ : I → G, (∀ i, γ i = 1 ∨ ∃ e ∈ J, ∃ f ∈ J, ∃ s : Fin 3,
        γ i = (u e s/u e 1)*(u f 1/u f 0)) ∧
      ∀ e ∈ F, ∀ s t : Fin 3, error S v ((u e s/u e t)/(γ (site e s)/γ (site e t))) 0 ≤ 5*ρ := by
  classical
  let J' := J.filter (fun e ↦ cost e ≤ ρ)
  have hJ : J' ⊆ J := Finset.filter_subset ..
  have hc : ∀ e ∈ J, 0 ≤ cost e := by
    intro e he
    apply le_trans _ (dom e he 0 1)
    exact sum_nonneg (fun _ _ ↦ abs_nonneg _)
  have hhalf : J.card ≤ 2*J'.card := filter_half J cost hρ hc total
  have cap' (a b : I) : (J'.filter fun e ↦ site e 1=b ∧ site e 0=a).card ≤ K :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hJ)).trans (cap a b)
  obtain ⟨F,hF,hcount,γ,hγ,he⟩ := actual_gauges site u J' K S v hmul d cap'
    (fun e hj a b ↦ (dom e (hJ hj) a b).trans (Finset.mem_filter.mp hj).2)
  refine ⟨F,hF.trans hJ, ?_,γ,?_,he⟩
  · calc
      J.card^2 ≤ (2*J'.card)^2 := Nat.pow_le_pow_left hhalf 2
      _ = 4*(J'.card^2) := by ring
      _ ≤ _ := by linarith
  · intro i
    rcases hγ i with h | ⟨e,he',f,hf',s,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨e,hJ he',f,hJ hf',s,h⟩

end Gain

/-- Total (both signs) size of an integer divisor. -/
noncomputable def mass {P : Type*} (D : P →₀ ℤ) : ℝ := ∑ p ∈ D.support, |(D p : ℝ)|

/-- Geometric pole height, expressed using only the finite integer divisor. -/
noncomputable def poleMass {P : Type*} (D : P →₀ ℤ) : ℝ := ∑ p ∈ D.support, max 0 (-(D p : ℝ))

private lemma mass_eq_of_enlarge {P : Type*} {S : Finset P} {D : P →₀ ℤ} (hS : D.support ⊆ S) :
    mass D = ∑ p ∈ S, |(D p : ℝ)| := by
  refine Finset.sum_subset hS fun p _ hp ↦ ?_
  simp only [Finsupp.mem_support_iff, not_not] at hp
  rw [hp]
  simp

lemma poleMass_le_mass {P : Type*} (D : P →₀ ℤ) : poleMass D ≤ mass D :=
  Finset.sum_le_sum fun i _ ↦ max_le (abs_nonneg _) (neg_le_abs (D i : ℝ))

/-- Version on all places with no prescribed finite place set. The input
`divisor` may be the principal divisor map on the multiplicative group of a
function field (or on a subgroup of its units). The integrated approximation
error delivers actual gauges whose residual gains have small pole heights. -/
theorem divisor_gauges {I E P G : Type*} [Fintype I] [Nonempty I] [DecidableEq I] [CommGroup G]
    (site : E → Fin 3 → I) (u : E → Fin 3 → G) (J : Finset E) (K : ℕ)
    (divisor : G → (P →₀ ℤ)) (hdiv : ∀ x y, divisor (x*y)=divisor x+divisor y)
    (d : I → P →₀ ℤ) (cost : E → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (cap : ∀ a b : I, (J.filter (fun e ↦ site e 1 = b ∧ site e 0 = a)).card ≤ K)
    (total : 2*∑ e ∈ J, cost e ≤ ρ*J.card)
    (dom : ∀ e ∈ J, ∀ a b : Fin 3,
      mass (divisor (u e a/u e b) - (d (site e a)-d (site e b))) ≤ cost e) :
    ∃ F ⊆ J, J.card^2 ≤ 4*K*(Fintype.card I)^2*F.card ∧
      ∃ γ : I → G, (∀ i, γ i = 1 ∨ ∃ e ∈ J, ∃ f ∈ J, ∃ s : Fin 3,
        γ i = (u e s/u e 1)*(u f 1/u f 0)) ∧
      ∀ e ∈ F, ∀ s t : Fin 3, poleMass (divisor ((u e s/u e t)/(γ (site e s)/γ (site e t)))) ≤ 5*ρ := by
  classical
  let S := J.biUnion (fun e ↦ Finset.univ.biUnion (fun s ↦ (divisor (u e s)).support ∪ (d (site e s)).support))
  have hu {e} (he : e ∈ J) (s) : (divisor (u e s)).support ⊆ S := fun p hp ↦
    Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,Finset.mem_union_left _ hp⟩⟩
  have hd {e} (he : e ∈ J) (s) : (d (site e s)).support ⊆ S := fun p hp ↦
    Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,Finset.mem_union_right _ hp⟩⟩
  have hdv (x y : G) : divisor (x/y) = divisor x - divisor y := by
    rw [eq_sub_iff_add_eq, ← hdiv, div_mul_cancel]
  let ν (p:P) (x:G) := (divisor x p : ℝ)
  have hν (p x y) : ν p (x*y)=ν p x + ν p y := by simp [ν,hdiv]
  let D (i:I) (p:P) := (d i p : ℝ)
  have hh {e} (he : e ∈ J) (s t : Fin 3) : error S ν (u e s/u e t) (D (site e s)-D (site e t)) ≤ cost e := by
    have hz := dom e he s t
    rw [mass_eq_of_enlarge (S:=S)] at hz
    · simpa [error,ν,D] using hz
    · rw [hdv]
      exact Finsupp.support_sub.trans (Finset.union_subset
        (Finsupp.support_sub.trans (Finset.union_subset (hu he s) (hu he t)))
        (Finsupp.support_sub.trans (Finset.union_subset (hd he s) (hd he t))))
  obtain ⟨F,hF,hc,γ,hγ,hE⟩ := from_total site u J K S ν hν D cost hρ cap total
    (fun e he s t ↦ hh he s t)
  have hg (i : I) : (divisor (γ i)).support ⊆ S := by
    rcases hγ i with h | ⟨e,he,f,hf,s,h⟩
    · have h1 : divisor (1:G) = 0 := by simpa using (hdv 1 1)
      simp [h,h1]
    · rw [h,hdiv,hdv,hdv]
      exact Finsupp.support_add.trans (Finset.union_subset
        (Finsupp.support_sub.trans (Finset.union_subset (hu he _) (hu he _)))
        (Finsupp.support_sub.trans (Finset.union_subset (hu hf _) (hu hf _))))
  refine ⟨F,hF,hc,γ,hγ,?_⟩
  intro e he s t
  refine (poleMass_le_mass _).trans ?_
  rw [mass_eq_of_enlarge (S:=S)]
  · simpa [error,ν] using hE e he s t
  · rw [hdv,hdv,hdv]
    exact Finsupp.support_sub.trans (Finset.union_subset
      (Finsupp.support_sub.trans (Finset.union_subset (hu (hF he) _) (hu (hF he) _)))
      (Finsupp.support_sub.trans (Finset.union_subset (hg _) (hg _))))

end Erdos104.ApproximateGauge
