import FormalConjecturesUtil

/-! # Retaining incidence density inside a rectangle cut out by bounded-rank equations -/

namespace Erdos104.RankRect
open Finset
variable {α β : Type*}

/-- Count marked pairs in `A ×ˢ B`. -/
noncomputable def edges (E : α → β → Prop) (A : Finset α) (B : Finset β) : ℕ := by
  classical
  exact ∑ a ∈ A, (B.filter (E a)).card

theorem edges_swap (E : α → β → Prop) (A : Finset α) (B : Finset β) :
    edges E A B = edges (fun b a ↦ E a b) B A := by
  classical
  exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow E

private theorem prune (A : Finset α) (f : α → ℕ) (N d : ℕ) (hN : 0 < N)
    (hf : ∀ a ∈ A, f a ≤ N) (h : A.card * N ≤ d * ∑ a ∈ A, f a) :
    ∃ A' ⊆ A, A.card ≤ (2*d) * A'.card ∧ ∀ a ∈ A', N ≤ (2*d)*f a := by
  classical
  let A' := A.filter (fun a ↦ N ≤ (2*d)*f a)
  refine ⟨A', Finset.filter_subset _ _, ?_, fun a ha ↦ (Finset.mem_filter.mp ha).2⟩
  have hsum : (2*d)*∑ a ∈ A, f a ≤
      A.card*N + A'.card * ((2*d)*N) := by
    calc
      (2*d)*∑ a ∈ A, f a = ∑ a ∈ A, (2*d)*f a := Finset.mul_sum ..
      _ ≤ ∑ a ∈ A, (N + (if N ≤ (2*d)*f a then (2*d)*N else 0)) := by
        apply Finset.sum_le_sum
        intro a ha
        split_ifs with hg
        · exact (Nat.mul_le_mul_left _ (hf a ha)).trans (Nat.le_add_left _ _)
        · omega
      _ = _ := by simp [Finset.sum_add_distrib, ← Finset.sum_filter, A']
  have h' : (A.card*N)*2 ≤ (2*d)*∑ a ∈ A,f a := by
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_right 2 h
  have h'' : A.card*N ≤ (2*d*A'.card)*N := by
    have := h'.trans hsum
    rw [show A'.card * (2*d*N) = (2*d*A'.card)*N by ring] at this
    omega
  exact Nat.le_of_mul_le_mul_right h'' hN

/-- Prune the low-degree vertices while retaining a quantitatively large fiber. -/
theorem prune_edges (E : α → β → Prop) (A : Finset α) (B : Finset β) (d : ℕ)
    (hB : B.Nonempty) (hedge : A.card * B.card ≤ d * edges E A B) :
    ∃ A' ⊆ A, A.card ≤ (2*d) * A'.card ∧ ∀ a ∈ A',
      B.card ≤ (2*d) * (edges E {a} B) := by
  classical
  obtain ⟨A',hsub,hcard,hgood⟩ :=
    prune A (fun a ↦ (B.filter (E a)).card) B.card d hB.card_pos
      (fun a _ ↦ Finset.card_filter_le _ _) hedge
  exact ⟨A',hsub,hcard,fun a ha ↦ by simpa [edges] using hgood a ha⟩

private theorem count_of_high_rows (E : α → β → Prop) {A : Finset α} {B : Finset β} {t : ℕ}
    (hh : ∀ a ∈ A, B.card ≤ t * edges E {a} B) : A.card * B.card ≤ t * edges E A B := by
  classical
  calc
    A.card * B.card = ∑ _a ∈ A, B.card := by simp
    _ ≤ ∑ a ∈ A, t * (B.filter (E a)).card := by
      apply Finset.sum_le_sum
      intro a ha
      simpa [edges] using hh a ha
    _ = _ := (Finset.mul_sum ..).symm

section Linear
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W]

private def vspan (K : Type*) [Field K] [Module K V] (u : α → V) (A : Finset α) : Submodule K V :=
  Submodule.span K (u '' (A : Set α))

private theorem descend (E : α → β → Prop) (u : α → V) (L : β → V →ₗ[K] W)
    (B : Finset β) (t : ℕ) (ht : 0 < t) {A : Finset α} (k : ℕ)
    (hk : Module.finrank K (vspan K u A) ≤ k) (hA : A.Nonempty)
    (hzero : ∀ a ∈ A, ∀ b ∈ B, E a b → L b (u a) = 0)
    (hh : ∀ a ∈ A, B.card ≤ t * edges E {a} B) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      A.card ≤ (2*t)^k * A'.card ∧ B.card ≤ (2*t) * B'.card ∧
      (∀ a ∈ A', ∀ b ∈ B', L b (u a) = 0) ∧
      (∀ b ∈ B', A'.card ≤ (2*t) * edges (fun b a ↦ E a b) {b} A') := by
  classical
  induction k using Nat.strong_induction_on generalizing A with
  | h k ih =>
    have hden : B.card * A.card ≤ t * edges (fun b a ↦ E a b) B A := by
      rw [mul_comm B.card, ← edges_swap E A B]
      exact count_of_high_rows E hh
    obtain ⟨C,hC,hCsize,hCgood⟩ := prune_edges (fun b a ↦ E a b) B A t hA hden
    by_cases hall : ∀ a ∈ A, ∀ b ∈ C, L b (u a) = 0
    · refine ⟨A,Subset.rfl,C,hC,?_,hCsize,hall,hCgood⟩
      exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) k)
    · push Not at hall
      obtain ⟨x,hx,b,hb,hbad⟩ := hall
      let S := A.filter (fun a ↦ E a b)
      have hS : S ⊆ A := Finset.filter_subset _ _
      have hSbig : A.card ≤ 2*t*S.card := by simpa [S,edges] using hCgood b hb
      have hSpos : S.Nonempty := by
        rw [← Finset.card_pos]
        by_contra! hempty
        have := hA.card_pos
        rw [show S.card=0 by omega, Nat.mul_zero] at hSbig
        omega
      have hspan : vspan K u S < vspan K u A := by
        apply lt_of_le_not_ge
        · exact Submodule.span_mono (Set.image_mono (show (S:Set α) ⊆ (A:Set α) from hS))
        · intro hge
          have hker : vspan K u S ≤ LinearMap.ker (L b) := by
            apply Submodule.span_le.2
            rintro _ ⟨a,ha,rfl⟩
            exact hzero a (hS ha) b (hC hb) (Finset.mem_filter.mp ha).2
          exact hbad (hker (hge (Submodule.subset_span ⟨x,hx,rfl⟩)))
      let k' := Module.finrank K (vspan K u S)
      have hlt : k' < k := lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hspan) hk
      obtain ⟨A',hA',B',hB',hcard₁,hcard₂,hrect,hdeg⟩ := ih k' hlt le_rfl hSpos
        (fun a ha ↦ hzero a (hS ha)) (fun a ha ↦ hh a (hS ha))
      refine ⟨A',hA'.trans hS,B',hB',?_,hcard₂,hrect,hdeg⟩
      calc A.card ≤ (2*t)*S.card := hSbig
        _ ≤ 2*t*((2*t)^k' * A'.card) := Nat.mul_le_mul_left _ hcard₁
        _ = (2*t)^(k'+1) * A'.card := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hlt)

/-- A dense subset of a bounded-rank zero locus has a large zero rectangle, still carrying
many of the originally marked pairs. The `L b` may be vector-valued, allowing any finite
system of polynomial equations with a common feature map `u`. -/
theorem extract (E : α → β → Prop) (u : α → V) (L : β → V →ₗ[K] W)
    (A : Finset α) (B : Finset β) (hA : A.Nonempty) (hB : B.Nonempty)
    (d : ℕ) (hd : 0 < d) (hedge : A.card * B.card ≤ d * edges E A B)
    (hzero : ∀ a ∈ A, ∀ b ∈ B, E a b → L b (u a) = 0) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      A.card ≤ (2*d * (4*d)^Module.finrank K V) * A'.card ∧ B.card ≤ (4*d) * B'.card ∧
      (∀ a ∈ A', ∀ b ∈ B', L b (u a) = 0) ∧ A'.card * B'.card ≤ (4*d) * edges E A' B' := by
  classical
  obtain ⟨C,hC,hCb,hCh⟩ := prune_edges E A B d hB hedge
  have hCpos : C.Nonempty := by
    rw [← Finset.card_pos]
    by_contra! hempty
    have := hA.card_pos
    rw [show C.card=0 by omega, Nat.mul_zero] at hCb
    omega
  obtain ⟨A',hA',B',hB',hc₁,hc₂,hr,hgood⟩ := descend E u L B (2*d) (by omega)
    (A:=C) (Module.finrank K V) (Submodule.finrank_le _) hCpos
    (fun a ha ↦ hzero a (hC ha)) hCh
  rw [show 2*(2*d)=4*d by ring] at hc₁ hc₂ hgood
  refine ⟨A',hA'.trans hC,B',hB',?_,hc₂,hr,?_⟩
  · exact hCb.trans (by simpa only [mul_assoc] using Nat.mul_le_mul_left (2*d) hc₁)
  · rw [mul_comm A'.card, edges_swap E A' B']
    exact count_of_high_rows _ hgood

end Linear

/-- Polynomial version. `S` is any bounded support containing all occurring monomials on the
left; the coefficients can depend arbitrarily on the right label. The number of equations
indexed by `ι` need not be bounded. -/
theorem extract_polynomial {K σ ι : Type*} [Field K] (E : α → β → Prop)
    (x : α → σ → K) (p : β → ι → MvPolynomial σ K) (S : Finset (σ →₀ ℕ))
    (A : Finset α) (B : Finset β) (hA : A.Nonempty) (hB : B.Nonempty)
    (hS : ∀ b ∈ B, ∀ i, (p b i).support ⊆ S)
    (d : ℕ) (hd : 0 < d) (hedge : A.card * B.card ≤ d * edges E A B)
    (hzero : ∀ a ∈ A, ∀ b ∈ B, E a b → ∀ i, MvPolynomial.eval (x a) (p b i) = 0) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      A.card ≤ (2*d * (4*d)^S.card) * A'.card ∧ B.card ≤ (4*d) * B'.card ∧
      (∀ a ∈ A', ∀ b ∈ B', ∀ i, MvPolynomial.eval (x a) (p b i) = 0) ∧
      A'.card * B'.card ≤ (4*d) * edges E A' B' := by
  classical
  let u (a : α) (e : S) := ∏ j ∈ e.val.support, x a j ^ e.val j
  let L (b : β) : (S → K) →ₗ[K] (ι → K) :=
    LinearMap.pi (fun i ↦ ∑ e : S, (p b i).coeff e.val • (LinearMap.proj e : (S → K) →ₗ[K] K))
  have hev (a : α) (b : β) (hb : b ∈ B) (i : ι) :
      L b (u a) i = MvPolynomial.eval (x a) (p b i) := by
    simp only [L, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.proj_apply, u, MvPolynomial.eval_eq]
    rw [Finset.sum_coe_sort S (fun e ↦ (p b i).coeff e * ∏ j ∈ e.support, x a j ^ e j)]
    symm
    apply Finset.sum_subset (hS b hb i)
    intro e he hnot
    simp [MvPolynomial.notMem_support_iff.mp hnot]
  obtain ⟨A',hA',B',hB',hc₁,hc₂,hr,hden⟩ := extract E u L A B hA hB d hd hedge
    (fun a ha b hb h ↦ by ext i; exact (hev a b hb i).trans (hzero a ha b hb h i))
  refine ⟨A',hA',B',hB',?_,hc₂,?_,hden⟩
  · simpa [Module.finrank_fintype_fun_eq_card] using hc₁
  · intro a ha b hb i
    rw [← hev a b (hB' hb) i, hr a ha b hb, Pi.zero_apply]

end Erdos104.RankRect
