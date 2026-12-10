import Submission.DenseBox

/-! # Dense grids of rich endpoint pairs from path counts

A path is used only as a token endowed with its pivot (second vertex) and its two
endpoints. After fixing the pivot, admissibility bounds the multiplicity of the two-end
projection. Bounded host degree constrains the available endpoint set sizes. A finite
box argument returns a full rich rectangle with many distinct first endpoints and a
positive fraction of all far endpoints. -/

namespace Erdos571.CK.PivotGrid
open Finset
open scoped Classical

/-- Density denominator passed to dependent choice. -/
def dens (K J E : ℕ) := K*J*E

/-- Required lower degree for requesting `t` distinct labels in the first neighborhood. -/
def minD (K J E t : ℕ) := 4*(dens K J E)*(t+1)

/-- Denominator for the extracted common set on the far side. -/
def loss (K J E t : ℕ) := K*E*(2*(dens K J E)*(4*(dens K J E))^t)

theorem extract {X Y : Type*} (A : Finset X) (B : Finset Y) (p : X → Y → Prop)
    (d s K J E t : ℕ) (hd : 0 < d) (hK : 0 < K) (hJ : 0 < J) (hE : 0 < E)
    (ha : d ≤ #A) (hA : #A ≤ K*d) (hB : #B ≤ J*s)
    (he : d*s ≤ E * ∑ b ∈ B, #(A.filter fun a ↦ p a b))
    (hsz : minD K J E t ≤ d) :
    ∃ A₀ ⊆ A, #A₀=t ∧ ∃ B₀ ⊆ B, s ≤ loss K J E t * #B₀ ∧ ∀ a ∈ A₀, ∀ b ∈ B₀, p a b := by
  classical
  have hC : 0 < dens K J E := by unfold dens; positivity
  have hden : #A*#B ≤ dens K J E * ∑ b ∈ B, #(A.filter fun a ↦ p a b) :=
    calc #A*#B ≤ (K*d)*(J*s) := Nat.mul_le_mul hA hB
         _ = (K*J)*(d*s) := by ring
         _ ≤ (K*J)*(E*∑ b ∈ B, #(A.filter fun a ↦ p a b)) := Nat.mul_le_mul_left _ he
         _ = _ := by simp [dens, Nat.mul_assoc]
  obtain ⟨A₀,hsub,hsize,hgrid⟩ := Box.dense_common A B p t (dens K J E) hC (hsz.trans ha) hden
  have hs : s ≤ K*E*#B := by
    have hh : (∑ b ∈ B, #(A.filter fun a ↦ p a b)) ≤ #B*#A := by
      simpa using (sum_le_sum (s := B) fun b _ ↦ card_filter_le A (fun a ↦ p a b))
    apply Nat.le_of_mul_le_mul_left _ hd
    calc d*s ≤ E* (#B*#A) := he.trans (Nat.mul_le_mul_left E hh)
         _ ≤ E* (#B*(K*d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hA)
         _ = d*(K*E*#B) := by ring
  let B₀ := B.filter fun b ↦ ∀ a ∈ A₀, p a b
  refine ⟨A₀,hsub,hsize,B₀,filter_subset ..,?_,fun a ha b hb ↦ (mem_filter.mp hb).2 a ha⟩
  have he := hs.trans (Nat.mul_le_mul_left (K*E) hgrid)
  simpa only [B₀,loss,Nat.mul_assoc] using he

/-- Bound the number of tokens at one fixed pivot by endpoint-pair projection with a
uniform multiplicity. -/
theorem card_pair_bound {U X Y : Type*} (P : Finset U) (A : Finset X) (B : Finset Y)
    (f : U → X) (g : U → Y) (p : X → Y → Prop) (L : ℕ)
    (hf : ∀ z ∈ P, f z ∈ A) (hg : ∀ z ∈ P, g z ∈ B) (hp : ∀ z ∈ P, p (f z) (g z))
    (hm : ∀ a ∈ A, ∀ b ∈ B, #(P.filter fun z ↦ f z = a ∧ g z = b) ≤ L) :
    #P ≤ L * ∑ b ∈ B, #(A.filter fun a ↦ p a b) := by
  classical
  have houter := card_eq_sum_card_fiberwise (s:=P) (t:=B) (f:=g) hg
  rw [houter, mul_sum]
  refine sum_le_sum fun b hb ↦ ?_
  let A₀ := A.filter fun a ↦ p a b
  have hinner := card_eq_sum_card_fiberwise (s:=P.filter fun z ↦ g z=b) (t:=A₀) (f:=f)
    (fun z hz ↦ mem_filter.mpr ⟨hf _ (mem_filter.mp hz).1,(mem_filter.mp hz).2 ▸ hp _ (mem_filter.mp hz).1⟩)
  rw [hinner]
  have hterm (a) (ha : a ∈ A₀) : #((P.filter fun z ↦ g z=b).filter fun z ↦ f z=a) ≤ L := by
    simpa only [Finset.filter_filter,and_comm] using hm a (mem_filter.mp ha).1 b hb
  simpa [A₀, Nat.mul_comm] using sum_le_sum (s:=A₀) hterm

/-- A rich path count supplies a pivot with many different endpoint pairs. No path
structure beyond the three label projections is used. In the application, `s=d^(j−1)` and
`A v = N(v)`; `B v` is a `(j−1)`-step reachability set. -/
theorem good_pivot {V U X Y : Type*} [Fintype V] [Nonempty V]
    (P : Finset U) (pivot : U → V) (f : U → X) (g : U → Y)
    (A : V → Finset X) (B : V → Finset Y) (p : X → Y → Prop)
    (m η L : ℕ) (hdens : Fintype.card V * m ≤ η * #P)
    (hf : ∀ z ∈ P, f z ∈ A (pivot z)) (hg : ∀ z ∈ P, g z ∈ B (pivot z))
    (hp : ∀ z ∈ P, p (f z) (g z))
    (hm : ∀ v, ∀ a ∈ A v, ∀ b ∈ B v,
      #(P.filter fun z ↦ pivot z = v ∧ f z = a ∧ g z = b) ≤ L) :
    ∃ v, m ≤ η*L * ∑ b ∈ B v, #((A v).filter fun a ↦ p a b) := by
  classical
  have hpiv (v) : #(P.filter fun z ↦ pivot z = v) ≤ L * ∑ b ∈ B v, #((A v).filter fun a ↦ p a b) := by
    apply card_pair_bound
    · intro z hz; exact (mem_filter.mp hz).2 ▸ hf z (mem_filter.mp hz).1
    · intro z hz; exact (mem_filter.mp hz).2 ▸ hg z (mem_filter.mp hz).1
    · intro z hz; exact hp z (mem_filter.mp hz).1
    · intro a ha b hb; simpa only [filter_filter] using hm v a ha b hb
  have houter := card_eq_sum_card_fiberwise (s:=P) (t:=univ) (f:=pivot) (fun _ _ ↦ mem_univ _)
  have hall : ∑ _v : V, m ≤ ∑ v, η*L * ∑ b ∈ B v, #((A v).filter fun a ↦ p a b) := by
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [houter, mul_sum] at hdens
    refine hdens.trans (sum_le_sum fun v _ ↦ ?_)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (hpiv v)
  obtain ⟨v,_,hv⟩ := exists_le_of_sum_le univ_nonempty hall
  exact ⟨v,hv⟩

/-- Full rich grid extraction, with `d * s` the per-pivot normalization scale
(for `j`-paths, `s = d^(j-1)` and `J=K^(j-1)`). The sets `A v`, `B v` may overlap.
`P` is the set of bad paths, first `f`, second `pivot`, last `g`; the uniform relation `p`
in practice is the oracle for ample disjoint path interiors between endpoints. -/
theorem grid_of_many {V U X Y : Type*} [Fintype V] [Nonempty V]
    (P : Finset U) (pivot : U → V) (f : U → X) (g : U → Y)
    (A : V → Finset X) (B : V → Finset Y) (p : X → Y → Prop)
    (d s K J C L t : ℕ) (hd : 0 < d) (hs : 0 < s) (hK : 0 < K) (hJ : 0 < J)
    (hC : 0 < C) (hL : 0 < L) (hsize : minD K J (C*L) t ≤ d)
    (hA : ∀ v, d ≤ #(A v) ∧ #(A v) ≤ K*d) (hB : ∀ v, #(B v) ≤ J*s)
    (hP : Fintype.card V * (d*s) ≤ C * #P)
    (hf : ∀ z ∈ P, f z ∈ A (pivot z)) (hg : ∀ z ∈ P, g z ∈ B (pivot z))
    (hp : ∀ z ∈ P, p (f z) (g z))
    (hm : ∀ v, ∀ a ∈ A v, ∀ b ∈ B v,
      #(P.filter fun z ↦ pivot z = v ∧ f z = a ∧ g z = b) ≤ L) :
    ∃ v, ∃ A₀ ⊆ A v, #A₀ = t ∧ ∃ B₀ ⊆ B v, B₀.Nonempty ∧
      s ≤ loss K J (C*L) t * #B₀ ∧ ∀ a ∈ A₀, ∀ b ∈ B₀, p a b := by
  obtain ⟨v,hv⟩ := good_pivot P pivot f g A B p (d*s) C L hP hf hg hp hm
  obtain ⟨A₀,ha₀,ht,B₀,hb₀,hc₀,hr₀⟩ :=
    extract (A v) (B v) p d s K J (C*L) t hd hK hJ (Nat.mul_pos hC hL)
      (hA v).1 (hA v).2 (hB v) hv hsize
  refine ⟨v,A₀,ha₀,ht,B₀,hb₀,?_,hc₀,hr₀⟩
  by_contra! h
  simp [h] at hc₀
  omega

end Erdos571.CK.PivotGrid
