import Submission.Orbit

/-! # Two independent copies through the same annihilating vector

Take a fresh copy over the coordinates of `x`. Computing the rank of both
charts together with `x` in two orders controls the dimension of their sum
and shows that the charts are independent over the original base.
-/

namespace Erdos1083
open Module

section
variable {K I : Type} [Field K] [Fintype I] {F : Subfield K}
  {B : LinearMap.BilinForm K (I → K)} {A C S : Plane I K}

/- The matrix entries are already in the smaller field. -/
private theorem two_bover {G : Subfield K} (hb : BOver F B) (h : F ≤ G) : BOver G B := by
  classical
  have he (i : I) : Over F (Pi.single i (1 : K)) := by
    intro j
    rw [Pi.single_apply]
    split <;> simp
  intro x y hx hy
  rw [← Matrix.toBilin'_toMatrix' B, Matrix.toBilin'_apply]
  refine G.sum_mem fun i _ ↦ G.sum_mem fun j _ ↦ ?_
  rw [LinearMap.BilinForm.toMatrix'_apply]
  exact G.mul_mem (G.mul_mem (hx i) (h (hb _ _ (he i) (he j)))) (hy j)

open scoped Classical in
/-- If the first chart costs `u` one rank, then `u` also costs the chart
one rank. The fresh chart still contributes that remaining positive rank. -/
private theorem two_ranks {s t u : Finset K} (ha : 2 ≤ rk F s)
    (hcnd : rk (adj F s) u + 1 = rk F u)
    (hcopy : rk (adj (adj F u) s) t = rk (adj F u) s) :
    0 < rk (adj (adj F u) s) t ∧
    rk F (s ∪ t) + rk (adj F (s ∪ t)) u + 2 = rk F u + 2 * rk F s := by
  have hs : rk (adj F u) s + 1 = rk F s := by
    have h := rk_union F s u
    rw [Finset.union_comm, rk_union] at h
    omega
  refine ⟨by omega, ?_⟩
  rw [← rk_union, Finset.union_comm, ← Finset.union_assoc, rk_union F (u ∪ s) t,
    adj_union, rk_union F u s]
  omega

/-- A totally isotropic annihilator inside a sum of small dimension forces
that sum to be self-annihilating, with dimension exactly two larger than `A`. -/
private theorem two_isotropic (hs : B.IsSymm) (hn : B.Nondegenerate) (ha : A ≤ S)
    (hdim : 2 * finrank K A + 4 ≤ Fintype.card I ∨
      (2 * finrank K A + 2 ≤ Fintype.card I ∧
        finrank K (A ⊓ ann B A : Plane I K) + 3 ≤ finrank K A))
    (hm : finrank K S ≤ finrank K A + 2) (hi : IsoPlane B (ann B S)) :
    finrank K S = finrank K A + 2 ∧ 2 * finrank K S = Fintype.card I ∧ IsoPlane B S := by
  have hle : ann B S ≤ S := by
    have h : ann B S ≤ ann B (ann B S) := hi
    rwa [ann_ann hn hs] at h
  have hd := ann_finrank hn S
  have he : finrank K S = finrank K A + 2 ∧ 2 * finrank K S = Fintype.card I := by
    rcases hdim with h | ⟨h, hr⟩
    · have := Submodule.finrank_mono hle
      omega
    · -- A large part of the annihilator would have to lie in the radical of A.
      have h₁ := Submodule.finrank_mono (sup_le ha hle)
      have h₂ := Submodule.finrank_mono (inf_le_inf_left A (ann_anti B ha))
      have h₃ := Submodule.finrank_sup_add_finrank_inf_eq A (ann B S)
      omega
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  rw [heq] at hi
  exact ⟨he.1, he.2, hi⟩

open scoped Classical in
/-- Comparing the rank bounds forces equality in subadditivity. For a null
vector the strict quadratic bound applies unless the preceding lemma does. -/
private theorem two_compare [CharZero K] {s t : Finset K} {x : I → K}
    (hb : BOver F B) (hs : B.IsSymm) (hn : B.Nondegenerate)
    (hx : x ∈ ann B (A ⊔ C)) (hd : DefOver (adj F (s ∪ t)) (A ⊔ C))
    (hgt : finrank K A < finrank K (A ⊔ C : Plane I K))
    (hdim : 2 * finrank K A + 4 ≤ Fintype.card I ∨
      (2 * finrank K A + 2 ≤ Fintype.card I ∧
        finrank K (A ⊓ ann B A : Plane I K) + 3 ≤ finrank K A))
    (ht : rk F (vals x) + finrank K A = Fintype.card I + 1 ∨
      (B x x = 0 ∧ rk F (vals x) + finrank K A = Fintype.card I))
    (he : rk F t = rk F s)
    (hr : rk F (s ∪ t) + rk (adj F (s ∪ t)) (vals x) + 2 = rk F (vals x) + 2 * rk F s) :
    Free F s t ∧ (finrank K (A ⊔ C : Plane I K) = finrank K A + 1 ∨
      (2 * finrank K (A ⊔ C : Plane I K) = Fintype.card I ∧ Perp B A C)) := by
  have hb' := two_bover hb (le_adj F (s ∪ t))
  have han := hd.ann hb'
  have hu := rk_subadd F s t
  have hj := rank_vec han hx
  have hN := ann_finrank hn (A ⊔ C)
  unfold Free
  rcases ht with h | ⟨hq, h⟩
  · exact ⟨by omega, .inl (by omega)⟩
  by_cases hi : IsoPlane B (ann B (A ⊔ C))
  · have hm : finrank K (A ⊔ C : Plane I K) ≤ finrank K A + 2 := by omega
    obtain ⟨hm', heq, hsum⟩ := two_isotropic hs hn le_sup_left hdim hm hi
    exact ⟨by omega, .inr ⟨heq, fun _ hy _ hz ↦
      hsum _ (Submodule.mem_sup_left hy) _ (Submodule.mem_sup_right hz)⟩⟩
  · have := rank_quad han hb' hs hx hq hi
    exact ⟨by omega, .inl (by omega)⟩

end

open scoped Classical in
/-- Make a second copy of `A` whose chart is independent of the first over `F`
while retaining `x` in the common annihilator. -/
theorem two_copies {K I J : Type} [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
    [Fintype I] [Fintype J] {F : Subfield K} (hc : Countable F)
    {B : LinearMap.BilinForm K (I → K)} (hb : BOver F B) (hs : B.IsSymm) (hn : B.Nondegenerate)
    {A : Plane I K} (p : Chart A J) {x : I → K} (hx : x ∈ ann B A)
    (ha : 2 ≤ rk F (entries p.vec))
    (hdim : 2 * finrank K A + 4 ≤ Fintype.card I ∨
      (2 * finrank K A + 2 ≤ Fintype.card I ∧
        finrank K (A ⊓ ann B A : Plane I K) + 3 ≤ finrank K A))
    (ht : rk F (vals x) + finrank K A = Fintype.card I + 1 ∨
      (B x x = 0 ∧ rk F (vals x) + finrank K A = Fintype.card I))
    (hcnd : rk (adj F (entries p.vec)) (vals x) + 1 = rk F (vals x)) :
    ∃ σ : K →+* K, Fixes F σ ∧ Free F (entries p.vec) ((entries p.vec).image σ) ∧
      x ∈ ann B (A ⊔ send σ A) ∧
      (finrank K (A ⊔ send σ A : Plane I K) = finrank K A + 1 ∨
        (2 * finrank K (A ⊔ send σ A : Plane I K) = Fintype.card I ∧ Perp B A (send σ A))) := by
  let s := entries p.vec
  let u := vals x
  obtain ⟨σ, hσ, hcopy⟩ := fresh_copy (count_adj F hc u) s s
  let t := s.image σ
  have hf : Fixes F σ := fun a h ↦ hσ a (le_adj F u h)
  have hσx : σ ∘ x = x := funext fun i ↦ hσ _ (adj_mem x i)
  have hx' : x ∈ ann B (A ⊔ send σ A) := by
    have hy := send_mem σ hx
    rw [send_ann σ hn, sendB_fixed hf hb, hσx] at hy
    rw [ann_sup]
    exact ⟨hx, hy⟩
  obtain ⟨hpos, hr⟩ := two_ranks ha hcnd hcopy
  have he : rk F t = rk F s := by
    have h := rk_map σ F s
    rwa [FreeLinear.map_fixed hf] at h
  obtain ⟨q, hq⟩ := p.lift σ
  have hqt : entries q.vec = t := by
    rw [hq]
    exact (Finset.image_image (f := fun ij : J × I ↦ p.vec ij.1 ij.2)
      (s := Finset.univ) (g := σ)).symm
  -- If the sum did not grow, the new chart would be defined over the old one.
  have hgt : finrank K A < finrank K (A ⊔ send σ A : Plane I K) := by
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne le_sup_left ?_
    intro h
    have hle : send σ A ≤ A := le_sup_right.trans h.ge
    have heq := Submodule.eq_of_le_of_finrank_eq hle (send_finrank σ A)
    have hd : DefOver (adj (adj F u) s) (send σ A) := by
      rw [heq]
      exact p.defined _
    have hmem := q.def_entries.mp hd
    rw [hqt] at hmem
    exact hpos.ne' (rk_zero.mpr fun z hz ↦ le_acl _ (hmem z hz))
  have hd : DefOver (adj F (s ∪ t)) (A ⊔ send σ A) := by
    apply DefOver.sup
    · exact p.def_entries.mpr fun _ hz ↦ mem_adj (Finset.mem_union_left t hz)
    · rw [q.def_entries, hqt]
      exact fun _ hz ↦ mem_adj (Finset.mem_union_right s hz)
  obtain ⟨hfree, hdim'⟩ := two_compare hb hs hn hx' hd hgt hdim ht he hr
  exact ⟨σ, hf, hfree, hx', hdim'⟩

end Erdos1083
