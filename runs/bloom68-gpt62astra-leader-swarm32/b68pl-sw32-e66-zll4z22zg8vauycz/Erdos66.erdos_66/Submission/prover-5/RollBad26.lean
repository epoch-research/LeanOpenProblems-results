import Submission.Local

/-! Sparse exceptional slope layers for rolling parabola walls. -/

namespace Erdos66.Roll.BadMean26
open Finset

variable (M : Model)

/-- Exceptional slope pairs compatible with the target's bottom residue. The layer
constraint must be kept even when the buffer estimate considers perturbed grid targets. -/
noncomputable def labelSet (n t s K : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((range (M.k t)) ×ˢ (range (M.k s))).filter fun ij =>
    (ij.1+ij.2)%K = n%K ∧ ∃ c ∈ M.wall t ∩ M.wall s, ∃ d e : Fin 2,
    M.collision c ij.1 ij.2 (complement (M.p c) (M.x c n) d)
      (complement (M.p c) (M.y c n) e)

/-- Form of the finite hue theorem used below. The projection onto the first
index matches the univariate interpolation bound on each integer anti-diagonal. -/
def CollisionBound (t s B : ℕ) : Prop :=
  ∀ c ∈ M.wall t ∩ M.wall s, ∀ X < M.p c, ∀ Y < M.p c, ∀ h : ℕ,
    ∀ A : Finset ℕ, (∀ i ∈ A, i < M.k t ∧ i ≤ h ∧ h-i < M.k s ∧
      M.collision c i (h-i) X Y) → A.card ≤ B

theorem mem_labelSet_of_bad {n t s K a b : ℕ} (ha : a+b=n) (h1 : K ∣ M.k t)
    (h2 : K ∣ M.k s) (hb : M.bad n t s a b) :
    (M.label t a,M.label s b) ∈ labelSet M n t s K := by
  classical
  simp only [labelSet, mem_filter, mem_product, mem_range]
  refine ⟨⟨Nat.mod_lt _ (M.k_pos t),Nat.mod_lt _ (M.k_pos s)⟩, ?_, hb⟩
  rw [←ha, Model.label, Model.label]
  exact ((Nat.mod_modEq a (M.k t)).of_dvd h1).add ((Nat.mod_modEq b (M.k s)).of_dvd h2)

/-- On a genuine target layer (including a cyclic target), testing membership in
`labelSet` recovers exactly the rolling construction's bad predicate. -/
theorem mem_labelSet_iff_bad_of_modEq {n t s K a b : ℕ} (ha : a+b ≡ n [MOD K])
    (h1 : K ∣ M.k t) (h2 : K ∣ M.k s) :
    (M.label t a,M.label s b) ∈ labelSet M n t s K ↔ M.bad n t s a b := by
  classical
  have hmod := (((Nat.mod_modEq a (M.k t)).of_dvd h1).add
    ((Nat.mod_modEq b (M.k s)).of_dvd h2)).trans ha
  change (a % M.k t + b % M.k s) % K = n % K at hmod
  simp only [labelSet, mem_filter, mem_product, mem_range, Model.label, Model.bad,
    Nat.mod_lt _ (M.k_pos _), hmod, true_and]

/-- Counts one carry variant and one integer layer. -/
private theorem single_layer {t s B : ℕ} (hc : CollisionBound M t s B)
    {c : ℕ} (hc' : c ∈ M.wall t ∩ M.wall s) (h X Y : ℕ) (hx : X < M.p c)
    (hy : Y < M.p c) (A : Finset (ℕ×ℕ))
    (hA : ∀ ij ∈ A, ij.1 < M.k t ∧ ij.2 < M.k s ∧ ij.1+ij.2=h ∧
                    M.collision c ij.1 ij.2 X Y) : A.card ≤ B := by
  have hi : (A.image Prod.fst).card = A.card := by
    apply card_image_of_injOn
    intro x hx y hy he
    have hx' := (hA x hx).2.2.1
    have hy' := (hA y hy).2.2.1
    exact Prod.ext he (by omega)
  rw [←hi]
  apply hc c hc' X hx Y hy h
  rintro i hi
  obtain ⟨⟨j,l⟩,hlj,rfl⟩ := mem_image.mp hi
  obtain ⟨hj,hl,heq,hcoll⟩ := hA (j,l) hlj
  dsimp at *
  have hh : h-j=l := by omega
  exact ⟨hj,by omega,hh ▸ hl, hh ▸ hcoll⟩

/-- Sum over at most four carries `(d,e)` and four possible integer layers per
field, independent of the prime size and of the summands' positions. -/
theorem card_labelSet {n t s K B : ℕ} (_hK : 0 < K)
    (h₁ : M.k t ≤ 2*K) (h₂ : M.k s ≤ 2*K) (hc : CollisionBound M t s B) :
    (labelSet M n t s K).card ≤ 16 * (M.wall t ∩ M.wall s).card * B := by
  classical
  let W := M.wall t ∩ M.wall s
  let A := labelSet M n t s K
  let Q (z : ℕ) (c : ℕ) (u : Fin 2 × Fin 2) := A.filter fun ij =>
    ij.1+ij.2 = n%K + z*K ∧ M.collision c ij.1 ij.2
      (complement (M.p c) (M.x c n) u.1) (complement (M.p c) (M.y c n) u.2)
  have hQ (z c) (hc' : c ∈ W) (u : Fin 2 × Fin 2) : (Q z c u).card ≤ B := by
    apply single_layer M hc hc' (n%K+z*K) _ _ (Nat.mod_lt _ (M.prime_p c).pos)
      (Nat.mod_lt _ (M.prime_p c).pos) (Q z c u)
    intro ij hij
    rcases mem_filter.mp hij with ⟨hA,layer⟩
    rcases (mem_product.mp (mem_filter.mp hA).1) with ⟨hi,hj⟩
    exact ⟨mem_range.mp hi,mem_range.mp hj,layer⟩
  have cover : A ⊆ (range 4).biUnion (fun z => W.biUnion (fun c => univ.biUnion (Q z c))) := by
    intro ij hij
    rcases mem_filter.mp hij with ⟨hcart,hmod,c,hc,d,e,hbad⟩
    have hcart' := mem_product.mp hcart
    have hfst := mem_range.mp hcart'.1; have hsnd := mem_range.mp hcart'.2
    let z := (ij.1+ij.2)/K
    have htop : z < 4 := Nat.div_lt_of_lt_mul (by omega)
    have hsum := Nat.mod_add_div (ij.1+ij.2) K
    rw [hmod,mul_comm] at hsum
    exact mem_biUnion.mpr ⟨z, mem_range.mpr htop, mem_biUnion.mpr ⟨c,hc,
      mem_biUnion.mpr ⟨(d,e), mem_univ _, mem_filter.mpr ⟨hij,hsum.symm,hbad⟩⟩⟩⟩
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ z ∈ range 4, ∑ c ∈ W, ∑ u : Fin 2 × Fin 2, (Q z c u).card := by
      apply (card_biUnion_le ..).trans
      apply sum_le_sum; intro z hz
      apply (card_biUnion_le ..).trans
      apply sum_le_sum; intro c hc; apply card_biUnion_le
    _ ≤ ∑ _z ∈ range 4, ∑ _c ∈ W, ∑ _ : Fin 2 × Fin 2, B := by
      gcongr with z hz c hc u hu
      exact hQ z c hc u
    _ = _ := by simp [W]; ring

/-- Every fixed left slope is used by at most `P/k` prefix residues. -/
private theorem card_pre_le {P k : ℕ} [NeZero P] (hk : k ∣ P) (hk0 : 0 < k)
    (R : Finset (ZMod P)) (i : ℕ) (hR : ∀ r ∈ R, r.val % k = i) : R.card ≤ P/k := by
  rw [← card_range (P/k)]
  apply card_le_card_of_injOn (fun (r : ZMod P) => r.val / k)
  · intro r hr; apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hk0).mpr
    rw [Nat.div_mul_cancel hk]; exact r.val_lt
  · intro r₁ hr₁ r₂ hr₂ he
    apply ZMod.val_injective P
    change r₁.val/k = r₂.val/k at he
    have h := Nat.mod_add_div r₁.val k
    rw [hR r₁ hr₁, he] at h
    rw [←hR r₂ hr₂, Nat.mod_add_div] at h
    exact h.symm

/-- Uniform for *any* right label assignment, even after perturbing field/lower targets. -/
theorem card_prefix_bad_le {P k : ℕ} [NeZero P] (hk : k ∣ P) (hk0 : 0 < k)
    (S : Finset (ℕ×ℕ)) (j : ZMod P → ℕ) :
    (univ.filter (fun r : ZMod P => (r.val%k,j r) ∈ S)).card ≤ P/k * S.card := by
  classical
  apply card_le_mul_card_image_of_maps_to (f:=fun r : ZMod P => (r.val%k,j r))
    (fun r hr => (mem_filter.mp hr).2)
  rintro ⟨i,l⟩ hil
  exact card_pre_le hk hk0 _ i fun r hr => congrArg Prod.fst (mem_filter.mp hr).2

/-- Expected number on a bad label layer when the remaining grid factors, for each
prefix, have total number at most `Bγ`. True independently of the buffer output. -/
theorem sum_prefix_bad_le {P t s : ℕ} [NeZero P] (hk : M.k t ∣ P) (S : Finset (ℕ×ℕ))
    (z : ZMod P) (F : ZMod P → ℕ) (Bγ : ℕ) (hF : ∀ r, F r ≤ Bγ) :
    ∑ r : ZMod P, (if (r.val%M.k t, (z-r).val%M.k s) ∈ S then F r else 0) ≤
      (P / M.k t * S.card) * Bγ := by
  classical
  rw [← sum_filter]
  apply (sum_le_card_nsmul _ F _ fun a _ => hF a).trans
  simpa [nsmul_eq_mul] using Nat.mul_le_mul_right Bγ
    (card_prefix_bad_le hk (M.k_pos t) S (fun r => (z-r).val%M.k s))

/-- Contribution per field of two raw graphs after discarding the fixed prefix
slope tests, before density normalization. One active graph gives exactly `p`
possible points, none gives `p²`, and two parabola graphs give at most 2. -/
def planeCap (t s c : ℕ) : ℕ :=
  (if c ∈ M.wall t ∩ M.wall s then 2 else 1) * (if c ∈ M.wall t then 1 else M.p c) *
    (if c ∈ M.wall s then 1 else M.p c)

lemma planeCap_prod {t s : ℕ} (I : Finset ℕ) (ht : M.wall t ⊆ I) (hs : M.wall s ⊆ I) :
    (∏ c ∈ I, planeCap M t s c) * M.den t * M.den s =
      2 ^ (M.wall t ∩ M.wall s).card * ∏ c ∈ I, M.p c ^ 2 := by
  have rt : M.den t = ∏ c ∈ I, if c ∈ M.wall t then M.p c else 1 := by
    simp [Model.den, Finset.prod_ite_mem, Finset.inter_eq_right.mpr ht]
  have rs : M.den s = ∏ c ∈ I, if c ∈ M.wall s then M.p c else 1 := by
    simp [Model.den, Finset.prod_ite_mem, Finset.inter_eq_right.mpr hs]
  have ri : 2 ^ (M.wall t ∩ M.wall s).card =
      ∏ c ∈ I, if c ∈ M.wall t ∩ M.wall s then 2 else 1 := by
    rw [prod_ite_mem, Finset.inter_eq_right.mpr (Finset.inter_subset_left.trans ht)]; simp
  rw [rt, rs, ri, ←prod_mul_distrib, ←prod_mul_distrib, ←prod_mul_distrib]
  refine prod_congr rfl (fun c hc => ?_)
  rw [planeCap]
  by_cases h₁ : c ∈ M.wall t <;> by_cases h₂ : c ∈ M.wall s <;> simp [h₁,h₂,pow_two,mul_assoc]

/-- Fully normalized label oracle for a pure target, ready for the buffered pair
kernel. `F r` is the unbuffered field sum with bottom residue `r` fixed. -/
theorem grid_count_norm {n t s K B P : ℕ} [NeZero P] (hK : 0 < K)
    (h₁ : M.k t ≤ 2*K) (h₂ : M.k s ≤ 2*K) (hc : CollisionBound M t s B)
    (hk : M.k t ∣ P) (I : Finset ℕ) (ht : M.wall t ⊆ I) (hs : M.wall s ⊆ I)
    (z : ZMod P) (F : ZMod P → ℕ) (hF : ∀ r, F r ≤ ∏ c ∈ I, planeCap M t s c) :
    (∑ r : ZMod P, if (r.val%M.k t, (z-r).val%M.k s) ∈ labelSet M n t s K then F r else 0) *
      M.k t * M.den t * M.den s ≤
      16 * (M.wall t ∩ M.wall s).card * B * 2 ^ (M.wall t ∩ M.wall s).card * P *
        ∏ c ∈ I, M.p c ^ 2 := by
  classical
  have hpre := sum_prefix_bad_le M (s:=s) hk (labelSet M n t s K) z F _ hF
  have hS := card_labelSet M (n:=n) hK h₁ h₂ hc
  calc
    _ ≤ ((P/M.k t * (labelSet M n t s K).card)*(∏ c ∈ I,planeCap M t s c))*M.k t*M.den t*M.den s := by gcongr
    _ = (labelSet M n t s K).card * (P/M.k t*M.k t) * ((∏ c ∈ I,planeCap M t s c)*M.den t*M.den s) := by ring
    _ ≤ (16 * (M.wall t ∩ M.wall s).card * B) * P * (2 ^ (M.wall t ∩ M.wall s).card * ∏ c ∈ I,M.p c^2) := by
      rw [Nat.div_mul_cancel hk,planeCap_prod M I ht hs]; gcongr
    _ = _ := by ring

end Erdos66.Roll.BadMean26
