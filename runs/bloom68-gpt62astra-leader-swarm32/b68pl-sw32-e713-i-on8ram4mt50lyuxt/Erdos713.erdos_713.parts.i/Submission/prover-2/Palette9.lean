import FormalConjecturesUtil

/-! Selection and deconfliction of finite book palettes. -/

open Finset
open scoped Classical

namespace Erdos713.Palette

variable {I : Type*} [Fintype I] {C : I → Type*} [∀ i, Fintype (C i)]

/-- Two-coordinate factorization for independent finite choices with possibly different weights. -/
theorem cylinder_two (w f g : ∀ i, C i → ℝ)
    (hm : ∀ i, ∑ a, w i a = 1) {i j : I} (h : i ≠ j) :
    (∑ x : (k : I) → C k, (∏ k, w k (x k)) * (f i (x i) * g j (x j))) =
    (∑ a, w i a * f i a) * ∑ a, w j a * g j a := by
  classical
  let W : ∀ k, C k → ℝ := fun k a ↦ w k a *
    (if k=i then f k a else 1) * (if k=j then g k a else 1)
  have hp (x : (k : I) → C k) : ∏ k, W k (x k) = (∏ k, w k (x k)) * (f i (x i) * g j (x j)) := by
    simp only [W, prod_mul_distrib, Finset.prod_ite_eq', mem_univ, if_true, mul_assoc]
  have ht (k : I) : ∑ a, W k a =
      (if k=i then ∑ a, w k a * f k a else 1) *
      (if k=j then ∑ a, w k a * g k a else 1) := by
    by_cases hi : k = i <;> by_cases hj : k = j
    · subst i; contradiction
    · simp only [W, if_pos hi, if_neg hj, mul_one]
    · simp only [W, if_neg hi, if_pos hj, mul_one, one_mul]
    · simp [W,hi,hj,hm]
  simp_rw [←hp, ← Fintype.prod_sum, ht, prod_mul_distrib]
  simp

variable {V : Type*} [Fintype V]

/-- Simultaneous palette choice. An ordered pair is forbidden if the soft labels of one
palette hit *any* label of another. Hard-hard overlaps are unrestricted. The palettes may
have different choice spaces and arbitrary finite probability laws, including zero weights. -/
theorem select_diffuse
    (w : ∀ i, C i → ℝ) (hw : ∀ i a, 0 ≤ w i a) (hm : ∀ i, ∑ a, w i a = 1)
    (soft whole : ∀ i, C i → Finset V) (η : ℝ) (hη : 0 ≤ η) (K : ℕ)
    (hsoft : ∀ i v, (∑ a, w i a * if v ∈ soft i a then 1 else 0) ≤ η)
    (hwhole : ∀ i a, (whole i a).card ≤ K)
    (hsmall : (Fintype.card I:ℝ)^2 * η * K < 1) :
    ∃ x : (i:I) → C i, 0 < ∏ i, w i (x i) ∧
      ∀ i j, i ≠ j → Disjoint (soft i (x i)) (whole j (x j)) := by
  classical
  let mass (x : (i:I) → C i) := ∏ i, w i (x i)
  let S (i:I) (v:V) (a:C i) := if v ∈ soft i a then (1:ℝ) else 0
  let H (i:I) (v:V) (a:C i) := if v ∈ whole i a then (1:ℝ) else 0
  let cost (x : (i:I) → C i) (i j:I) := if i=j then 0 else ∑ v, S i v (x i) * H j v (x j)
  have nonneg (x : (i:I) → C i) : 0 ≤ mass x := prod_nonneg fun i _ ↦ hw i _
  have cn (x : (i:I) → C i) (i j:I) : 0 ≤ cost x i j := by
    dsimp [cost,S,H]; positivity
  have sumone : ∑ x, mass x = 1 := by simp [mass, ← Fintype.prod_sum, hm]
  have htot (j:I) : ∑ v, ∑ a, w j a * H j v a = ∑ a, w j a * (whole j a).card := by
    rw [sum_comm]; apply sum_congr rfl; intro a _
    simp [H, mul_comm]
  have step (i j:I) : ∑ x, mass x * cost x i j ≤ η*K := by
    by_cases hij : i = j
    · simp [cost,hij]; positivity
    simp only [cost,if_neg hij,mul_sum]; rw [sum_comm]
    change (∑ v, ∑ x : (k:I) → C k, (∏ k, w k (x k)) * (S i v (x i) * H j v (x j))) ≤ _
    have fact (v:V) := cylinder_two w (fun k a ↦ S k v a) (fun k a ↦ H k v a) hm hij
    simp_rw [fact]
    calc
      _ ≤ ∑ v, η * ∑ a, w j a * H j v a := by
        apply sum_le_sum; intro v _
        apply mul_le_mul_of_nonneg_right (hsoft i v)
        apply sum_nonneg; intro a _; apply mul_nonneg (hw ..); simp [H]; positivity
      _ = η * ∑ a, w j a * (whole j a).card := by rw [←mul_sum, htot]
      _ ≤ η * ∑ a, w j a * (K:ℝ) := by
        gcongr with a <;> first | exact hw j a | exact hwhole j a
      _ = _ := by simp [←sum_mul,hm]
  by_contra! hno
  have point (x : (i:I) → C i) : mass x ≤ mass x * ∑ i, ∑ j, cost x i j := by
    by_cases hz : 0 < mass x
    · obtain ⟨i,j,hij,hd⟩ := hno x hz
      rw [Finset.not_disjoint_iff] at hd
      obtain ⟨v,hs,ht⟩ := hd
      apply le_mul_of_one_le_right (nonneg x)
      calc
        (1:ℝ) = S i v (x i) * H j v (x j) := by simp [S,H,hs,ht]
        _ ≤ cost x i j := by simp only [cost, if_neg hij]; apply single_le_sum (f:=fun v ↦ S i v (x i)*H j v (x j)) _ (mem_univ v); intro _ _; dsimp [S,H]; positivity
        _ ≤ ∑ j, cost x i j := single_le_sum (f:=fun j ↦ cost x i j) (fun j _ ↦ cn x i j) (mem_univ j)
        _ ≤ ∑ i, ∑ j, cost x i j := single_le_sum (fun i _ ↦ sum_nonneg fun j _ ↦ cn x i j) (mem_univ i)
    · simp [le_antisymm (le_of_not_gt hz) (nonneg x)]
  have h := sum_le_sum (s:=univ) (fun x _ ↦ point x)
  rw [sumone] at h
  simp only [mul_sum] at h
  rw [sum_comm] at h
  conv at h => rhs; arg 2; intro i; rw [sum_comm]
  have ht := sum_le_sum (s:=univ) (fun i _ ↦ sum_le_sum (s:=univ) (fun j _ ↦ step i j))
  simp only [sum_const,card_univ,nsmul_eq_mul] at ht
  nlinarith


omit [Fintype I] [Fintype V] in
/-- Hard labels may overlap along the orbits of a fixed involution. By sharing the
trimming budget between the two endpoints, losing only half the overlap at each one
suffices. Singletons have no conflict. -/
theorem split_paired [LinearOrder I] (p : I → I) (hp : Function.Involutive p)
    (H : I → Finset V) (q : ℕ)
    (hsep : ∀ i j, i ≠ j → j ≠ p i → Disjoint (H i) (H j))
    (hpair : ∀ i, i ≠ p i → (H i ∩ H (p i)).card ≤ 2*q) :
    ∃ Z : I → Finset V, (∀ i, (Z i).card ≤ q) ∧
      ∀ i j, i ≠ j → Disjoint (H i \ Z i) (H j \ Z j) := by
  classical
  let P (i:I) := H i ∩ H (p i)
  have hpart (i:I) : ∃ A ⊆ P i, A.card = min q (P i).card := exists_subset_card_eq (min_le_right ..)
  choose A hA hcard using hpart
  let Z (i:I) := if i < p i then A i else if i = p i then ∅ else P (p i) \ A (p i)
  refine ⟨Z,?_,?_⟩
  · intro i; by_cases hi : i < p i
    · simp only [Z,if_pos hi]; rw [hcard]; exact min_le_left ..
    by_cases he : i=p i
    · simp only [Z,if_neg hi,if_pos he,card_empty,Nat.zero_le]
    simp only [Z,if_neg hi,if_neg he,card_sdiff_of_subset (hA _),hcard]
    have h := hpair (p i) (by rw [hp]; exact Ne.symm he)
    change (P (p i)).card ≤ 2*q at h
    omega
  · intro i j hij
    by_cases he : j = p i
    · subst j
      wlog hlt : i < p i generalizing i
      · have hpi : p i < p (p i) := by rw [hp]; exact lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
        simpa only [hp i] using (this (i:=p i) (ne_of_lt hpi) hpi).symm
      have hno : ¬ p i < p (p i) := by rw [hp]; exact not_lt_of_gt hlt
      have hne : ¬p i = p (p i) := by rw [hp]; exact Ne.symm hij
      simp only [Z,if_pos hlt,if_neg hno,if_neg (Ne.symm hij),hp i]
      rw [disjoint_left]; intro v hv hw
      have hvA := (mem_sdiff.mp hv).2
      exact (mem_sdiff.mp hw).2 (mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_sdiff.mp hv).1,(mem_sdiff.mp hw).1⟩,hvA⟩)
    · exact (hsep i j hij he).mono sdiff_subset sdiff_subset

omit [Fintype V] in
/-- At most `#B` members of a disjoint collection of finite sets can meet `B`. -/
theorem card_avoiding (B : Finset V) {J : Type*} [Fintype J] (P : J → Finset V)
    (hp : ∀ j k, j ≠ k → Disjoint (P j) (P k)) :
    Fintype.card J ≤ B.card + (univ.filter (fun j ↦ Disjoint (P j) B)).card := by
  classical
  let bad := univ.filter (fun j ↦ ¬Disjoint (P j) B)
  have hit (j:bad) : ∃ v, v ∈ P (j:J) ∧ v ∈ B :=
    not_disjoint_iff.mp (mem_filter.mp j.2).2
  choose v ha hb using hit
  have inj : Function.Injective (fun j : bad ↦ (⟨v j,hb j⟩ : B)) := by
    intro j k he
    by_contra hn
    have hj : (j:J) ≠ (k:J) := fun hh ↦ hn (Subtype.ext hh)
    have hv : v j=v k := congrArg Subtype.val he
    exact disjoint_left.mp (hp _ _ hj) (ha j) (hv ▸ ha k)
  have hbound : bad.card ≤ B.card := card_le_card_of_injective inj
  have hc := Finset.card_filter_add_card_filter_not (s:=univ) (fun j ↦ Disjoint (P j) B)
  change _ + bad.card = _ at hc
  rw [card_univ] at hc
  omega

omit [Fintype I] [Fintype V] in
/-- After sampling the anchor at every root, each retained page footprint consists
of fixed soft and hard labels. A fixed blocker set is also avoided, e.g. the scaffold
and all chosen anchors. Completableness of the omitted labels is handled separately. -/
theorem trim_paired [LinearOrder I] (p : I → I) (hp : Function.Involutive p)
    (soft hard : I → Finset V) (B : Finset V) (r q k : ℕ)
    (P : I → Fin r → Finset V)
    (hdiff : ∀ i j, i ≠ j → Disjoint (soft i) (soft j ∪ hard j))
    (hsep : ∀ i j, i ≠ j → j ≠ p i → Disjoint (hard i) (hard j))
    (hpair : ∀ i, i ≠ p i → (hard i ∩ hard (p i)).card ≤ 2*q)
    (hpage : ∀ i a, P i a ⊆ soft i ∪ hard i)
    (hinj : ∀ i j j', j≠j' → Disjoint (P i j) (P i j'))
    (hbudget : k+q+B.card ≤ r) :
    ∃ f : I → (Fin k ↪ Fin r),
      (∀ i a, Disjoint (P i (f i a)) B) ∧
      (∀ i j a a', (i ≠ j ∨ a ≠ a') → Disjoint (P i (f i a)) (P j (f j a'))) := by
  classical
  obtain ⟨Z,hZ,hdis⟩ := split_paired p hp hard q hsep hpair
  let good (i:I) := univ.filter (fun a ↦ Disjoint (P i a) (B ∪ Z i))
  have hc (i:I) : k ≤ (good i).card := by
    have hf := card_avoiding (B ∪ Z i) (P i) (hinj i)
    change Fintype.card (Fin r) ≤ _ + (good i).card at hf
    rw [Fintype.card_fin] at hf
    have := card_union_le B (Z i); have := hZ i; omega
  let emb (i:I) : Fin k ↪ (good i : Set (Fin r)) := (Fin.castLEEmb (hc i)).trans (good i).equivFin.symm.toEmbedding
  let f (i:I) := (emb i).trans (Function.Embedding.subtype _)
  have clean (i:I) (a:Fin k) : Disjoint (P i (f i a)) (B ∪ Z i) := (mem_filter.mp ((emb i a).2)).2
  refine ⟨f,fun i a ↦ (clean i a).mono_right subset_union_left,?_⟩
  intro i j a a' h
  by_cases he : i=j
  · subst j; exact hinj _ _ _ (fun eq ↦ (h.resolve_left (not_not_intro rfl)) ((f i).injective eq))
  rw [disjoint_left]; intro v hv hw
  have h1 := hpage i (f i a) hv; have h2 := hpage j (f j a') hw
  have hn1 : v ∉ Z i := fun hh ↦ disjoint_left.mp (clean i a) hv (mem_union_right _ hh)
  have hn2 : v ∉ Z j := fun hh ↦ disjoint_left.mp (clean j a') hw (mem_union_right _ hh)
  rcases mem_union.mp h1 with hs|ht
  · exact disjoint_left.mp (hdiff i j he) hs h2
  rcases mem_union.mp h2 with hs|ht'
  · exact disjoint_left.mp (hdiff j i (Ne.symm he)) hs h1
  · exact disjoint_left.mp (hdis i j he) (mem_sdiff.mpr ⟨ht,hn1⟩) (mem_sdiff.mpr ⟨ht',hn2⟩)

/-- A finite, deterministic output of independent sparse palette sampling and
balanced trimming. Each chosen anchor avoids the fixed core. Kept page footprints
are disjoint from one another, all anchors and the core. The choice space for
root `i` can, for example, be the subtype of its rich incident edges. -/
theorem choose_frames [Nontrivial I] (p : I → I) (hp : Function.Involutive p)
    (T : I → Finset V) (B : Finset V) (a : ∀ i, C i → V)
    (soft hard : ∀ i, C i → Finset V) (r q k d s K : ℕ)
    (P : ∀ i, C i → Fin r → Finset V)
    (hdeg : ∀ i, d ≤ Fintype.card (C i))
    (hsoft : ∀ i v, (univ.filter (fun c : C i ↦ v ∈ soft i c)).card ≤ s)
    (hwhole : ∀ i c, (soft i c ∪ hard i c).card ≤ K)
    (hsmall : (Fintype.card I)^2*s*(K+B.card) < d)
    (ha : ∀ i c, a i c ∈ soft i c)
    (hsupp : ∀ i c, hard i c ⊆ T i)
    (hsep : ∀ i j, i ≠ j → j ≠ p i → Disjoint (T i) (T j))
    (hlight : ∀ i c, i ≠ p i → (hard i c).card ≤ 2*q)
    (hpage : ∀ i c j, P i c j ⊆ soft i c ∪ hard i c)
    (hpinj : ∀ i c j j', j≠j' → Disjoint (P i c j) (P i c j'))
    (hbudget : k+q+B.card+Fintype.card I ≤ r) :
    ∃ (x : ∀ i, C i) (f : I → (Fin k ↪ Fin r)),
      Function.Injective (fun i ↦ a i (x i)) ∧ (∀ i, a i (x i) ∉ B) ∧
      (∀ i j, Disjoint (P i (x i) (f i j)) (B ∪ univ.image (fun i ↦ a i (x i)))) ∧
      (∀ i i' j j', (i ≠ i' ∨ j ≠ j') → Disjoint (P i (x i) (f i j)) (P i' (x i') (f i' j'))) := by
  classical
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hsmall
  let w : ∀ i, C i → ℝ := fun i _ ↦ (Fintype.card (C i) : ℝ)⁻¹
  have hpos (i:I) : (0:ℝ) < Fintype.card (C i) := by exact_mod_cast (hd.trans_le (hdeg i))
  have hm (i:I) : ∑ c, w i c = 1 := by simp [w,(hpos i).ne']
  let K' := K+B.card
  let whole (i:I) (c:C i) := soft i c ∪ hard i c ∪ B
  have hK (i:I) (c:C i) : (whole i c).card ≤ K' :=
    (card_union_le _ _).trans (Nat.add_le_add_right (hwhole i c) _)
  have hsc (i:I) (v:V) : (∑ c, w i c * (if v ∈ soft i c then 1 else 0)) ≤ (s:ℝ)/d := by
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    calc
      _ = ((univ.filter (fun c : C i ↦ v ∈ soft i c)).card : ℝ) / Fintype.card (C i) := by
        simp only [w, ← mul_sum, sum_boole, div_eq_mul_inv, mul_comm]
      _ ≤ (s:ℝ) / Fintype.card (C i) := by gcongr; exact hsoft i v
      _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg s) hd' (by exact_mod_cast hdeg i)
  have hsc' : (Fintype.card I:ℝ)^2 * ((s:ℝ)/d) * K' < 1 := by
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    field_simp [ne_of_gt hd']; exact_mod_cast hsmall
  obtain ⟨x,_,hc⟩ := select_diffuse w (fun i _ ↦ (inv_nonneg.mpr (hpos i).le)) hm soft whole ((s:ℝ)/d) (by positivity) K' hsc hK hsc'
  have ainj : Function.Injective (fun i ↦ a i (x i)) := by
    intro i j he
    change a i (x i) = a j (x j) at he
    by_contra hn
    exact disjoint_left.mp (hc i j hn) (ha i _) (by rw [he]; exact mem_union_left _ (mem_union_left _ (ha j _)))
  have aclean (i:I) : a i (x i) ∉ B := by
    obtain ⟨j,hj⟩ := exists_ne i
    exact fun h ↦ disjoint_left.mp (hc i j (Ne.symm hj)) (ha i _) (mem_union_right _ h)
  let A := univ.image (fun i ↦ a i (x i))
  have hA : A.card ≤ Fintype.card I := by simpa [A] using (card_image_le (f:=fun i ↦ a i (x i)) (s:=univ))
  let _ := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  obtain ⟨f,hf,hf'⟩ := trim_paired p hp (fun i ↦ soft i (x i)) (fun i ↦ hard i (x i))
    (B ∪ A) r q k (fun i ↦ P i (x i))
    (fun i j h ↦ (hc i j h).mono_right subset_union_left)
    (fun i j h h' ↦ (hsep i j h h').mono (hsupp ..) (hsupp ..))
    (fun i h ↦ (card_le_card inter_subset_left).trans (hlight i _ h))
    (fun i ↦ hpage i _) (fun i ↦ hpinj i _) (by have := card_union_le B A; omega)
  exact ⟨x,f,ainj,aclean,hf,hf'⟩

end Erdos713.Palette
