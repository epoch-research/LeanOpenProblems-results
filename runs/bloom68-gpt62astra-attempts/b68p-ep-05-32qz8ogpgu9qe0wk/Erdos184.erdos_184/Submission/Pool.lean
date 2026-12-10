import Submission.Interfaces

/-! # A small pool of common neighbors

Count tuples with replacement in `A`, taking their support for the pool. For a
rich pair, use a grid of distinct witnesses: hitting every row gives distinct
common neighbors. Two batches of draws suffice to make a missed row rare.
-/

namespace EG184
open Finset

private def draws (A : Block) (m : ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset fun _ => A

private lemma card_draws (A : Block) (m : ℕ) : (draws A m).card = A.card ^ m :=
  Fintype.card_piFinset_const _ _

private def drawn {m : ℕ} (f : Fin m → ℕ) : Block := univ.image f

/-- With `a` possible misses and `b` possible hits, the linear term of
Bernoulli's inequality bounds the miss fraction of a batch of `k` draws. -/
private lemma batch_bound {a b n k t : ℕ} (hab : a + b = n) (hn : 0 < n)
    (ht : n * t ≤ (k + 1) * b) : a ^ k * t ≤ n ^ k := by
  have h := pow_add_mul_le_add_pow (Nat.zero_le a) (Nat.zero_le (2*a+b)) (k+1)
  simp only [Nat.cast_id, Nat.add_sub_cancel, hab] at h
  apply Nat.le_of_mul_le_mul_right (c := n) _ hn
  calc
    a ^ k * t * n = a ^ k * (n * t) := by ac_rfl
    _ ≤ a ^ k * ((k + 1) * b) := Nat.mul_le_mul_left _ ht
    _ = (k + 1) * a ^ k * b := by ac_rfl
    _ ≤ n ^ (k + 1) := (Nat.le_add_left ..).trans h
    _ = n ^ k * n := pow_succ ..

/-- In a tuple of length `floor(n/p^60)`, missing a fixed block of `p^95`
vertices costs a factor of at least `p^68`. The last, possibly odd, draw
need not be used in the two-batch estimate. -/
private lemma miss_bound (p n : ℕ) (hp : 2 ≤ p) (hn : p^95 ≤ n) :
    (n - p^95) ^ (n / p^60) * p^68 ≤ n ^ (n / p^60) := by
  let q := n / (2 * p^60)
  have hp₀ : 0 < p := by omega
  have hd : 0 < 2 * p^60 := by positivity
  have hsize : n * p^34 ≤ (q + 1) * p^95 := calc
    _ ≤ (2 * p^60 * (q + 1)) * p^34 :=
      Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ n hd).le
    _ = (q + 1) * (2 * p^94) := by ring
    _ ≤ (q + 1) * (p * p^94) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp)
    _ = _ := by ring
  have hb := batch_bound (Nat.sub_add_cancel hn) ((Nat.pow_pos hp₀).trans_le hn) hsize
  have hq : q + q ≤ n / p^60 := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos hp₀)).mpr
    calc
      (q + q) * p^60 = q * (2 * p^60) := by ring
      _ ≤ n := Nat.div_mul_le_self ..
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hq
  rw [hr]
  calc
    (n - p^95) ^ (q + q + r) * p^68 =
        (((n - p^95)^q * p^34) * ((n - p^95)^q * p^34)) * (n - p^95)^r := by
      simp only [pow_add]; ring
    _ ≤ (n^q * n^q) * n^r :=
      Nat.mul_le_mul (Nat.mul_le_mul hb hb) (Nat.pow_le_pow_left (Nat.sub_le ..) _)
    _ = n ^ (q + q + r) := by simp only [pow_add]

/-- Embed `L` rows of `b` distinct witnesses in `C`. Every tuple with fewer
than `L` distinct hits lies in the union of the `L` row-miss events. -/
private lemma few_hits {A C : Block} (L b m : ℕ) (hCA : C ⊆ A) (hgrid : L * b ≤ C.card) :
    ((draws A m).filter fun f => (C ∩ drawn f).card < L).card ≤
      L * (A.card - b)^m := by
  classical
  have hdom : Fintype.card (Fin L × Fin b) ≤ C.card := by simpa using hgrid
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset hdom
  let row (i : Fin L) := univ.image (fun j : Fin b => e (i,j))
  have hrC (i : Fin L) : row i ⊆ C :=
    image_subset_iff.mpr fun j _ => he ⟨(i,j), rfl⟩
  have hrow (i : Fin L) : (row i).card = b := by
    have hi : Function.Injective (fun j : Fin b => e (i,j)) :=
      fun _ _ h => congrArg Prod.snd (e.injective h)
    simp [row, card_image_of_injective _ hi]
  let miss (i : Fin L) := draws (A \ row i) m
  have hsub : ((draws A m).filter fun f => (C ∩ drawn f).card < L) ⊆ univ.biUnion miss := by
    intro f hf
    obtain ⟨hfA, hlt⟩ := mem_filter.mp hf
    by_contra hout
    have hits (i : Fin L) : ∃ j : Fin b, e (i,j) ∈ drawn f := by
      by_contra! hmiss
      apply hout
      refine mem_biUnion.mpr ⟨i, mem_univ _, Fintype.mem_piFinset.mpr fun k => ?_⟩
      refine mem_sdiff.mpr ⟨Fintype.mem_piFinset.mp hfA k, ?_⟩
      intro hk
      obtain ⟨j, _, hj⟩ := mem_image.mp hk
      exact hmiss j (hj ▸ mem_image_of_mem f (mem_univ k))
    choose j hj using hits
    have inj : Function.Injective (fun i : Fin L => e (i,j i)) :=
      fun _ _ h => congrArg Prod.fst (e.injective h)
    have hle : (univ : Finset (Fin L)).card ≤ (C ∩ drawn f).card :=
      card_le_card_of_injOn _ (fun i _ => mem_inter.mpr ⟨he ⟨_, rfl⟩, hj i⟩) inj.injOn
    exact hlt.not_ge (by simpa using hle)
  calc
    _ ≤ (univ.biUnion miss).card := card_le_card hsub
    _ ≤ univ.card * (A.card - b)^m := card_biUnion_le_card_mul _ _ _ (fun i _ => by
      simp only [miss, card_draws, card_sdiff_of_subset ((hrC i).trans hCA), hrow, le_refl])
    _ = _ := by simp

/-- For any set of at least `p^100` witnesses, at most one tuple in `p^36`
fails to supply `16*p^4` distinct witnesses. -/
private lemma pair_bound {A C : Block} {p : ℕ} (hp : 16 ≤ p) (hCA : C ⊆ A)
    (hC : p^100 ≤ C.card) :
    ((draws A (A.card / p^60)).filter fun f => (C ∩ drawn f).card < 16*p^4).card * p^36 ≤
      (draws A (A.card / p^60)).card := by
  have hp₀ : 0 < p := by omega
  have hg : (16*p^4)*p^95 ≤ C.card := calc
    _ ≤ (p*p^4)*p^95 := by gcongr
    _ = p^100 := by ring
    _ ≤ _ := hC
  have hn : p^95 ≤ A.card :=
    (Nat.pow_le_pow_right hp₀ (by decide : 95 ≤ 100)).trans (hC.trans (card_le_card hCA))
  have hscale : (16*p^4)*p^36 ≤ p^68 := calc
    _ ≤ (p*p^4)*p^36 := by gcongr
    _ = p^41 := by ring
    _ ≤ _ := Nat.pow_le_pow_right hp₀ (by decide)
  let m := A.card / p^60
  calc
    _ ≤ ((16*p^4) * (A.card - p^95)^m) * p^36 := Nat.mul_le_mul_right _ (few_hits _ _ m hCA hg)
    _ = (A.card - p^95)^m * ((16*p^4)*p^36) := by ac_rfl
    _ ≤ (A.card - p^95)^m * p^68 := Nat.mul_le_mul_left _ hscale
    _ ≤ A.card^m := miss_bound p A.card (by omega) hn
    _ = _ := (card_draws ..).symm

private def fails (E : ES) (p : ℕ) {m : ℕ} (f : Fin m → ℕ) (B : Block) : Prop :=
  ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ ((nb E x ∩ nb E y) ∩ drawn f).card < 16*p^4

open scoped Classical in
/-- Union bound over the distinct ordered pairs of one group. -/
private lemma group_bound {E : ES} {A B : Block} {p : ℕ} (hp : 16 ≤ p)
    (hA : verts E ⊆ A) (hB : B.card = p^16) (hr : Rich E (p^100) B) :
    ((draws A (A.card / p^60)).bipartiteBelow (fails E p) B).card * p^4 ≤
      (draws A (A.card / p^60)).card := by
  let T := draws A (A.card / p^60)
  let Q := (B ×ˢ B).filter fun z => z.1 ≠ z.2
  let bad (z : ℕ × ℕ) := T.filter fun f => ((nb E z.1 ∩ nb E z.2) ∩ drawn f).card < 16*p^4
  have hsub : T.bipartiteBelow (fails E p) B ⊆ Q.biUnion bad := by
    intro f hf
    obtain ⟨hfT, x, hx, y, hy, hxy, hlt⟩ := mem_filter.mp hf
    exact mem_biUnion.mpr ⟨(x,y), mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩, hxy⟩,
      mem_filter.mpr ⟨hfT, hlt⟩⟩
  have hbad (z : ℕ × ℕ) (hz : z ∈ Q) : (bad z).card ≤ T.card / p^36 := by
    obtain ⟨hmem, hne⟩ := mem_filter.mp hz
    obtain ⟨hx, hy⟩ := mem_product.mp hmem
    have hC : nb E z.1 ∩ nb E z.2 ⊆ A :=
      inter_subset_left.trans ((filter_subset ..).trans hA)
    apply (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < p) _)).mpr
    exact pair_bound hp hC (hr _ hx _ hy hne)
  have hQ : Q.card ≤ p^32 := calc
    _ ≤ (B ×ˢ B).card := card_filter_le ..
    _ = p^32 := by rw [card_product, hB]; ring
  calc
    _ ≤ (Q.card * (T.card / p^36)) * p^4 := Nat.mul_le_mul_right _
      ((card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ hbad))
    _ ≤ (p^32 * (T.card / p^36)) * p^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hQ)
    _ = (T.card / p^36) * p^36 := by ring
    _ ≤ _ := Nat.div_mul_le_self ..

/-- Take the support of a tuple with at most a `1/p^4` fraction of failed
groups. Their union is the exceptional set `W`. -/
theorem hubPool : HubPool := by
  classical
  refine ⟨16, ?_⟩
  intro E A J p hA hp _ hJ hdis hrich
  let m := A.card / p^60
  let T := draws A m
  have hT : T.Nonempty := by
    apply card_pos.mp
    rw [card_draws]
    by_cases h : A.card = 0
    · simp [m, h]
    · exact Nat.pow_pos (Nat.pos_of_ne_zero h)
  let fail := fails E p (m := m)
  have havg : ∑ f ∈ T, (J.bipartiteAbove fail f).card * p^4 ≤ ∑ _ ∈ T, J.card := calc
    _ = (∑ f ∈ T, (J.bipartiteAbove fail f).card) * p^4 := (sum_mul ..).symm
    _ = (∑ B ∈ J, (T.bipartiteBelow fail B).card) * p^4 := by
      rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fail]
    _ = ∑ B ∈ J, (T.bipartiteBelow fail B).card * p^4 := sum_mul ..
    _ ≤ ∑ _ ∈ J, T.card := sum_le_sum fun B hB =>
      group_bound hp hA (hrich B hB).1 (hrich B hB).2
    _ = _ := by simp [Nat.mul_comm]
  obtain ⟨f, hf, hfew⟩ := exists_le_of_sum_le hT havg
  let F := J.bipartiteAbove fail f
  let W := F.biUnion id
  have hF : F ⊆ J := filter_subset ..
  have hW : W ⊆ A := (biUnion_subset_biUnion_of_subset_left id hF).trans hJ
  have hR : drawn f ⊆ A := image_subset_iff.mpr fun i _ => Fintype.mem_piFinset.mp hf i
  have hsizeR : (drawn f).card ≤ m := calc
    _ ≤ (univ : Finset (Fin m)).card := card_image_le
    _ = m := by simp
  have hsizeW : W.card ≤ F.card * p^16 :=
    card_biUnion_le_card_mul F id _ fun B hB => (hrich B (hF hB)).1.le
  have hmass : J.card * p^16 ≤ A.card := calc
    _ = ∑ _ ∈ J, p^16 := by simp
    _ = ∑ B ∈ J, B.card := sum_congr rfl fun B hB => (hrich B hB).1.symm
    _ = (J.biUnion id).card := (card_biUnion hdis).symm
    _ ≤ _ := card_le_card hJ
  refine ⟨drawn f, W, hR, hW, (Nat.mul_le_mul_right _ hsizeR).trans (Nat.div_mul_le_self ..), ?_, ?_⟩
  · calc
      W.card * p^4 ≤ (F.card * p^16) * p^4 := Nat.mul_le_mul_right _ hsizeW
      _ = (F.card * p^4) * p^16 := by ac_rfl
      _ ≤ J.card * p^16 := Nat.mul_le_mul_right _ hfew
      _ ≤ _ := hmass
  · intro B hB
    by_cases hbad : fail f B
    · exact Or.inl (subset_biUnion_of_mem id (show B ∈ F from mem_filter.mpr ⟨hB,hbad⟩))
    · right
      intro x hx y hy hne
      exact Nat.le_of_not_lt (fun hlt => hbad ⟨x, hx, y, hy, hne, hlt⟩)

end EG184
