import Submission.Interfaces

/-! A simultaneous multicover of polynomially many large neighbourhoods, by a
small vertex reservoir. The tuple counts below use the elementary batch and
row arguments of `Submission.Pool`, with parameters for order shaving. -/
namespace EG184.Thin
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

set_option exponentiation.threshold 512 in
/-- Sixteen independent batches; a missed row loses a factor `s^18` per batch. -/
private lemma row_miss {s n : ℕ} (hs : 16 ≤ s) (hn : s^20 ≤ n) :
    (n-s^20)^(16*(n/(16*s))) * s^288 ≤ n^(16*(n/(16*s))) := by
  let k := n/(16*s)
  have hp : 0 < s := by omega
  have hsize : n * s^18 ≤ (k+1)*s^20 := calc
    _ ≤ (16*s*(k+1))*s^18 := Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ n (by positivity)).le
    _ = (k+1)*(16*s^19) := by ring
    _ ≤ (k+1)*(s*s^19) := by gcongr
    _ = _ := by ring
  have hb := batch_bound (Nat.sub_add_cancel hn) ((Nat.pow_pos hp).trans_le hn) hsize
  simpa only [mul_pow, ← pow_mul, Nat.mul_comm k 16] using Nat.pow_le_pow_left hb 16

/-- Each large set in `J` gets `s^70` distinct representatives in the same
reservoir. Its entire incident edge set can later be left unpaid. -/
theorem pool {A : Block} {J : Family} {s : ℕ} (hs : 16 ≤ s) (hn : s^95 ≤ A.card)
    (hJ : J.card ≤ s^210) (hlarge : ∀ C ∈ J, C ⊆ A ∧ s^95 ≤ C.card) :
    ∃ U ⊆ A, U.card*s ≤ A.card ∧ ∀ C ∈ J, s^70 ≤ (C ∩ U).card := by
  classical
  have hp : 0 < s := by omega
  let m := 16*(A.card/(16*s))
  let T := draws A m
  let bad (C : Block) := T.filter fun f => (C ∩ drawn f).card < s^70
  have hrow := row_miss hs ((Nat.pow_le_pow_right hp (by decide : 20 ≤ 95)).trans hn)
  have hset (C : Block) (hC : C ∈ J) : (bad C).card ≤ s^70*(A.card - s^20)^m :=
    few_hits _ _ _ (hlarge _ hC).1 ((by rw [← pow_add]; exact Nat.pow_le_pow_right hp (by decide) :
      s^70*s^20 ≤ s^95).trans (hlarge _ hC).2)
  have hcount : (J.biUnion bad).card * s^8 ≤ T.card := calc
    _ ≤ (J.card*(s^70*(A.card-s^20)^m))*s^8 := Nat.mul_le_mul_right _ (card_biUnion_le_card_mul _ _ _ hset)
    _ ≤ (s^210*(s^70*(A.card-s^20)^m))*s^8 := by gcongr
    _ = (A.card-s^20)^m*s^288 := by ring
    _ ≤ _ := (hrow.trans_eq (card_draws ..).symm)
  have hpos : 0 < T.card := by rw [card_draws]; exact Nat.pow_pos ((Nat.pow_pos hp).trans_le hn)
  have hfac : 2 ≤ s^8 := (by omega : 2 ≤ s).trans (Nat.le_self_pow (by decide) s)
  have hlt : (J.biUnion bad).card < T.card := by nlinarith
  obtain ⟨f,hf,hgood⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨drawn f, image_subset_iff.mpr fun i _ => Fintype.mem_piFinset.mp hf i, ?_, ?_⟩
  · have hsize : (drawn f).card ≤ m := card_image_le.trans (by simp)
    calc
      _ ≤ m*s := Nat.mul_le_mul_right _ hsize
      _ = (A.card/(16*s))*(16*s) := by dsimp [m]; ac_rfl
      _ ≤ _ := Nat.div_mul_le_self ..
  · intro C hC; by_contra! hh
    exact hgood (mem_biUnion.mpr ⟨C,hC,mem_filter.mpr ⟨hf,hh⟩⟩)

end EG184.Thin
