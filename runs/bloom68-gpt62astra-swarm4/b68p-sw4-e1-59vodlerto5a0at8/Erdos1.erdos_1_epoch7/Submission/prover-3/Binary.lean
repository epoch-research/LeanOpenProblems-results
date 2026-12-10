import FormalConjecturesUtil

/-! # From separated integer forms to sets with distinct binary subset sums -/

namespace Erdos1Aux
open Finset

private def digits {k : ℕ} (s : Finset (Fin k)) : ℕ := ∑ i ∈ s, 2 ^ i.val

private lemma digits_inj {k : ℕ} : Function.Injective (digits (k := k)) := by
  intro s t h
  apply Finset.map_injective (Fin.valEmbedding (n := k))
  apply Finset.geomSum_injective (n := 2) (by decide)
  simpa [Finset.sum_map, digits] using h

private lemma digits_lt {k : ℕ} (s : Finset (Fin k)) : digits s < 2 ^ k := by
  have h := Finset.sum_le_univ_sum_of_nonneg (s := s) (fun i : Fin k => Nat.zero_le (2 ^ i.val))
  rw [Fin.sum_univ_eq_sum_range] at h
  have h' : (∑ i ∈ Finset.range k, 2 ^ i) + 1 = 2 ^ k := by
    simpa using geom_sum_mul_add (1 : ℕ) k
  unfold digits
  omega

private lemma abs_form_inj {m k : ℕ} (a : Fin m → ℤ)
    (hker : ∀ z : Fin m → ℤ, (∀ i, |z i| < (2 : ℤ) ^ k) →
      (∑ i, a i * z i) = 0 → z = 0)
    (x y : Fin m → ℕ) (hx : ∀ i, x i < 2 ^ k) (hy : ∀ i, y i < 2 ^ k)
    (h : (∑ i, (a i).natAbs * x i) = ∑ i, (a i).natAbs * y i) : x = y := by
  let z : Fin m → ℤ := fun i => if 0 ≤ a i then (x i : ℤ) - y i else (y i : ℤ) - x i
  have hz : z = 0 := by
    apply hker
    · intro i
      have hx' : (x i : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast hx i
      have hy' : (y i : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast hy i
      dsimp [z]; split <;> rw [abs_lt] <;> omega
    · have hh : (∑ i, ((a i).natAbs : ℤ) * (x i : ℤ)) -
                  (∑ i, ((a i).natAbs : ℤ) * (y i : ℤ)) = 0 := by
        apply sub_eq_zero.mpr
        exact_mod_cast h
      rw [← Finset.sum_sub_distrib] at hh
      convert hh using 1
      apply Finset.sum_congr rfl
      intro i _
      rw [← Int.abs_eq_natAbs]; dsimp [z]; split_ifs with hi
      · rw [abs_of_nonneg hi]; ring
      · rw [abs_of_neg (lt_of_not_ge hi)]; ring
  funext i
  have hi := congrFun hz i
  dsimp [z] at hi; split_ifs at hi <;> omega

/-- Expanding each coefficient of a separated form into `k` binary weights preserves
all `2^((d+1)*k)` subset sums and multiplies the maximum by less than `2^k`. -/
theorem binaryCounterexample {d k : ℕ} {ε : ℝ} (a : Fin (d + 1) → ℤ)
    (hk : 0 < k) (he : 0 < ε)
    (hsize : ∀ i, |(a i : ℝ)| ≤ ε * (2 : ℝ) ^ (d * k))
    (hker : ∀ z : Fin (d + 1) → ℤ, (∀ i, |z i| < (2 : ℤ) ^ k) →
      (∑ i, a i * z i) = 0 → z = 0) :
    ∃ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective ∧
      N ≠ 0 ∧ ¬ ε * 2 ^ A.card < N := by
  classical
  let w : Fin (d+1) × Fin k → ℕ := fun p => (a p.1).natAbs * 2 ^ p.2.val
  let fiber (S : Finset (Fin (d+1) × Fin k)) (i : Fin (d+1)) : Finset (Fin k) :=
    univ.filter fun j => (i,j) ∈ S
  have hsum (S : Finset (Fin (d+1) × Fin k)) :
      S.sum w = ∑ i, (a i).natAbs * digits (fiber S i) := by
    rw [← Finset.sum_ite_mem_eq S w, Fintype.sum_prod_type]
    simp [digits, fiber, Finset.sum_filter, Finset.mul_sum, w, mul_ite]
  have hsub : Function.Injective (fun S : Finset (Fin (d+1) × Fin k) => S.sum w) := by
    intro S T h
    change S.sum w = T.sum w at h
    rw [hsum, hsum] at h
    have hF := abs_form_inj a hker (fun i => digits (fiber S i))
      (fun i => digits (fiber T i)) (fun _ => digits_lt _) (fun _ => digits_lt _) h
    ext ⟨i,j⟩
    have heq : fiber S i = fiber T i := digits_inj (congrFun hF i)
    simpa [fiber] using (Finset.ext_iff.mp heq j)
  have hw : Function.Injective w := by
    intro p q h
    apply Finset.singleton_inj.mp
    apply hsub
    simpa using h
  have hpos (p) : 0 < w p := by
    by_contra! h
    have hh : ({p} : Finset (Fin (d+1) × Fin k)) = ∅ := by
      apply hsub
      simp [Nat.eq_zero_of_le_zero h]
    simp at hh
  let A := univ.image w
  have himage {S : Finset ℕ} (hS : S ⊆ A) :
      (univ.filter fun p => w p ∈ S).image w = S := by
    ext b
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨p,hp,rfl⟩; exact hp
    · intro hb
      obtain ⟨p,_,rfl⟩ := mem_image.mp (hS hb)
      exact ⟨p,hb,rfl⟩
  have hne : A.Nonempty := by
    exact ⟨w (0,⟨0,hk⟩), Finset.mem_image_of_mem _ (mem_univ _)⟩
  let N := A.max' hne
  have hN : N ∈ A := A.max'_mem hne
  obtain ⟨q,_,hq⟩ := mem_image.mp hN
  refine ⟨N,A,?_,?_,?_,?_⟩
  · intro b hb
    obtain ⟨p,_,rfl⟩ := mem_image.mp hb
    exact mem_Icc.mpr ⟨hpos p, A.le_max' _ hb⟩
  · rintro ⟨S,hS⟩ ⟨T,hT⟩ h
    change S.sum id = T.sum id at h
    apply Subtype.ext
    have hs := himage (mem_powerset.mp hS)
    have ht := himage (mem_powerset.mp hT)
    rw [← hs, ← ht, sum_image hw.injOn, sum_image hw.injOn] at h
    have := hsub (by simpa only [id_eq] using h)
    exact hs.symm.trans ((congrArg (image w) this).trans ht)
  · exact hq ▸ (hpos q).ne'
  · have hcard : A.card = (d+1)*k := by
      simp [A, Finset.card_image_of_injective _ hw]
    have h1 : ((a q.1).natAbs : ℝ) ≤ ε * (2 : ℝ) ^ (d*k) := by
      have hv : ((a q.1).natAbs : ℝ) = |(a q.1 : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hv]; exact hsize _
    have h2 : (2 : ℝ)^q.2.val ≤ (2 : ℝ)^k := pow_le_pow_right₀ (by norm_num) q.2.isLt.le
    apply not_lt.mpr
    rw [hcard, Nat.add_mul, one_mul, pow_add, ← mul_assoc, ← hq]
    dsimp [w]; push_cast
    exact mul_le_mul h1 h2 (by positivity) (by positivity)

end Erdos1Aux
