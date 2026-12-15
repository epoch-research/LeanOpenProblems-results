import Submission.Blocks
/-! A product of different prime blocks recovers all the choices. -/
noncomputable section
namespace E821
open Finset Real

lemma Frame.mul_large {a : Frame} {x y : ℕ} (hx : a.large x) (hy : a.large y) : a.large (x*y) := by
  refine ⟨⟨Nat.mul_pos hx.1.1 hy.1.1,fun p hp h h' => ?_⟩,a.b.clean_mul hx.2 hy.2⟩
  exact (hp.dvd_mul.mp h').elim (hx.1.2 _ hp h) (hy.1.2 _ hp h)

lemma blend_mem {A P : Finset ℕ} {x p : ℕ} (hx : x ∈ A) (hp : p ∈ P) : x*p ∈ blend A P :=
  mem_image.mpr ⟨(x,p),mem_product.mpr ⟨hx,hp⟩,rfl⟩

lemma mem_blend {A P : Finset ℕ} {n : ℕ} (hn : n ∈ blend A P) :
    ∃ x ∈ A, ∃ p ∈ P, n = x*p := by
  obtain ⟨⟨x,p⟩,h,rfl⟩ := mem_image.mp hn
  exact ⟨x,(mem_product.mp h).1,p,(mem_product.mp h).2,rfl⟩

lemma sum_blend (A P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (h : ∀ x ∈ A, ∀ p ∈ P, ¬p ∣ x) (F : ℕ → ℝ) :
    (∑ u ∈ blend A P, F u) = ∑ x ∈ A, ∑ p ∈ P, F (x*p) := by
  rw [blend,sum_image,sum_product]
  rintro ⟨x,p⟩ hx ⟨y,q⟩ hy he
  obtain ⟨hx,hp'⟩ := mem_product.mp hx
  obtain ⟨hy,hq'⟩ := mem_product.mp hy
  change x*p = y*q at he
  have hd : p ∣ y*q := he ▸ dvd_mul_left p x
  have heq := (Nat.prime_dvd_prime_iff_eq (hp _ hp') (hp _ hq')).mp
    (((hp _ hp').dvd_mul.mp hd).resolve_left (h _ hy _ hp'))
  change p = q at heq
  subst q
  rw [Nat.eq_of_mul_eq_mul_right (hp _ hp').pos he]

namespace Blocks
variable {a : Frame} (b : Blocks a)

lemma chain_large {i x : ℕ} (hi : i ≤ b.m) (h : x ∈ chain b.W i) : a.large x := by
  induction i generalizing x with
  | zero => simpa [chain] using (show ∀ x ∈ chain b.W 0, a.large x from by simp [chain,a.large_one]) x h
  | succ i ih =>
    obtain ⟨y,hy,p,hp,rfl⟩ := mem_blend h
    exact Frame.mul_large (ih (by omega) hy) (b.large _ hi _ hp)

lemma chain_factor {i x p : ℕ} (hi : i ≤ b.m) (h : x ∈ chain b.W i)
    (hp : p.Prime) (hd : p ∣ x) : ∃ j < i, p ∈ b.W j := by
  induction i generalizing x with
  | zero => simp [chain] at h; subst x; exact False.elim (hp.not_dvd_one hd)
  | succ i ih =>
    obtain ⟨y,hy,q,hq,rfl⟩ := mem_blend h
    rcases hp.dvd_mul.mp hd with h|h
    · obtain ⟨j,hj,he⟩ := ih (by omega) hy h
      exact ⟨j,by omega,he⟩
    · exact ⟨i,by omega,by rwa [(Nat.prime_dvd_prime_iff_eq hp (b.prime _ hi _ hq)).mp h]⟩

lemma chain_sum {i : ℕ} (hi : i < b.m) (F : ℕ → ℝ) :
    (∑ z ∈ chain b.W (i+1), F z) = ∑ d ∈ chain b.W i, ∑ p ∈ b.W i, F (d*p) := by
  refine sum_blend _ _ (b.prime i hi) ?_ F
  intro d hd p hp h
  obtain ⟨j,hj,h⟩ := b.chain_factor hi.le hd (b.prime i hi p hp) h
  exact disjoint_left.mp (b.disj j i hj hi) h hp
end Blocks
end E821
