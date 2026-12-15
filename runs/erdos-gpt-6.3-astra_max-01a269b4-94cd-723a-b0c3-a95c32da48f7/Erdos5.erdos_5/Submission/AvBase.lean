import Submission.Sieve

/-!
# Real-valued primitive tests on squarefree moduli

We use the elementary orthogonal decomposition according to the primes on which
a residue class test has mean zero. No complex characters are needed.
-/

open Finset Real
noncomputable section

namespace Erdos5.Av

def md (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

def Primes (s : Finset ℕ) : Prop := ∀ p ∈ s, Nat.Prime p

theorem Primes.pos {s : Finset ℕ} (h : Primes s) : 0 < md s :=
  prod_pos fun p hp => (h p hp).pos

theorem Primes.inject {s u : Finset ℕ} (hs : Primes s) (hu : Primes u) (h : md s = md u) : s = u :=
  (Nat.primeFactors_prod hs).symm.trans ((congrArg Nat.primeFactors h).trans (Nat.primeFactors_prod hu))

theorem prime_sets_card {S : Finset (Finset ℕ)} {Q : ℕ}
    (hS : ∀ s ∈ S, Primes s ∧ md s ≤ Q) : S.card ≤ Q := by
  have h := card_le_card_of_injOn md (s := S) (t := Icc 1 Q)
    (fun s hs => mem_Icc.mpr ⟨(hS s hs).1.pos,(hS s hs).2⟩)
    (fun s hs u hu e => (hS s hs).1.inject (hS u hu).1 e)
  simpa using h

inductive Centered (s : Finset ℕ) : (ℕ → ℝ) → Prop
  | base (f : ℕ → ℕ → ℝ)
      (per : ∀ p ∈ s, ∀ x y : ℕ, x ≡ y [MOD p] → f p x = f p y)
      (mean : ∀ p ∈ s, ∑ x ∈ range p, f p x = 0) :
      Centered s (fun x => ∏ p ∈ s, f p x)
  | zero : Centered s (fun _ => 0)
  | add {f g : ℕ → ℝ} (hf : Centered s f) (hg : Centered s g) :
      Centered s (fun x => f x + g x)
  | scale {f : ℕ → ℝ} (c : ℝ) (hf : Centered s f) : Centered s (fun x => c * f x)

namespace Centered
variable {s : Finset ℕ} {f : ℕ → ℝ}

theorem sum {ι : Type*} (I : Finset ι) {g : ι → ℕ → ℝ}
    (hg : ∀ i ∈ I, Centered s (g i)) : Centered s (fun x => ∑ i ∈ I, g i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (Centered.zero (s := s))
  | insert i I hi ih =>
    simp_rw [sum_insert hi]
    exact (hg i (mem_insert_self ..)).add (ih fun j hj => hg j (mem_insert_of_mem hj))

theorem per (h : Centered s f) (x y : ℕ) (he : x ≡ y [MOD md s]) : f x = f y := by
  induction h with
  | base a hp hm => exact prod_congr rfl fun p h => hp p h x y (he.of_dvd (dvd_prod_of_mem _ h))
  | zero => rfl
  | add _ _ ih ig => exact congrArg₂ (· + ·) ih ig
  | scale c _ ih => exact congrArg (c * ·) ih

theorem mean (h : Centered s f) (hs : Primes s) (hne : s.Nonempty) :
    ∑ i ∈ range (md s), f i = 0 := by
  induction h with
  | base a hp hm =>
    obtain ⟨p,hp'⟩ := hne
    rw [md, Sift.crt_sum hs a hp, prod_eq_zero hp' (hm p hp')]
  | zero => simp
  | add _ _ ih ig => rw [sum_add_distrib, ih, ig, add_zero]
  | scale c _ ih => rw [← mul_sum, ih, mul_zero]

theorem mul {u : Finset ℕ} {g : ℕ → ℝ} (hf : Centered s f) (hg : Centered u g)
    (hd : Disjoint s u) : Centered (s ∪ u) (fun i => f i * g i) := by
  classical
  induction hf with
  | zero => simpa using (Centered.zero (s := s ∪ u))
  | add _ _ ih ig => simpa only [add_mul] using ih.add ig
  | scale c _ ih => simpa only [mul_assoc] using ih.scale c
  | base a hp hm =>
    induction hg with
    | zero => simpa using (Centered.zero (s := s ∪ u))
    | add _ _ ih ig => simpa only [mul_add] using ih.add ig
    | scale c _ ih => simpa only [mul_left_comm c] using ih.scale c
    | base b hq hn =>
      let g := fun p => if p ∈ s then a p else b p
      have hgu (p) (h : p ∈ u) : g p = b p := if_neg (disjoint_left.mp hd.symm h)
      have hgs (p) (h : p ∈ s) : g p = a p := if_pos h
      have he (x : ℕ) : (∏ p ∈ s, a p x) * ∏ p ∈ u, b p x = ∏ p ∈ s ∪ u, g p x := by
        rw [prod_union hd]
        exact congrArg₂ (· * ·) (prod_congr rfl fun p h => by rw [hgs p h])
          (prod_congr rfl fun p h => by rw [hgu p h])
      simp_rw [he]
      refine base g ?_ ?_
      · intro p h
        rcases mem_union.mp h with h|h
        · rw [hgs p h]; exact hp p h
        · rw [hgu p h]; exact hq p h
      · intro p h
        rcases mem_union.mp h with h|h
        · rw [hgs p h]; exact hm p h
        · rw [hgu p h]; exact hn p h

end Centered

structure Test (s : Finset ℕ) (f : ℕ → ℝ) : Prop where
  center : Centered s f
  unit : ∀ x, ¬ Nat.Coprime (md s) x → f x = 0

theorem Test.dilate {s : Finset ℕ} {f : ℕ → ℝ} (h : Test s f) (hs : Primes s) (n : ℕ) :
    Centered s (fun x => f (n*x)) := by
  by_cases hn : (md s).Coprime n
  · have hc := h.center
    clear h
    induction hc with
    | zero => exact Centered.zero
    | add _ _ ih ig => exact ih.add ig
    | scale c _ ih => exact ih.scale c
    | base a hp hm =>
      refine Centered.base (fun p x => a p (n*x)) (fun p h x y he => hp p h _ _ (he.mul_left _)) ?_
      intro p h
      have hpn : p.Coprime n := Nat.coprime_prod_left_iff.mp hn p h
      simpa only [zero_add, hm p h] using Sift.affine_sum (hs p h).pos hpn 0 (a p) (hp p h)
  · have he (x : ℕ) : f (n*x) = 0 := h.unit _ fun h' => hn ((Nat.coprime_mul_iff_right.mp h').1)
    simp_rw [he]; exact Centered.zero

end Erdos5.Av
