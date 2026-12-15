import Submission.Rising

/-!
# Hilbert function bound for a pair of rising-factorial equations

Use the polynomials `x^a * rise b y 1 * rise c z 1` with `b < h`, `c < g`.
The window contains the polynomials with `a < n` and enlarging `n` costs at
most `h*g` dimensions per step.  Reducing products with a long rising factorial
costs only the number of full wraps of the corresponding short index, plus one.
-/

namespace Erdos478.Win
noncomputable section
open Finset Module
variable {Ω K : Type*} [Field K]

/-- The ordinary step-one rising factorial evaluated on a function. -/
def P (k : ℕ) (x : Ω → K) : Ω → K := fun t => rise k (x t) 1

def term (x y z e : Ω → K) (a b c : ℕ) := x^a * P b y * P c z * e

def win (x y z e : Ω → K) (n h g : ℕ) : Submodule K (Ω → K) :=
  Submodule.span K (Set.range fun i : Fin n × Fin h × Fin g =>
    term x y z e i.1.val i.2.1.val i.2.2.val)

variable {x y z e f : Ω → K} {n m h g D d i : ℕ}

instance win_finite : FiniteDimensional K (win x y z e n h g) :=
  FiniteDimensional.span_of_finite K (Set.finite_range _)

lemma mem {a b c : ℕ} (ha : a < n) (hb : b < h) (hc : c < g) :
    term x y z e a b c ∈ win x y z e n h g :=
  Submodule.subset_span (Set.mem_range.mpr ⟨(⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩),rfl⟩)

lemma win_le {U : Submodule K (Ω → K)}
    (H : ∀ a b c, a < n → b < h → c < g → term x y z e a b c ∈ U) :
    win x y z e n h g ≤ U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,b,c⟩,rfl⟩
  exact H _ _ _ a.isLt b.isLt c.isLt

lemma mono (hn : n ≤ m) : win x y z e n h g ≤ win x y z e m h g :=
  win_le fun _ _ _ ha hb hc => mem (ha.trans_le hn) hb hc

lemma flip : win x y z e n h g = win x z y e n g h := by
  apply le_antisymm <;> apply win_le <;> intro a b c ha hb hc
  · convert mem (x := x) (y := z) (z := y) (e := e) ha hc hb using 1
    simp only [term]; ring
  · convert mem (x := x) (y := y) (z := z) (e := e) ha hc hb using 1
    simp only [term]; ring

lemma rank (x y z e : Ω → K) (n h g : ℕ) : finrank K (win x y z e n h g) ≤ n*h*g := by
  classical
  let F := fun i : Fin n × Fin h × Fin g => term x y z e i.1.val i.2.1.val i.2.2.val
  refine (finrank_span_le_card (Set.range F)).trans ?_
  rw [Set.toFinset_card]
  simpa [Fintype.card_prod, mul_assoc] using Fintype.card_range_le F

lemma growth (x y z e : Ω → K) (n h g L : ℕ) :
    finrank K (win x y z e (n+L) h g) ≤ finrank K (win x y z e n h g) + L*h*g := by
  let A := win x y z e n h g
  let B := win x y z (x^n*e) L h g
  have H : win x y z e (n+L) h g ≤ A ⊔ B := by
    apply win_le
    intro a b c ha hb hc
    by_cases H : a < n
    · exact Submodule.mem_sup_left (mem H hb hc)
    · have h₁ : a-n < L := by omega
      have eq : term x y z e a b c = term x y z (x^n*e) (a-n) b c := by
        unfold term
        rw [show x^a = x^(a-n)*x^n by rw [← pow_add,Nat.sub_add_cancel (by omega : n ≤ a)]]
        ring
      rw [eq]
      exact Submodule.mem_sup_right (mem h₁ hb hc)
  have hs := Submodule.finrank_sup_add_finrank_inf_eq A B
  exact (Submodule.finrank_mono H).trans ((Nat.le.intro hs).trans
    (Nat.add_le_add_left (rank _ _ _ _ _ _ _) _))

lemma mul_terms {v : Ω → K} (V : Submodule K (Ω → K))
    (H : ∀ a b c, a < n → b < h → c < g → v * term x y z e a b c ∈ V)
    (hf : f ∈ win x y z e n h g) : v*f ∈ V := by
  let M : (Ω → K) →ₗ[K] (Ω → K) := LinearMap.mul K _ v
  exact win_le (U := V.comap M) H hf

lemma mul_x (hf : f ∈ win x y z e n h g) : x*f ∈ win x y z e (n+1) h g := by
  apply mul_terms _ _ hf
  intro a b c ha hb hc
  convert mem (x := x) (y := y) (z := z) (e := e) (Nat.succ_lt_succ ha) hb hc using 1
  simp only [term,pow_succ]; ring

lemma mul_add_x (hf : f ∈ win x y z e n h g) (s : K) :
    (fun t => x t + s)*f ∈ win x y z e (n+1) h g := by
  rw [show (fun t => x t + s)*f = x*f + s • f by ext; simp; ring]
  exact Submodule.add_mem _ (mul_x hf) (Submodule.smul_mem _ _ (mono (by omega : n ≤ n+1) hf))

lemma mul_shift (hf : f ∈ win x y z e n h g) (s : K) (k : ℕ) :
    P k (fun t => x t + s)*f ∈ win x y z e (n+k) h g := by
  induction k with
  | zero => rw [show P 0 (fun t => x t + s) = 1 by ext; simp [P],one_mul]; exact hf
  | succ k ih =>
    rw [← Nat.add_assoc]
    convert mul_add_x ih (s+(k+1:K)) using 1
    ext
    simp only [Pi.mul_apply,P,rise_succ]
    ring

lemma mul_px (hf : f ∈ win x y z e n h g) (k : ℕ) :
    P k x * f ∈ win x y z e (n+k) h g := by simpa using mul_shift hf 0 k

private lemma mul_y_aux {a c : ℕ} (ha : a < n) (hc : c < g) (hh : 0 < h)
    (hd : d ≤ D) (hy : P h y = P d (fun t => x t + (i:K))) (k b : ℕ) (hb : b < h) :
    P k y * term x y z e a b c ∈ win x y z e (n+D*((k+b)/h)) h g := by
  induction k generalizing b with
  | zero =>
    rw [show P 0 y = 1 by ext; simp [P],one_mul]
    exact mono (Nat.le_add_right _ _) (mem ha hb hc)
  | succ k ih =>
    have eq : P (k+1) y * term x y z e a b c =
        P k y * term x y z e a (b+1) c + ((k:K)-b) • (P k y * term x y z e a b c) := by
      ext
      simp only [term,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,P,rise_succ]
      ring
    rw [eq,show k+1+b=k+(b+1) by omega]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (mono ?_ (ih b hb)))
    · rcases eq_or_lt_of_le (show b+1 ≤ h from hb) with H|H
      · rw [H,show term x y z e a h c = P d (fun t => x t + (i:K))*term x y z e a 0 c by
          unfold term; rw [hy,show P 0 y = 1 by ext; simp [P]]; ring,
          mul_left_comm,Nat.add_div_right k hh,Nat.mul_add,Nat.mul_one,← Nat.add_assoc]
        exact mono (Nat.add_le_add_left hd _) (mul_shift (by simpa using ih 0 hh) _ _)
      · exact ih (b+1) H
    · gcongr; omega

lemma mul_py (hf : f ∈ win x y z e n h g) (hh : 0 < h) (hd : d ≤ D)
    (hy : P h y = P d (fun t => x t + (i:K))) (k : ℕ) :
    P k y * f ∈ win x y z e (n+D*(k/h+1)) h g := by
  apply mul_terms _ _ hf
  intro a b c ha hb hc
  have h₁ : (k+b)/h ≤ k/h+1 := (Nat.div_le_div_right (by omega : k+b ≤ k+h)).trans
    (Nat.add_div_right k hh).le
  exact mono (Nat.add_le_add_left (Nat.mul_le_mul_left _ h₁) _)
    (mul_y_aux ha hc hh hd hy k b hb)

lemma mul_pz (hf : f ∈ win x y z e n h g) (hg : 0 < g) (hd : d ≤ D)
    (hz : P g z = P d (fun t => x t + (i:K))) (k : ℕ) :
    P k z * f ∈ win x y z e (n+D*(k/g+1)) h g := by
  rw [flip] at hf ⊢
  exact mul_py hf hg hd hz k

lemma mul_y (hf : f ∈ win x y z e n h g) (hh : 0 < h)
    (hy : P h y = P d (fun t => x t + (i:K))) :
    y*f ∈ win x y z e (n+d*(1/h+1)) h g := by
  rw [show y*f = P 1 y * f - f by ext; simp [P,rise]; ring]
  exact Submodule.sub_mem _ (mul_py hf hh le_rfl hy 1) (mono (Nat.le_add_right _ _) hf)

lemma mul_z (hf : f ∈ win x y z e n h g) (hg : 0 < g)
    (hz : P g z = P d (fun t => x t + (i:K))) :
    z*f ∈ win x y z e (n+d*(1/g+1)) h g := by
  rw [flip] at hf ⊢
  exact mul_y hf hg hz

end
end Erdos478.Win
