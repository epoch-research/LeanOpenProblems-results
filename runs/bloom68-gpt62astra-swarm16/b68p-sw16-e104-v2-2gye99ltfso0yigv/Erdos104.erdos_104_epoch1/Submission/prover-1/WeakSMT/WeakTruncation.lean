import Submission.WeakSMT.RectPoly

namespace Erdos104.Disc
open MvPolynomial
open Fuchs (val₂)
variable {K F V : Type*} [Field K] [Field F]
namespace Atlas
variable (G : Atlas K F V)

noncomputable def bill (s : K) (S : Finset K) (T : Finset V) : ℕ :=
  ∑ v ∈ T, ∑ a ∈ S, (G.c v).excess s a

lemma one_le (a s : K) (T : Finset V) : (∑ v∈T, (G.c v).excess s a) ≤ G.h (s-a) :=
  (Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _)).trans (G.sum_zero_le _ _)

lemma bill_trivial (s : K) (S : Finset K) (T : Finset V) : G.bill s S T ≤ ∑ a∈S, G.h (s-a) := by
  rw [bill,Finset.sum_comm]
  exact Finset.sum_le_sum fun a _ => G.one_le a s T

lemma overlap (s a b : K) (v : V) (hab : a ≠ b) :
    min ((G.c v).excess s a) ((G.c v).excess s b) ≤ ((G.c v).e (a-b)).order.toNat := by
  let e := (G.c v).e
  have he : e (a-b) = e (s-b) + -(e (s-a)) := by simp [e,map_sub]
  have hn : e (s-b) + -e (s-a) ≠ 0 := he ▸ (map_ne_zero e).mpr (sub_ne_zero.mpr hab)
  have hd := HahnSeries.min_order_le_order_add hn
  rw [HahnSeries.order_neg,←he] at hd
  change min ((e (s-a)).order.toNat-1) ((e (s-b)).order.toNat-1) ≤ (e (a-b)).order.toNat
  omega

lemma active_bill (p : Biv K) (S : Finset K) (hpins : ∀ a∈S, val₂ p a (G.D a)=0) :
    ∃ C₀, ∀ s, val₂ p s (G.D s)≠0 → ∀ T, G.bill s S T ≤ G.h (val₂ p s (G.D s)) + C₀ := by
  classical
  rcases S.eq_empty_or_nonempty with rfl|hS
  · exact ⟨0,by simp [bill]⟩
  choose f fin hf using fun i : S => G.ordinary_pay p i (hpins i i.property)
  let B := ∑ i : S, ∑ᶠ v, f i v
  let E := ∑ a∈S, ∑ b∈S, G.h (a-b)
  refine ⟨B+E,fun s hs T => ?_⟩
  let b0 := fun v => ((G.c v).e (val₂ p s (G.D s))).order.toNat
  let m := fun a b v => ((G.c v).e (a-b)).order.toNat
  have hlocal (v : V) : (∑ a∈S, (G.c v).excess s a) ≤ (b0 v + ∑ i:S, f i v) + ∑ a∈S, ∑ b∈S, m a b v := by
    obtain ⟨j,hj,hmax⟩ := S.exists_max_image (fun a => (G.c v).excess s a) hS
    rw [← Finset.sum_erase_add _ _ hj, Nat.add_comm (∑ a∈S.erase j, _)]
    apply Nat.add_le_add
    · have h := (hf ⟨j,hj⟩ s hs v)
      exact h.trans (Nat.add_le_add_left (Finset.single_le_sum (f:=fun i:S => f i v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨j,hj⟩)) _)
    · apply (Finset.sum_le_sum _).trans (Finset.sum_le_sum_of_subset (Finset.erase_subset j S))
      intro a ha
      have h := G.overlap s a j v (Finset.ne_of_mem_erase ha)
      rw [min_eq_left (hmax a (Finset.mem_of_mem_erase ha))] at h
      exact h.trans (Finset.single_le_sum (f:=fun b => m a b v) (fun _ _ => Nat.zero_le _) hj)
  have hB : (∑ v∈T,∑ i:S, f i v) ≤ B := by
    rw [Finset.sum_comm]; exact Finset.sum_le_sum fun i _ => sum_le_all T (f i) (fin i)
  have hE : (∑ v∈T,∑ a∈S,∑ b∈S, m a b v) ≤ E := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro a _
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun b _ => G.sum_zero_le T (a-b)
  have h := Finset.sum_le_sum (s:=T) (fun v _ => hlocal v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  exact h.trans (by have ha : (∑ v∈T,b0 v) ≤ _ := G.sum_zero_le T (val₂ p s (G.D s)); omega)

lemma frozen_bill [CharZero F] (p : Biv K) (S : Finset K)
    (hpins : ∀ a∈S, val₂ p a (G.D a)=0)
    (hsep : ∀ a∈S, val₂ (pderiv 1 p) a (G.D a)≠0) :
    ∃ C₀, ∀ s, val₂ p s (G.D s)=0 → ∀ T, G.bill s S T ≤ C₀ := by
  classical
  choose f fin hf using fun i : S => G.leaf_pay p i (hpins i i.property) (hsep i i.property)
  refine ⟨∑ i : S, ∑ᶠ v, f i v, fun s hs T => ?_⟩
  rw [bill, Finset.sum_comm, ← Finset.sum_attach S]
  apply Finset.sum_le_sum
  intro a _
  exact (Finset.sum_le_sum (fun v _ => hf a s hs v)).trans (sum_le_all _ _ (fin a))

lemma poly_bill [CharZero K] [CharZero F] {d l : ℕ} (p : Biv K) (hp : p≠0) (hb : RectBound p d l)
    (S : Finset K) (hpins : ∀ a∈S, val₂ p a (G.D a)=0) :
    ∃ C₀ : ℕ, ∀ s T, G.bill s S T ≤ (d+2*l)*G.h s+C₀ := by
  classical
  induction l generalizing S p with
  | zero =>
    have hv := finite_vertical p hp (fun m hm => Nat.eq_zero_of_le_zero (hb m hm).2) G.D
    obtain ⟨A,hA⟩ := G.active_bill p S hpins
    obtain ⟨B,hB⟩ := G.eval_height p hb
    let E := hv.toFinset
    let C₁ := ∑ s ∈ E, ∑ a∈S, G.h (s-a)
    refine ⟨A+B+C₁,fun s T => ?_⟩
    by_cases hh : val₂ p s (G.D s)=0
    · have h : s∈E := hv.mem_toFinset.mpr hh
      have h₁ := Finset.single_le_sum (f:=fun s => ∑ a∈S, G.h (s-a)) (fun _ _ => Nat.zero_le _) h
      have h₂ := G.bill_trivial s S T
      dsimp only [C₁]; omega
    · have h₁ := hA s hh T
      have h₂ := hB s (G.D s)
      simp only [Nat.zero_mul, Nat.add_zero, Nat.mul_zero] at h₂ ⊢
      omega
  | succ l ih =>
    obtain ⟨A,hA⟩ := G.active_bill p S hpins
    obtain ⟨B,hB⟩ := G.eval_height p hb
    obtain ⟨C₁,hC⟩ := G.deriv_height
    let q := pderiv (1:Fin 2) p
    by_cases hq : q=0
    · have hv := finite_vertical p hp (vertical_of_derivative p hq) G.D
      let E := hv.toFinset
      let C₂ := ∑ s ∈ E, ∑ a∈S, G.h (s-a)
      refine ⟨A+B+(l+1)*C₁+C₂,fun s T => ?_⟩
      by_cases hh : val₂ p s (G.D s)=0
      · have h : s∈E := hv.mem_toFinset.mpr hh
        have h₁ := Finset.single_le_sum (f:=fun s => ∑ a∈S, G.h (s-a)) (fun _ _ => Nat.zero_le _) h
        have h₂ := G.bill_trivial s S T
        dsimp only [C₂]; omega
      · have h₁ := hA s hh T
        have h₂ := hB s (G.D s)
        have h₃ := Nat.mul_le_mul_left (l+1) (hC s)
        nlinarith [show 0≤C₂ by omega]
    · let Z := S.filter fun a => val₂ q a (G.D a)=0
      let N := S.filter fun a => ¬val₂ q a (G.D a)=0
      obtain ⟨C₂,hZ⟩ := ih q hq (pderiv_bound p hb) Z (fun _ ha => (Finset.mem_filter.mp ha).2)
      obtain ⟨C₃,hN⟩ := G.frozen_bill p N (fun a ha => hpins a (Finset.mem_filter.mp ha).1) (fun _ ha => (Finset.mem_filter.mp ha).2)
      refine ⟨A+B+(l+1)*C₁+C₂+C₃,fun s T => ?_⟩
      by_cases hh : val₂ p s (G.D s)=0
      · have heq : G.bill s S T = G.bill s Z T + G.bill s N T := by
          simp only [bill,Z,N,← Finset.sum_add_distrib, Finset.sum_filter_add_sum_filter_not]
        rw [heq]
        have h₁ := hZ s T
        have h₂ := hN s hh T
        nlinarith [Nat.zero_le (G.h s)]
      · have h₁ := hA s hh T
        have h₂ := hB s (G.D s)
        have h₃ := Nat.mul_le_mul_left (l+1) (hC s)
        nlinarith [Nat.zero_le C₂,Nat.zero_le C₃]
end Atlas
end Erdos104.Disc
