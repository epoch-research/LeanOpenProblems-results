import Submission.FanoTwins

namespace Erdos713.BinaryPol
variable {V W : Type*}
open Fintype SimpleGraph FanoTwins Finset
open scoped Classical

variable {K : Type*} [Field K]

def base (K : Type*) [Field K] : SimpleGraph (Co K) where
  Adj x y := x ≠ y ∧ x.2+y.2 = x.1*y.1
  symm.symm x y h := ⟨h.1.symm, by simpa [mul_comm, add_comm] using h.2⟩
  loopless.irrefl x h := h.1 rfl

def clone (G : SimpleGraph V) (b : ℕ) : SimpleGraph (V × Fin b) := G.comap Prod.fst

lemma adj_inc [CharP K 2] {p l : Co K} (h : (base K).Adj p l) : Inc p l := by
  obtain ⟨-,g⟩ := h
  unfold Inc
  have two : (2:K)=0 := CharP.cast_eq_zero K 2
  linear_combination g-l.2*two

/-- Any two different left vertices in the binary polarity graph have at most one common neighbor. -/
lemma base_partial {x y l m : Co K} (hxy : x ≠ y) (hxl : (base K).Adj x l)
    (hxm : (base K).Adj x m) (hyl : (base K).Adj y l) (hym : (base K).Adj y m) : l=m := by
  obtain ⟨-,a⟩ := hxl
  obtain ⟨-,b⟩ := hxm
  obtain ⟨-,c⟩ := hyl
  obtain ⟨-,d⟩ := hym
  have h₀ : x.1 ≠ y.1 := by
    intro h; apply hxy; apply Prod.ext h; rw [h] at a; exact add_right_cancel (a.trans c.symm)
  have h₁ : (x.1-y.1)*(l.1-m.1)=0 := by linear_combination b-a+c-d
  have hl := sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero.mpr h₀) h₁)
  exact Prod.ext hl (by rw [hl] at a; exact add_left_cancel (a.trans b.symm))

/-- Point/line labels need only be injective within each role, not globally, for the geometric
obstruction; loops remain absent in the base simple graph. -/
lemma base_no_nonFano [CharP K 2] (p : Fin 7 → Co K) (l : Fin 9 → Co K)
    (hp : Function.Injective p) (hl : Function.Injective l)
    (hi : ∀ i j, i ∈ rows j → (base K).Adj (p i) (l j)) : False :=
  no_proj p l (fun _ _ _ hij _ _ eq => (hij (hp eq)).elim)
    (fun _ _ _ hij _ _ eq => (hij (hl eq)).elim) (fun i j h => adj_inc (hi i j h))

lemma degree_base_bound [Fintype K] (x : Co K) : card K-1 ≤ (base K).degree x := by
  classical
  let f : K ↪ Co K := ⟨fun b => (b,x.1*b-x.2), by intro u v h; exact congrArg Prod.fst h⟩
  have hs : univ.map f ⊆ insert x ((base K).neighborFinset x) := by
    intro w hw; obtain ⟨y,hy,rfl⟩ := mem_map.mp hw; rcases eq_or_ne (f y) x with he | he
    · simp [he]
    · apply mem_insert_of_mem; rw [mem_neighborFinset]
      exact ⟨he.symm, by change x.2+(x.1*y-x.2)=x.1*y; ring⟩
  have hh := card_le_card hs
  rw [card_map, card_univ, card_insert_of_notMem (by simp), card_neighborFinset_eq_degree] at hh
  omega

lemma degree_clone [Fintype V] (G : SimpleGraph V) (b) (v : V × Fin b) :
    (clone G b).degree v = b * G.degree v.1 := by
  classical
  have h : (clone G b).neighborFinset v = (G.neighborFinset v.1) ×ˢ (univ : Finset (Fin b)) := by
    ext q; simp only [mem_neighborFinset, mem_product, mem_univ, and_true]; rfl
  rw [← card_neighborFinset_eq_degree, h, card_product, card_univ, Fintype.card_fin, card_neighborFinset_eq_degree, mul_comm]

/-- Generic construction lower bound with no forbidden-graph formalization dependencies. -/
theorem lower_of_free [Fintype K] (b : ℕ) (H : SimpleGraph W) (h : H.Free (clone (base K) b)) :
    (b * (card K)^2) * (b*(card K-1)) ≤ 2 * extremalNumber (b * (card K)^2) H := by
  classical
  have hV : card (Co K × Fin b) = b*(card K)^2 := by simp [Co, pow_two, mul_comm]
  have lb (v : Co K × Fin b) : b*(card K-1) ≤ (clone (base K) b).degree v := by
    rw [degree_clone]; exact Nat.mul_le_mul_left b (degree_base_bound v.1)
  have hh := sum_le_sum (s:=univ) (fun i _ => lb i)
  rw [sum_const, card_univ, Nat.nsmul_eq_mul, hV, sum_degrees_eq_twice_card_edges] at hh
  have hf := card_edgeFinset_le_extremalNumber h; rw [hV] at hf; omega

/-- Output for binary scales `n=b·4^k` and any fixed abstract forbidden graph. -/
theorem binary_lower (b m : ℕ) (hm : m≠0) (H : SimpleGraph W)
    (h : H.Free (clone (base (GaloisField 2 m)) b)) :
    (b*(2^m)^2)*(b*(2^m-1)) ≤ 2*extremalNumber (b*(2^m)^2) H := by
  let K := GaloisField 2 m
  let : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K=2^m := (Nat.card_eq_fintype_card.symm).trans (GaloisField.card 2 m hm)
  simpa only [hc] using lower_of_free (K:=K) b H h

end Erdos713.BinaryPol
