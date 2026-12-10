import FormalConjecturesUtil
/-! # A characteristic-sensitive forbidden graph: a complete quadrangle with noncollinear diagonals. -/
open Matrix SimpleGraph Finset Fintype
namespace E713
variable {K : Type*} [Field K] [CharP K 2]
def homP (p : K × K) : Fin 3 → K := ![p.1, p.2, 1]
def cr (a b : Fin 3 → K) : Fin 3 → K := ![a 1*b 2 - a 2*b 1, a 0*b 1 - a 1*b 0, a 2*b 0 - a 0*b 2]
def Inc (p l : K × K) := p.2 + l.2 = p.1 * l.1
lemma Inc.symm {p l : K × K} (h : Inc p l) : Inc l p := by simpa [Inc, add_comm l.2,mul_comm l.1] using h
lemma nei_fst {p q l : K × K} (hpq : p ≠ q) (h : Inc p l) (h' : Inc q l) : p.1 ≠ q.1 := by
  intro hh; apply hpq; apply Prod.ext hh
  dsimp [Inc] at h h'
  have := (h.trans <| Eq.trans (congrArg (· * l.1) hh) h'.symm)
  exact add_right_cancel this
lemma cr_inc {p q l : K × K} (h : Inc p l) (h' : Inc q l) :
    cr (homP p) (homP q) = (q.1 - p.1) • homP l := by
  dsimp [Inc] at h h'
  ext i; fin_cases i <;> simp [cr, homP, mul_comm]
  · calc
      p.2 - q.2 = (p.1-q.1)*l.1 := by linear_combination h - h'
      _ = l.1 * (q.1 - p.1) := by rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, add_comm p.1 q.1,mul_comm]
  · linear_combination p.1 * h' - q.1 * h
lemma cr_smul (a b : Fin 3 → K) (x y : K) : cr (x • a) (y • b) = (x*y) • cr a b := by
  ext i; fin_cases i <;> simp [cr] <;> ring
lemma quad (a b c d : Fin 3 → K) :
    cr (cr a b) (cr c d) + cr (cr a c) (cr b d) + cr (cr a d) (cr b c) = 0 := by
  ext i; fin_cases i <;> simp [cr] <;> ring_nf <;> simp [CharTwo.two_eq_zero]
lemma pl_deduce {p q r l : K × K} {a b c : K} (hc : c ≠ 0)
    (hh : a • homP p + b • homP q + c • homP r = 0)
    (hp : Inc p l) (hq : Inc q l) : Inc r l := by
  have h0 := congrFun hh 0
  have h1 := congrFun hh 1
  have h2 := congrFun hh 2
  simp [homP] at h0 h1 h2
  dsimp [Inc] at *
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp ?_).resolve_left hc
  linear_combination h1 - l.1 * h0 + l.2 * h2 - a * hp - b * hq
lemma pl_unique {p q l m : K × K} (hne : p ≠ q) (hp : Inc p l) (hq : Inc q l)
    (hp' : Inc p m) (hq' : Inc q m) : l = m := by
  have hn := sub_ne_zero.mpr (nei_fst hne hp hq).symm
  have hh := (cr_inc hp hq).symm.trans (cr_inc hp' hq')
  apply Prod.ext <;> apply mul_left_cancel₀ hn
  · simpa [homP] using congrFun hh 0
  · simpa [homP] using congrFun hh 1

def pairs : Finset (Fin 15 × Fin 15) :=
  {(0,7),(1,7),(4,7),(2,8),(3,8),(4,8),(0,9),(2,9),(5,9),(1,10),(3,10),(5,10),
   (0,11),(3,11),(6,11),(1,12),(2,12),(6,12),(4,13),(5,13),(4,14),(6,14)}
def NF := SimpleGraph.fromRel (fun (a b : Fin 15) => (a,b) ∈ pairs)
instance : DecidableRel NF.Adj := by delta NF; infer_instance
lemma NF.bip : NF.IsBipartite := by
  refine ⟨⟨fun i => if i < 7 then 0 else 1, ?_⟩⟩
  decide
lemma NF.edges : 2 ≤ NF.edgeFinset.card := by decide

def orbit (K : Type*) [Field K] : SimpleGraph (K × K) := SimpleGraph.fromRel Inc
lemma orbit_inc {p q : K × K} (h : (orbit K).Adj p q) : Inc p q := h.2.elim id Inc.symm
lemma orbit_free : NF.Free (orbit K) := by
  rintro ⟨f⟩
  let p (i : Fin 15) := f i
  have inc (i j : Fin 15) (h : NF.Adj i j) : Inc (p i) (p j) := orbit_inc (f.toHom.map_adj h)
  have neq (i j : Fin 15) (h : i ≠ j) : p i ≠ p j := fun h' => h (f.injective h')
  have QQ := quad (homP (p 0)) (homP (p 1)) (homP (p 2)) (homP (p 3))
  rw [cr_inc (inc 0 7 (by decide)) (inc 1 7 (by decide))] at QQ
  rw [cr_inc (inc 2 8 (by decide)) (inc 3 8 (by decide))] at QQ
  rw [cr_inc (inc 0 9 (by decide)) (inc 2 9 (by decide))] at QQ
  rw [cr_inc (inc 1 10 (by decide)) (inc 3 10 (by decide))] at QQ
  rw [cr_inc (inc 0 11 (by decide)) (inc 3 11 (by decide))] at QQ
  rw [cr_inc (inc 1 12 (by decide)) (inc 2 12 (by decide))] at QQ
  simp only [cr_smul] at QQ
  rw [cr_inc (inc 7 4 (by decide)) (inc 8 4 (by decide))] at QQ
  rw [cr_inc (inc 9 5 (by decide)) (inc 10 5 (by decide))] at QQ
  rw [cr_inc (inc 11 6 (by decide)) (inc 12 6 (by decide))] at QQ
  simp only [smul_smul] at QQ
  have nn (i j k : Fin 15) (h : i ≠ j) (h₁ : NF.Adj i k) (h₂ : NF.Adj j k) :
      (p j).1 - (p i).1 ≠ 0 := sub_ne_zero.mpr (nei_fst (neq _ _ h) (inc _ _ h₁) (inc _ _ h₂)).symm
  have fr : Inc (p 6) (p 13) := pl_deduce (mul_ne_zero (mul_ne_zero (nn 0 3 11 (by decide) (by decide) (by decide)) (nn 1 2 12 (by decide) (by decide) (by decide))) (nn 11 12 6 (by decide) (by decide) (by decide))) QQ (inc 4 13 (by decide)) (inc 5 13 (by decide))
  exact neq 13 14 (by decide) <| pl_unique (neq 4 6 (by decide)) (inc 4 13 (by decide)) fr (inc 4 14 (by decide)) (inc 6 14 (by decide))

open scoped Classical in
lemma deg_lb [Fintype K] (p : K × K) : Fintype.card K ≤ (orbit K).degree p + 1 := by
  classical
  let φ (m : K) : K × K := (m, p.1*m - p.2)
  have hφ : Function.Injective φ := fun _ _ h => congrArg Prod.fst h
  have hsub : univ.image φ ⊆ insert p ((orbit K).neighborFinset p) := by
    rintro _ hm
    obtain ⟨m, -, rfl⟩ := mem_image.mp hm
    by_cases he : p = φ m
    · simp [he]
    · exact mem_insert_of_mem <| (mem_neighborFinset _ ..).mpr ⟨he, Or.inl <| by simp [φ, Inc]⟩
  calc
    Fintype.card K = (univ.image φ).card := by simp [Finset.card_image_of_injective _ hφ]
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := by simpa only [card_neighborFinset_eq_degree] using card_insert_le p ((orbit K).neighborFinset p)

lemma nf_lower (k : ℕ) (hk : k ≠ 0) :
    ((2:ℕ)^k)^2 * (2^k - 1) ≤ 2 * extremalNumber ((2^k)^2) NF := by
  classical
  let L := GaloisField 2 k
  letI : Fintype L := Fintype.ofFinite L
  have hcard : Fintype.card L = 2^k := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 k hk
  have H := Finset.sum_le_sum (s := (univ : Finset (L × L))) fun x _ => Nat.sub_le_of_le_add (deg_lb x)
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, hcard, ← sq, sum_degrees_eq_twice_card_edges] at H
  have H₂ := card_edgeFinset_le_extremalNumber (orbit_free (K:=L))
  rw [Fintype.card_prod, hcard, ← sq] at H₂
  exact H.trans (Nat.mul_le_mul_left 2 H₂)
end E713
