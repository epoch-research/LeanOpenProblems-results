import FormalConjecturesUtil
/-! # A characteristic-sensitive forbidden graph from the diagonal points of a quadrangle -/

open SimpleGraph Classical Matrix
open scoped Matrix Classical
noncomputable section
namespace Erdos713.Fano

-- The ordered numeration of the three diagonal points has no effect on the obstruction.
theorem fano_identity {K : Type*} [Field K] [CharP K 2] (a b c d : Fin 3 → K) :
    ((a ⨯₃ b) ⨯₃ (c ⨯₃ d)) + ((a ⨯₃ c) ⨯₃ (b ⨯₃ d)) +
      ((a ⨯₃ d) ⨯₃ (b ⨯₃ c)) = 0 := by
  have h2 : (2:K) = 0 := CharP.cast_eq_zero K 2
  ext i; fin_cases i <;> simp [cross_apply] <;> ring_nf <;> simp [h2]

variable {K : Type*} [Field K]

def inc (p l : K × K) : Prop := p.2 + l.2 = p.1 * l.1

def point (p : K×K) : Fin 3 → K := ![p.1, p.2, 1]
def line (l : K×K) : Fin 3 → K := ![l.1, -1, -l.2]

-- Two affine joins/meets are calculated projectively. Nonzero scales are all that matters.
theorem join_scale {p q l : K × K} (hpq : p ≠ q) (hp : inc p l) (hq : inc q l) :
    ∃ u : K, u ≠ 0 ∧ point p ⨯₃ point q = u • line l := by
  rcases p with ⟨a,b⟩; rcases q with ⟨c,d⟩; rcases l with ⟨m,s⟩
  change b+s=a*m at hp; change d+s=c*m at hq
  refine ⟨a-c, sub_ne_zero.mpr ?_, ?_⟩
  · intro h; subst c; apply hpq; simp; linear_combination hp-hq
  · ext i; fin_cases i <;> simp [point,line,cross_apply]
    · linear_combination hp-hq
    · linear_combination a*hq - c*hp

theorem meet_scale {p l m : K × K} (hne : l ≠ m) (hl : inc p l) (hm : inc p m) :
    ∃ u : K, u ≠ 0 ∧ line l ⨯₃ line m = u • point p := by
  rcases p with ⟨a,b⟩; rcases l with ⟨s,t⟩; rcases m with ⟨u,v⟩
  change b+t=a*s at hl; change b+v=a*u at hm
  refine ⟨u-s, sub_ne_zero.mpr ?_, ?_⟩
  · intro h; subst u; apply hne; simp; linear_combination hl-hm
  · ext i; fin_cases i <;> simp [point,line,cross_apply]
    · linear_combination hm-hl
    · linear_combination s*hm-u*hl
    · ring

theorem diag_scale {a b c d p l m : K×K} (hab : a ≠ b) (hcd : c ≠ d) (hlm : l ≠ m)
    (ha : inc a l) (hb : inc b l) (hc : inc c m) (hd : inc d m)
    (hp : inc p l) (hq : inc p m) :
    ∃ u : K, u ≠ 0 ∧ (point a ⨯₃ point b) ⨯₃ (point c ⨯₃ point d) = u • point p := by
  obtain ⟨u,hu,hab'⟩ := join_scale hab ha hb
  obtain ⟨v,hv,hcd'⟩ := join_scale hcd hc hd
  obtain ⟨w,hw,hlm'⟩ := meet_scale hlm hp hq
  refine ⟨u*v*w, mul_ne_zero (mul_ne_zero hu hv) hw, ?_⟩
  simp only [hab', hcd', LinearMap.map_smul, LinearMap.smul_apply, hlm', smul_smul, mul_assoc]

theorem dot_line_point (l p : K×K) : line l ⬝ᵥ point p = 0 ↔ inc p l := by
  simp [line,point,inc]; constructor <;> intro h <;> linear_combination -h

theorem line_unique {p q l m : K×K} (hne : p ≠ q) (hl : inc p l) (hl' : inc q l)
    (hm : inc p m) (hm' : inc q m) : l = m := by
  obtain ⟨u,hu,hlq⟩ := join_scale hne hl hl'
  obtain ⟨v,hv,hmq⟩ := join_scale hne hm hm'
  have h := hlq.symm.trans hmq
  have huv := congrFun h 1
  simp [line] at huv
  subst v
  have h' := congrFun h 0
  have h'' := congrFun h 2
  apply Prod.ext
  · simpa [line, hu] using h'
  · simpa [line, hu] using h''

-- Four base points (0...3), their three diagonal points (4...6),
-- the sides (0...5), and two distinct joins (6,7) testing noncollinearity.
def sides : Fin 8 → Finset (Fin 7)
  | 0 => {0, 1, 4} | 1 => {2, 3, 4}
  | 2 => {0, 2, 5} | 3 => {1, 3, 5}
  | 4 => {0, 3, 6} | 5 => {1, 2, 6}
  | 6 => {4, 5} | 7 => {4, 6}

def H : SimpleGraph (Fin 7 ⊕ Fin 8) where
  Adj
    | .inl p, .inr l | .inr l, .inl p => p ∈ sides l
    | _, _ => False
  symm.symm a b := by rcases a with a|a <;> rcases b with b|b <;> exact id

def polarity (K : Type*) [Field K] : SimpleGraph (K×K) where
  Adj p q := p ≠ q ∧ inc p q
  symm := ⟨by intro a b h; refine ⟨Ne.symm h.1, ?_⟩; simpa [inc, add_comm, mul_comm] using h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem H_free [CharP K 2] : H.Free (polarity K) := by
  classical
  rintro ⟨f⟩
  let p (i : Fin 7) := f (.inl i)
  let l (i : Fin 8) := f (.inr i)
  have hp : Function.Injective p := f.injective.comp Sum.inl_injective
  have hl : Function.Injective l := f.injective.comp Sum.inr_injective
  have inc' {i : Fin 7} {j : Fin 8} (h : i ∈ sides j) : inc (p i) (l j) :=
    (f.toHom.map_rel' (show H.Adj (.inl i) (.inr j) from h)).2
  obtain ⟨u,hu,h1⟩ := diag_scale (p:=p 4) (hp.ne (show 0 ≠ 1 by decide)) (hp.ne (show 2 ≠ 3 by decide))
    (hl.ne (show 0 ≠ 1 by decide)) (inc' (by decide)) (inc' (by decide)) (inc' (by decide)) (inc' (by decide))
    (inc' (by decide)) (inc' (by decide))
  obtain ⟨v,hv,h2⟩ := diag_scale (p:=p 5) (hp.ne (show 0 ≠ 2 by decide)) (hp.ne (show 1 ≠ 3 by decide))
    (hl.ne (show 2 ≠ 3 by decide)) (inc' (by decide)) (inc' (by decide)) (inc' (by decide)) (inc' (by decide))
    (inc' (by decide)) (inc' (by decide))
  obtain ⟨w,hw,h3⟩ := diag_scale (p:=p 6) (hp.ne (show 0 ≠ 3 by decide)) (hp.ne (show 1 ≠ 2 by decide))
    (hl.ne (show 4 ≠ 5 by decide)) (inc' (by decide)) (inc' (by decide)) (inc' (by decide)) (inc' (by decide))
    (inc' (by decide)) (inc' (by decide))
  have h := fano_identity (point (p 0)) (point (p 1)) (point (p 2)) (point (p 3))
  rw [h1,h2,h3] at h
  have hx : inc (p 4) (l 6) := inc' (by decide)
  have hy : inc (p 5) (l 6) := inc' (by decide)
  have hz := congrArg (fun z => line (l 6) ⬝ᵥ z) h
  simp only [dotProduct_add,dotProduct_smul,(dot_line_point ..).2 hx,(dot_line_point ..).2 hy, mul_zero,
    dotProduct_zero,zero_add,smul_eq_mul,mul_eq_zero,hw, false_or] at hz
  apply hl.ne (show (6:Fin 8) ≠ 7 by decide)
  exact line_unique (hp.ne (show 4 ≠ 6 by decide)) hx ((dot_line_point ..).1 hz) (inc' (by decide)) (inc' (by decide))

theorem degree_ge [Fintype K] (p : K×K) : Fintype.card K - 1 ≤ (polarity K).degree p := by
  classical
  let e : K ↪ K×K := ⟨fun s => (s,p.1*s-p.2), Function.LeftInverse.injective (g:=Prod.fst) (fun _ => rfl)⟩
  have hs : ((Finset.univ.erase p.1).map e) ⊆ (polarity K).neighborFinset p := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht
    have hup := (Finset.mem_erase.mp hu).1
    apply ((polarity K).mem_neighborFinset ..).mpr
    constructor
    · intro h; exact hup (congrArg Prod.fst h).symm
    · dsimp [inc,e]; ring
  simpa using Finset.card_le_card hs

theorem lower_at_field (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    Fintype.card K ^ 2 * (Fintype.card K - 1) ≤ 2 * extremalNumber (Fintype.card K ^ 2) H := by
  classical
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun (p : K×K) _ => degree_ge p)
  rw [sum_degrees_eq_twice_card_edges] at h
  simpa [sq] using h.trans (Nat.mul_le_mul_left _ (card_edgeFinset_le_extremalNumber (H_free (K:=K))))

theorem lower_dyadic (m : ℕ) (hm : m ≠ 0) :
    (2^m)^2 * (2^m - 1) ≤ 2 * extremalNumber ((2^m)^2) H := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let := Fintype.ofFinite (GaloisField 2 m)
  simpa [← Nat.card_eq_fintype_card, GaloisField.card 2 m hm] using lower_at_field (GaloisField 2 m)

end Erdos713.Fano
