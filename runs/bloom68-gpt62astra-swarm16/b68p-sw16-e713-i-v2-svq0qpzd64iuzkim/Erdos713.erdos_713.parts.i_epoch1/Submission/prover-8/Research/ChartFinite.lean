import Submission.Research.AntiWitness
import Submission.Research.Trim

/-!
# Counting horizons, coordinate charts, and their missing cells

A chart consists of one incident horizon and an ordered triple of different
points on it.  At maximum degree `q`, specifying one direction in the chart
leaves at most `q³` possible extensions.
-/

open Finset Function
namespace Erdos713.FanoChart

universe u v
variable {P : Type u} {L : Type v} {q : ℕ}

private theorem port {α : Type*} [Fintype α] {S : Finset α} {p : α → Prop}
    (h : S.card ≤ q) (hS : ∀ a, a ∈ S ↔ p a) : Nonempty ({a // p a} ↪ Fin q) := by
  classical
  apply Embedding.nonempty_iff_card_le.mpr
  rwa [Fintype.card_fin, Fintype.card_subtype,
    show univ.filter p = S from Finset.ext fun a ↦ by simp [hS a]]

/-- Choose distinct port numbers using the degree cap. -/
noncomputable def Geometry.ofCapped [Fintype P] [Fintype L] (I : P → L → Prop) (h : Trim.NoC4 I)
    (hd : ∀ p, Trim.degree I p ≤ q) (hd' : ∀ l, Trim.degree (Trim.transpose I) l ≤ q) : Geometry P L q where
  I := I
  linear' h₁ h₂ h₃ h₄ := h h₁ h₂ h₃ h₄
  pport p := (port (S := Trim.neighbors I p) (hd p) (fun _ ↦ Trim.mem_neighbors)).some
  lport l := (port (S := Trim.neighbors (Trim.transpose I) l) (hd' l) (fun _ ↦ Trim.mem_neighbors)).some

variable (G : Geometry P L q)

/-- Record the three direction points as a single injection into the horizon. -/
def chartEquiv : Chart G ≃ (Σ h : L, Fin 3 ↪ {p // G.I p h}) where
  toFun C := ⟨C.h, ⟨fun i ↦ ⟨C.x i, C.incident i⟩, fun _ _ e ↦ C.x.injective (congrArg Subtype.val e)⟩⟩
  invFun c := ⟨c.1, c.2.trans (Embedding.subtype _), fun i ↦ (c.2 i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance [Fintype P] [Fintype L] : Fintype (Chart G) := by
  classical exact Fintype.ofEquiv _ (chartEquiv G).symm

noncomputable instance [Fintype P] (C : Chart G) : Fintype C.Cell := Fintype.ofFinite _

@[ext] theorem Chart.eq_of_h_x {C D : Chart G} (hh : C.h = D.h) (hx : ∀ i, C.x i = D.x i) : C = D := by
  cases C; cases D; congr; exact DFunLike.ext _ _ hx

variable [Fintype P] [Fintype L]

omit [Fintype P] in
lemma Geometry.degree_le (p : P) : Trim.degree G.I p ≤ q := by
  classical
  simpa only [Trim.degree, Trim.neighbors, Fintype.card_subtype, Fintype.card_fin]
    using Fintype.card_le_of_embedding (G.pport p)

lemma card_charts : Fintype.card (Chart G) = ∑ l : L, (Trim.degree (Trim.transpose G.I) l).descFactorial 3 := by
  classical
  rw [Fintype.card_congr (chartEquiv G)]
  simp only [Fintype.card_sigma, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_subtype, Trim.degree, Trim.neighbors]
  rfl

/-- Local deficit in the ordered, distinct triple count. -/
private lemma cube_le_triple_add (q r : ℕ) (hr : r ≤ q) :
    q^3 ≤ r.descFactorial 3 + 3*q^2*(q-r+2) := by
  let x := r-2
  have hx : x ≤ r := Nat.sub_le _ _
  have hdiff : q ≤ x+(q-r+2) := by dsimp [x]; omega
  have hfact : x^3 ≤ r.descFactorial 3 := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.mul_one]
    change x^3 ≤ x*((r-1)*r)
    rw [pow_succ',pow_two]
    gcongr; dsimp [x]; omega
  have he := Nat.mul_le_mul_left (q^2+q*x+x^2) hdiff
  have hu : q^2 + q*x + x^2 ≤ 3*q^2 := by nlinarith only [Nat.mul_le_mul_left q (hx.trans hr), Nat.pow_le_pow_left (hx.trans hr) 2]
  nlinarith only [hfact,he,Nat.mul_le_mul_right (q-r+2) hu]

/-- Near the density cap there are almost `q⁵` charts. -/
theorem card_chart_deficit (hL : Fintype.card L = q^2) :
    q^5 ≤ Fintype.card (Chart G) + 3*q^2*(q^3 - Trim.incidences G.I + 2*q^2) := by
  classical
  let r := Trim.degree (Trim.transpose G.I)
  have hr (l) : r l ≤ q := G.flip.degree_le l
  have hsum : ∑ l, r l + ∑ l, (q-r l) = q^3 := by
    rw [← sum_add_distrib]
    conv_lhs => apply_congr;
                · skip
                · rw [Nat.add_sub_of_le (hr _)]
    simp [hL,pow_succ]
  have he : (∑ l, r l) = Trim.incidences G.I := Trim.incidences_transpose G.I
  rw [he] at hsum
  have hc := sum_le_sum (s := (univ : Finset L)) fun l _ ↦ cube_le_triple_add q (r l) (hr l)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, hL] at hc
  have hd : ∑ l, (q - r l) = q^3 - Trim.incidences G.I := by omega
  rw [hd] at hc
  rw [card_charts G]
  simpa only [r, mul_comm (q^2) 2, ← pow_add, Nat.reduceAdd] using hc

/-- A sufficient, deliberately loose density condition for at least `q⁵/2` charts. -/
theorem card_chart_large (hL : Fintype.card L = q^2) (hq : 64 ≤ q)
    (he : 64 * (q^3 - Trim.incidences G.I) ≤ q^3) : q^5 ≤ 2*Fintype.card (Chart G) := by
  have hb := card_chart_deficit G hL
  nlinarith only [hb,Nat.mul_le_mul_left (q^2) he,Nat.mul_le_mul_right (q^4) hq, Nat.zero_le (q^5)]

omit [Fintype P] [Fintype L] in
private theorem Geometry.eq_of_lport {a b : L} (hab : a = b) {u w : P}
    {hu : G.I u a} {hw : G.I w b} (he : G.lport a ⟨u, hu⟩ = G.lport b ⟨w, hw⟩) : u = w := by
  subst b
  exact congrArg Subtype.val <| (G.lport a).injective he

open scoped Classical in
/-- Bounding the number of charts containing a specified point in direction slot `i`.
Choose the horizon through it and two other directions on the horizon, using the port labels. -/
theorem charts_through_le (i : Fin 3) (r : P) :
    (univ.filter fun C : Chart G ↦ C.x i = r).card ≤ q^3 := by
  classical
  let T := {C : Chart G // C.x i = r}
  let π := Equiv.swap (0 : Fin 3) i
  let cod (C : T) : Fin q × Fin q × Fin q :=
    (G.pport r ⟨C.val.h, (congrArg (G.I · C.val.h) C.2).mp (C.val.incident i)⟩,
     G.lport C.val.h ⟨C.val.x (π 1), C.val.incident _⟩,
     G.lport C.val.h ⟨C.val.x (π 2), C.val.incident _⟩)
  have hi : Injective cod := by
    intro M N he
    obtain ⟨hh,h₁,h₂⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
    have hH : M.val.h = N.val.h := congrArg Subtype.val <| (G.pport r).injective hh
    refine Subtype.ext <| Chart.eq_of_h_x G hH fun k ↦ ?_
    obtain ⟨k,rfl⟩ := π.surjective k
    fin_cases k
    · simpa [π] using M.2.trans N.2.symm
    · exact G.eq_of_lport hH h₁
    · exact G.eq_of_lport hH h₂
  have hc := Fintype.card_le_of_injective cod hi
  simpa [T, Fintype.card_subtype, Nat.pow_succ, Nat.mul_assoc] using hc

open scoped Classical in
/-- `q²` minus the occupied cell count is the number of unusable points.
An unusable point either lies on the horizon or lacks its join to some direction. -/
private theorem holes_le_chart (hP : Fintype.card P = q^2) (C : Chart G) :
    q^2 - Fintype.card C.Cell ≤ q + ∑ i : Fin 3, ∑ t ∈ Trim.missingPairs G.I,
      if C.x i = t.2 then 1 else 0 := by
  classical
  let M := Trim.missingPairs G.I
  let B := {p : P // ¬ C.valid p}
  let A := (Fin q) ⊕ (Σ i : Fin 3, {t : ↥M // C.x i = t.1.2})
  have cov (p : B) : ∃ a : A, match a with
    | .inl j => ∃ h : G.I p.val C.h, G.lport C.h ⟨p.val,h⟩ = j
    | .inr v => v.2.val.val.1 = p.val := by
    by_cases h : G.I p.val C.h
    · exact ⟨.inl (G.lport C.h ⟨p.val,h⟩), h, rfl⟩
    have nb : ¬ ∀ i, ∃ l, G.I p.val l ∧ G.I (C.x i) l := fun e ↦ p.2 ⟨h,e⟩
    push Not at nb
    obtain ⟨i, hi⟩ := nb
    have hm : (p.val,C.x i) ∈ M := Trim.mem_missingPairs.mpr (by rintro ⟨l,hl,hl'⟩; exact hi l hl hl')
    exact ⟨.inr ⟨i,⟨⟨_,hm⟩,rfl⟩⟩,rfl⟩
  choose f hf using cov
  have f_inj : Injective f := by
    intro p r he
    have hp := hf p
    have hr := hf r
    rw [←he] at hr
    rcases ha : f p with j|v
    · rw [ha] at hp hr
      obtain ⟨h,hp⟩ := hp
      obtain ⟨h',hr⟩ := hr
      exact Subtype.ext (G.eq_of_lport rfl (hp.trans hr.symm))
    · rw [ha] at hp hr
      exact Subtype.ext (hp.symm.trans hr)
  have hc := Fintype.card_le_of_injective f f_inj
  rw [show Fintype.card B = q^2-Fintype.card C.Cell by
    change Fintype.card {p // ¬C.valid p} = _
    rw [Fintype.card_subtype_compl, hP]] at hc
  refine hc.trans_eq ?_
  change Fintype.card (Fin q ⊕ _) = _
  rw [Fintype.card_sum, Fintype.card_fin,Fintype.card_sigma]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Fintype.card_subtype, card_filter]
  exact Finset.sum_coe_sort M (fun t ↦ if C.x i = t.2 then 1 else 0)

/-- Global holes charged to a horizon point (at most `q` per chart) or a
missing point pair with an ordered choice of direction and at most `q³` extensions. -/
theorem sum_holes (hP : Fintype.card P = q^2) :
    (∑ C : Chart G, (q^2 - Fintype.card C.Cell)) ≤
      Fintype.card (Chart G)*q + 3*(Trim.missingPairs G.I).card*q^3 := by
  classical
  have hc := sum_le_sum (s := (univ : Finset (Chart G))) fun C _ ↦ holes_le_chart G hP C
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hc
  apply hc.trans
  gcongr _ + ?_
  rw [sum_comm]
  simp_rw [(show ∀ i : Fin 3,
      (∑ C : Chart G, ∑ t ∈ Trim.missingPairs G.I, if C.x i = t.2 then 1 else 0) =
        ∑ t ∈ Trim.missingPairs G.I, ∑ C : Chart G, if C.x i = t.2 then 1 else 0 from fun i ↦ sum_comm)]
  have hu (i : Fin 3) (t : P × P) : (∑ C : Chart G, if C.x i = t.2 then 1 else 0) ≤ q^3 := by
    rw [← card_filter]; exact charts_through_le G i t.2
  calc
    _ ≤ ∑ _i : Fin 3, ∑ _t ∈ Trim.missingPairs G.I, q^3 :=
      sum_le_sum fun i _ ↦ sum_le_sum fun t _ ↦ hu i t
    _ = _ := by simp [Nat.mul_assoc]

end Erdos713.FanoChart
