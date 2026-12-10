import FormalConjecturesUtil

/-! A single-graph candidate: the split Fano configuration is forbidden by binary polarity graphs. -/
open SimpleGraph Finset Fintype
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Erdos713.Binary

/-- Rows of the split-Fano incidence relation; points are indexed `X,Y,Z,A,B,C,E`. -/
def table : Fin 8 → Finset (Fin 7) :=
  ![{0,1,2}, {0,3,4}, {0,5,6}, {1,3,5}, {1,4,6}, {2,3,6}, {2,4}, {2,5}]

def D : SimpleGraph (Fin 7 ⊕ Fin 8) where
  Adj
    | .inl p, .inr l | .inr l, .inl p => p ∈ table l
    | _, _ => False
  symm := ⟨by rintro (a|a) (b|b) h <;> exact h⟩
  loopless := ⟨by rintro (a|a) h <;> exact h⟩

variable {F : Type*} [Field F]
private def inc (p l : F × F) := p.2+l.2=p.1*l.1
/-- Affine part of the natural polarity graph of the plane. -/
def polarity (F : Type*) [Field F] : SimpleGraph (F × F) where
  Adj p l := p ≠ l ∧ inc p l
  symm := ⟨fun {p l} ⟨hne, h⟩ => ⟨hne.symm, by simpa [inc, add_comm, mul_comm] using h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem point_x {p q l : F × F} (hpq : p ≠ q) (hp : inc p l) (hq : inc q l) : p.1 ≠ q.1 := by
  intro h; apply hpq; apply Prod.ext h; unfold inc at hp hq; rw [h] at hp; exact add_right_cancel (hp.trans hq.symm)

private theorem line_m {p a b : F × F} (hab : a ≠ b) (ha : inc p a) (hb : inc p b) : a.1 ≠ b.1 := by
  intro h; apply hab; apply Prod.ext h; unfold inc at ha hb; rw [h] at ha; exact add_left_cancel (ha.trans hb.symm)

private def height (a q : F × F) := q.2 + a.2 - q.1*a.1
private def pencil (a p q : F × F) := (q.1-p.1) / height a q

private theorem pencil_calc {a p q l : F × F} (hpq : q ≠ p) (hla : l ≠ a) (hpa : inc p a)
    (hpl : inc p l) (hql : inc q l) : pencil a p q = (l.1 - a.1)⁻¹ := by
  have hp := sub_ne_zero.mpr (point_x hpq hql hpl); have hm := sub_ne_zero.mpr (line_m hla hpl hpa)
  have he : height a q = (q.1-p.1)*(l.1-a.1) := by
    unfold height; unfold inc at *; linear_combination hql + hpa - hpl
  unfold pencil; rw [he]; field_simp

private theorem pencil_rel (a p x y z : F × F) :
    (x.1-y.1)*pencil a z p = (z.1-y.1)*pencil a x p + (x.1-z.1)*pencil a y p := by
  unfold pencil; ring

/-- Split-Fano incidences have no faithful point-line realization over any binary field. -/
theorem no_realization [CharP F 2] (P : Fin 7 → F × F) (L : Fin 8 → F × F)
    (hP : Function.Injective P) (hL : Function.Injective L) (flag : ∀ p l, p ∈ table l → inc (P p) (L l)) : False := by
  let v (i j : Fin 7) := pencil (L 0) (P i) (P j)
  have hc (i j : Fin 7) (k : Fin 8) (hij : j ≠ i) (hk : k ≠ 0) (h0 : i ∈ table 0) (hi : i ∈ table k)
      (hj : j ∈ table k) : v i j = ((L k).1 - (L 0).1)⁻¹ :=
    pencil_calc (hP.ne hij) (hL.ne hk) (flag _ _ h0) (flag _ _ hi) (flag _ _ hj)
  have same (i j j' : Fin 7) (k : Fin 8) (hi : j ≠ i) (hi' : j' ≠ i) (hk : k ≠ 0)
      (h0 : i ∈ table 0) (h : i ∈ table k) (hj : j ∈ table k) (hj' : j' ∈ table k) : v i j = v i j' :=
    (hc i j k hi hk h0 h hj).trans (hc i j' k hi' hk h0 h hj').symm
  have hr := same 0 3 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hr' := same 0 6 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hcol := same 1 3 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hcol' := same 1 6 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs := same 2 3 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrel (j : Fin 7) : ((P 0).1-(P 1).1)*v 2 j = ((P 2).1-(P 1).1)*v 0 j + ((P 0).1-(P 2).1)*v 1 j :=
    pencil_rel _ _ _ _ _
  have hd := sub_ne_zero.mpr <| point_x (hP.ne (by decide : (0 : Fin 7) ≠ 1)) (flag _ 0 (by decide)) (flag _ 0 (by decide))
  have he : ((P 0).1-(P 1).1)*(v 2 4+v 2 5) = ((P 0).1-(P 1).1)*(v 2 3+v 2 6) := by
    simp only [mul_add,hrel,hr,hr',hcol,hcol']; ring
  have he' := mul_left_cancel₀ hd he
  rw [hs, CharTwo.add_self_eq_zero] at he'
  have he'' : v 2 4 = v 2 5 := by simpa [CharTwo.neg_eq] using (eq_neg_of_add_eq_zero_left he')
  rw [hc 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide),
      hc 2 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)] at he''
  exact line_m (hL.ne (by decide : (6 : Fin 8) ≠ 7)) (flag _ _ (by decide : 2 ∈ table 6))
    (flag _ _ (by decide : 2 ∈ table 7)) (sub_left_injective <| inv_injective he'')

theorem free [CharP F 2] : D.Free (polarity F) := by
  rintro ⟨e⟩
  apply no_realization (fun i => e (.inl i)) (fun j => e (.inr j)) (e.injective.comp Sum.inl_injective)
    (e.injective.comp Sum.inr_injective)
  exact fun i j hij => (e.toHom.map_adj (show D.Adj (.inl i) (.inr j) from hij)).2

noncomputable section

theorem degree_lower [Fintype F] (a : F × F) : Fintype.card F - 1 ≤ (polarity F).degree a := by
  classical
  let s : Finset F := {a.1}ᶜ
  let f (b : s) : (polarity F).neighborSet a := ⟨(b.val,a.1*b.val-a.2), by
    constructor
    · intro h; have hb : b.val ≠ a.1 := by simpa only [s, Finset.mem_compl, Finset.mem_singleton] using b.prop
      exact hb (congrArg Prod.fst h).symm
    · change a.2+(a.1*b.val-a.2)=a.1*b.val; ring⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext <| congrArg (fun v : (polarity F).neighborSet a => v.val.1) h
  have hc := Fintype.card_le_of_injective _ hf
  rw [Fintype.card_coe, SimpleGraph.card_neighborSet_eq_degree] at hc
  simpa only [s, card_compl, Finset.card_singleton] using hc

/-- The lower subsequence in the arithmetic-order obstruction, for a single forbidden graph. -/
theorem even_power_lower (k : ℕ) (hk : k ≠ 0) :
    2^(2*k) * (2^k-1) ≤ 2 * extremalNumber (2^(2*k)) D := by
  classical
  let K := GaloisField 2 k
  let : Fintype K := Fintype.ofFinite K
  have hq : Fintype.card K = 2^k := by rw [←Nat.card_eq_fintype_card]; exact GaloisField.card _ _ hk
  have hn : Fintype.card (K × K) = 2^(2*k) := by rw [Fintype.card_prod, hq, two_mul, pow_add]
  rw [←hn, ←hq]
  apply le_trans _ (Nat.mul_le_mul_left 2 (card_edgeFinset_le_extremalNumber (free (F := K))))
  rw [←SimpleGraph.sum_degrees_eq_twice_card_edges]
  calc
    _ = ∑ _ : K × K, (Fintype.card K-1) := by simp
    _ ≤ _ := Finset.sum_le_sum fun a _ => degree_lower a

end
end Erdos713.Binary
