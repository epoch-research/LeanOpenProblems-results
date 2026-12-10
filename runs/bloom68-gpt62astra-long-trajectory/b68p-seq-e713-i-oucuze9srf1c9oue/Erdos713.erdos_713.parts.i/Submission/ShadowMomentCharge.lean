import Submission.ShadowMomentLists

/-! Charge a triple only once per eligible center, at price `1 / cap`.
A weak triple has a small hitting set of actual labels. A blocked spoke is
charged via a path on its switched list, including when capacities differ. -/

namespace Shadow713.Moment
open Finset Function SimpleGraph
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

abbrev Triple (V : Type*) := Fin 3 → V

def Fits (G : SimpleGraph V) (U : Triple V) (f : Petal → V) : Prop :=
  ∀ i, G.Adj (U i) (f (some i)) ∧ G.Adj (f none) (f (some i))

def Strong (G : SimpleGraph V) (U : Triple V) : Prop := ∀ B : Finset V, B.card ≤ 64 →
  ∃ f, Fits G U f ∧ Injective f ∧ ∀ a, f a ∉ B

def Eligible (G : SimpleGraph V) (p z : V) (U : Triple V) : Prop := ∃ m : Fin 3 → V,
  Injective (Option.elim' z m) ∧ (∀ i, Clean G p z (U i,m i)) ∧
  ∀ i, ∃ j, Compat G p z (U i,m i) (U j,m j)

def Hit (G : SimpleGraph V) (p z : V) (U : Triple V) := ¬Strong G U ∧ Eligible G p z U

def charge (G : SimpleGraph V) (p z : V) (U : Triple V) : ℝ := if Hit G p z U then 1 / cap G p z else 0

theorem charge_nonneg (p z : V) (U : Triple V) : 0 ≤ charge G p z U := by
  unfold charge; split_ifs <;> first | exact div_nonneg zero_le_one (cap_nonneg ..) | rfl

theorem one_le_cap {p z : V} {e : Pair V} (h : Clean G p z e) : 1 ≤ cap G p z := by
  unfold cap; exact_mod_cast card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,h⟩⟩

private def surch (G : SimpleGraph V) (b v z : V) : ℝ :=
  if z ∈ (cleanList G b v).image Prod.fst then 1 / cap G b v else 0

private theorem surch_nn (b v z : V) : 0 ≤ surch G b v z := by unfold surch; split_ifs <;> first | exact div_nonneg zero_le_one (cap_nonneg ..) | rfl

private theorem surch_total (b v : V) : ∑ z, surch G b v z ≤ 1 := by
  let L := cleanList G b v
  have hc : ((L.image Prod.fst).card : ℝ) ≤ cap G b v := by unfold cap; exact_mod_cast (card_image_le (s := L) (f := Prod.fst))
  calc
    _ = ((L.image Prod.fst).card : ℝ) * (1 / cap G b v) := by
      unfold surch; rw [← sum_filter]; simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,L]
    _ ≤ cap G b v * (1 / cap G b v) := mul_le_mul_of_nonneg_right hc (by unfold cap; positivity)
    _ ≤ 1 := by by_cases h : cap G b v = 0 <;> simp [h]

private def budget (G : SimpleGraph V) (b z : V) (U : Triple V) : ℝ :=
  bit (z = b) + ∑ j, surch G b (U j) z

private theorem budget_nn (b z : V) (U : Triple V) : 0 ≤ budget G b z U :=
  add_nonneg (bit_nonneg _) (sum_nonneg fun _ _ ↦ surch_nn ..)

private theorem budget_total (b : V) (U : Triple V) : ∑ z, budget G b z U ≤ 4 := by
  simp only [budget,sum_add_distrib,bit]; rw [sum_comm (f := fun z j ↦ surch G b (U j) z)]
  calc
    _ ≤ (∑ z, if z = b then (1:ℝ) else 0) + ∑ _ : Fin 3, (1:ℝ) := by gcongr with j; exact surch_total ..
    _ = _ := by norm_num

/-- Deletion budget for a single actual ordered triple, across all list ends. -/
theorem charge_total (p : V) (U : Triple V) : ∑ z, charge G p z U ≤ 256 := by
  classical
  by_cases hs : Strong G U
  · simp [charge,Hit,hs]
  obtain ⟨B,hB,block⟩ : ∃ B : Finset V, B.card ≤ 64 ∧ ∀ f, Fits G U f → Injective f → ∃ a, f a ∈ B := by
    simpa [Strong,not_forall] using hs
  have per (z : V) : charge G p z U ≤ ∑ b ∈ B, budget G b z U := by
    by_cases hz : Hit G p z U
    · obtain ⟨m,hm,hc,hpar⟩ := hz.2
      let f := Option.elim' z m
      have hfits : Fits G U f := fun i ↦ ⟨(hc i).1.2.1,(hc i).1.2.2.1.symm⟩
      obtain ⟨a,ha⟩ := block f hfits hm
      refine le_trans ?_ (single_le_sum (f := fun b ↦ budget G b z U) (fun _ _ ↦ budget_nn ..) ha)
      rw [charge,if_pos hz]; cases a with
      | none =>
        change _ ≤ bit (z = z) + ∑ j, surch G z (U j) z
        have ht := one_le_cap (hc 0)
        have hn := sum_nonneg (s := (univ : Finset (Fin 3))) (fun j _ ↦ surch_nn (G := G) z (U j) z)
        simp only [bit,if_true]; exact (div_le_one_of_le₀ ht (by linarith)).trans (by linarith)
      | some i =>
        obtain ⟨j,hj⟩ := hpar i
        have he := switched hj
        have hmem : z ∈ (cleanList G (m i) (U j)).image Prod.fst := mem_image.mpr ⟨(z,m j),mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
        calc
          _ ≤ surch G (m i) (U j) z := by rw [surch,if_pos hmem]; exact one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one (one_le_cap he)) hj.2.1
          _ ≤ ∑ j, surch G (m i) (U j) z := single_le_sum (fun _ _ ↦ surch_nn ..) (mem_univ j)
          _ ≤ _ := le_add_of_nonneg_left (bit_nonneg _)
    · rw [charge,if_neg hz]; exact sum_nonneg fun _ _ ↦ budget_nn ..
  calc
    _ ≤ _ := sum_le_sum fun z _ ↦ per z
    ∑ z, ∑ b ∈ B, budget G b z U = _ := sum_comm
    _ ≤ ∑ _b ∈ B, (4:ℝ) := sum_le_sum fun _ _ ↦ budget_total ..
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      have hb : (B.card : ℝ) ≤ 64 := by exact_mod_cast hB
      linarith

variable {p z : V}

private def prehead (t : Role → Entry G p z) : Head → V :=
  Sum.elim (fun ib ↦ coord ib.2 (t ib.1)) (fun b ↦ if b then z else p)

private theorem head_inj (t : Role → Entry G p z) (hn : ¬ Clash coord t) : Injective (prehead t) := by
  apply Injective.sumElim
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    have hij : i = j := by by_contra hh; exact hn ⟨i,j,a,b,hh,h⟩
    subst j; congr 1
    cases a <;> cases b <;> first | rfl | exact ((ent (t i)).1.2.1.ne h).elim | exact ((ent (t i)).1.2.1.ne h.symm).elim
  · have hpz := (ent (t (corner 0))).1.2.2.2.1
    rintro (_|_) (_|_) h <;> first | rfl | exact (hpz h).elim | exact (hpz h.symm).elim
  · rintro ⟨i,(_|_)⟩ (_|_)
    · exact (ent (t i)).1.1.ne.symm
    · exact (ent (t i)).2.2.1.symm
    · exact (ent (t i)).2.1.1.symm
    · exact (ent (t i)).1.2.2.1.ne

abbrev Rel (G : SimpleGraph V) (p z : V) (a b : Entry G p z) := Compat G p z a.val b.val

def tupleTriple (t : Role → Entry G p z) (l : Fin 7) : Triple V := fun j ↦ (t (req l j)).val.1

theorem tuple_hit (hG : J.Free G) (t : Role → Entry G p z) (ht : Box (Rel G p z) t) (hn : ¬ Clash coord t) :
    ∃ l, Hit G p z (tupleTriple t l) := by
  classical
  have hcomp (i j : Role) (h : Across i j) : Rel G p z (t i) (t j) := by
    cases i <;> cases j <;> first | exact h.elim | apply ht | apply compat_symm (ht ..)
  have he (l : Fin 7) : Eligible G p z (tupleTriple t l) := by
    let m (j : Fin 3) := (t (req l j)).val.2
    refine ⟨m,?_,fun j ↦ ent _,?_⟩
    · rintro (a|a) (b|b) h
      · rfl
      · exact ((ent (t (req l b))).1.2.2.1.ne h.symm).elim
      · exact ((ent (t (req l a))).1.2.2.1.ne h).elim
      · by_cases e : a = b
        · rw [e]
        · exact (hn ⟨_,_,true,true,(req_inj l).ne e,h⟩).elim
    · intro i; obtain ⟨j,hj⟩ := req_partner l i; exact ⟨j,hcomp _ _ hj⟩
  by_contra! h
  have hs (l : Fin 7) : Strong G (tupleTriple t l) := by by_contra hl; exact h l ⟨hl,he l⟩
  let _ : Nonempty V := ⟨p⟩
  obtain ⟨f,hf,hi⟩ := allocate (prehead t) (head_inj t hn) (fun l ↦ Fits G (tupleTriple t l)) (by
    intro l B hb; apply hs l B; exact hb.trans (by decide))
  exact hG (contains_of_pole (prehead t) f hi (fun i ↦ (ent (t i)).1.1.symm)
    (fun i ↦ ⟨(ent (t i)).1.2.1,(ent (t i)).1.2.2.1.symm⟩) hf)

def triples (G : SimpleGraph V) (p : V) : Finset (Triple V) :=
  Fintype.piFinset fun _ : Fin 3 ↦ univ.filter (G.Adj p)

theorem triples_card (p : V) : (triples G p).card = deg G p ^ 3 := by simp [triples,deg]

def hits (G : SimpleGraph V) (p z : V) := (triples G p).filter (Hit G p z)

theorem hits_mem {U : Triple V} (h : Hit G p z U) : U ∈ hits G p z := by
  obtain ⟨m,_,hc,_⟩ := h.2
  exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun j ↦ mem_filter.mpr ⟨mem_univ _,(hc j).1.1⟩),h⟩

set_option maxHeartbeats 800000 in
/-- Collision loss plus the weak triple charge, with three independent
fixed positions (not eight mutually compatible positions). -/
theorem template_bound (hG : J.Free G) (p z : V) (hc : 0 < cap G p z) :
    (edgeProb (Rel G p z))^15 ≤ 256 * (64 / cap G p z) + 7 * (hits G p z).card * (64 / cap G p z)^3 := by
  have : Nonempty (Entry G p z) := Fintype.card_pos_iff.mp (by rw [← card_entry] at hc; exact_mod_cast hc)
  let hasHit (t : Role → Entry G p z) := ∃ l, Hit G p z (tupleTriple t l)
  have h1 := prob_split (P := Box (a := 5) (b := 3) (Rel G p z)) (Q := Clash coord) (R := hasHit) fun t ht ↦ or_iff_not_imp_left.mpr (tuple_hit hG t ht)
  have h2 := clash_bound (I := Role) (coord (G := G) (p := p) (z := z)) (64 / cap G p z) (by unfold cap; positivity) (coord_bound p z)
  have hp (l : Fin 7) (U : Triple V) : prob (fun t : Role → Entry G p z ↦ tupleTriple t l = U) ≤ (64 / cap G p z)^3 := by
    let P (i : Fin 3) (e : Entry G p z) := coord false e = U i
    calc
      prob (fun t : Role → Entry G p z ↦ tupleTriple t l = U) ≤ prob (fun t : Role → Entry G p z ↦ P 0 (t (req l 0)) ∧ P 1 (t (req l 1)) ∧ P 2 (t (req l 2))) :=
        prob_mono fun t h ↦ ⟨congrFun h 0,congrFun h 1,congrFun h 2⟩
      _ = prob (P 0) * prob (P 1) * prob (P 2) := prob_three (req l 0) (req l 1) (req l 2) ((req_inj l).ne (by decide)) ((req_inj l).ne (by decide)) ((req_inj l).ne (by decide)) (P 0) (P 1) (P 2)
      _ ≤ (64 / cap G p z)^3 := by rw [pow_succ, sq]; gcongr <;> first | exact prob_nonneg _ | exact coord_bound p z false _
  have h3 : prob hasHit ≤ ∑ k ∈ (univ : Finset (Fin 7)) ×ˢ hits G p z, prob (fun t : Role → Entry G p z ↦ tupleTriple t k.1 = k.2) := by
    apply prob_union_bound; intro t ⟨l,hl⟩; exact ⟨(l,tupleTriple t l),mem_product.mpr ⟨mem_univ l,hits_mem hl⟩,rfl⟩
  have h4 := (h3.trans (sum_le_sum fun k _ ↦ hp k.1 k.2))
  simp only [sum_const,card_product,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at h4
  norm_num at h2
  exact (show edgeProb (Rel G p z)^15 = (edgeProb (Rel G p z)^5)^3 from pow_mul _ 5 3).le.trans
    ((box_lower 4 2 _).trans (h1.trans (add_le_add (by simpa using h2) h4)))

end
end Shadow713.Moment
