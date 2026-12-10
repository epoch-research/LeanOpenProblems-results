import Submission.GridSubset
import Submission.LineGrid

/-! # Incidence bound for chord-pair compositions -/
noncomputable section
open Finset Polynomial
namespace Erdos104.LineQuartic

/-- The lexicographic half of distinct site pairs. -/
def up (p q : Pt) := p.1<q.1 ∨ p.1=q.1 ∧ p.2<q.2
instance (p q : Pt) : Decidable (up p q) := Classical.propDecidable _

private abbrev i := algebraMap ℂ[X] (RatFunc ℂ)
private def eqn (p q : Pt) : ℂ[X][X] := if p.1=q.1 then L (p.1:ℂ) p.2 q.2 else H (p.1:ℂ) p.2 q.1 q.2

private lemma eqn_ir {p q : Pt} (hp : 0<p.2) (hq : 0<q.2) (h : up p q) :
    Irreducible ((eqn p q).map i) := by
  rcases h with h|⟨h,e⟩
  · simpa [eqn,h.ne] using irred_H p.1 p.2 q.1 q.2 h.ne' hp.ne' hq.ne'
  · simpa [eqn,h,LL] using irred_L (u:=q.1) hp e

private lemma eqn_deg {p q : Pt} (hp : 0<p.2) (hq : 0<q.2) (h : up p q) :
    (eqn p q).natDegree = if p.1=q.1 then 2 else 4 := by
  rcases h with h|⟨h,_⟩
  · simpa [eqn,h.ne] using H_deg_y h.ne' hp.ne' hq.ne'
  · simp [eqn,h,L_deg_y]

private lemma eqn_spec (p q : Pt) (k : ℕ) : ((eqn p q).coeff k).natDegree ≤ 4 := by
  unfold eqn; split_ifs
  · exact (L_deg_x ..).trans (by decide)
  · exact H_deg_x ..

private lemma eqn_root {p q xy : Pt} (hp : 0<p.2) (h : up p q) {A : Finset ℝ} {k : Key} (hw : xy∈trace A p q k) :
    ((eqn p q).eval (C (xy.2:ℂ))).eval (xy.1:ℂ)=0 := by
  obtain ⟨z,_,h1,h2,_⟩ := (mem_trace.mp hw).2
  unfold hit at h1 h2
  rw [mul_comm] at h2
  unfold eqn; split_ifs with he
  · have hn : p.2 < q.2 := h.resolve_left (by linarith) |>.2
    rw [← he] at h2
    have hd : (p.2:ℂ)^2≠(q.2:ℂ)^2 := by exact_mod_cast (show p.2^2≠q.2^2 by nlinarith)
    exact L_zero_of_match _ _ _ _ (z:ℂ) _ hd (by exact_mod_cast h1) (by exact_mod_cast h2)
  · exact H_zero_of_match _ _ _ _ _ (z:ℂ) _ (by exact_mod_cast h1) (by exact_mod_cast h2)

private lemma eqn_key {p q P Q : Pt} (hp : 0<p.2) (hq : 0<q.2) (hP : 0<P.2) (hQ : 0<Q.2)
    (h : up p q) (H : up P Q) (ha : Associated ((eqn p q).map i) ((eqn P Q).map i)) : (p,q)=(P,Q) := by
  have hdeg : (eqn p q).natDegree=(eqn P Q).natDegree := by
    have he := (natDegree_le_of_dvd ha.dvd (eqn_ir hP hQ H).ne_zero).antisymm (natDegree_le_of_dvd ha.dvd' (eqn_ir hp hq h).ne_zero)
    simpa only [natDegree_map_eq_of_injective (RatFunc.algebraMap_injective ℂ)] using he
  rw [eqn_deg hp hq h,eqn_deg hP hQ H] at hdeg
  rcases h with h|⟨he,hv⟩ <;> rcases H with H|⟨He,Hv⟩
  · rw [eqn,if_neg h.ne,eqn,if_neg H.ne] at ha
    obtain ⟨hx,hy,hx',hy'⟩ := params_of_associated h.ne' hp hq H.ne' hP hQ ha
    exact Prod.ext (Prod.ext hx hy) (Prod.ext hx' hy')
  · simp [h.ne,He] at hdeg
  · simp [he,H.ne] at hdeg
  · rw [eqn,if_pos he,eqn,if_pos He] at ha
    obtain ⟨hx,hy,hy'⟩ := params_of_associated_vertical hp hv hP Hv ha
    exact Prod.ext (Prod.ext hx hy) (Prod.ext (he.symm.trans (hx.trans He)) hy')

lemma trace_overlap {A : Finset ℝ} {p q P Q : Pt} (hp : 0<p.2) (hq : 0<q.2) (hP : 0<P.2) (hQ : 0<Q.2)
    (h : up p q) (H : up P Q) (hne : (p,q) ≠ (P,Q)) (k k' : Key) :
    (trace A p q k ∩ trace A P Q k').card ≤ 128 := by
  let f := eqn p q; let g := eqn P Q
  have ic : IsCoprime (f.map i) (g.map i) := ((eqn_ir hp hq h).isCoprime_or_dvd _).resolve_right
    (fun e => hne (eqn_key hp hq hP hQ h H ((eqn_ir hp hq h).associated_of_dvd (eqn_ir hP hQ H) e)))
  have hyf := eqn_deg hp hq h; have hyg := eqn_deg hP hQ H
  change f.natDegree = _ at hyf; change g.natDegree = _ at hyg
  apply overlap (d:=4) ic (by rw [hyf]; split_ifs <;> decide) (by rw [hyf]; split_ifs <;> decide)
    (by rw [hyg]; split_ifs <;> decide) (eqn_spec p q) (eqn_spec P Q) _ (fun x ↦ (x.1:ℂ)) (fun x ↦ (x.2:ℂ))
  · intro w hw; obtain ⟨h1,h2⟩ := mem_inter.mp hw
    exact ⟨eqn_root hp h h1,eqn_root hP H h2⟩
  · intro a; apply Nat.le_trans ?_ (by decide : 1≤4); apply card_le_one.mpr
    intro v hv w hw
    obtain ⟨h1,he⟩ := mem_filter.mp hv; obtain ⟨h2,He⟩ := mem_filter.mp hw
    exact trace_graph hp hq k (mem_inter.mp h1).1 (mem_inter.mp h2).1 (Complex.ofReal_injective (he.trans He.symm))

private def rank (A : Finset ℝ) (x : ℝ) := (A.filter (· < x)).card

private lemma rank_mono (A : Finset ℝ) : Monotone (rank A) := by
  intro x y h; apply card_le_card; exact fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,((mem_filter.mp ha).2.trans_le h)⟩

private lemma rank_inj (A : Finset ℝ) : Set.InjOn (rank A) A := by
  have h : StrictMonoOn (rank A) A := by
    intro x hx y hy hxy; apply card_lt_card; apply ssubset_iff_subset_ne.mpr
    refine ⟨fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans hxy⟩,?_⟩
    intro e; have hh : x∈A.filter (· < y) := mem_filter.mpr ⟨hx,hxy⟩; rw [← e] at hh; exact ((mem_filter.mp hh).2.false)
  exact h.injOn

lemma grid_trace_sum_bound (A : Finset ℝ) (C : Finset (Pt×Pt)) (b : ℕ) (hb : 0<b)
    (hC : ∀c∈C, 0<c.1.2 ∧ 0<c.2.2 ∧ up c.1 c.2) (k : Key) :
    ∑ c ∈ C, (trace A c.1 c.2 k).card ≤ C.card * (2*(A.card/b+1)) * 128 +
      (A.card/b+1)^2*((b^2)^129*b^2) := by
  classical
  let q := A.card/b + 1
  let I := range q ×ˢ range q
  let b1 (x : ℝ) := rank A x / b
  let block (x : Pt) : ℕ×ℕ := (b1 x.1,b1 x.2)
  have hl (x) : b1 x<q := Nat.lt_succ_of_le (Nat.div_le_div_right (card_filter_le _ _))
  have hm : Monotone b1 := fun a b h ↦ Nat.div_le_div_right (rank_mono A h)
  have hs : ∀i∈I, ((A×ˢA).filter (block · = i)).card ≤ b^2 := by
    intro i hi
    rw [show b^2=(range b ×ˢ range b).card by simp [sq]]
    apply card_le_card_of_injOn (fun x : Pt => (rank A x.1%b,rank A x.2%b))
    · intro x hx; exact mem_product.mpr ⟨mem_range.mpr <| Nat.mod_lt _ hb,mem_range.mpr <| Nat.mod_lt _ hb⟩
    · intro x hx y hy h
      obtain ⟨hx,heb⟩ := mem_filter.mp hx; obtain ⟨hy,Heb⟩ := mem_filter.mp hy
      obtain ⟨hx,hx'⟩ := mem_product.mp hx; obtain ⟨hy,hy'⟩ := mem_product.mp hy
      obtain ⟨h1,h2⟩ : rank A x.1 % b=rank A y.1 % b ∧ rank A x.2 % b=rank A y.2 % b := Prod.mk_inj.mp h
      obtain ⟨d1,d2⟩ : rank A x.1 / b=rank A y.1 / b ∧ rank A x.2 / b=rank A y.2 / b := Prod.mk_inj.mp (heb.trans Heb.symm)
      apply Prod.ext (rank_inj A hx hy ?_) (rank_inj A hx' hy' ?_)
      · rw [← Nat.div_add_mod (rank A x.1) b,← Nat.div_add_mod (rank A y.1) b,h1,d1]
      · rw [← Nat.div_add_mod (rank A x.2) b,← Nat.div_add_mod (rank A y.2) b,h2,d2]
  have hT (c) (hc:c∈C) : ((trace A c.1 c.2 k).image block).card≤2*q := by
    let G (v : ℕ×ℕ) := v.1 + (if dir k then v.2 else q-1-v.2)
    rw [← card_range (2*q)]
    apply card_le_card_of_injOn G
    · intro p hp; obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      have h1 := hl x.1; have h2 := hl x.2
      apply mem_range.mpr; dsimp [G,block]; split_ifs <;> omega
    · intro p hp r hr he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp; obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
      have h12 (v w : Pt) (hv : v∈trace A c.1 c.2 k) (hw : w∈trace A c.1 c.2 k) (h : v.1≤w.1)
          (he : G (block v)=G (block w)) : block v=block w := by
        have hpq := hC c hc
        have H := (trace_mono hpq.1 hpq.2.1 k hv hw).mp h
        have h1 := hm h; have hv2 := hl v.2; have hw2 := hl w.2
        cases d : dir k
        · simp [orient,d] at H; have h2 := hm H
          dsimp [block]; dsimp [G,block] at he; rw [d] at he; simp at he
          exact Prod.ext (by omega) (by omega)
        · simp [orient,d] at H; have h2 := hm H
          dsimp [block]; dsimp [G,block] at he; rw [d] at he; simp at he
          exact Prod.ext (by omega) (by omega)
      rcases le_total x.1 y.1 with h|h
      · exact h12 x y hx hy h he
      · exact (h12 y x hy hx h he.symm).symm
  have HB (p : Pt) (_ : p∈A×ˢA) : block p ∈ I := mem_product.mpr ⟨mem_range.mpr (hl _),mem_range.mpr (hl _)⟩
  have HT (c) (_ : c∈C) : trace A c.1 c.2 k ⊆ A×ˢA := fun _ h => (mem_trace.mp h).1
  have HP (c) (hc:c∈C) (d) (hd:d∈C) (h:c≠d) := trace_overlap (A:=A) (hC c hc).1 (hC c hc).2.1 (hC d hd).1 (hC d hd).2.1 (hC c hc).2.2 (hC d hd).2.2 h k k
  simpa [I,q,sq] using gridIncidence_subset_bound (A×ˢA) C I block (fun c => trace A c.1 c.2 k) 128 (b^2) (2*q) HB hs HT hT HP

end Erdos104.LineQuartic
