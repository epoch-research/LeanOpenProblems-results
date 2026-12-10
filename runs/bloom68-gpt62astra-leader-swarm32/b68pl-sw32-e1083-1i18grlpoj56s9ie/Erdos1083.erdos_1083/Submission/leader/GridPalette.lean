import Submission.GridZones

/-! # Finite output bound for a two-branch monotone family of real functions

Each row is strictly monotone in two signed orders along the sampled interval.
All but linearly many pairs of query sites have bounded common-output codegrees. -/
namespace Erdos1083.GridPalette
open Finset GridZones
noncomputable section
attribute [local instance] Classical.propDecidable
variable {α : Type*} {n : ℕ}
abbrev Pair n := Fin n × Fin n
/-- Data of a finite projection table. -/
structure Family (α : Type*) (n : ℕ) where
  source : Finset α
  val : α → Fin n → ℝ
  tag : α → Fin n → Bool
  goodTest : Pair n → Prop

variable (Y : Family α n)
def matchAt (r : α×α) (q : Pair n) := Y.val r.1 q.1 = Y.val r.2 q.2
def good : Finset (Pair n) := univ.filter Y.goodTest
def bad : Finset (Pair n) := univ.filter fun q => ¬ Y.goodTest q
def signs(r : α×α) (q : Pair n) := (Y.tag r.1 q.1,Y.tag r.2 q.2)
def nb (f g : Bool) (r : α×α) : Finset (Pair n) := (good Y).filter fun q => matchAt Y r q ∧ signs Y r q=(f,g)

/-- All constants here are absolute. Strengthening `code` to 2-sets with
no equal coordinate is harmless and sufficient for most applications. -/
structure Bounds : Prop where
  mono : ∀{x}, x∈Y.source → ∀{i j b}, Y.tag x i=b → Y.tag x j=b →
    rank b i < rank b j → Y.val x i < Y.val x j
  singles : ∀ q, ((Y.source ×ˢ Y.source).filter fun r => matchAt Y r q).card ≤ 2*Y.source.card
  code : ∀p∈good Y,∀q∈good Y,p≠q →
    ((Y.source ×ˢ Y.source).filter (fun r => matchAt Y r p ∧ matchAt Y r q)).card ≤ 2
  except : (bad Y).card ≤ 2*n

variable {Y}
lemma mem_good {p : Pair n} : p∈good Y ↔ Y.goodTest p := by simp [good]
lemma mem_bad {p : Pair n} : p∈bad Y ↔ ¬Y.goodTest p := by simp [bad]
lemma mem_nb {f g : Bool} {r : α×α} {q : Pair n} :
    q∈nb Y f g r ↔ q∈good Y ∧ matchAt Y r q ∧ signs Y r q = (f,g) := mem_filter

variable (Y) (H : Bounds Y)
include H
lemma order_equiv (f g : Bool) {r : α×α}
    (hr : r∈Y.source ×ˢ Y.source) {p q : Pair n} (hp:p∈nb Y f g r) (hq:q∈nb Y f g r) :
    Erdos1083.GridZones.rank f p.1 < Erdos1083.GridZones.rank f q.1 ↔ Erdos1083.GridZones.rank g p.2 < Erdos1083.GridZones.rank g q.2 := by
  obtain ⟨_, h1, hp'⟩ := mem_nb.mp hp
  obtain ⟨_, h2, hq'⟩ := mem_nb.mp hq
  obtain ⟨pa,pb⟩ := Prod.mk.inj hp'
  obtain ⟨qa,qb⟩ := Prod.mk.inj hq'
  simp only [matchAt] at h1 h2
  have L := (mem_product.mp hr).1; have L' := (mem_product.mp hr).2
  constructor
  · intro he
    have ha := H.mono L pa qa he
    rw [h1,h2] at ha
    by_contra! hh
    rcases hh.eq_or_lt with e|e
    · exact ha.ne (by rw [Erdos1083.GridZones.rank_injective g e])
    · exact (H.mono L' qb pb e).not_gt ha
  · intro he
    have ha := H.mono L' pb qb he
    rw [←h1,←h2] at ha
    by_contra! hh
    rcases hh.eq_or_lt with e|e
    · exact ha.ne (by rw [Erdos1083.GridZones.rank_injective f e])
    · exact (H.mono L qa pa e).not_gt ha

lemma nb_slots (f g : Bool) {r : α×α}
    (hr : r∈Y.source ×ˢ Y.source) (h : ℕ) :
    ((nb Y f g r).image (Erdos1083.GridZones.cell f g h)).card ≤ 2*(n/h)+1 := by
  apply Erdos1083.GridZones.slots
  intro p hp q hq
  have h1 := order_equiv Y H f g hr hp hq
  have h2 := order_equiv Y H f g hr hq hp
  omega

theorem good_band (f g : Bool) (h : ℕ) (hh:0<h) :
    ∑ r∈Y.source ×ˢ Y.source,(nb Y f g r).card ≤ Y.source.card^2*(2*(n/h)+1)+(good Y).card*h^2*2 := by
  let R := Y.source ×ˢ Y.source
  have pairCap p (hp:p∈good Y) q (hq:q∈good Y) (hne:p≠q) :
      (R.filter fun r => p∈nb Y f g r ∧ q∈nb Y f g r).card ≤ 2 := by
    apply le_trans _ (H.code p hp q hq hne)
    apply card_le_card
    intro r hr
    obtain ⟨hR, hpr,hqr⟩:=mem_filter.mp hr
    exact mem_filter.mpr ⟨hR,(mem_nb.mp hpr).2.1,(mem_nb.mp hqr).2.1⟩
  convert sum_neighbors R (good Y) (nb Y f g) (cell f g h) (2*(n/h)+1) (h^2) 2
    (fun r _ => filter_subset _ _) (fun r hr => nb_slots Y H f g hr h)
    (fun p _ => fiber_size _ _ _ h hh p) (fun p hp q hq hn _ => pairCap p hp q hq hn) using 1
  simp [R,sq]

omit H
lemma swap_count {α β : Type*} (S : Finset α) (T : Finset β) (p : α → β → Prop) [DecidableRel p] :
    ∑ x∈S, (T.filter (p x)).card = ∑ y∈T, (S.filter fun x => p x y).card := by
  calc ∑ x∈S,(T.filter (p x)).card = ∑ x∈S,∑ y∈T,if p x y then 1 else 0 :=
        sum_congr rfl fun x _ => (sum_boole (R:=ℕ) (p x) T).symm
       _ = ∑ y∈T,∑ x∈S,if p x y then 1 else 0 := sum_comm
       _ = _ := sum_congr rfl fun y _ => sum_boole (R:=ℕ) (fun x => p x y) S

def energy :=
  ∑ r∈Y.source ×ˢ Y.source, (univ.filter (matchAt Y r)).card

include H
/-- Two finite point clouds on the positive semicircle, with one paired by a
nonsingular nonsimilarity, satisfy the Cartesian incidence estimate at every scale. -/
theorem energy_bound (h : ℕ) (hh:0<h) :
    energy Y ≤ 4*(Y.source.card^2*(2*(n/h)+1)+n^2*h^2*2) + 4*n*Y.source.card := by
  let R := Y.source ×ˢ Y.source
  let G (r : α×α) := (good Y).filter (matchAt Y r)
  let B (r : α×α) := (bad Y).filter (matchAt Y r)
  have split : energy Y = (∑ r∈R, (G r).card) + ∑r∈R, (B r).card := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro r _
    let a := Y.goodTest
    have e := (card_filter_add_card_filter_not (s:=univ.filter (matchAt Y r)) a).symm
    simpa only [G,B,good,bad,a,filter_filter,not_not,and_comm] using e
  have bsum : ∑ r∈R,(B r).card ≤ 4*n*Y.source.card := by
    unfold B
    rw [swap_count R (bad Y) (matchAt Y)]
    calc ∑ q∈bad Y, _ ≤ ∑ _q∈bad Y, (2*Y.source.card) := sum_le_sum (fun q _ => H.singles q)
         _ = (bad Y).card*(2*Y.source.card) := by simp
         _ ≤ (2*n)*(2*Y.source.card) := Nat.mul_le_mul_right _ (H.except)
         _ = _ := by ring
  have band_le (b : Bool×Bool) : ∑ r∈R,(nb Y b.1 b.2 r).card ≤ Y.source.card^2*(2*(n/h)+1)+n^2*h^2*2 := by
    apply (good_band Y H _ _ _ hh).trans
    have hle : (good Y).card ≤ n^2 := by simpa only [good,sq,card_univ,Fintype.card_prod,Fintype.card_fin] using (card_filter_le univ Y.goodTest)
    gcongr
  have gsum : ∑ r∈R,(G r).card ≤ 4*(Y.source.card^2*(2*(n/h)+1)+n^2*h^2*2) := by
    have eg (r) : (G r).card = ∑ b : Bool×Bool,(nb Y b.1 b.2 r).card := by
      have hmap : (G r : Set (Pair n)).MapsTo (signs Y r) (univ : Finset (Bool×Bool)) := by simp [Set.MapsTo]
      simpa only [nb,G,filter_filter,and_assoc,Prod.mk.eta] using card_eq_sum_card_fiberwise hmap
    simp_rw [eg]
    rw [sum_comm]
    exact (sum_le_sum fun b _ => band_le b).trans_eq (by simp)
  rw [split]; exact Nat.add_le_add gsum bsum

omit H
lemma collision_lower (P : Finset ℝ)
    (hP: ∀ x∈Y.source,∀ i,Y.val x i ∈ P) : (Y.source.card*n)^2 ≤ P.card*energy Y := by
  let Z := Y.source ×ˢ (univ : Finset (Fin n))
  let f (p : α×Fin n) := Y.val p.1 p.2
  let count (s : ℝ) := (Z.filter fun p => f p = s).card
  have hmap : (Z : Set (α×Fin n)).MapsTo f P := fun p hp => hP p.1 (mem_product.mp hp).1 p.2
  have ht : Z.card = ∑ s∈P,count s := card_eq_sum_card_fiberwise hmap
  have hcoll : ∑ s∈P,count s^2 = ∑ p∈Z,∑ q∈Z,if f p = f q then 1 else 0 := by
    calc ∑ s∈P,count s^2 = ∑ s∈P,∑ p∈Z with f p=s, count (f p) := by
          apply sum_congr rfl
          intro s _
          calc count s^2 = ∑ _p∈Z with f _p=s,count s := by simp [sq,count]
               _ = _ := sum_congr rfl fun p hp => congrArg count (mem_filter.mp hp).2.symm
         _ = ∑ p∈Z,count (f p) := sum_fiberwise_of_maps_to hmap _
         _ = _ := by
           refine sum_congr rfl fun p _ => ?_
           rw [sum_boole (R:=ℕ) (fun q => f p=f q) Z]
           simp [count,eq_comm]
  have herr : (∑ p∈Z,∑ q∈Z,if f p = f q then 1 else 0) = energy Y := by
    unfold energy
    simp_rw [show ∀ r, (#(univ.filter (matchAt Y r)) : ℕ) =
        ∑ q : Pair n, if matchAt Y r q then 1 else 0 from
      fun r => (sum_boole (R:=ℕ) _ _).symm]
    simp only [Z, sum_product, Fintype.sum_prod_type, f,matchAt]
    exact sum_congr rfl fun x _ => sum_comm
  rw [show Y.source.card*n=Z.card from by simp [Z],ht, ←herr, ←hcoll]
  exact sq_sum_le_card_mul_sum_sq

include H
theorem ordered_palette (hn:Y.source.card=n) (P : Finset ℝ)
    (hP:∀x∈Y.source,∀ i,Y.val x i∈P) : n^4 ≤ 80^3*P.card^3 := by
  rcases Nat.eq_zero_or_pos n with hn' | hn'
  · simp [hn']
  let h := Nat.nthRoot 3 n
  have hh : 0<h := (Nat.le_nthRoot_iff (by decide : 3≠0)).mpr (by simpa using (show 1 ≤ n by omega))
  have hlo : h^3≤n := Nat.pow_nthRoot_le (.inl (by decide : 3≠0))
  have hup : n < (h+1)^3 := Nat.lt_pow_nthRoot_add_one (by decide : 3≠0) n
  have hd : n/h ≤ 8*h^2 := by
    have h8 : n ≤ 8*h^2 * h := (hup.le.trans <| by
      calc (h+1)^3 ≤ (2*h)^3 := by gcongr; omega
           _ = _ := by ring)
    exact Nat.div_le_of_le_mul (by simpa [mul_comm] using h8)
  have he := energy_bound Y H h hh
  rw [hn] at he
  have hE : energy Y ≤ n^2*(80*h^2) := by
    apply he.trans
    calc 4*(n^2*(2*(n/h)+1) + n^2*h^2*2)+4*n*n ≤ 4*(n^2*(2*(8*h^2)+1) + n^2*h^2*2)+4*n*n := by gcongr
         _ = n^2*(72*h^2+8) := by ring
         _ ≤ _ := by gcongr; nlinarith [show 1 ≤ h^2 from Nat.one_le_pow _ _ hh]
  have hL := collision_lower Y P hP
  rw [hn] at hL
  have hN : n^2 ≤ P.card*(80*h^2) := Nat.le_of_mul_le_mul_left (a:=n^2) (by
    calc n^2*n^2 = (n*n)^2 := by ring
         _ ≤ _ := hL
         _ ≤ P.card*(n^2*(80*h^2)) := Nat.mul_le_mul_left _ hE
         _ = n^2*(P.card*(80*h^2)) := by ring) (by positivity)
  apply Nat.le_of_mul_le_mul_left (c:=n^2) _ (by positivity)
  calc n^2*n^4 = (n^2)^3 := by ring
       _ ≤ (P.card * (80*h^2))^3 := by gcongr
       _ = (h^3)^2*(80^3*P.card^3) := by ring
       _ ≤ _ := by gcongr

end
end Erdos1083.GridPalette
