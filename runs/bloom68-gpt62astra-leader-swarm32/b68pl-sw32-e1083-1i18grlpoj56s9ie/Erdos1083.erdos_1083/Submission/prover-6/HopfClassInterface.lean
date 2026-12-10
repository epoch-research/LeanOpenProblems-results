import Submission.DistanceEstimateImports

/-! # Hopf Class Interface and its supporting estimates -/

section File_GridZones
/-  # A graph incidence estimate with a cell decomposition of the query side -/
namespace Erdos1083.GridZones
open Finset
theorem sum_neighbors {ρ σ κ : Type*} [DecidableEq κ] [DecidableEq σ] (R : Finset ρ)
    (D : Finset σ) (N : ρ → Finset σ) (cell : σ → κ) (H W C : ℕ)
    (hD : ∀ r∈R, N r ⊆ D) (hocc : ∀r∈R, ((N r).image cell).card ≤ H)
    (hsize : ∀ p∈D,(D.filter (fun q => cell q=cell p)).card ≤ W)
    (hcode : ∀ p∈D,∀ q∈D,p≠q → cell p=cell q →
      (R.filter (fun r => p∈N r ∧ q∈N r)).card≤C) :
    ∑ r∈R,(N r).card ≤ R.card*H + D.card*W*C := by
  classical
  let T := (D ×ˢ D).filter (fun p => p.1 ≠ p.2 ∧ cell p.1=cell p.2)
  have hT (p q) : (p,q)∈T ↔ p∈D ∧ q∈D ∧ p≠q ∧ cell p=cell q := by simp [T,and_assoc]
  let hit (r : ρ) (p : σ × σ) := p.1 ∈ N r ∧ p.2 ∈ N r
  let T' (r : ρ) := T.filter (hit r)
  have rows (r) (hr:r∈R) : (N r).card ≤ H + (T' r).card := by
    let I := (T' r).image Prod.fst
    let U := N r \ I
    have sub (p) (hp:p∈I) : p∈N r := by
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp hq).2.1
    have hsmall : U.card ≤ ((N r).image cell).card := by
      apply card_le_card_of_injOn cell
      · exact fun x hx => mem_image_of_mem _ (mem_sdiff.mp hx).1
      · intro x hx y hy h
        by_contra! hn
        have ex := (Finset.mem_sdiff.mp (show x∈U from hx)).1
        have ey := (Finset.mem_sdiff.mp (show y∈U from hy)).1
        apply (mem_sdiff.mp hx).2
        have hxy := (hT x y).mpr ⟨hD r hr ex,hD r hr ey,hn,h⟩
        exact mem_image.mpr ⟨(x,y), mem_filter.mpr ⟨hxy,ex,ey⟩,rfl⟩
    calc (N r).card = U.card + I.card := (card_sdiff_add_card_eq_card sub).symm
         _ ≤ H+(T' r).card := add_le_add (hsmall.trans (hocc _ hr)) card_image_le
  have hsum : ∑ r∈R,(T' r).card ≤ T.card*C := by
    calc ∑ r∈R,(T' r).card = ∑ r∈R,∑ p∈T,if hit r p then 1 else 0 := by
          exact sum_congr rfl fun r _ => (Finset.sum_boole (R:=ℕ) (hit r) T).symm
         _ = ∑ p∈T,∑ r∈R,if hit r p then 1 else 0 := sum_comm
         _ ≤ ∑ _p∈T,C := by
           apply sum_le_sum
           rintro ⟨p,q⟩ hp
           obtain ⟨h1,h2,h3,h4⟩ := (hT p q).mp hp
           simpa [hit] using hcode p h1 q h2 h3 h4
         _ = _ := by simp
  have hcount : T.card ≤ W * D.card := by
    apply card_le_mul_card_image_of_maps_to (f:=Prod.fst) (fun ⟨p,q⟩ hp => ((hT p q).mp hp).1) W
    intro p hp
    apply le_trans _ (hsize p hp)
    apply card_le_card_of_injOn Prod.snd
    · rintro ⟨i,j⟩ hm
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hm
      obtain ⟨_, hj, _, he⟩ := (hT i j).mp h1
      exact mem_filter.mpr ⟨hj,he.symm.trans (congrArg _ h2)⟩
    · intro x hx y hy h
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) h
  calc ∑r∈R, (N r).card ≤ ∑ r∈R,(H+(T' r).card) := sum_le_sum rows
    _ ≤ R.card*H+T.card*C := by simpa [sum_add_distrib] using Nat.add_le_add_left hsum (R.card*H)
    _ ≤ _ := by simpa [mul_comm D.card W] using Nat.add_le_add_left (Nat.mul_le_mul_right C hcount) (R.card*H)
def rank {n : ℕ} (up : Bool) (i : Fin n) : ℕ := if up then i.val else n-1-i.val
lemma rank_lt {n} (b : Bool) (i : Fin n) : rank b i < n := by
  cases b <;> simp [rank]; omega
lemma rank_injective {n} (b : Bool) : Function.Injective (@rank n b) := by
  intro x y h
  apply Fin.ext
  cases b <;> simp [rank] at h <;> omega
def cell {n : ℕ} (f g : Bool) (h : ℕ) (p : Fin n × Fin n) := (rank f p.1 / h, rank g p.2 / h)
lemma fiber_size {n} (D : Finset (Fin n×Fin n)) (f g : Bool) (h : ℕ) (hh : 0<h) (p : Fin n×Fin n) :
    (D.filter (fun q => cell f g h q = cell f g h p)).card ≤ h^2 := by
  classical
  let rem (q : Fin n × Fin n) := (rank f q.1 % h,rank g q.2 % h)
  rw [sq, ← card_range h, ← card_product, card_range]
  apply card_le_card_of_injOn rem
  · intro q _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hh),mem_range.mpr (Nat.mod_lt _ hh)⟩
  · intro x hx y hy hxy
    have e := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    obtain ⟨a,b⟩ := Prod.mk.inj e
    obtain ⟨c,d⟩ := Prod.mk.inj hxy
    apply Prod.ext
    · apply rank_injective f
      exact (Nat.mod_add_div _ _).symm.trans ((congrArg₂ (·+·) c (congrArg (h*·) a)).trans (Nat.mod_add_div _ _))
    · apply rank_injective g
      exact (Nat.mod_add_div _ _).symm.trans ((congrArg₂ (·+·) d (congrArg (h*·) b)).trans (Nat.mod_add_div _ _))
lemma slots {n : ℕ} (D : Finset (Fin n × Fin n)) (f g : Bool) (h : ℕ)
    (hc : ∀ p∈D,∀q∈D,
      (rank f p.1 ≤ rank f q.1 ∧ rank g p.2 ≤ rank g q.2) ∨
      (rank f q.1 ≤ rank f p.1 ∧ rank g q.2 ≤ rank g p.2)) :
    (D.image (cell f g h)).card ≤ 2*(n/h)+1 := by
  classical
  rw [←card_range (2*(n/h)+1)]
  apply card_le_card_of_injOn (fun p : ℕ×ℕ => p.1+p.2)
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    have b1 := Nat.div_le_div_right (rank_lt f p.1).le (c:=h)
    have b2 := Nat.div_le_div_right (rank_lt g p.2).le (c:=h)
    apply mem_range.mpr
    change rank f p.1/h + rank g p.2/h < _
    omega
  · intro a ha b hb he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    change rank f p.1/h+rank g p.2/h=rank f q.1/h+rank g q.2/h at he
    rcases hc p hp q hq with ⟨e1,e2⟩ | ⟨e1,e2⟩ <;>
      have z1 := Nat.div_le_div_right e1 (c:=h) <;>
      have z2 := Nat.div_le_div_right e2 (c:=h) <;>
      apply Prod.ext <;> dsimp [cell] <;> omega
end Erdos1083.GridZones
end File_GridZones

section File_GridPalette
/-  # Finite output bound for a two-branch monotone family of real functions -/
namespace Erdos1083.GridPalette
open Finset GridZones
noncomputable section
attribute [local instance] Classical.propDecidable
variable {α : Type*} {n : ℕ}
abbrev Pair n := Fin n × Fin n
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
end File_GridPalette

section File_Plucker4
/-  # Orthogonal projections between oriented two-planes in four-space -/
namespace Erdos1083.Hopf4
open Matrix
abbrev V (n : ℕ) := Fin n → ℝ
structure Frame where
  a : V 4
  b : V 4
  aa : a ⬝ᵥ a = 1
  bb : b ⬝ᵥ b = 1
  ab : a ⬝ᵥ b = 0
@[simp] theorem Frame.ba (F : Frame) : F.b ⬝ᵥ F.a = 0 := by
  rw [dotProduct_comm, F.ab]
def wedge (a b : V 4) : V 6 :=
  ![a 0*b 1-a 1*b 0, a 0*b 2-a 2*b 0, a 0*b 3-a 3*b 0,
    a 1*b 2-a 2*b 1, a 1*b 3-a 3*b 1, a 2*b 3-a 3*b 2]
def Frame.pl (F : Frame) : V 6 := wedge F.a F.b
def plus (w : V 6) : V 3 := ![w 0+w 5,w 1-w 4,w 2+w 3]
def minus (w : V 6) : V 3 := ![w 0-w 5,w 1+w 4,w 2-w 3]
def dual (w : V 6) : V 6 := ![w 5,-w 4,w 3,w 2,-w 1,w 0]
def Frame.u (F : Frame) := plus F.pl
def Frame.v (F : Frame) := minus F.pl
def proj (F G : Frame) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![F.a ⬝ᵥ G.a, F.a ⬝ᵥ G.b; F.b ⬝ᵥ G.a, F.b ⬝ᵥ G.b]
lemma wedge_dot (a b c d : V 4) : wedge a b ⬝ᵥ wedge c d =
    (a ⬝ᵥ c)*(b ⬝ᵥ d) - (a ⬝ᵥ d)*(b ⬝ᵥ c) := by
  simp [wedge, dotProduct, Fin.sum_univ_succ]
  ring
lemma wedge_dual_self (a b : V 4) : wedge a b ⬝ᵥ dual (wedge a b) = 0 := by
  simp [wedge, dual, dotProduct, Fin.sum_univ_succ]
  ring
lemma plus_dot (x y : V 6) : plus x ⬝ᵥ plus y = x ⬝ᵥ y + x ⬝ᵥ dual y := by
  simp [dotProduct,plus,dual,Fin.sum_univ_succ]
  ring
lemma minus_dot (x y : V 6) : minus x ⬝ᵥ minus y = x ⬝ᵥ y - x ⬝ᵥ dual y := by
  simp [dotProduct,minus,dual,Fin.sum_univ_succ]
  ring
@[simp] lemma Frame.pl_dot_self (F : Frame) : F.pl ⬝ᵥ F.pl = 1 := by
  rw [Frame.pl, wedge_dot, F.aa, F.bb, F.ab, F.ba]
  norm_num
@[simp] lemma Frame.u_dot_self (F : Frame) : F.u ⬝ᵥ F.u = 1 := by
  rw [Frame.u, plus_dot, F.pl_dot_self, Frame.pl, wedge_dual_self,add_zero]
@[simp] lemma Frame.v_dot_self (F : Frame) : F.v ⬝ᵥ F.v = 1 := by
  rw [Frame.v, minus_dot, F.pl_dot_self, Frame.pl, wedge_dual_self,sub_zero]
lemma pl_dot_eq_det (F G : Frame) : F.pl ⬝ᵥ G.pl = (proj F G).det := by
  simp [proj, Frame.pl, wedge_dot]
lemma poles_sum (F G : Frame) : F.u ⬝ᵥ G.u + F.v ⬝ᵥ G.v = 2*(proj F G).det := by
  rw [Frame.u, Frame.u, plus_dot, Frame.v, Frame.v, minus_dot, ← pl_dot_eq_det]
  ring
def rows (a b c d : V 4) : Matrix (Fin 4) (Fin 4) ℝ := ![a,b,c,d]
lemma wedge_dual_dot_eq_det (a b c d : V 4) : wedge a b ⬝ᵥ dual (wedge c d) =
    (rows a b c d).det := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ,Matrix.det_fin_three,rows,wedge,dual,dotProduct]
  ring!
lemma gram_complement (F G : Frame) :
    (F.pl ⬝ᵥ dual G.pl)^2 = 1 - ((proj F G 0 0)^2 + (proj F G 0 1)^2 +
        (proj F G 1 0)^2 + (proj F G 1 1)^2) + (proj F G).det^2 := by
  let M := rows F.a F.b G.a G.b
  let a := F.a ⬝ᵥ G.a
  let b := F.a ⬝ᵥ G.b
  let c := F.b ⬝ᵥ G.a
  let d := F.b ⬝ᵥ G.b
  have gram : M * M.transpose = !![1,0,a,b;0,1,c,d;a,c,1,0;b,d,0,1] := by
    ext i j
    change M i ⬝ᵥ M j = _
    fin_cases i <;> fin_cases j <;> first | rfl | exact F.aa | exact F.bb | exact F.ab | exact F.ba | exact G.aa | exact G.bb | exact G.ab | exact G.ba | apply dotProduct_comm
  change (wedge F.a F.b ⬝ᵥ dual (wedge G.a G.b))^2 = _
  rw [wedge_dual_dot_eq_det]
  rw [Matrix.det_fin_two]
  change M.det^2 = 1-(a^2+b^2+c^2+d^2)+(a*d-b*c)^2
  rw [sq]
  calc
    M.det * M.det = (M*M.transpose).det := by rw [Matrix.det_mul, Matrix.det_transpose]
    _ = _ := by
      rw [gram, Matrix.det_succ_row_zero]
      have hv : (2 : Fin 4).succAbove (2 : Fin 3) = (3 : Fin 4) := rfl
      have hw : (3 : Fin 4).succAbove (2 : Fin 3) = (2 : Fin 4) := rfl
      simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, hv, hw]
      ring!
lemma poles_minus (F G : Frame) : (1-F.u ⬝ᵥ G.u) * (1-F.v ⬝ᵥ G.v) =
    ((proj F G 0 0) - (proj F G 1 1))^2 + ((proj F G 0 1) + (proj F G 1 0))^2 := by
  simp only [Frame.u,Frame.v,plus_dot,minus_dot,pl_dot_eq_det]
  have h := gram_complement F G
  rw [Matrix.det_fin_two] at h ⊢
  nlinarith only [h]
lemma poles_plus (F G : Frame) : (1+F.u ⬝ᵥ G.u) * (1+F.v ⬝ᵥ G.v) =
    ((proj F G 0 0) + (proj F G 1 1))^2 + ((proj F G 0 1) - (proj F G 1 0))^2 := by
  simp only [Frame.u,Frame.v,plus_dot,minus_dot,pl_dot_eq_det]
  have h := gram_complement F G
  rw [Matrix.det_fin_two] at h ⊢
  nlinarith only [h]
def Similar (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  M 0 0 ^2 + M 0 1 ^2 = M 1 0 ^2 + M 1 1 ^2 ∧ M 0 0*M 1 0 + M 0 1*M 1 1 = 0
def SamePole {n : ℕ} (x y : V n) : Prop := x = y ∨ x = -y
lemma unit_dot_one_iff {n : ℕ} {x y : V n} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    x ⬝ᵥ y = 1 ↔ x = y := by
  refine ⟨fun h ↦ sub_eq_zero.mp (dotProduct_self_eq_zero.mp ?_), ?_⟩
  · rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y x, hx, hy, h]
    norm_num
  · rintro rfl
    exact hx
lemma unit_dot_neg_one_iff {n : ℕ} {x y : V n} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    x ⬝ᵥ y = -1 ↔ x = -y := by
  have h := @unit_dot_one_iff n x (-y) hx (by simpa only [neg_dotProduct_neg] using hy)
  simpa only [dotProduct_neg,neg_eq_iff_eq_neg] using h
lemma similar_iff_zero (M : Matrix (Fin 2) (Fin 2) ℝ) : Similar M ↔
    ((M 0 0-M 1 1)^2 + (M 0 1+M 1 0)^2 = 0 ∨ (M 0 0+M 1 1)^2 + (M 0 1-M 1 0)^2 = 0) := by
  rw [← mul_eq_zero]
  have h : ((M 0 0-M 1 1)^2 + (M 0 1+M 1 0)^2) * ((M 0 0+M 1 1)^2 + (M 0 1-M 1 0)^2) =
      ((M 0 0^2+M 0 1^2)-(M 1 0^2+M 1 1^2))^2 + 4*(M 0 0*M 1 0+M 0 1*M 1 1)^2 := by ring
  rw [h]
  constructor
  · rintro ⟨hr,hs⟩
    simp only [hr, hs, sub_self,zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  · intro h
    constructor
    · nlinarith only [h, sq_nonneg (M 0 0*M 1 0+M 0 1*M 1 1),
        sq_nonneg ((M 0 0^2+M 0 1^2)-(M 1 0^2+M 1 1^2))]
    · nlinarith only [h, sq_nonneg ((M 0 0^2+M 0 1^2)-(M 1 0^2+M 1 1^2))]
theorem similar_iff_shared_pole (F G : Frame) : Similar (proj F G) ↔
    SamePole F.u G.u ∨ SamePole F.v G.v := by
  rw [similar_iff_zero, ← poles_minus, ← poles_plus, mul_eq_zero, mul_eq_zero]
  have u1 := unit_dot_one_iff F.u_dot_self G.u_dot_self
  have v1 := unit_dot_one_iff F.v_dot_self G.v_dot_self
  have u2 := unit_dot_neg_one_iff F.u_dot_self G.u_dot_self
  have v2 := unit_dot_neg_one_iff F.v_dot_self G.v_dot_self
  simp only [SamePole]
  constructor
  · rintro ((h|h)|(h|h))
    · exact Or.inl (Or.inl (u1.mp (by linarith)))
    · exact Or.inr (Or.inl (v1.mp (by linarith)))
    · exact Or.inl (Or.inr (u2.mp (by linarith)))
    · exact Or.inr (Or.inr (v2.mp (by linarith)))
  · rintro ((h|h)|(h|h))
    · exact Or.inl (Or.inl (by rw [u1.mpr h]; ring))
    · exact Or.inr (Or.inl (by rw [u2.mpr h]; ring))
    · exact Or.inl (Or.inr (by rw [v1.mpr h]; ring))
    · exact Or.inr (Or.inr (by rw [v2.mpr h]; ring))
private lemma normsq_of_direct (M : Matrix (Fin 2) (Fin 2) ℝ)
    (h : (M 0 0-M 1 1)^2 + (M 0 1+M 1 0)^2 = 0) (t : V 2) :
    (M *ᵥ t) ⬝ᵥ (M *ᵥ t) = M.det * (t ⬝ᵥ t) := by
  have h₁ : M 0 0 = M 1 1 := by nlinarith [sq_nonneg (M 0 1+M 1 0)]
  have h₂ : M 0 1 = -(M 1 0) := by nlinarith [sq_nonneg (M 0 0-M 1 1)]
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two, h₁, h₂]
  ring
theorem projected_sq_of_shared_left (F G : Frame) (h : F.u = G.u) (t : V 2) :
    (proj F G *ᵥ t) ⬝ᵥ (proj F G *ᵥ t) = ((1 + F.v ⬝ᵥ G.v)/2) * (t ⬝ᵥ t) := by
  have a := poles_minus F G
  rw [h, G.u_dot_self] at a
  have b := poles_sum F G
  rw [h,G.u_dot_self] at b
  rw [normsq_of_direct (proj F G) (by simpa only [sub_self,zero_mul] using a.symm) t]
  congr 1
  linarith
theorem projected_sq_of_shared_right (F G : Frame) (h : F.v = G.v) (t : V 2) :
    (proj F G *ᵥ t) ⬝ᵥ (proj F G *ᵥ t) = ((1 + F.u ⬝ᵥ G.u)/2) * (t ⬝ᵥ t) := by
  have a := poles_minus F G
  rw [h, G.v_dot_self] at a
  have b := poles_sum F G
  rw [h,G.v_dot_self] at b
  rw [normsq_of_direct (proj F G) (by simpa only [sub_self,mul_zero] using a.symm) t]
  congr 1
  linarith
def Frame.point (F : Frame) (t : V 2) : V 4 := t 0 • F.a + t 1 • F.b
def Frame.coords (F : Frame) (x : V 4) : V 2 := ![F.a ⬝ᵥ x,F.b ⬝ᵥ x]
theorem coords_point (F G : Frame) (t : V 2) :
    F.coords (G.point t) = proj F G *ᵥ t := by
  ext i
  fin_cases i <;> simp [Frame.coords,Frame.point,proj,Matrix.mulVec,Fin.sum_univ_succ,dotProduct] <;> ring
@[simp] theorem coords_point_self (F : Frame) (t : V 2) :
    F.coords (F.point t) = t := by
  rw [coords_point]
  have hs : proj F F = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | exact F.aa | exact F.bb | exact F.ab | exact F.ba
  rw [hs, Matrix.one_mulVec]
theorem dot_point_left (F : Frame) (t : V 2) (x : V 4) :
    (F.point t) ⬝ᵥ x = t ⬝ᵥ F.coords x := by
  rw [Frame.point,add_dotProduct,smul_dotProduct,smul_dotProduct]
  change t 0 * (F.a ⬝ᵥ x) + t 1 * (F.b ⬝ᵥ x) = t ⬝ᵥ F.coords x
  rw [Frame.coords,show t ⬝ᵥ ![F.a ⬝ᵥ x,F.b ⬝ᵥ x] = t 0*(F.a ⬝ᵥ x)+t 1*(F.b ⬝ᵥ x) by
    rw [dotProduct, Fin.sum_univ_two]; rfl]
theorem point_dot_point (F G : Frame) (t s : V 2) :
    F.point t ⬝ᵥ G.point s = t ⬝ᵥ (proj F G *ᵥ s) := by rw [dot_point_left,coords_point]
@[simp] theorem point_dot_point_self (F : Frame) (t s : V 2) :
    F.point t ⬝ᵥ F.point s = t ⬝ᵥ s := by rw [dot_point_left,coords_point_self]
def Frame.flip (F : Frame) : Frame := ⟨F.b,F.a,F.bb,F.aa,F.ba⟩
lemma wedge_swap (a b : V 4) : wedge b a = -wedge a b := by
  ext i; fin_cases i <;> simp [wedge] <;> ring
@[simp] lemma Frame.u_flip (F : Frame) : F.flip.u = -F.u := by
  ext i; fin_cases i <;> simp [Frame.flip,Frame.u,Frame.pl,wedge_swap F.a F.b,plus] <;> ring
@[simp] lemma Frame.v_flip (F : Frame) : F.flip.v = -F.v := by
  ext i; fin_cases i <;> simp [Frame.flip,Frame.v,Frame.pl,wedge_swap F.a F.b,minus] <;> ring
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
lemma inner_eq_dot {n} (x y : E n) : inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp
noncomputable def Frame.ofBasis (S : Submodule ℝ (E 4)) (B : OrthonormalBasis (Fin 2) ℝ S) : Frame where
  a := ((B 0 : S) : E 4).ofLp
  b := ((B 1 : S) : E 4).ofLp
  aa := by
    rw [← inner_eq_dot]
    exact (orthonormal_iff_ite.mp B.orthonormal) 0 0
  bb := by
    rw [← inner_eq_dot]
    exact (orthonormal_iff_ite.mp B.orthonormal) 1 1
  ab := by
    rw [← inner_eq_dot]
    exact (orthonormal_iff_ite.mp B.orthonormal) 0 1
noncomputable def Frame.ofPlane (S : Submodule ℝ (E 4)) (h : Module.finrank ℝ S = 2) : Frame :=
  Frame.ofBasis S ((stdOrthonormalBasis ℝ S).reindex (finCongr h))
theorem point_ofBasis_repr (S : Submodule ℝ (E 4)) (B : OrthonormalBasis (Fin 2) ℝ S) (x : S) :
    (Frame.ofBasis S B).point ((B.repr x).ofLp) = (x : E 4).ofLp := by
  have h := B.sum_repr x
  rw [Fin.sum_univ_two] at h
  exact congrArg (fun y : S => (y : E 4).ofLp) h
theorem exists_point_ofPlane (S : Submodule ℝ (E 4)) (h : Module.finrank ℝ S = 2)
    (x : E 4) (hx : x ∈ S) : ∃ t : V 2, (Frame.ofPlane S h).point t = x.ofLp ∧
    t ⬝ᵥ t = inner ℝ x x := by
  let B := (stdOrthonormalBasis ℝ S).reindex (finCongr h)
  let t := (B.repr ⟨x,hx⟩).ofLp
  have h' : (Frame.ofPlane S h).point t = x.ofLp := point_ofBasis_repr S B ⟨x,hx⟩
  exact ⟨t,h',by rw [inner_eq_dot, ← h', point_dot_point_self]⟩
end Erdos1083.Hopf4
end File_Plucker4

section File_EllipseCore
/-  # Elementary incidence geometry of two noncircularly projected circles -/
namespace Erdos1083.Hopf4.Ellipse
open Matrix Finset Polynomial
open scoped Matrix Polynomial
abbrev V2 := V 2
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
def half (u : V2) : Prop := 0 < u 0 ∧ u ⬝ᵥ u = 1
noncomputable def slope (u : V2) := u 1 / u 0
def area (u v : V2) := u 0*v 1-u 1*v 0
def n2 (u : V2) := u ⬝ᵥ u
lemma n2_def (u : V2) : n2 u = u 0^2 + u 1^2 := by simp [n2,dotProduct,Fin.sum_univ_two,sq]
lemma dot_def (u v : V2) : u ⬝ᵥ v = u 0*v 0+u 1*v 1 := Fin.sum_univ_two _
lemma half_unit {u : V2} (h : half u) : u 0^2+u 1^2=1 := (n2_def u).symm.trans h.2
lemma half_ne_zero {u : V2} (h : half u) : u ≠ 0 := fun h0 => ne_of_gt h.1 (congrFun h0 _)
lemma slope_mul {u : V2} (h : half u) : slope u*u 0 = u 1 := div_mul_cancel₀ _ h.1.ne'
lemma slope_eq_iff {u v : V2} (hu : half u) (hv : half v) : slope u = slope v ↔ u = v := by
  refine ⟨fun h ↦ ?_,congrArg slope⟩
  let s := slope u
  have hu' : s*u 0=u 1 := slope_mul hu
  have hv' : s*v 0=v 1 := by change slope u*v 0=v 1; rw [h]; exact slope_mul hv
  have q1 := half_unit hu
  have q2 := half_unit hv
  rw [←hu'] at q1
  rw [←hv'] at q2
  have eq : (u 0^2-v 0^2)*(1+s^2) = 0 := by linear_combination q1-q2
  have e := (mul_eq_zero.mp eq).resolve_right (by positivity)
  have h0 : u 0 = v 0 := by nlinarith [hu.1,hv.1]
  ext i
  fin_cases i
  · exact h0
  · change u 1=v 1
    rw [←hu',←hv',h0]
lemma area_ne_zero {u v : V2} (hu : half u) (hv : half v) (h : u ≠ v) : area u v ≠ 0 := by
  intro e
  apply h
  apply (slope_eq_iff hu hv).mp
  exact (div_eq_div_iff hu.1.ne' hv.1.ne').mpr (by linarith [show u 0*v 1-u 1*v 0 = 0 from e])
lemma area_pos {u v : V2} (hu : half u) (hv : half v) (h : slope u < slope v) : 0 < area u v := by
  have he := (div_lt_div_iff₀ hu.1 hv.1).mp h
  dsimp [area]
  linarith
lemma card_quad_le (S : Finset V2) (hp : ∀ x∈S,half x) (a b c : ℝ)
    (habc : ¬(a=0 ∧ b=0 ∧ c=0))
    (hq : ∀x∈S, a*(x 1)^2+b*(x 1*x 0)+c*(x 0)^2=0) : S.card ≤ 2 := by
  classical
  let p : ℝ[X] := C a * X^2 + C b * X + C c
  have hne : p ≠ 0 := by
    intro h
    have f (t : ℝ) : a*t^2+b*t+c=0 := by simpa [p] using congrArg (eval t) h
    apply habc
    have h0 := f 0; have h1 := f 1; have hn := f (-1)
    norm_num at h0 h1 hn
    exact ⟨by linarith, by linarith, h0⟩
  have hmem : (S.image slope).val ⊆ p.roots := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (show z∈S.image slope from hz)
    apply (mem_roots hne).mpr
    simp only [IsRoot,p,eval_add,eval_mul,eval_C,eval_pow,eval_X,slope]
    field_simp [(hp x hx).1.ne']
    linear_combination hq x hx
  have hi : (S : Set V2).InjOn slope := fun x hx y hy h => (slope_eq_iff (hp x hx) (hp y hy)).mp h
  calc S.card = (S.image slope).card := (card_image_of_injOn hi).symm
       _ ≤ p.natDegree := card_le_degree_of_subset_roots hmem
       _ ≤ 2 := natDegree_quadratic_le
lemma card_dot_level (S : Finset V2) (hp : ∀ x∈S,half x) (a : V2) (ha : a≠0) (t : ℝ)
    (hc : ∀ x∈S,x ⬝ᵥ a = t) : S.card ≤ 2 := by
  classical
  apply card_quad_le S hp (a 1^2-t^2) (2*a 1*a 0) (a 0^2-t^2)
  · rintro ⟨h1,h2,h0⟩
    rcases mul_eq_zero.mp h2 with h|h
    · have hy := (mul_eq_zero.mp h).resolve_left (by norm_num)
      apply ha
      ext i
      fin_cases i
      · change a 0 = 0; nlinarith
      · change a 1 = 0; nlinarith
    · apply ha
      ext i
      fin_cases i
      · change a 0 = 0; nlinarith
      · change a 1 = 0; nlinarith
  · intro x hx
    have hs := congrArg (fun v : ℝ => v^2) (hc x hx)
    rw [dot_def] at hs
    linear_combination hs - t^2 * (half_unit (hp x hx))
lemma area_mulVec (M : Mat) (x y : V2) : area (M *ᵥ x) (M *ᵥ y)=M.det * area x y := by
  simp [area, mulVec, dotProduct, Matrix.det_fin_two, Fin.sum_univ_two]
  ring
lemma similar_transpose_iff (M : Mat) : Similar M.transpose ↔ Similar M := by
  rw [similar_iff_zero, similar_iff_zero]
  simp only [Matrix.transpose_apply]
  ring_nf
lemma gram_ne_scalar (M : Mat) (hM : ¬Similar M) (k : ℝ) : M.transpose*M ≠ k • 1 := by
  intro hh
  apply hM
  apply (similar_transpose_iff _).mp
  have ha := congrFun (congrFun hh 0) 0
  have hb := congrFun (congrFun hh 1) 1
  have hc := congrFun (congrFun hh 0) 1
  simp [Matrix.mul_apply,Fin.sum_univ_two] at ha hb hc
  constructor
  · simp only [Matrix.transpose_apply]; nlinarith only [ha,hb]
  · exact hc
lemma card_n2_level (S : Finset V2) (M : Mat) (k : ℝ) (hg : M.transpose * M ≠ k • 1)
    (hp : ∀ x∈S,half x) (hm : ∀ x∈S,n2 (M *ᵥ x) = k) : S.card ≤ 2 := by
  apply card_quad_le S hp (M 0 1^2 + M 1 1^2-k)
    (2*(M 0 0*M 0 1+ M 1 0*M 1 1)) (M 0 0^2+M 1 0^2-k)
  · rintro ⟨a,b,c⟩
    apply hg
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      nlinarith only [a,b,c]
  · intro x hx
    have e := hm x hx
    simp [n2_def] at e
    linear_combination e - k*(half_unit (hp x hx))
lemma codegree (S : Finset (V2 × V2)) (a b c d : V2) (hbd : area b d ≠ 0)
    (hneq : n2 a ≠ n2 b) (hunit : ∀ p ∈ S,half p.1 ∧ half p.2)
    (hab : ∀ p∈S, a ⬝ᵥ p.1 = b ⬝ᵥ p.2) (hcd : ∀ p∈S,c ⬝ᵥ p.1 = d ⬝ᵥ p.2) : S.card ≤ 2 := by
  classical
  let P : Mat := ![a,c]
  let Q : Mat := ![b,d]
  have hQ : IsUnit Q.det := isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_fin_two])
  let T := Q⁻¹ * P
  have he : Q*T=P := by dsimp [T]; rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hQ,Matrix.one_mul]
  have hG : T.transpose*T ≠ (1 : ℝ) • 1 := by
    simp only [one_smul]
    intro h
    have h' : T*T.transpose = 1 := (mul_eq_one_comm.mp h)
    have hh : P*P.transpose = Q*Q.transpose := by
      nth_rw 1 [← he]
      nth_rw 1 [← he]
      rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc T, h', Matrix.one_mul]
    have hNorm := congrFun (congrFun hh 0) 0
    exact hneq hNorm
  have hw (p) (hp:p∈S) : T *ᵥ p.1 = p.2 := by
    apply Matrix.mulVec_injective_of_det_ne_zero (isUnit_iff_ne_zero.mp hQ)
    rw [Matrix.mulVec_mulVec,he]
    ext i; fin_cases i
    · exact hab p hp
    · exact hcd p hp
  have hI : (S : Set (V2×V2)).InjOn Prod.fst := by
    intro x hx y hy e
    exact Prod.ext e (by rw [←hw x hx, ←hw y hy,e])
  rw [← card_image_of_injOn hI]
  apply card_n2_level _ T 1 hG
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (hunit p hp).1
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    rw [hw p hp]
    exact (hunit p hp).2.2
def up (a x : V2) : Prop := area a x ≤ 0
lemma dot_change (a u v : V2) (hu : half u) (hv : half v) :
    (a ⬝ᵥ u - a ⬝ᵥ v)*(1+u ⬝ᵥ v)=area u v*(area a u + area a v) := by
  simp only [dot_def,area]
  linear_combination (a 0*v 0+a 1*v 1)*(half_unit hu) - (a 0*u 0+a 1*u 1)*(half_unit hv)
lemma one_plus_dot_pos {u v : V2} (hu : half u) (hv : half v) : 0 < 1+u ⬝ᵥ v := by
  rw [dot_def]
  have h0 : 0 < (u 0+v 0)^2 := sq_pos_of_pos (add_pos hu.1 hv.1)
  nlinarith only [half_unit hu,half_unit hv,h0,sq_nonneg (u 1+v 1)]
lemma area_pair_test (a u v : V2) (h : area u v ≠ 0) (h1 : area a u = 0) (h2 : area a v = 0) : a = 0 := by
  ext i; fin_cases i
  · change a 0=0
    apply (mul_eq_zero.mp (show area u v * a 0 = 0 from ?_)).resolve_left h
    dsimp [area] at *
    linear_combination -v 0*h1 + u 0*h2
  · change a 1=0
    apply (mul_eq_zero.mp (show area u v * a 1 = 0 from ?_)).resolve_left h
    dsimp [area] at *
    linear_combination -v 1*h1 + u 1*h2
lemma dot_lt_of_up {a u v : V2} (ha:a≠0) (hu : half u) (hv : half v) (hs : slope u < slope v)
    (h1 : up a u) (h2 : up a v) : a ⬝ᵥ u < a ⬝ᵥ v := by
  have h:=area_pos hu hv hs
  have ht : area a u + area a v < 0 := lt_of_le_of_ne (add_nonpos h1 h2) (fun e => ha <|
    area_pair_test _ _ _ h.ne' (by linarith [show area a u≤0 from h1,show area a v≤0 from h2])
      (by linarith [show area a u≤0 from h1,show area a v≤0 from h2]))
  have hneg := mul_neg_of_pos_of_neg h ht
  rw [← dot_change _ _ _ hu hv] at hneg
  by_contra! hbad
  exact hneg.not_ge (mul_nonneg (sub_nonneg.mpr hbad) (one_plus_dot_pos hu hv).le)
lemma dot_gt_of_not_up {a u v : V2} (hu : half u) (hv : half v) (hs : slope u < slope v)
    (h1 : ¬up a u) (h2 : ¬up a v) : a ⬝ᵥ v < a ⬝ᵥ u := by
  have h:=area_pos hu hv hs
  have ht : 0 < area a u + area a v := add_pos (lt_of_not_ge h1) (lt_of_not_ge h2)
  have hpos := mul_pos h ht
  rw [← dot_change _ _ _ hu hv] at hpos
  by_contra! hbad
  exact hpos.not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbad) (one_plus_dot_pos hu hv).le)
end Erdos1083.Hopf4.Ellipse
end File_EllipseCore

section File_EllipseGrid
/-  # Equal-dot energy of two finite samples on a pair of circles -/
namespace Erdos1083.Hopf4.Ellipse
open Matrix Finset
open scoped Matrix
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n : ℕ}
structure Ordered (n : ℕ) where
  pt : Fin n → V2
  unit : ∀i,half (pt i)
  sorted : StrictMono (fun i => slope (pt i))
lemma Ordered.inj (Y : Ordered n) : Function.Injective Y.pt :=
  fun _ _ h => Y.sorted.injective (congrArg slope h)
def flag (a x : V2) : Bool := decide (up a x)
lemma dot_lt_rank (Y : Ordered n) {a : V2} (ha : a ≠ 0) {b : Bool} {i j : Fin n}
    (hi : flag a (Y.pt i)=b) (hj : flag a (Y.pt j)=b)
    (h : Erdos1083.GridZones.rank b i < Erdos1083.GridZones.rank b j) : a ⬝ᵥ Y.pt i < a ⬝ᵥ Y.pt j := by
  cases b
  · simp only [Erdos1083.GridZones.rank, Bool.false_eq_true, if_false] at h
    simp [flag] at hi hj
    exact dot_gt_of_not_up (Y.unit j) (Y.unit i) (Y.sorted (show j < i by omega)) hj hi
  · simp [Erdos1083.GridZones.rank] at h
    simp [flag] at hi hj
    exact dot_lt_of_up ha (Y.unit i) (Y.unit j) (Y.sorted h) hi hj
def kernel (M : Mat) (x y : V2) := x ⬝ᵥ M *ᵥ y
lemma covector (M : Mat) (x y : V2) : kernel M x y=(M.transpose *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_comm (M.transpose *ᵥ x), Matrix.dotProduct_transpose_mulVec]; rfl
lemma covector_ne {M : Mat} (h : M.det ≠ 0) {u : V2} (hu : half u) : M.transpose*ᵥu≠0 :=
  fun he => half_ne_zero hu (Matrix.eq_zero_of_mulVec_eq_zero (by simpa using h : M.transpose.det≠0) he)
abbrev Pair n := Fin n×Fin n
def matchAt (Y : Ordered n) (M : Mat) (r : V2×V2) (q : Pair n) := kernel M r.1 (Y.pt q.1) = kernel M r.2 (Y.pt q.2)
def good (Y : Ordered n) (M : Mat) : Finset (Pair n) := univ.filter <|
  fun q => n2 (M *ᵥ Y.pt q.1) ≠ n2 (M *ᵥ Y.pt q.2)
def signs (Y : Ordered n) (M : Mat) (r : V2×V2) (q : Pair n) :=
  (flag (M.transpose *ᵥ r.1) (Y.pt q.1),flag (M.transpose *ᵥ r.2) (Y.pt q.2))
def nb (Y : Ordered n) (M : Mat) (f g : Bool) (r : V2×V2) : Finset (Pair n) :=
  (good Y M).filter fun q => matchAt Y M r q ∧ signs Y M r q = (f,g)
lemma mem_nb {Y : Ordered n} {M : Mat} {f g : Bool} {r : V2×V2} {q : Pair n} :
    q∈nb Y M f g r ↔ q∈good Y M ∧ matchAt Y M r q ∧ signs Y M r q = (f,g) := mem_filter
lemma order_equiv (Y : Ordered n) (M : Mat) (hM:M.det≠0) (f g : Bool) {r : V2×V2}
    (hr : half r.1 ∧ half r.2) {p q : Pair n} (hp:p∈nb Y M f g r) (hq:q∈nb Y M f g r) :
    Erdos1083.GridZones.rank f p.1 < Erdos1083.GridZones.rank f q.1 ↔ Erdos1083.GridZones.rank g p.2 < Erdos1083.GridZones.rank g q.2 := by
  obtain ⟨_, h1, hp'⟩ := mem_nb.mp hp
  obtain ⟨_, h2, hq'⟩ := mem_nb.mp hq
  obtain ⟨pa,pb⟩ := Prod.mk.inj hp'
  obtain ⟨qa,qb⟩ := Prod.mk.inj hq'
  simp only [matchAt,covector] at h1 h2
  have L := covector_ne hM hr.1; have L' := covector_ne hM hr.2
  constructor
  · intro he
    have ha := dot_lt_rank Y L pa qa he
    rw [h1,h2] at ha
    by_contra! hh
    rcases hh.eq_or_lt with e|e
    · exact ha.ne (by rw [Erdos1083.GridZones.rank_injective g e])
    · exact (dot_lt_rank Y L' qb pb e).not_gt ha
  · intro he
    have ha := dot_lt_rank Y L' pb qb he
    rw [←h1,←h2] at ha
    by_contra! hh
    rcases hh.eq_or_lt with e|e
    · exact ha.ne (by rw [Erdos1083.GridZones.rank_injective f e])
    · exact (dot_lt_rank Y L qa pa e).not_gt ha
lemma nb_slots (Y : Ordered n) (M : Mat) (hM:M.det≠0) (f g : Bool) {r : V2×V2}
    (hr : half r.1 ∧ half r.2) (h : ℕ) :
    ((nb Y M f g r).image (Erdos1083.GridZones.cell f g h)).card ≤ 2*(n/h)+1 := by
  apply Erdos1083.GridZones.slots
  intro p hp q hq
  have h1 := order_equiv Y M hM f g hr hp hq
  have h2 := order_equiv Y M hM f g hr hq hp
  omega
theorem good_band (X : Finset V2) (hX : ∀x∈X,half x) (Y : Ordered n) (M : Mat) (hM:M.det≠0)
    (f g : Bool) (h : ℕ) (hh:0<h) :
    ∑ r∈ X ×ˢ X, (nb Y M f g r).card ≤ X.card^2*(2*(n/h)+1) + (good Y M).card*h^2*2 := by
  let R := X ×ˢ X
  have halfR {r : V2×V2} (hr : r∈R) : half r.1 ∧ half r.2 := by
    exact ⟨hX _ (mem_product.mp hr).1,hX _ (mem_product.mp hr).2⟩
  have pairCap (p) (hp:p∈good Y M) (q) (_hq:q∈good Y M) (hne:p≠q) :
      (R.filter fun r => p∈nb Y M f g r ∧ q∈nb Y M f g r).card ≤ 2 := by
    let S := R.filter fun r => p∈nb Y M f g r ∧ q∈nb Y M f g r
    by_cases hS : S.Nonempty
    · obtain ⟨r,hr⟩ := hS
      obtain ⟨hrR, hpr,hqr⟩ := mem_filter.mp hr
      have od := order_equiv Y M hM f g (halfR hrR) hpr hqr
      have od' := order_equiv Y M hM f g (halfR hrR) hqr hpr
      have h2 : p.2≠q.2 := by
        intro e
        rw [e] at od od'
        apply hne
        exact Prod.ext (Erdos1083.GridZones.rank_injective f (by omega)) e
      apply codegree S (M*ᵥY.pt p.1) (M*ᵥY.pt p.2) (M*ᵥY.pt q.1) (M*ᵥY.pt q.2)
      · rw [area_mulVec]; exact mul_ne_zero hM (area_ne_zero (Y.unit _) (Y.unit _) (Y.inj.ne h2))
      · exact (mem_filter.mp hp).2
      · intro s hs; exact halfR (mem_filter.mp hs).1
      · intro s hs
        rw [dotProduct_comm (M*ᵥY.pt p.1),dotProduct_comm (M*ᵥY.pt p.2)]
        exact (mem_nb.mp (mem_filter.mp hs).2.1).2.1
      · intro s hs
        rw [dotProduct_comm (M*ᵥY.pt q.1),dotProduct_comm (M*ᵥY.pt q.2)]
        exact (mem_nb.mp (mem_filter.mp hs).2.2).2.1
    · change S.card ≤ 2
      simp [not_nonempty_iff_eq_empty.mp hS]
  convert Erdos1083.GridZones.sum_neighbors R (good Y M) (nb Y M f g) (Erdos1083.GridZones.cell f g h) (2*(n/h)+1) (h^2) 2
    (fun r _ => filter_subset _ _) (fun r hr => nb_slots Y M hM f g (halfR hr) h)
    (fun p _ => Erdos1083.GridZones.fiber_size _ _ _ h hh p) (fun p hp q hq hn _ => pairCap p hp q hq hn) using 1
  simp [R, sq]
lemma swap_count {α β : Type*} (S : Finset α) (T : Finset β) (p : α → β → Prop) [DecidableRel p] :
    ∑ x∈S, (T.filter (p x)).card = ∑ y∈T, (S.filter fun x => p x y).card := by
  calc ∑ x∈S,(T.filter (p x)).card = ∑ x∈S,∑ y∈T,if p x y then 1 else 0 :=
        sum_congr rfl fun x _ => (sum_boole (R:=ℕ) (p x) T).symm
       _ = ∑ y∈T,∑ x∈S,if p x y then 1 else 0 := sum_comm
       _ = _ := sum_congr rfl fun y _ => sum_boole (R:=ℕ) (fun x => p x y) S
def bad (Y : Ordered n) (M : Mat) : Finset (Pair n) := univ.filter <|
  fun q => n2 (M *ᵥ Y.pt q.1) = n2 (M *ᵥ Y.pt q.2)
lemma bad_card (Y : Ordered n) (M : Mat) (hns:¬Similar M) : (bad Y M).card ≤ 2*n := by
  have h : (bad Y M).card ≤ 2*(univ : Finset (Fin n)).card := by
    apply card_le_mul_card_image_of_maps_to (f:=Prod.fst) (fun _ _ => mem_univ _) 2
    intro i _
    let F := (bad Y M).filter fun q => q.1 = i
    let val : Pair n → V2 := fun p => Y.pt p.2
    have inj : (F : Set (Pair n)).InjOn val := fun _ hp _ hq he =>
      Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) (Y.inj he)
    rw [← card_image_of_injOn inj]
    apply card_n2_level _ M (n2 (M *ᵥ Y.pt i)) (gram_ne_scalar M hns _)
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact Y.unit p.2
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      obtain ⟨h1,h2⟩ := mem_filter.mp hp
      have hh := (mem_filter.mp h1).2.symm
      exact h2 ▸ hh
  simpa using h
lemma all_row_count (X : Finset V2) (hX:∀ x∈X,half x) (Y : Ordered n) (M : Mat) (hM:M.det≠0)
    (q : Pair n) : ((X ×ˢ X).filter fun r => matchAt Y M r q).card ≤ 2*X.card := by
  let S := (X ×ˢ X).filter fun r => matchAt Y M r q
  apply card_le_mul_card_image_of_maps_to (f:=Prod.fst) (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1) 2
  intro x _
  let T := S.filter fun r => r.1=x
  have inj : (T:Set (V2×V2)).InjOn Prod.snd := fun _ hp _ hq he =>
    Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
  rw [←card_image_of_injOn inj]
  apply card_dot_level _ _ (M *ᵥ Y.pt q.2)
    (fun e => half_ne_zero (Y.unit q.2) (Matrix.eq_zero_of_mulVec_eq_zero hM e)) (kernel M x (Y.pt q.1))
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    rw [←h2]; exact (mem_filter.mp h1).2.symm
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact hX _ (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
def energy (X : Finset V2) (Y : Ordered n) (M : Mat) :=
  ∑ r∈X ×ˢ X, (univ.filter (matchAt Y M r)).card
theorem energy_bound (X : Finset V2) (hX:∀x∈X,half x) (Y : Ordered n) (M : Mat)
    (hM:M.det≠0) (hns:¬Similar M) (h : ℕ) (hh:0<h) :
    energy X Y M ≤ 4*(X.card^2*(2*(n/h)+1)+n^2*h^2*2) + 4*n*X.card := by
  let R := X ×ˢ X
  let G (r : V2×V2) := (good Y M).filter (matchAt Y M r)
  let B (r : V2×V2) := (bad Y M).filter (matchAt Y M r)
  have split : energy X Y M = (∑ r∈R, (G r).card) + ∑r∈R, (B r).card := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro r _
    let a := fun p : Pair n => n2 (M *ᵥ Y.pt p.1) ≠ n2 (M *ᵥ Y.pt p.2)
    have e := (card_filter_add_card_filter_not (s:=univ.filter (matchAt Y M r)) a).symm
    simpa only [G,B,good,bad,a,filter_filter,not_not,and_comm] using e
  have bsum : ∑ r∈R,(B r).card ≤ 4*n*X.card := by
    unfold B
    rw [swap_count R (bad Y M) (matchAt Y M)]
    calc ∑ q∈bad Y M, _ ≤ ∑ _q∈bad Y M, (2*X.card) := sum_le_sum (fun q _ => all_row_count X hX Y M hM q)
         _ = (bad Y M).card*(2*X.card) := by simp
         _ ≤ (2*n)*(2*X.card) := Nat.mul_le_mul_right _ (bad_card _ _ hns)
         _ = _ := by ring
  have band_le (b : Bool×Bool) : ∑ r∈R,(nb Y M b.1 b.2 r).card ≤ X.card^2*(2*(n/h)+1)+n^2*h^2*2 := by
    apply (good_band X hX Y M hM _ _ _ hh).trans
    have hle : (good Y M).card ≤ n^2 := by simpa only [good,sq,card_univ,Fintype.card_prod,Fintype.card_fin] using (card_filter_le univ (fun q : Pair n =>
      n2 (M *ᵥ Y.pt q.1) ≠ n2 (M *ᵥ Y.pt q.2)))
    gcongr
  have gsum : ∑ r∈R,(G r).card ≤ 4*(X.card^2*(2*(n/h)+1)+n^2*h^2*2) := by
    have eg (r) : (G r).card = ∑ b : Bool×Bool,(nb Y M b.1 b.2 r).card := by
      have hmap : (G r : Set (Pair n)).MapsTo (signs Y M r) (univ : Finset (Bool×Bool)) := by simp [Set.MapsTo]
      simpa only [nb,G,filter_filter,and_assoc,Prod.mk.eta] using card_eq_sum_card_fiberwise hmap
    simp_rw [eg]
    rw [sum_comm]
    exact (sum_le_sum fun b _ => band_le b).trans_eq (by simp)
  rw [split]; exact Nat.add_le_add gsum bsum
lemma collision_lower (X : Finset V2) (Y : Ordered n) (M : Mat) (P : Finset ℝ)
    (hP: ∀ x∈X,∀ i,kernel M x (Y.pt i) ∈ P) : (X.card*n)^2 ≤ P.card*energy X Y M := by
  let Z := X ×ˢ (univ : Finset (Fin n))
  let f (p : V2×Fin n) := kernel M p.1 (Y.pt p.2)
  let count (s : ℝ) := (Z.filter fun p => f p = s).card
  have hmap : (Z : Set (V2×Fin n)).MapsTo f P := fun p hp => hP p.1 (mem_product.mp hp).1 p.2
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
  have herr : (∑ p∈Z,∑ q∈Z,if f p = f q then 1 else 0) = energy X Y M := by
    unfold energy
    simp_rw [show ∀ r, (#(univ.filter (matchAt Y M r)) : ℕ) =
        ∑ q : Pair n, if matchAt Y M r q then 1 else 0 from
      fun r => (sum_boole (R:=ℕ) _ _).symm]
    simp only [Z, sum_product, Fintype.sum_prod_type, f,matchAt]
    exact sum_congr rfl fun x _ => sum_comm
  rw [show X.card*n=Z.card from by simp [Z],ht, ←herr, ←hcoll]
  exact sq_sum_le_card_mul_sum_sq
theorem ordered_palette (X : Finset V2) (hX:∀x∈X,half x) (Y : Ordered n)
    (hn:X.card=n) (M : Mat) (hM:M.det≠0) (hns:¬Similar M) (P : Finset ℝ)
    (hP:∀x∈X,∀ i,kernel M x (Y.pt i)∈P) : n^4 ≤ 80^3*P.card^3 := by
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
  have he := energy_bound X hX Y M hM hns h hh
  rw [hn] at he
  have hE : energy X Y M ≤ n^2*(80*h^2) := by
    apply he.trans
    calc 4*(n^2*(2*(n/h)+1) + n^2*h^2*2)+4*n*n ≤ 4*(n^2*(2*(8*h^2)+1) + n^2*h^2*2)+4*n*n := by gcongr
         _ = n^2*(72*h^2+8) := by ring
         _ ≤ _ := by gcongr; nlinarith [show 1 ≤ h^2 from Nat.one_le_pow _ _ hh]
  have hL := collision_lower X Y M P hP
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
lemma sorted_sample (S : Finset V2) (hS:∀ u∈S,half u) : ∃ Y:Ordered S.card, ∀i,Y.pt i∈S := by
  let T := S.image slope
  have he : T.card=S.card := card_image_of_injOn (fun x hx y hy => (slope_eq_iff (hS _ hx) (hS _ hy)).mp)
  let order := T.orderIsoOfFin he
  have pre (i : Fin S.card) : ∃ x∈S, slope x = (order i : ℝ) := mem_image.mp (order i).property
  choose pts hin hsl using pre
  refine ⟨⟨pts,fun i => hS _ (hin i),?_⟩,hin⟩
  intro i j hij
  change slope (pts i)<slope (pts j)
  rw [hsl,hsl]; exact order.strictMono hij
def foldSign (x : V2) : V2 := if 0<x 0 then x else -x
def front (S : Finset V2) := (S.filter (fun u => u 0 ≠ 0)).image foldSign
lemma fold_cases (x : V2) : foldSign x = x ∨ foldSign x = -x := by
  by_cases h:0<x 0 <;> simp [foldSign,h]
lemma front_half {S : Finset V2} (hS:∀x∈S,n2 x=1) : ∀ x∈front S, half x := by
  intro u hu
  obtain ⟨x,h,rfl⟩ := mem_image.mp hu
  obtain ⟨hx,hx'⟩ := mem_filter.mp h
  have h₁ : x ⬝ᵥ x = 1 := hS x hx
  by_cases e:0<x 0
  · simpa [foldSign,e] using (show half x from ⟨e,h₁⟩)
  · have hh : 0 < -x 0 := by linarith [lt_of_le_of_ne (le_of_not_gt e) hx']
    simpa [foldSign,e] using (show half (-x) from ⟨hh,by rw [neg_dotProduct_neg,h₁]⟩)
lemma front_size {S : Finset V2} (hS:∀x∈S,n2 x=1) : S.card ≤ 2*(front S).card+2 := by
  let R := S.filter fun x => x 0 ≠ 0
  have h0 : (S.filter fun x => x 0=0).card ≤ 2 := by
    have inc : (S.filter fun x => x 0=0) ⊆ {![0,(1:ℝ)],![0,(-1:ℝ)]} := by
      intro x hx
      obtain ⟨hx,hx0⟩ := mem_filter.mp hx
      have hsq := hS x hx
      rw [n2_def,hx0] at hsq
      have hs : x 1=1 ∨ x 1 = -1 := by
        have : (x 1-1)*(x 1+1)=0 := by nlinarith only [hsq]
        rcases mul_eq_zero.mp this with ht|ht
        exacts [Or.inl (by linarith), Or.inr (by linarith)]
      rcases hs with ht|ht <;>
        simp only [mem_insert,mem_singleton] <;> first
        | left; ext i; fin_cases i <;> first | exact hx0 | exact ht
        | right; ext i; fin_cases i <;> first | exact hx0 | exact ht
    exact (card_le_card inc).trans (Finset.card_le_two ..)
  have hr : R.card≤2*(front S).card := by
    apply card_le_mul_card_image R 2
    intro y _
    have inc : (R.filter fun x => foldSign x = y) ⊆ {y,-y} := by
      intro x hx
      obtain ⟨_,hx'⟩ := mem_filter.mp hx
      rcases fold_cases x with h|h
      · exact mem_insert.mpr (Or.inl (h.symm.trans hx'))
      · exact mem_insert_of_mem (mem_singleton.mpr (by rw [←hx',h,neg_neg]))
    exact (card_le_card inc).trans (Finset.card_le_two ..)
  have hs := card_filter_add_card_filter_not (s:=S) (fun x : V2 => x 0 ≠ 0)
  simp only [not_not] at hs
  change R.card+_=_ at hs
  omega
theorem two_circle_palette (S T : Finset V2) (m:ℕ) (hs:m≤S.card) (ht:m≤T.card)
    (hS:∀ x∈S,n2 x=1) (hT:∀ x∈T,n2 x=1) (M : Mat) (hM : M.det≠0) (hns:¬Similar M)
    (P:Finset ℝ) (hP:∀ x∈S,∀ y∈T,kernel M x y∈P) : m^4 ≤ 1048576000*(P.card+1)^3 := by
  let m' := min (front S).card (front T).card
  obtain ⟨X,hXS,hXc⟩:=exists_subset_card_eq (min_le_left (front S).card (front T).card)
  obtain ⟨Y,hYT,hYc⟩:=exists_subset_card_eq (min_le_right (front S).card (front T).card)
  have hXC : X.card=m' := hXc
  have hYC : Y.card=m' := hYc
  obtain ⟨Y',hp⟩ := sorted_sample Y (fun _ hy => front_half hT _ (hYT hy))
  let P' := P ∪ P.image Neg.neg
  have hP' (x) (hx:x∈X) (i) : kernel M x (Y'.pt i)∈P' := by
    obtain ⟨a,ha,e⟩ := mem_image.mp (hXS hx)
    obtain ⟨b,hb,h⟩ := mem_image.mp (hYT (hp i))
    have h₀ := hP a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
    have h₁ : kernel M a b∈P' := mem_union_left _ h₀
    have h₂ : -(kernel M a b)∈P' := mem_union_right _ (mem_image_of_mem _ h₀)
    rw [←e,←h]
    rcases fold_cases a with h|h <;> rw [h] <;> rcases fold_cases b with hi|hi <;> rw [hi] <;>
      simp only [kernel, Matrix.mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg] at h₁ h₂ ⊢ <;> assumption
  have hev := ordered_palette X (fun _ hx => front_half hS _ (hXS hx)) Y' (hXC.trans hYC.symm) M hM hns P' hP'
  rw [hYC] at hev
  have hfr : m ≤ 2*m'+2 := by
    dsimp [m']; have a:=front_size hS; have b:=front_size hT; omega
  have hPP : P'.card≤2*P.card := by
    apply (card_union_le _ _).trans; have hle : (P.image Neg.neg).card≤P.card := card_image_le; omega
  by_cases hlarge : 4 ≤ m
  · have hm4 : m≤4*m' := by omega
    calc m^4 ≤ (4*m')^4 := by gcongr
         _ = 4^4*m'^4 := by ring
         _ ≤ 4^4*(80^3*P'.card^3) := by gcongr
         _ ≤ 4^4*(80^3*(2*P.card)^3) := by gcongr
         _ = 1048576000*P.card^3 := by ring
         _ ≤ _ := by gcongr; omega
  · have hm3:m≤3 := by omega
    calc m^4 ≤ 3^4 := by gcongr
         _ ≤ _ := by have : (P.card+1)^3≥1 := Nat.one_le_pow _ _ (by omega); omega
end
end Erdos1083.Hopf4.Ellipse
end File_EllipseGrid

section File_HopfFiberMass
/-  # Pinning a Hopf family of rich circles -/
namespace Erdos1083.HopfFiberMass
abbrev Plane := Fin 2 → ℝ
abbrev dot (a z : Plane) : ℝ := a 0 * z 0 + a 1 * z 1
abbrev det (a z : Plane) : ℝ := a 0 * z 1 - a 1 * z 0
theorem unit_slice (A : Finset Plane) (hunit : ∀ a ∈ A, dot a a = 1)
    (v : Plane) (hv : v ≠ 0) (t : ℝ) : (A.filter fun a ↦ dot a v = t).card ≤ 2 := by
  classical
  let F := A.filter fun a ↦ dot a v = t
  obtain hEmp | ⟨p, hp⟩ := F.eq_empty_or_nonempty
  · change F.card ≤ _; simp [hEmp]
  have hv2 : v 0 * v 0 + v 1 * v 1 ≠ 0 := by
    intro h; apply hv; ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 1), sq_nonneg (v 0)]
  have hval {a} (ha : a ∈ F) : dot a v = t ∧ dot a a = 1 :=
    ⟨(Finset.mem_filter.mp ha).2, hunit _ (Finset.mem_filter.mp ha).1⟩
  have hs {a} (ha : a ∈ F) : det a v ^ 2 = dot v v - t^2 := by
    obtain ⟨e1,e2⟩ := hval ha
    rw [← e1, ← one_mul (dot v v), ← e2]; dsimp [dot, det]; ring
  calc
    F.card ≤ ({det p v, -det p v} : Finset ℝ).card := by
      apply Finset.card_le_card_of_injOn (fun a ↦ det a v)
      · intro a ha
        simpa using (sq_eq_sq_iff_eq_or_eq_neg.mp ((hs ha).trans (hs hp).symm))
      · intro a ha b hb e
        have he : dot a v = dot b v := (hval ha).1.trans (hval hb).1.symm
        change det a v = det b v at e
        ext i
        fin_cases i
        · change a 0 = b 0
          apply mul_right_cancel₀ hv2
          linear_combination (v 0 * he + v 1 * e)
        · change a 1 = b 1
          apply mul_right_cancel₀ hv2
          linear_combination (v 1 * he - v 0 * e)
    _ ≤ 2 := Finset.card_le_two
theorem card_le_twice_palette (A : Finset Plane) (S : Finset ℝ)
    (hunit : ∀ a ∈ A, dot a a = 1) (v : Plane) (hv : v ≠ 0)
    (hS : ∀ a ∈ A, dot a v ∈ S) : A.card ≤ 2*S.card :=
  Finset.card_le_mul_card_image_of_maps_to hS _ fun t _ ↦ unit_slice A hunit v hv t
def PartitionBound : Prop :=
  ∀ (P : Finset Plane) (T : Finset (ℝ × ℝ)) (j : ℕ),
    (∑ l ∈ T, (P.filter fun p ↦ p 1 = l.1 * p 0 + l.2).card) ≤
    P.card + (24 * 2^j + 1)*T.card + P.card*(P.card/(2^j)^2)
private theorem pin_count {m s q U I : ℕ} (hm : 128 ≤ m) (hms : m ≤ 2*s)
    (hq : q ≤ m*s) (hlow : m * U ≤ 2*I+2*U)
    (hhigh : ∀ j : ℕ, I ≤ q + (24 * 2^j + 1) * U + q * (q / (2^j)^2)) :
    m * U ≤ 300000*s^2 := by
  let j := Nat.log 2 (m/128)
  let B := 2^j
  have hB0 : 0 < B := by positivity
  have hBl : 128 * B ≤ m := by
    rw [mul_comm]; apply (Nat.le_div_iff_mul_le (by decide : 0 < 128)).1
    exact Nat.pow_log_le_self 2 (by omega)
  have hBu : m ≤ 256 * B := by
    have e := Nat.lt_pow_succ_log_self (b := 2) (by decide) (m/128)
    rw [pow_succ] at e; change m/128 < B * 2 at e; omega
  let h := q*(q/B^2)
  have hAbs : m * U ≤ 4*(q+h) := by
    have hp := hhigh j
    change I ≤ q + (24*B+1)*U+h at hp
    have hcoef : 4*(24*B+2) ≤ m := by omega
    nlinarith [Nat.mul_le_mul_right U hcoef]
  have hsmallq : q ≤ 2*s^2 := by nlinarith [Nat.mul_le_mul_right s hms]
  have hh : h ≤ 65536*s^2 := by
    apply Nat.le_of_mul_le_mul_left (c := B^2) _ (by positivity)
    calc B^2 * h = q * ((q/B^2) * B^2) := by dsimp [h]; ring
         _ ≤ q*q := by gcongr; exact Nat.div_mul_le_self _ _
         _ ≤ (256*B*s)*(256*B*s) := by gcongr <;> exact hq.trans (Nat.mul_le_mul_right s hBu)
         _ = B^2 * (65536*s^2) := by ring
  nlinarith
theorem planar_dot_bound (hPP : PartitionBound) (A Z : Finset Plane) (S : Finset ℝ)
    (hm : 128 ≤ A.card) (hunit : ∀ a ∈ A, dot a a = 1) (hms : A.card ≤ 2*S.card)
    (hdot : ∀ a ∈ A, ∀ z ∈ Z, dot a z ∈ S) : A.card * Z.card ≤ 300000 * S.card^2 := by
  classical
  let D := A.filter fun a ↦ a 1 ≠ 0
  let Q (a : Plane) (k : ℝ) : Plane := ![a 0/a 1,k/a 1]
  let X := (D ×ˢ S).image fun x ↦ Q x.1 x.2
  let ln (z : Plane) : ℝ × ℝ := (z 0,z 1)
  let T := Z.image ln
  have hT : T.card = Z.card := by
    apply Finset.card_image_of_injOn
    intro a _ b _ e; ext i; fin_cases i
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  let I := ∑ l ∈ T, (X.filter fun p ↦ p 1 = l.1*p 0 + l.2).card
  apply pin_count (q := X.card) (I := I) hm hms
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]; exact Nat.mul_le_mul_right S.card (Finset.card_filter_le A _)
  · have hvert : (A.filter fun a ↦ a 1 = 0).card ≤ 2 := by
      have h := unit_slice A hunit ![0,1] (by intro e; have := congrFun e 1; norm_num at this) 0
      simpa [dot] using h
    have hD : A.card ≤ D.card + 2 := by
      have e := A.card_filter_add_card_filter_not (fun a ↦ a 1 = 0)
      change (A.filter fun a ↦ a 1 = 0).card + D.card = A.card at e; omega
    have hline (l) (hl : l ∈ T) : D.card ≤ 2*(X.filter fun p ↦ p 1 = l.1*p 0 + l.2).card := by
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hl
      let pt (a : Plane) := Q a (dot a z)
      apply Finset.card_le_mul_card_image_of_maps_to (f := pt)
      · intro a ha
        obtain ⟨haA,ha1⟩ := Finset.mem_filter.mp ha
        apply Finset.mem_filter.mpr
        constructor
        · exact Finset.mem_image.mpr ⟨(a,dot a z),Finset.mem_product.mpr ⟨ha,hdot a haA z hz⟩,rfl⟩
        · change dot a z / a 1 = z 0 * (a 0/a 1) + z 1
          dsimp only [dot]; field_simp
      · intro p _
        refine (Finset.card_le_card (t := A.filter fun a ↦ dot a ![1,-p 0] = 0) ?_).trans
          (unit_slice A hunit _ (by intro e; have := congrFun e 0; norm_num at this) _)
        intro a ha
        obtain ⟨ha,e⟩ := Finset.mem_filter.mp ha
        obtain ⟨haA,ha1⟩ := Finset.mem_filter.mp ha
        have e0 := congrFun e 0
        change a 0 / a 1 = p 0 at e0
        rw [div_eq_iff ha1] at e0
        apply Finset.mem_filter.mpr ⟨haA,?_⟩
        simp [dot, e0]; ring
    have eqsum := Finset.sum_le_sum hline
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at eqsum
    change T.card * D.card ≤ 2*I at eqsum
    rw [hT, mul_comm Z.card] at eqsum
    nlinarith [Nat.mul_le_mul_right Z.card hD]
  · intro j; simpa [hT] using hPP X T j
theorem projection_card {ι : Type*} (W : Finset ι) (F : ι → Finset Plane)
    (z : ι → Plane → Plane) (d : ι → ℝ) (m : ℕ) (hm : ∀ j ∈ W, m ≤ (F j).card)
    (hunit : ∀ j ∈ W, ∀ x ∈ F j, 2 * dot (z j x) (z j x) = 1 + d j)
    (hinj : ∀ j ∈ W, d j ≠ -1 → Set.InjOn (z j) ↑(F j)) :
    m * (W.image d).card ≤ (W.biUnion fun j ↦ (F j).image (z j)).card + m := by
  classical
  let R := W.image d
  let Z := W.biUnion fun j ↦ (F j).image (z j)
  let test := fun v : Plane ↦ 2*dot v v - 1
  have per (c) (hc : c ∈ R.erase (-1)) : m ≤ (Z.filter fun v ↦ test v = c).card := by
    obtain ⟨hc, hcR⟩ := Finset.mem_erase.mp hc
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hcR
    refine (hm j hj).trans ?_
    apply Finset.card_le_card_of_injOn (z j) _ (hinj j hj hc)
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image_of_mem _ hx⟩, ?_⟩
    dsimp [test]; linarith [hunit j hj x hx]
  have hs := Finset.sum_le_sum per
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_card_fiberwise_eq_card_filter] at hs
  have hs' := hs.trans (Finset.card_filter_le Z _)
  have hR : R.card ≤ (R.erase (-1)).card + 1 := by
    by_cases e : (-1:ℝ) ∈ R
    · rw [Finset.card_erase_add_one e]
    · simp [Finset.erase_eq_of_notMem e]
  change m * R.card ≤ Z.card + m
  nlinarith [Nat.mul_le_mul_left m hR]
abbrev massConstant : ℕ := 1061208 * 300004^2
theorem fixed_family_bound {ι : Type*} (hPP : PartitionBound) (W : Finset ι)
    (F : ι → Finset Plane) (d : ι → ι → ℝ) (proj : ι → ι → Plane → Plane) (S : Finset ℝ)
    {m : ℕ} (h128 : 128 ≤ m) (hm : ∀ j ∈ W, m ≤ (F j).card)
    (hunit : ∀ j ∈ W, ∀ x ∈ F j, dot x x = 1) (hrefl : ∀ i ∈ W, d i i = 1)
    (hnorm : ∀ i ∈ W, ∀ j ∈ W, ∀ x ∈ F j, 2 * dot (proj i j x) (proj i j x) = 1 + d i j)
    (hinj : ∀ i ∈ W, ∀ j ∈ W, d i j ≠ -1 → Set.InjOn (proj i j) ↑(F j))
    (hdot : ∀ i ∈ W, ∀ j ∈ W, ∀ a ∈ F i, ∀ x ∈ F j, dot a (proj i j x) ∈ S)
    (hpin : W.Nonempty → ∃ i ∈ W, W.card^2 ≤ 1061208 * (W.image (d i)).card^3) :
    W.card * m^3 ≤ massConstant * S.card^3 := by
  classical
  rcases W.eq_empty_or_nonempty with e | e
  · simp [e]
  obtain ⟨i, hi, hpin⟩ := hpin e
  let Z := W.biUnion fun j ↦ (F j).image (proj i j)
  let R := W.image (d i)
  have hR : m * R.card ≤ Z.card + m := projection_card W F (proj i) (d i) m hm
    (hnorm i hi) (hinj i hi)
  have ⟨x,hx⟩ : (F i).Nonempty := Finset.card_pos.mp (by have := hm i hi; omega)
  let v := proj i i x
  have hv : v ≠ 0 := by
    intro e
    have h := hnorm i hi i hi x hx
    change 2*dot v v = _ at h
    norm_num [hrefl i hi,e,dot] at h
  have hsmall := card_le_twice_palette (F i) S (hunit i hi) v hv
    (fun a ha ↦ hdot i hi i hi a ha x hx)
  have hZ := planar_dot_bound hPP (F i) Z S (h128.trans (hm i hi)) (hunit i hi) hsmall (by
    intro a ha z hz
    obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
    exact hdot i hi j hj a ha p hp)
  have hS : m ≤ 2*S.card := (hm i hi).trans hsmall
  have hRR : m^2 * R.card ≤ 300004 * S.card^2 := by
    calc m^2 * R.card = m * (m*R.card) := by ring
         _ ≤ m * (Z.card+m) := by gcongr
         _ = m*Z.card + m^2 := by ring
         _ ≤ 300000*S.card^2 + (2*S.card)^2 := by
           exact add_le_add ((Nat.mul_le_mul_right _ (hm i hi)).trans hZ) (Nat.pow_le_pow_left hS _)
         _ = _ := by ring
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
  calc (W.card*m^3)^2 = m^6 * W.card^2 := by ring
       _ ≤ m^6 * (1061208*R.card^3) := by gcongr
       _ = 1061208 * (m^2*R.card)^3 := by ring
       _ ≤ 1061208 * (300004*S.card^2)^3 := by gcongr
       _ ≤ (massConstant*S.card^3)^2 := by unfold massConstant; ring_nf; gcongr; decide
theorem heavy_mass_of_cubic_tail {ι : Type*} (W : Finset ι) (w : ι → ℕ) {M C : ℕ}
    (hM : 0 < M) (hcount : ∀ t ≥ M, (W.filter fun i ↦ t ≤ w i).card * t^3 ≤ C) :
    M^2 * (∑ i ∈ W with M ≤ w i, w i) ≤ 4*C := by
  classical
  let G (m : ℕ) := W.filter fun i ↦ m ≤ w i
  have aux (k m) (hk : ∀ i ∈ W, w i < m * 2^k) (hm : M ≤ m) :
      m^2 * (∑ i ∈ G m, w i) ≤ 4*C := by
    induction k generalizing m with
    | zero =>
      have e : G m = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr; intro i hi
        obtain ⟨hW,hp⟩ := Finset.mem_filter.mp hi
        have := hk _ hW; omega
      simp [e]
    | succ k ih =>
      have sub : G (2*m) ⊆ G m := by
        intro i hi
        obtain ⟨hW, hw⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨hW, by omega⟩
      have hk' : ∀ i ∈ W, w i < (2*m)*2^k := by
        intro i hi
        calc w i < m * 2^(k+1) := hk i hi
             _ = (2*m)*2^k := by rw [pow_succ]; ring
      have hlarge := ih (2*m) hk' (by omega)
      have hlo := hcount m hm
      change (G m).card * m^3 ≤ C at hlo
      have hlight : (∑ i ∈ G m \ G (2*m), w i) ≤ (G m).card * (2*m) := by
        calc (∑ i ∈ G m \ G (2*m), w i) ≤ ∑ _ ∈ G m \ G (2*m), 2*m := by
               apply Finset.sum_le_sum; intro i hi
               obtain ⟨hi,hno⟩ := Finset.mem_sdiff.mp hi
               have hW := (Finset.mem_filter.mp hi).1
               by_contra! e; exact hno (Finset.mem_filter.mpr ⟨hW,e.le⟩)
             _ ≤ (G m).card * (2*m) := by
               simp only [Finset.sum_const, nsmul_eq_mul]
               exact Nat.mul_le_mul_right _ (Finset.card_mono (Finset.sdiff_subset))
      have hdecomp := Finset.sum_sdiff sub (f := w)
      rw [← hdecomp]
      nlinarith [Nat.mul_le_mul_left (m^2) hlight]
  apply aux (W.sum w + 1) M _ le_rfl
  intro i hi
  have hw := Finset.single_le_sum (f := w) (fun _ _ ↦ Nat.zero_le _) hi
  have hp := Nat.lt_two_pow_self (n := W.sum w+1)
  have hh := Nat.mul_le_mul_right (2^(W.sum w+1)) (by omega : 1 ≤ M)
  exact (hw.trans_lt ((Nat.lt_succ_self _).trans hp)).trans_le (by simpa only [one_mul] using hh)
end Erdos1083.HopfFiberMass
end File_HopfFiberMass

section File_HopfFiberAmbient
/-  # Removing all rich circles in one coherent Hopf fibration -/
namespace Erdos1083.HopfFiberMass
open Matrix Hopf4
def PinnedSphereBound : Prop := ∀ (W : Finset (V 3)), W.Nonempty →
  (∀ x ∈ W, x ⬝ᵥ x = 1) → ∃ v ∈ W, W.card^2 ≤ 1061208*(W.image (fun x ↦ v ⬝ᵥ x)).card^3
def commonPole (left : Bool) (F : Frame) := if left then F.u else F.v
def basePole (left : Bool) (F : Frame) := if left then F.v else F.u
lemma base_unit (l) (F : Frame) : basePole l F ⬝ᵥ basePole l F = 1 := by
  cases l <;> simp [basePole]
lemma proj_norm {F G : Frame} {l : Bool} (hC : commonPole l F = commonPole l G) (t : V 2) :
    (proj F G *ᵥ t) ⬝ᵥ (proj F G *ᵥ t) = ((1 + basePole l F ⬝ᵥ basePole l G)/2) * (t ⬝ᵥ t) := by
  cases l
  · exact projected_sq_of_shared_right F G hC t
  · exact projected_sq_of_shared_left F G hC t
lemma proj_inj {F G : Frame} {l : Bool} (hC : commonPole l F = commonPole l G)
    (h : basePole l F ⬝ᵥ basePole l G ≠ -1) : Function.Injective (proj F G).mulVec := by
  intro a b e
  have := proj_norm hC (a-b)
  rw [mulVec_sub,e,sub_self,zero_dotProduct] at this
  have hc : ((1+basePole l F ⬝ᵥ basePole l G)/2) ≠ 0 := by intro hn; apply h; linarith
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp ((mul_eq_zero.mp this.symm).resolve_left hc))
lemma point_in_plane_of_poles {F G : Frame} {l : Bool}
    (hC : commonPole l F = commonPole l G) (hB : basePole l F = basePole l G) (t : V 2) :
    F.point (F.coords (G.point t)) = G.point t := by
  have h := proj_norm hC t
  rw [hB,base_unit, show ((1 + 1 : ℝ)/2) = 1 by norm_num, one_mul, ← coords_point] at h
  apply sub_eq_zero.mp; apply dotProduct_self_eq_zero.mp
  simp only [dotProduct_sub,sub_dotProduct,point_dot_point_self]
  rw [dotProduct_comm (G.point t),dot_point_left,h]
  ring
noncomputable def bag (P : Finset (V 4)) (F : Frame) : Finset (V 4) := by
  classical exact P.filter fun x ↦ ∃ t, F.point t = x
noncomputable def params (P : Finset (V 4)) (F : Frame) := (bag P F).image F.coords
lemma mem_params_iff (P : Finset (V 4)) (F : Frame) (a : V 2) :
    a ∈ params P F ↔ F.point a ∈ P := by
  classical
  constructor
  · rintro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hxP, t, rfl⟩ := Finset.mem_filter.mp hx
    rwa [coords_point_self]
  · intro hx
    exact Finset.mem_image.mpr ⟨F.point a, Finset.mem_filter.mpr ⟨hx,a,rfl⟩,coords_point_self _ _⟩
@[simp] lemma card_params (P : Finset (V 4)) (F : Frame) : (params P F).card = (bag P F).card := by
  classical
  apply Finset.card_image_of_injOn
  intro x hx y hy e
  obtain ⟨_,a,rfl⟩ := Finset.mem_filter.mp hx
  obtain ⟨_,b,rfl⟩ := Finset.mem_filter.mp hy
  rw [coords_point_self,coords_point_self] at e; rw [e]
lemma bag_eq_of_poles (P : Finset (V 4)) {F G : Frame} {l : Bool}
    (hC : commonPole l F = commonPole l G) (hB : basePole l F = basePole l G) :
    bag P F = bag P G := by
  ext x
  simp only [bag, Finset.mem_filter]
  apply and_congr_right; intro _
  constructor
  · rintro ⟨t,rfl⟩; exact ⟨_,point_in_plane_of_poles hC.symm hB.symm t⟩
  · rintro ⟨t,rfl⟩; exact ⟨_,point_in_plane_of_poles hC hB t⟩
theorem framed_rich (hPP : PartitionBound) (hPin : PinnedSphereBound) (P : Finset (V 4))
    (hP : ∀ x ∈ P, x ⬝ᵥ x = 1) (S : Finset ℝ) (hS : ∀ x ∈ P, ∀ y ∈ P, x ⬝ᵥ y ∈ S)
    (l : Bool) (W : Finset Frame) (hC : ∀ i ∈ W, ∀ j ∈ W, commonPole l i = commonPole l j)
    (hI : Set.InjOn (basePole l) ↑W) {m : ℕ} (hm : 128 ≤ m) (hW : ∀ j ∈ W, m ≤ (bag P j).card) :
    W.card * m^3 ≤ massConstant * S.card^3 := by
  classical
  let d : Frame → Frame → ℝ := fun i j ↦ basePole l i ⬝ᵥ basePole l j
  apply fixed_family_bound hPP W (params P) d (fun i j ↦ (proj i j).mulVec) S hm
  · simpa only [card_params] using hW
  · intro j _ x hx
    have := hP (j.point x) ((mem_params_iff P j x).mp hx)
    rw [point_dot_point_self] at this
    simpa only [dot, dotProduct, Fin.sum_univ_two] using this
  · intro j _; exact base_unit l j
  · intro i hi j hj x hx
    have hx' : x ⬝ᵥ x = 1 := by
      simpa only [point_dot_point_self] using hP (j.point x) ((mem_params_iff P j x).mp hx)
    have := proj_norm (hC i hi j hj) x
    rw [hx',mul_one] at this
    change 2*dot _ _ = 1 + basePole l i ⬝ᵥ basePole l j
    have e : (proj i j *ᵥ x) ⬝ᵥ (proj i j *ᵥ x) = dot (proj i j *ᵥ x) (proj i j *ᵥ x) := by
      simp only [dotProduct, dot, Fin.sum_univ_two]
    linarith
  · intro i hi j hj hd; exact (proj_inj (hC i hi j hj) hd).injOn
  · intro i hi j hj a ha b hb
    have h := hS _ ((mem_params_iff _ _ _).mp ha) _ ((mem_params_iff _ _ _).mp hb)
    rw [point_dot_point] at h
    simpa only [dot, dotProduct, Fin.sum_univ_two] using h
  · intro hw
    obtain ⟨v,hv,hb⟩ := hPin (W.image (basePole l)) (hw.image _) (by
      intro v hv; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv; exact base_unit _ _)
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    refine ⟨j,hj,?_⟩
    simpa only [Finset.card_image_of_injOn hI,Finset.image_image,Function.comp_def] using hb
noncomputable def footprint (P : Finset (V 4)) (W : Finset Frame) : Finset (V 4) :=
  W.biUnion (bag P)
theorem coherent_mass (hPP : PartitionBound) (hPin : PinnedSphereBound) (P : Finset (V 4))
    (hP : ∀ x ∈ P, x ⬝ᵥ x = 1) (S : Finset ℝ) (hS : ∀ x ∈ P, ∀ y ∈ P, x ⬝ᵥ y ∈ S)
    (l : Bool) (W : Finset Frame) (hC : ∀ i ∈ W, ∀ j ∈ W, commonPole l i = commonPole l j)
    {m : ℕ} (hm : 128 ≤ m) (hW : ∀ j ∈ W, m ≤ (bag P j).card) :
    m^2 * (footprint P W).card ≤ 4*(massConstant * S.card^3) := by
  classical
  obtain ⟨T,hT,hI,himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := basePole l)
    (↑W : Set Frame) (W.image (basePole l)) (by rw [Finset.coe_image]; exact Set.surjOn_image _ _)
  have hsub : footprint P W ⊆ T.biUnion (bag P) := by
    intro x hx
    obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp hx
    have hmj : basePole l j ∈ T.image (basePole l) := by
      rw [himg]; exact Finset.mem_image_of_mem _ hj
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hmj
    exact Finset.mem_biUnion.mpr ⟨i,hi,by rwa [bag_eq_of_poles _ (hC i (hT hi) j hj) he]⟩
  let w := fun F ↦ (bag P F).card
  have hsz := heavy_mass_of_cubic_tail T w (C := massConstant*S.card^3) (M := m) (by omega) (by
    intro t htm
    let U := T.filter fun F ↦ t ≤ w F
    have hUT : U ⊆ T := Finset.filter_subset _ _
    exact framed_rich hPP hPin P hP S hS l U (fun i hi j hj ↦ hC _ (hT (hUT hi)) _ (hT (hUT hj)))
      (hI.mono hUT) (hm.trans htm) (fun i hi ↦ (Finset.mem_filter.mp hi).2))
  have e : T.filter (fun i ↦ m ≤ w i) = T := Finset.filter_true_of_mem fun i hi ↦ hW i (hT hi)
  rw [e] at hsz
  exact (Nat.mul_le_mul_left (m^2) ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans hsz
lemma bag_flip (P : Finset (V 4)) (F : Frame) : bag P F.flip = bag P F := by
  ext x
  simp only [bag, Finset.mem_filter]
  apply and_congr_right; intro _
  constructor <;> rintro ⟨t,rfl⟩ <;> refine ⟨![t 1,t 0],?_⟩ <;>
    simp [Frame.flip,Frame.point,add_comm]
@[simp] lemma commonPole_flip (l : Bool) (F : Frame) :
    commonPole l F.flip = -commonPole l F := by cases l <;> simp [commonPole]
theorem one_family_mass (hPP : PartitionBound) (hPin : PinnedSphereBound) (P : Finset (V 4))
    (hP : ∀ x ∈ P, x ⬝ᵥ x = 1) (S : Finset ℝ) (hS : ∀ x ∈ P, ∀ y ∈ P, x ⬝ᵥ y ∈ S)
    (l : Bool) (W : Finset Frame) (center : V 3) (hC : ∀ i ∈ W, SamePole (commonPole l i) center)
    {m : ℕ} (hm : 128 ≤ m) (hW : ∀ j ∈ W, m ≤ (bag P j).card) :
    m^2 * (footprint P W).card ≤ 4*(massConstant*S.card^3) := by
  classical
  let orient := fun F : Frame ↦ if commonPole l F = center then F else F.flip
  let U := W.image orient
  have same (F) (hF : F ∈ U) : commonPole l F = center := by
    obtain ⟨G,hG,rfl⟩ := Finset.mem_image.mp hF
    dsimp [orient]; split_ifs with e
    · exact e
    · rw [commonPole_flip,(hC G hG).resolve_left e,neg_neg]
  have bag_orient (G : Frame) : bag P (orient G) = bag P G := by
    dsimp [orient]; split_ifs <;> simp [bag_flip]
  have hsz := coherent_mass hPP hPin P hP S hS l U
    (fun i hi j hj ↦ (same i hi).trans (same j hj).symm) hm (by
      intro k hk
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
      rw [bag_orient]; exact hW _ hj)
  have hsub : footprint P W ⊆ footprint P U := by
    intro y hy
    obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hy
    exact Finset.mem_biUnion.mpr ⟨orient i,Finset.mem_image_of_mem _ hi,bag_orient i ▸ hx⟩
  exact (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)).trans hsz
end Erdos1083.HopfFiberMass
end File_HopfFiberAmbient

section File_HopfCover
/-  # Covering orthogonality-exceptional pairs by coordinate fibers -/
namespace Erdos1083.HopfCover
open Finset Module
variable {α β γ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem exists_matching (s : Finset α) (left : α → β) (right : α → γ) (w : α → E)
    (unit : ∀ i ∈ s, ‖w i‖ = 1)
    (orth : ∀ i ∈ s, ∀ j ∈ s, left i ≠ left j → right i ≠ right j →
      inner ℝ (w i) (w j) = 0) :
    ∃ t ⊆ s, t.card ≤ finrank ℝ E ∧ Set.InjOn left (t : Set α) ∧
      Set.InjOn right (t : Set α) ∧ ∀ i ∈ s, ∃ j ∈ t, left i = left j ∨ right i = right j := by
  classical
  let B := s.powerset.filter (fun t : Finset α ↦ Set.InjOn left (t : Set α) ∧
    Set.InjOn right (t : Set α))
  have hmem (t : Finset α) : t ∈ B ↔ t ⊆ s ∧ Set.InjOn left (t : Set α) ∧
      Set.InjOn right (t : Set α) := by simp [B]
  have hne : B.Nonempty := ⟨∅, by simp [B]⟩
  obtain ⟨t, htb, hmax⟩ := B.exists_max_image Finset.card hne
  obtain ⟨hts, hl, hr⟩ := (hmem t).mp htb
  have horth : Orthonormal ℝ (fun j : t ↦ w j) := by
    refine ⟨fun i ↦ unit _ (hts i.2), ?_⟩
    intro i j hij
    apply orth _ (hts i.2) _ (hts j.2)
    · exact fun h ↦ hij (Subtype.ext (hl i.2 j.2 h))
    · exact fun h ↦ hij (Subtype.ext (hr i.2 j.2 h))
  refine ⟨t, hts, by simpa using horth.linearIndependent.fintype_card_le_finrank, hl, hr, ?_⟩
  intro i his
  by_contra! h
  have hnot : i ∉ t := by intro ht; exact (h i ht).1 rfl
  have hnot' : i ∉ (t : Set α) := hnot
  have hb' : insert i t ∈ B := by
    refine (hmem _).mpr ⟨Finset.insert_subset his hts, ?_⟩
    rw [Finset.coe_insert, Set.injOn_insert hnot', Set.injOn_insert hnot']
    exact ⟨⟨hl, fun ⟨j,hj,heq⟩ ↦ (h _ hj).1 heq.symm⟩,
           ⟨hr, fun ⟨j,hj,heq⟩ ↦ (h _ hj).2 heq.symm⟩⟩
  have hgt := hmax _ hb'
  simp [Finset.card_insert_of_notMem hnot] at hgt
end Erdos1083.HopfCover
end File_HopfCover

section File_HopfFiberPrune
/-  # Removing all projective-line-concentrated points on a unit three-sphere -/
namespace Erdos1083.HopfFiberMass
open Matrix Hopf4
private noncomputable def signPair (v : V 3) : Finset (V 3) := {v, -v}
private lemma signPair_eq (v w : V 3) : signPair v = signPair w ↔ SamePole v w := by
  classical
  constructor
  · intro e
    have hv : v ∈ signPair w := e ▸ (by simp [signPair] : v ∈ signPair v)
    simpa [SamePole,signPair] using hv
  · intro e; rcases e with rfl | rfl
    · rfl
    · ext i; simp [signPair,or_comm]
theorem mass_of_exceptional (hPP : PartitionBound) (hPin : PinnedSphereBound) (P : Finset (V 4))
    (hP : ∀ x ∈ P, x ⬝ᵥ x = 1) (S : Finset ℝ) (hS : ∀ x ∈ P, ∀ y ∈ P, x ⬝ᵥ y ∈ S)
    (W : Finset Frame) (hclass : ∀ i ∈ W, ∀ j ∈ W, Similar (proj i j) ∨ (proj i j).det = 0)
    {m : ℕ} (hm : 128 ≤ m) (hW : ∀ j ∈ W, m ≤ (bag P j).card) :
    m^2 * (footprint P W).card ≤ 48*(massConstant*S.card^3) := by
  classical
  let vec := fun F : Frame ↦ WithLp.toLp 2 F.pl
  have hi (F G : Frame) : inner ℝ (vec F) (vec G) = F.pl ⬝ᵥ G.pl := inner_eq_dot _ _
  obtain ⟨T,_,h6,_,_,hcover⟩ := HopfCover.exists_matching W (fun F ↦ signPair F.u)
    (fun F ↦ signPair F.v) vec (fun i _ ↦ by
      have h := hi i i; rw [real_inner_self_eq_norm_sq,i.pl_dot_self] at h
      nlinarith [norm_nonneg (vec i)]) (by
    intro i hiw j hjw hL hR
    rw [hi,pl_dot_eq_det]
    rcases hclass i hiw j hjw with h | h
    · rcases (similar_iff_shared_pole _ _).mp h with hu | hv
      · exact False.elim (hL ((signPair_eq _ _).mpr hu))
      · exact False.elim (hR ((signPair_eq _ _).mpr hv))
    · exact h)
  have h6' : T.card ≤ 6 := by simpa using h6
  let layer := fun (l : Bool) (j : Frame) ↦ W.filter fun i ↦ SamePole (commonPole l i) (commonPole l j)
  let piece := fun j ↦ footprint P (layer true j) ∪ footprint P (layer false j)
  have hsub : footprint P W ⊆ T.biUnion piece := by
    intro x hx
    obtain ⟨i,hiW,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j,hj,he | he⟩ := hcover i hiW
    · refine Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_union_left _ ?_⟩
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨hiW,(signPair_eq _ _).mp he⟩,hx⟩
    · refine Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_union_right _ ?_⟩
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨hiW,(signPair_eq _ _).mp he⟩,hx⟩
  have hmLayer l j : m^2*(footprint P (layer l j)).card ≤ 4*(massConstant*S.card^3) := by
    refine one_family_mass hPP hPin P hP S hS l _ (commonPole l j) ?_ hm ?_
    · intro i hiW; exact (Finset.mem_filter.mp hiW).2
    · intro i hiW; exact hW i (Finset.mem_filter.mp hiW).1
  calc
    m^2 * (footprint P W).card ≤ m^2 * (∑ j ∈ T, (piece j).card) :=
      Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    _ = ∑ j ∈ T, m^2 * (piece j).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _ ∈ T, 8*(massConstant*S.card^3) := by
      apply Finset.sum_le_sum
      intro j _
      have e := Nat.mul_le_mul_left (m^2) (Finset.card_union_le (footprint P (layer true j))
        (footprint P (layer false j)))
      rw [mul_add] at e
      exact e.trans (by linarith [hmLayer true j,hmLayer false j])
    _ ≤ 48*(massConstant*S.card^3) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      nlinarith [Nat.mul_le_mul_right (8*(massConstant*S.card^3)) h6']
theorem prune (hPP : PartitionBound) (hPin : PinnedSphereBound) (P : Finset (V 4))
    (hP : ∀ x ∈ P, x ⬝ᵥ x = 1) (S : Finset ℝ) (hS : ∀ x ∈ P, ∀ y ∈ P, x ⬝ᵥ y ∈ S)
    {m : ℕ} (hm : 128 ≤ m)
    (hclass : ∀ F G : Frame, m ≤ (bag P F).card → m ≤ (bag P G).card →
      Similar (proj F G) ∨ (proj F G).det = 0) :
    ∃ T ⊆ P, m^2 * (P.card - T.card) ≤ 48*(massConstant*S.card^3) ∧
      ∀ F : Frame, (bag T F).card < m := by
  classical
  let bad := P.filter fun x ↦ ∃ F : Frame, m ≤ (bag P F).card ∧ x ∈ bag P F
  have he (x : bad) : ∃ F : Frame, m ≤ (bag P F).card ∧ x.val ∈ bag P F :=
    (Finset.mem_filter.mp x.property).2
  choose chooseFrame hr hf using he
  let W := bad.attach.image chooseFrame
  have hW (j) (hj : j ∈ W) : m ≤ (bag P j).card := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hj; exact hr x
  have hs := mass_of_exceptional hPP hPin P hP S hS W (fun i hi j hj ↦ hclass i j (hW _ hi) (hW _ hj)) hm hW
  have hsub : bad ⊆ footprint P W := by
    intro x hx
    let i : bad := ⟨x,hx⟩
    exact Finset.mem_biUnion.mpr ⟨chooseFrame i,Finset.mem_image_of_mem _ (Finset.mem_attach _ i),hf i⟩
  refine ⟨P \ bad,Finset.sdiff_subset,?_,?_⟩
  · have hc := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ P : bad ⊆ P)
    change (P\bad).card + bad.card = P.card at hc
    rw [show P.card - (P\bad).card = bad.card by omega]
    exact (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)).trans hs
  · intro F; by_contra! hn
    have grow : bag (P\bad) F ⊆ bag P F := by
      intro x hx
      obtain ⟨hc, h⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hc).1,h⟩
    obtain ⟨x,hx⟩ := Finset.card_pos.mp ((show 0 < m by omega).trans_le hn)
    obtain ⟨hc,_⟩ := Finset.mem_filter.mp hx
    have hxP := (Finset.mem_sdiff.mp hc).1
    exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr
      ⟨hxP,F,hn.trans (Finset.card_mono grow),grow hx⟩)
end Erdos1083.HopfFiberMass
end File_HopfFiberPrune

section File_HopfClassInterface
/-  # The two-circle palette bound supplies the rich-frame hypothesis of Hopf pruning. -/
namespace Erdos1083.HopfFiberMass
open Matrix Hopf4
theorem rich_frame_class (P : Finset (V 4)) (hP : ∀ x ∈ P, x ⬝ᵥ x = 1)
    (S : Finset ℝ) (hS : ∀ x ∈ P, ∀ y ∈ P, x ⬝ᵥ y ∈ S)
    {m : ℕ} (hgap : 1048576000 * (S.card + 1)^3 < m^4) :
    ∀ F G : Frame, m ≤ (bag P F).card → m ≤ (bag P G).card →
      Similar (proj F G) ∨ (proj F G).det = 0 := by
  intro F G hF hG
  by_cases hs : Similar (proj F G)
  · exact Or.inl hs
  right
  by_contra hd
  have unit (H : Frame) (a : V 2) (ha : a ∈ params P H) : Ellipse.n2 a = 1 := by
    simpa only [Ellipse.n2, point_dot_point_self] using hP _ ((mem_params_iff P H a).mp ha)
  apply hgap.not_ge
  refine Ellipse.two_circle_palette (params P F) (params P G) m
    (by rwa [card_params]) (by rwa [card_params]) (unit F) (unit G) (proj F G) hd hs S ?_
  intro a ha b hb
  rw [Ellipse.kernel, ← point_dot_point]
  exact hS _ ((mem_params_iff P F a).mp ha) _ ((mem_params_iff P G b).mp hb)
theorem prune_of_palette (hPP : PartitionBound) (hPin : PinnedSphereBound)
    (P : Finset (V 4)) (hP : ∀ x ∈ P, x ⬝ᵥ x = 1)
    (S : Finset ℝ) (hS : ∀ x ∈ P, ∀ y ∈ P, x ⬝ᵥ y ∈ S)
    {m : ℕ} (hgap : 1048576000 * (S.card + 1)^3 < m^4) :
    ∃ T ⊆ P, m^2 * (P.card - T.card) ≤ 48 * (massConstant * S.card^3) ∧
      ∀ F : Frame, (bag T F).card < m := by
  have hm : 128 ≤ m := by
    by_contra! h
    have hpow := Nat.pow_le_pow_left h.le 4
    have hpos : 0 < (S.card + 1)^3 := by positivity
    omega
  exact prune hPP hPin P hP S hS hm (rich_frame_class P hP S hS hgap)
end Erdos1083.HopfFiberMass
end File_HopfClassInterface

