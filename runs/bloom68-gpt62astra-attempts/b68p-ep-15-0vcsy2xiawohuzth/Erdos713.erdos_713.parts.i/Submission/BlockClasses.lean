import Submission.SeqAPI

/-! Bounded neighborhoods, including both bounded partitions and bounded-radius balls.
A three-color cut (unused, spread center, block center) makes all selected neighborhoods
pairwise disjoint. Only a bounded number of color coordinates are prescribed per flag. -/
namespace E713.Block
open Finset SimpleGraph Function Capture
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

structure Classes (V : Type*) [Fintype V] (B : ℕ) where
  box : V → Finset V
  self : ∀ x, x ∈ box x
  size : ∀ x, (box x).card ≤ B
  back : ∀ x, (univ.filter fun y => x ∈ box y).card ≤ B

def ballClasses (P : SimpleGraph V) (K R : ℕ) (dg : ∀ x, P.degree x ≤ K) :
    Classes V ((K+1)^R) := by
  have bounds (k : ℕ) : (∀ x, x ∈ ball P k x) ∧ (∀ x, (ball P k x).card ≤ (K+1)^k) ∧
      ∀ x, (univ.filter fun y => x ∈ ball P k y).card ≤ (K+1)^k := by
    induction k with
    | zero =>
      refine ⟨by simp [ball],by simp [ball],fun x => ?_⟩
      simpa only [card_singleton,pow_zero] using card_le_card (t := {x}) (show (univ.filter fun y => x ∈ ball P 0 y) ⊆ {x} from fun y hy => mem_singleton.mpr (mem_singleton.mp (mem_filter.mp hy).2).symm)
    | succ k h =>
      refine ⟨fun x => mem_union_left _ (h.1 x),fun x => ?_,fun x => ?_⟩
      · have a := card_biUnion_le_card_mul (ball P k x) (N P) K (fun y _ => dg y)
        exact (card_union_le ..).trans ((Nat.add_le_add (h.2.1 x)
          (a.trans (Nat.mul_le_mul_right _ (h.2.1 x)))).trans_eq (by rw [pow_succ]; ring))
      · let pre (v : V) := univ.filter (fun y => v ∈ ball P k y)
        have sub : (univ.filter fun y => x ∈ ball P (k+1) y) ⊆ pre x ∪ (N P x).biUnion pre := by
          intro y hy; rcases mem_union.mp (mem_filter.mp hy).2 with h|h
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
          · obtain ⟨v,hv,ha⟩ := mem_biUnion.mp h
            exact mem_union_right _ (mem_biUnion.mpr ⟨v,memN.mpr (memN.mp ha).symm,mem_filter.mpr ⟨mem_univ _,hv⟩⟩)
        have a := card_biUnion_le_card_mul (N P x) pre ((K+1)^k) (fun v _ => h.2.2 v)
        exact (card_le_card sub).trans ((card_union_le ..).trans ((Nat.add_le_add (h.2.2 x)
          (a.trans (Nat.mul_le_mul_right _ (dg x)))).trans_eq (by rw [pow_succ]; ring)))
  exact ⟨_,(bounds _).1,(bounds _).2.1,(bounds _).2.2⟩

variable {B : ℕ} (C : Classes V B)

def Classes.conflict (x : V) := (C.box x).biUnion (fun t => univ.filter fun y => t ∈ C.box y)
lemma mem_conflict {x y : V} : y ∈ C.conflict x ↔ ∃ t ∈ C.box x, t ∈ C.box y := by simp [Classes.conflict]
lemma conflict_self (x : V) : x ∈ C.conflict x := (mem_conflict C).mpr ⟨x,C.self x,C.self x⟩
lemma conflict_symm {x y : V} (h : x ∈ C.conflict y) : y ∈ C.conflict x := by
  obtain ⟨t,h₁,h₂⟩ := (mem_conflict C).mp h; exact (mem_conflict C).mpr ⟨t,h₂,h₁⟩
lemma conflict_size (x : V) : (C.conflict x).card ≤ B^2 :=
  (card_biUnion_le_card_mul _ _ _ (fun t _ => C.back t)).trans (by simpa [sq] using Nat.mul_le_mul_right B (C.size x))

private abbrev Dye := Fin 3
private def isolated (c : V → Dye) (x : V) := ∀ z ∈ C.conflict x, z ≠ x → c z = 0
private def fits (c : V → Dye) (e : V × V) := c e.1 = 1 ∧ c e.2 = 2 ∧ isolated C c e.1 ∧ isolated C c e.2

private lemma cut (s : Finset (V × V)) (far : ∀ e ∈ s, e.2 ∉ C.conflict e.1) :
    ∃ c : V → Dye, s.card ≤ 3^(2*B^2) * (s.filter (fits C c)).card := by
  let m := 3^(2*B^2)
  have per (e : V × V) (he : e ∈ s) : Fintype.card (V → Dye) ≤ m*(univ.filter (fun c => fits C c e)).card := by
    obtain ⟨x,y⟩ := e
    let U := C.conflict x ∪ C.conflict y
    have ub : U.card ≤ 2*B^2 := (card_union_le ..).trans (by have := conflict_size C x; have := conflict_size C y; omega)
    let a (z : V) : Dye := if z = x then 1 else if z = y then 2 else 0
    let f (z : V) : Finset Dye := if z ∈ U then {a z} else univ
    have hxy : x ≠ y := fun h => far _ he (h ▸ conflict_self C y)
    have sub : Fintype.piFinset f ⊆ univ.filter (fun c => fits C c (x,y)) := by
      intro c hc
      have fix (z) (hz : z ∈ U) : c z = a z := by simpa [f,hz] using Fintype.mem_piFinset.mp hc z
      refine mem_filter.mpr ⟨mem_univ _,?_,?_,?_,?_⟩
      · simpa [a] using fix _ (mem_union_left _ (conflict_self C x))
      · simpa [a,hxy.symm] using fix _ (mem_union_right _ (conflict_self C y))
      · intro z hz hn
        have ny : z ≠ y := fun h => far _ he (h ▸ hz)
        simp [fix _ (mem_union_left _ hz),a,hn,ny]
      · intro z hz hn
        have nx : z ≠ x := fun h => far _ he (conflict_symm C (h ▸ hz))
        simp [fix _ (mem_union_right _ hz),a,nx,hn]
    have eq : (Fintype.piFinset f).card = 3^Uᶜ.card := by
      rw [Fintype.card_piFinset]; simp only [f,apply_ite Finset.card,card_singleton,card_univ,Fintype.card_fin]
      rw [Finset.prod_ite]; simp [compl_eq_univ_sdiff,Finset.sdiff_eq_filter]
    calc Fintype.card (V → Dye) = 3^U.card * 3^Uᶜ.card := by rw [←pow_add,card_add_card_compl]; simp [Dye]
         _ ≤ m*(univ.filter (fun c => fits C c (x,y))).card := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ub) (eq ▸ card_le_card sub)
  have total := sum_le_sum (s := s) per
  simp only [sum_const,nsmul_eq_mul,card_filter,mul_sum] at total
  rw [sum_comm] at total
  obtain ⟨c,_,hc⟩ := exists_le_of_sum_le (s := (univ : Finset (V → Dye))) (f := fun _ => s.card)
      (g := fun c => m*(s.filter (fits C c)).card) univ_nonempty (by simpa only [sum_const,card_univ,nsmul_eq_mul,card_filter,mul_sum,Nat.cast_id,mul_comm s.card] using total)
  exact ⟨c,hc⟩

/-- Pigeonhole with no rounding loss. -/
lemma major {α β : Type*} [Fintype β] [Nonempty β] (s : Finset α) (f : α → β) :
    ∃ b, s.card ≤ Fintype.card β * (s.filter fun a => f a = b).card := by
  obtain ⟨b,_,hm⟩ := univ.exists_max_image (fun b => (s.filter fun a => f a = b).card) univ_nonempty
  refine ⟨b,?_⟩
  have h := sum_le_sum (s := univ) hm
  rw [show (∑ i, (s.filter fun a => f a = i).card) = s.card by simpa using sum_card_fiberwise_eq_card_filter s univ f] at h
  simpa using h

/-- A support uses ordinary edges between its representatives. `spread = true` is the
side with a large row (at least five neighbors in each supported block). -/
structure Stars (G : SimpleGraph V) where
  E : Finset (V × V)
  d : Fin 4
  spread : V → Bool
  active : V → Prop
  seat : V → ℕ → V
  zero : ∀ x, seat x 0 = x
  sides : ∀ ⦃x y⦄, (x,y) ∈ E → spread x = true ∧ spread y = false ∧ active x ∧ active y
  inj : ∀ ⦃x y i j⦄, active x → active y → i < (if spread x then 4-d.val else 5+d.val) →
    j < (if spread y then 4-d.val else 5+d.val) → seat x i = seat y j → x = y ∧ i = j
  star : ∀ ⦃x y i j⦄, (x,y) ∈ E → i < 4-d.val → j < 5+d.val → i = 0 ∨ j = 0 → G.Adj (seat x i) (seat y j)

omit [Fintype V] in
lemma Stars.sub {G : SimpleGraph V} (S : Stars G) {x y : V} (h : (x,y) ∈ S.E) : G.Adj x y := by
  have := S.d.isLt
  simpa only [S.zero] using S.star h (i := 0) (j := 0) (by omega) (by omega) (Or.inl rfl)

/-- Uniform bound for the number of signatures of a colored block. -/
abbrev Sig (B : ℕ) := (Fin B × Finset (Fin B)) × (Fin B × Finset (Fin B))
def cutCost (B : ℕ) := 2 * 3^(2*B^2) * Fintype.card (Sig B)
def localDeg (G : SimpleGraph V) (x y : V) := (N G x ∩ C.box y).card
def offenses (G : SimpleGraph V) := univ.filter (fun e : V × V => G.Adj e.1 e.2 ∧
  8 < localDeg C G e.1 e.2 + localDeg C G e.2 e.1)

/-- Enumerate `k` colors in a common mask, putting its distinguished color first. -/
private lemma palette {α : Type*} (s : Finset α) (a : α) (ha : a ∈ s) {k : ℕ} (hk : k+1 ≤ s.card) :
    ∃ f : ℕ → α, f 0 = a ∧ (∀ i, i ≤ k → f i ∈ s) ∧ ∀ i j, i ≤ k → j ≤ k → f i = f j → i = j := by
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α := Fin k) (β := ↥(s.erase a)) (by
    rw [Fintype.card_fin,Fintype.card_coe,card_erase_of_mem ha]; omega)
  let f : ℕ → α := fun i => if h : i < k then e ⟨i,h⟩ else a
  refine ⟨Nat.rec a (fun i _ => f i),rfl,?_,?_⟩
  · rintro (_|i) hi
    · exact ha
    · have hi' : i < k := by omega
      simpa [f,hi'] using (mem_erase.mp (e ⟨i,hi'⟩).property).2
  · rintro (_|i) (_|j) hi hj he
    · rfl
    · have hj' : j < k := by omega
      exact ((mem_erase.mp (e ⟨j,hj'⟩).property).1 (by simpa [f,hj'] using he.symm)).elim
    · have hi' : i < k := by omega
      exact ((mem_erase.mp (e ⟨i,hi'⟩).property).1 (by simpa [f,hi'] using he)).elim
    · have hi' : i < k := by omega
      have hj' : j < k := by omega
      exact congrArg Nat.succ (by simpa [f,hi',hj'] using he)

/-- Extract a single signature, without assuming the host or the quotient is linear. -/
theorem extract (G : SimpleGraph V) :
    (offenses C G).card ≤ Fintype.card V * B^2 ∨
    ∃ S : Stars G, (offenses C G).card ≤ Fintype.card V * B^2 + cutCost B * S.E.card ∧
      (∀ ⦃x y⦄, S.active x → S.active y → x ≠ y → Disjoint (C.box x) (C.box y)) ∧
      ∀ ⦃x i⦄, S.active x → i < (if S.spread x then 4-S.d.val else 5+S.d.val) → S.seat x i ∈ C.box x := by
  let near := pairs (fun x y => y ∈ C.conflict x) univ univ
  have close : near.card ≤ Fintype.card V * B^2 := by
    rw [show near.card = _ from card_pairs _ _ _]; simpa [row] using
      (sum_le_sum (s := univ) (fun x _ => conflict_size C x))
  let s := (offenses C G).filter fun e => e.2 ∉ C.conflict e.1 ∧ 5 ≤ localDeg C G e.1 e.2
  have cover : offenses C G ⊆ near ∪ (s ∪ s.image Prod.swap) := by
    rintro ⟨x,y⟩ h
    obtain ⟨xy,big⟩ := (mem_filter.mp h).2
    by_cases hc : y ∈ C.conflict x
    · exact mem_union_left _ (by simpa [near,pairs] using hc)
    apply mem_union_right
    by_cases hl : 5 ≤ localDeg C G x y
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hc,hl⟩)
    apply mem_union_right
    apply mem_image.mpr; refine ⟨(y,x),?_,rfl⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,xy.symm,by dsimp only at big ⊢; omega⟩,
      fun h => hc (conflict_symm C h),by dsimp only at big ⊢; omega⟩
  have initial : (offenses C G).card ≤ Fintype.card V * B^2 + 2*s.card :=
    (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add close ((card_union_le ..).trans (by have := card_image_le (f := Prod.swap) (s := s); omega))))
  by_cases hs : s.card = 0
  · exact Or.inl (by omega)
  right
  obtain ⟨c,hc⟩ := cut C s (fun _ he => (mem_filter.mp he).2.1)
  let t := s.filter (fits C c)
  have own {e : V × V} (he : e ∈ t) := (mem_filter.mp he).2
  -- Local indices in a class need not agree with indices in any other class.
  let enc (x : V) : C.box x ↪ Fin B := Classical.choice (Embedding.nonempty_of_card_le (by simpa using C.size x))
  let key (x v : V) := if hv : v ∈ C.box x then enc x ⟨v,hv⟩ else enc x ⟨x,C.self x⟩
  have ki (x : V) : Set.InjOn (key x) (C.box x) := by
    intro a ha b hb e; change a ∈ C.box x at ha; change b ∈ C.box x at hb
    simp only [key,dif_pos ha,dif_pos hb] at e; exact congrArg Subtype.val ((enc x).injective e)
  let read (x : V) (i : Fin B) := if h : ∃ v ∈ C.box x, key x v = i then h.choose else x
  have rk (x v : V) (hv : v ∈ C.box x) : read x (key x v) = v := by
    have ex : ∃ w ∈ C.box x, key x w = key x v := ⟨_,hv,rfl⟩
    simpa [read,ex] using ki x ex.choose_spec.1 hv ex.choose_spec.2
  let mask (x y : V) := (N G y ∩ C.box x).image (key x)
  have mc (x y : V) : (mask x y).card = localDeg C G y x :=
    card_image_of_injOn fun _ ha _ hb => ki x (mem_inter.mp ha).2 (mem_inter.mp hb).2
  let sig (e : V × V) : Sig B := ((key e.1 e.1,mask e.1 e.2),(key e.2 e.2,mask e.2 e.1))
  have bt : Nonempty V := by obtain ⟨e,_⟩ := card_pos.mp (Nat.pos_of_ne_zero hs); exact ⟨e.1⟩
  have bp : 0 < B := (card_pos.mpr ⟨_,C.self (Classical.choice bt)⟩).trans_le (C.size _)
  let : NeZero B := ⟨bp.ne'⟩
  obtain ⟨b,hb⟩ := major t sig
  let E := @Finset.filter _ (fun e => sig e = b) (Classical.decPred _) t
  have loss : (offenses C G).card ≤ Fintype.card V * B^2 + cutCost B * E.card := by
    change t.card ≤ _ * E.card at hb; change s.card ≤ _ * t.card at hc
    apply initial.trans; unfold cutCost; simp only [mul_assoc]; gcongr; exact hc.trans (Nat.mul_le_mul_left _ hb)
  have ep : 0 < E.card := by
    by_contra! h; have ez : E.card = 0 := by omega
    change t.card ≤ _ * E.card at hb; rw [ez,mul_zero] at hb
    change s.card ≤ _ * t.card at hc; rw [Nat.eq_zero_of_le_zero hb,mul_zero] at hc; omega
  have spec {x y : V} (he : (x,y) ∈ E) : G.Adj x y ∧
      (c x = 1 ∧ c y = 2 ∧ isolated C c x ∧ isolated C c y) ∧
      ((key x x, mask x y) = b.1 ∧ (key y y, mask y x) = b.2) ∧
      5 ≤ localDeg C G x y ∧ 8 < localDeg C G x y + localDeg C G y x := by
    have he' : (x,y) ∈ t ∧ sig (x,y) = b := (@Finset.mem_filter _ (fun e => sig e = b) (Classical.decPred _) t (x,y)).mp he
    obtain ⟨ht,hb'⟩ := he'
    have hs' : (x,y) ∈ s := (mem_filter.mp ht).1
    have h : (x,y) ∈ offenses C G ∧ y ∉ C.conflict x ∧ 5 ≤ localDeg C G x y := mem_filter.mp hs'
    exact ⟨(mem_filter.mp h.1).2.1,own ht,Prod.ext_iff.mp hb',h.2.2,(mem_filter.mp h.1).2.2⟩
  obtain ⟨⟨u,v⟩,he⟩ := card_pos.mp ep
  obtain ⟨uv,_,⟨bu,bv⟩,big,total⟩ := spec he
  have center {x y : V} (e : G.Adj x y) : key x x ∈ mask x y :=
    mem_image_of_mem _ (mem_inter.mpr ⟨memN.mpr e.symm,C.self x⟩)
  let d : Fin 4 := ⟨min 3 (localDeg C G u v - 5),by omega⟩
  have b1 : b.1.1 ∈ b.1.2 := by rw [←bu]; exact center uv
  have b2 : b.2.1 ∈ b.2.2 := by rw [←bv]; exact center uv.symm
  have dv := d.isLt
  obtain ⟨wl,wl0,wls,wli⟩ := palette b.1.2 b.1.1 b1 (k := 3-d.val) (by
    rw [←bu]; dsimp only; rw [mc]; have := card_pos.mpr ⟨_,center uv⟩; rw [mc] at this; dsimp [d]; omega)
  obtain ⟨wr,wr0,wrs,wri⟩ := palette b.2.2 b.2.1 b2 (k := 4+d.val) (by rw [←bv]; dsimp only; rw [mc]; dsimp [d]; omega)
  let spread (x : V) := decide (c x = 1)
  let active (x : V) := (∃ y, (x,y) ∈ E) ∨ (∃ y, (y,x) ∈ E)
  let seat (x : V) (i : ℕ) := if i = 0 then x else read x (if spread x then wl i else wr i)
  have get {x y i} (h : i ∈ mask x y) : read x i ∈ C.box x ∧ G.Adj y (read x i) ∧ key x (read x i) = i := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h; obtain ⟨hy,hx⟩ := mem_inter.mp hv
    rw [rk x v hx]; exact ⟨hx,memN.mp hy,rfl⟩
  have left {x y i} (h : (x,y) ∈ E) (hi : i < 4-d.val) :
      seat x i ∈ C.box x ∧ G.Adj y (seat x i) ∧ key x (seat x i) = wl i := by
    obtain ⟨xy,hc',⟨hx,_⟩,_⟩ := spec h
    have eq : seat x i = read x (wl i) := by
      by_cases hi0 : i = 0
      · subst i; simp [seat,wl0,←hx,rk x x (C.self x)]
      · simp [seat,hi0,spread,hc'.1]
    rw [eq]; apply get; simpa only [←hx] using wls i (by omega)
  have right' {x y j} (h : (x,y) ∈ E) (hj : j < 5+d.val) :
      seat y j ∈ C.box y ∧ G.Adj x (seat y j) ∧ key y (seat y j) = wr j := by
    obtain ⟨xy,hc',⟨_,hy⟩,_⟩ := spec h
    have eq : seat y j = read y (wr j) := by
      by_cases hj0 : j = 0
      · subst j; simp [seat,wr0,←hy,rk y y (C.self y)]
      · simp [seat,hj0,spread,hc'.2.1]
    rw [eq]; apply get; simpa only [←hy] using wrs j (by omega)
  have valid {x i} (h : active x) (hi : i < (if spread x then 4-d.val else 5+d.val)) :
      seat x i ∈ C.box x ∧ c x ≠ 0 ∧ isolated C c x ∧ key x (seat x i) = (if spread x then wl i else wr i) := by
    rcases h with ⟨y,e⟩|⟨y,e⟩
    · have s := (spec e).2.1; have hs' : spread x = true := by simp [spread,s.1]
      simp only [hs',if_true] at hi ⊢
      exact ⟨(left e hi).1,s.1 ▸ (by decide),s.2.2.1,(left e hi).2.2⟩
    · have s := (spec e).2.1; have hs' : spread x = false := by rw [show spread x = decide (c x = 1) from rfl,s.2.1]; decide
      simp only [hs',Bool.false_eq_true,if_false] at hi ⊢
      exact ⟨(right' e hi).1,s.2.1 ▸ (by decide),s.2.2.2,(right' e hi).2.2⟩
  have zfit (x : V) : 0 < (if spread x then 4-d.val else 5+d.val) := by split <;> omega
  have apart {x y} (ax : active x) (ay : active y) (ne : x ≠ y) : Disjoint (C.box x) (C.box y) := by
    apply Finset.disjoint_left.mpr; intro z hz hz'
    exact (valid ay (zfit y)).2.1 ((valid ax (zfit x)).2.2.1 y ((mem_conflict C).mpr ⟨z,hz,hz'⟩) ne.symm)
  refine ⟨⟨E,d,spread,active,seat,fun x => by simp [seat],?_,?_,?_⟩,loss,fun _ _ => apart,fun _ _ ax hi => (valid ax hi).1⟩
  · intro x y h; have s := (spec h).2.1
    refine ⟨by simp [spread,s.1],?_,Or.inl ⟨y,h⟩,Or.inr ⟨x,h⟩⟩
    dsimp [spread]; rw [s.2.1]; decide
  · intro x y i j ax ay hi hj eq
    obtain ⟨mx,hx,iso,kx⟩ := valid ax hi; obtain ⟨my,hy,_,ky⟩ := valid ay hj
    have same : x = y := by by_contra hn; exact hy (iso y ((mem_conflict C).mpr ⟨_,mx,eq ▸ my⟩) (Ne.symm hn))
    subst y; rw [eq,ky] at kx
    refine ⟨rfl,?_⟩; cases hc' : spread x <;> simp [hc'] at hi hj kx
    · exact wri i j (by omega) (by omega) kx.symm
    · exact wli i j (by omega) (by omega) kx.symm
  · intro x y i j he hi hj hor
    rcases hor with rfl|rfl
    · simpa only [seat,if_true] using (right' he hj).2.1
    · simpa only [seat,if_true] using (left he hi).2.1.symm

end
end E713.Block
