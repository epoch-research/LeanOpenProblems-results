import FormalConjecturesUtil

/-! Correction of almost translations in a separated frame. -/
noncomputable section
open Finset Function
open scoped Classical
namespace Rigidity

structure BiD (M : Type*) [Group M] where
  d : M → M → ℕ
  refl (x) : d x x = 0
  symm (x y) : d x y = d y x
  tri (x y z) : d x z ≤ d x y + d y z
  left (g x y) : d (g*x) (g*y) = d x y
  right (g x y) : d (x*g) (y*g) = d x y

namespace BiD
variable {M : Type*} [Group M] (D : BiD M)
lemma mul (x y u v : M) : D.d (x*y) (u*v) ≤ D.d x u + D.d y v := by
  simpa only [D.left, D.right, Nat.add_comm] using D.tri (x*y) (u*y) (u*v)
lemma inv (x y : M) : D.d x⁻¹ y⁻¹ = D.d x y := by
  calc
    _ = D.d (x*x⁻¹) (x*y⁻¹) := (D.left ..).symm
    _ = D.d ((x*x⁻¹)*y) ((x*y⁻¹)*y) := (D.right ..).symm
    _ = D.d x y := by simp [D.symm x y]
end BiD

/-- `g` almost permutes the frame `S`: its action has defect at most `r` away from at most
`k` frame points. -/
def Acts {M I : Type*} [Group M] (D : BiD M) (S : I → M) (g : M) (r k : ℕ) :=
  ∃ (σ : Equiv.Perm I) (bad : Finset I), bad.card ≤ k ∧
    ∀ i ∉ bad, D.d (g * S i) (S (σ i)) ≤ r

namespace Acts
variable {M I : Type*} [Group M] {D : BiD M} {S : I → M} {g h : M} {r k r' k' : ℕ}
theorem inv (hh : Acts D S g r k) : Acts D S g⁻¹ r k := by
  classical
  obtain ⟨σ,B,hB,h⟩ := hh
  refine ⟨σ.symm, B.map σ.toEmbedding, by simpa using hB, ?_⟩
  intro i hi
  have h' := h (σ.symm i) (by simpa [mem_map_equiv] using hi)
  rw [← D.left g, mul_inv_cancel_left, D.symm]
  simpa only [Equiv.apply_symm_apply] using h'

theorem mul (hg : Acts D S g r k) (hh : Acts D S h r' k') : Acts D S (g*h) (r+r') (k+k') := by
  classical
  obtain ⟨σ,B,hB,hg⟩ := hg
  obtain ⟨τ,C,hC,hh⟩ := hh
  refine ⟨τ.trans σ, (B.map τ.symm.toEmbedding) ∪ C,
    (card_union_le ..).trans (by simpa using Nat.add_le_add hB hC), ?_⟩
  intro i hi
  have : τ i ∉ B ∧ i ∉ C := by simpa only [mem_union,mem_map_equiv,Equiv.symm_symm,not_or] using hi
  calc
    _ ≤ D.d ((g*h)*S i) (g*S (τ i)) + D.d (g*S (τ i)) (S (σ (τ i))) := D.tri ..
    _ ≤ r + r' := by rw [mul_assoc,D.left]; have := hh i this.2; have := hg _ ‹_ ∧ _›.1; omega
end Acts

structure Family (I M : Type*) [Fintype I] [Group M] extends BiD M where
  S : I → M
  good : Finset I
  base : I
  base_good : base ∈ good
  base_one : S base = 1
  e : ℕ
  b : ℕ
  qerr : 6*b < Fintype.card I
  few_bad : Fintype.card I - good.card ≤ b
  separated {i j} (hi : i ∈ good) (hj : j ∈ good) (h : i ≠ j) : 25*e < d (S i) (S j)
  acts {i} (hi : i ∈ good) : Acts toBiD S (S i) e b

namespace Family
variable {I M : Type*} [Fintype I] [Group M] (F : Family I M)

def ts : Finset M := (F.good ×ˢ F.good).image fun p ↦ F.S p.1 * (F.S p.2)⁻¹
abbrev T := ↑F.ts
lemma mem_ts {g : M} : g ∈ F.ts ↔ ∃ a ∈ F.good, ∃ b ∈ F.good, F.S a * (F.S b)⁻¹ = g := by
  simp only [ts, mem_image, Prod.exists, mem_product]; aesop

lemma tsActs (g : F.T) : Acts F.toBiD F.S (g : M) (2*F.e) (2*F.b) := by
  obtain ⟨a,ha,b,hb,hg⟩ := F.mem_ts.mp g.2
  simpa only [hg,two_mul] using (F.acts ha).mul (F.acts hb).inv

lemma gap (x y : F.T) (hxy : F.d x y ≤ 20*F.e) : F.d x y ≤ 4*F.e := by
  obtain ⟨σ,B,hB,hσ⟩ := F.tsActs x
  obtain ⟨τ,C,hC,hτ⟩ := F.tsActs y
  let U := F.goodᶜ.map σ.symm.toEmbedding
  let V := F.goodᶜ.map τ.symm.toEmbedding
  have hc : ((B ∪ C) ∪ (U ∪ V)).card < (univ : Finset I).card := by
    have h1 := card_union_le B C
    have h2 := card_union_le U V
    have h3 := card_union_le (B ∪ C) (U ∪ V)
    have hu : U.card = Fintype.card I - F.good.card := by simp [U,Finset.card_compl]
    have hv : V.card = Fintype.card I - F.good.card := by simp [V,Finset.card_compl]
    have := F.qerr; have := F.few_bad; simp only [card_univ]; omega
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card hc
  simp only [U,V,mem_union,not_or,mem_map_equiv,Equiv.symm_symm,mem_compl,not_not] at hi
  have hx := hσ i hi.1.1; have hy := hτ i hi.1.2
  have h := F.tri (F.S (σ i)) ((x:M)*F.S i) (F.S (τ i))
  have h' := F.tri ((x:M)*F.S i) ((y:M)*F.S i) (F.S (τ i))
  rw [F.symm (F.S (σ i)) ((x:M)*F.S i)] at h
  rw [F.right] at h'
  have hst : σ i = τ i := by by_contra hh; have := F.separated hi.2.1 hi.2.2 hh; omega
  rw [hst] at hx
  rw [← F.right (F.S i)]
  rw [F.symm ((y:M)*F.S i) (F.S (τ i))] at hy
  exact (F.tri _ (F.S (τ i)) _).trans (by omega)

lemma hasRound (x y : F.T) : ∃ w : F.T, F.d ((x:M)*(y:M)) w ≤ 4*F.e := by
  obtain ⟨σ,B,hB,hσ⟩ := (F.tsActs x).mul (F.tsActs y)
  have hc : ((B ∪ F.goodᶜ) ∪ F.goodᶜ.map σ.symm.toEmbedding).card < (univ : Finset I).card := by
    have h1 := card_union_le B F.goodᶜ
    have h2 := card_union_le (B ∪ F.goodᶜ) (F.goodᶜ.map σ.symm.toEmbedding)
    simp only [Finset.card_compl,Finset.card_map] at h1 h2
    simp only [card_univ]; have := F.few_bad; have := F.qerr; omega
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card hc
  simp only [mem_union,mem_map_equiv,Equiv.symm_symm,mem_compl,not_or,not_not] at hi
  refine ⟨⟨F.S (σ i)*(F.S i)⁻¹,F.mem_ts.mpr ⟨_,hi.2,_,hi.1.2,rfl⟩⟩, ?_⟩
  change F.d _ (F.S (σ i)*(F.S i)⁻¹) ≤ _
  rw [← F.right (F.S i)]; simp only [mul_assoc,inv_mul_cancel,mul_one]
  rw [← mul_assoc]
  have := hσ i hi.1.1; omega

def tOne : F.T := ⟨1, F.mem_ts.mpr ⟨_,F.base_good,_,F.base_good, by simp⟩⟩
def tInv (x : F.T) : F.T := ⟨(x:M)⁻¹, by
  obtain ⟨a,ha,b,hb,h⟩ := F.mem_ts.mp x.2
  exact F.mem_ts.mpr ⟨b,hb,a,ha,by simp [← h]⟩⟩
def tMul (x y : F.T) : F.T := (F.hasRound x y).choose
lemma tMul_dist (x y : F.T) : F.d ((x:M)*(y:M)) (F.tMul x y) ≤ 4*F.e :=
  (F.hasRound x y).choose_spec

def sr : Setoid F.T where
  r x y := F.d x y ≤ 4*F.e
  iseqv := ⟨fun _ ↦ by simp [F.refl], fun {x y} h ↦ (F.symm ..).symm ▸ h,
    fun {x y z} h₁ h₂ ↦ F.gap x z (by have := F.tri (x:M) y z; omega)⟩
abbrev Q := Quotient F.sr

def qOne : F.Q := Quotient.mk _ F.tOne
def qInv : F.Q → F.Q := @Quotient.map _ _ F.sr F.sr F.tInv (by
  intro x y h
  change F.d (x:M)⁻¹ (y:M)⁻¹ ≤ 4*_
  rwa [BiD.inv])
def qMul : F.Q → F.Q → F.Q := @Quotient.map₂ _ _ F.sr F.sr _ F.sr F.tMul (by
  intro x a h₁ y b h₂
  change F.d (x:M) a ≤ 4*_ at h₁; change F.d (y:M) b ≤ 4*_ at h₂
  apply F.gap
  have h₃ := F.tMul_dist x y; have h₄ := F.tMul_dist a b
  rw [F.symm _ (F.tMul x y)] at h₃
  have h₅ := F.toBiD.mul (x:M) y a b
  have h₆ := F.tri (F.tMul x y : M) ((x:M)*y) ((a:M)*b)
  have h₇ := F.tri (F.tMul x y : M) ((a:M)*b) (F.tMul a b)
  omega)
lemma qOne_mul (x : F.Q) : F.qMul F.qOne x = x := by
  refine Quotient.inductionOn x fun y ↦ Quotient.sound ?_
  change F.d (F.tMul F.tOne y) y ≤ 4*_
  rw [F.symm]; simpa [tOne] using F.tMul_dist F.tOne y
lemma qMul_one (x : F.Q) : F.qMul x F.qOne = x := by
  refine Quotient.inductionOn x fun y ↦ Quotient.sound ?_
  change F.d (F.tMul y F.tOne) y ≤ 4*_
  rw [F.symm]; simpa [tOne] using F.tMul_dist y F.tOne
lemma qInv_mul_cancel (x : F.Q) : F.qMul (F.qInv x) x = F.qOne := by
  refine Quotient.inductionOn x fun y ↦ Quotient.sound ?_
  change F.d (F.tMul (F.tInv y) y) 1 ≤ 4*_
  rw [F.symm]; simpa [tInv] using F.tMul_dist (F.tInv y) y
lemma qMul_assoc (x y z : F.Q) : F.qMul (F.qMul x y) z = F.qMul x (F.qMul y z) := by
  refine Quotient.inductionOn₃ x y z fun a b c ↦ Quotient.sound (F.gap _ _ ?_)
  have h₁ := F.tMul_dist a b
  have h₂ := F.tMul_dist (F.tMul a b) c
  rw [F.symm _ (F.tMul (F.tMul a b) c)] at h₂
  have h₃ := F.tMul_dist b c
  have h₄ := F.tMul_dist a (F.tMul b c)
  have ha := F.tri (F.tMul (F.tMul a b) c) ((F.tMul a b:M)*c) (((a:M)*b)*(c:M))
  rw [F.right,F.symm _ ((a:M)*b)] at ha
  have hb := F.tri (F.tMul (F.tMul a b) c) (((a:M)*b)*(c:M)) ((a:M)*F.tMul b c)
  rw [mul_assoc,F.left] at hb
  rw [mul_assoc] at ha
  have hc := F.tri (F.tMul (F.tMul a b) c) ((a:M)*F.tMul b c) (F.tMul a (F.tMul b c))
  omega

instance grp : Group F.Q where
  one := F.qOne
  mul := F.qMul
  inv := F.qInv
  one_mul := F.qOne_mul
  mul_one := F.qMul_one
  inv_mul_cancel := F.qInv_mul_cancel
  mul_assoc := F.qMul_assoc

def ofGood (i : F.good) : F.T := ⟨F.S i,F.mem_ts.mpr ⟨_,i.2,_,F.base_good,by simp [F.base_one]⟩⟩
def ofGoodQ (i : F.good) : F.Q := Quotient.mk _ (F.ofGood i)
theorem ofGoodQ_injective : Injective F.ofGoodQ := by
  intro i j hij
  have hr := Quotient.exact hij
  change F.d (F.S i) (F.S j) ≤ 4*F.e at hr
  apply Subtype.ext
  by_contra h
  have := F.separated i.2 j.2 h; omega

theorem good_le_qcard : F.good.card ≤ Fintype.card F.Q := by
  simpa using Fintype.card_le_of_injective _ F.ofGoodQ_injective

theorem qcard_le : Fintype.card F.Q * (Fintype.card I - 2*F.b) ≤ (Fintype.card I)^2 := by
  classical
  choose e B hB h using fun x : F.Q ↦ F.tsActs (Quotient.out x)
  let P := (u : F.Q) × {i : I // i ∉ B u}
  let f (p : P) : I × I := (p.2,e p.1 p.2)
  have hinj : Injective f := by
    rintro ⟨u,⟨i,hi⟩⟩ ⟨v,⟨j,hj⟩⟩ hfg
    obtain ⟨rfl,he⟩ : i = j ∧ e u i = e v j := Prod.mk.inj hfg
    have hu := h u i hi; have hv := h v i hj
    have hdist := F.tri (((Quotient.out u : F.T):M)*F.S i) (F.S (e u i))
      (((Quotient.out v : F.T):M)*F.S i)
    rw [he,F.symm (F.S (e v i)) _,F.right] at hdist
    rw [he] at hu
    obtain rfl : u = v := (Quotient.out_eq u).symm.trans <| (Quotient.sound
      (show F.sr.r (Quotient.out u) (Quotient.out v) by
        change F.d _ _ ≤ 4*F.e; omega)).trans (Quotient.out_eq v)
    rfl
  calc
    Fintype.card F.Q * (Fintype.card I - 2*F.b) ≤ Fintype.card P := by
      rw [Fintype.card_sigma]; simp_rw [Fintype.card_subtype_compl,Fintype.card_coe]
      exact (by simpa using (Finset.sum_le_sum (s := (univ : Finset F.Q))
        (f := fun _ ↦ Fintype.card I - 2*F.b) (g := fun q ↦ Fintype.card I - (B q).card)
        (fun x _ ↦ Nat.sub_le_sub_left (hB x) _)))
    _ ≤ Fintype.card (I × I) := Fintype.card_le_of_injective f hinj
    _ = _ := by simp [pow_two]
end Family

section ManyInvolutions
variable {M : Type*} [Group M] [Fintype M]

private lemma leftDense (P : Finset M) (hP : Fintype.card M < 2*P.card) (g : M) :
    ∃ a ∈ P, g*a ∈ P := by
  classical
  let T := P.map (Equiv.mulLeft g).symm.toEmbedding
  have := card_union_add_card_inter P T
  have := card_le_univ (P ∪ T)
  have hT : T.card = P.card := by simp [T]
  have hc : 0 < (P ∩ T).card := by omega
  obtain ⟨a,ha⟩ := card_pos.mp hc
  refine ⟨a,(mem_inter.mp ha).1,?_⟩
  have := (mem_inter.mp ha).2; simpa [T,mem_map_equiv,Equiv.coe_mulLeft] using this

lemma manyInv (P : Finset M) (hpp : 3 * Fintype.card M < 4 * P.card)
    (hp : ∀ x ∈ P, x*x=1) : ∀ x:M, x*x=1 := by
  classical
  have hI : ∀ x ∈ P, x⁻¹=x := fun x hx ↦ (mul_eq_one_iff_eq_inv.mp (hp x hx)).symm
  have hc (g : M) (hg : g ∈ P) (x : M) : Commute g x := by
    let T := P.map (Equiv.mulLeft g).symm.toEmbedding
    have hT : ∀ a, a ∈ T ↔ g*a ∈ P := fun a ↦ by simp [T,mem_map_equiv,Equiv.coe_mulLeft]
    have hct : Fintype.card M < 2*(P ∩ T).card := by
      have := card_union_add_card_inter P T; have := card_le_univ (P ∪ T)
      have : T.card = P.card := by simp [T]
      omega
    have hcomm (a : M) (ha : a ∈ P ∩ T) : Commute g a := by
      obtain ⟨ha,hat⟩ := mem_inter.mp ha
      have hh := hI _ ((hT _).mp hat)
      rw [mul_inv_rev,hI a ha,hI g hg] at hh; exact hh.symm
    obtain ⟨a,ha,hta⟩ := leftDense _ hct x
    simpa [mul_assoc] using (hcomm _ hta).mul_right (hcomm a ha).inv_right
  intro x
  obtain ⟨a,ha,hxa⟩ := leftDense P (by omega) x
  have hh : Commute (x*a) a⁻¹ := (hc _ hxa _)
  have := hh.mul_pow 2
  rw [show x*a*a⁻¹=x by group] at this
  simp only [pow_two, hp _ hxa, hI a ha, hp a ha,one_mul] at this
  exact this

lemma card_two_pow_of_manyInv (P : Finset M) (hpp : 3 * Fintype.card M < 4 * P.card)
    (hp : ∀ x ∈ P, x*x=1) : ∃ k : ℕ, Fintype.card M = 2^k := by
  have hg : IsPGroup 2 M := fun g ↦ ⟨1, by simpa [pow_two] using manyInv P hpp hp g⟩
  simpa only [Nat.card_eq_fintype_card] using hg.exists_card_eq
end ManyInvolutions

namespace Family
variable {I M : Type*} [Fintype I] [Group M] (F : Family I M)

theorem ofGoodQ_inv (i : F.good) (hi : F.d (F.S i * F.S i) 1 ≤ F.e) :
    F.ofGoodQ i * F.ofGoodQ i = 1 := by
  refine Quotient.sound (F.gap _ _ ?_)
  change F.d (F.tMul (F.ofGood i) (F.ofGood i)) 1 ≤ 20*_
  have h := F.tMul_dist (F.ofGood i) (F.ofGood i)
  change F.d (F.S i * F.S i) _ ≤ _ at h
  rw [F.symm (F.S i * F.S i) _] at h
  have := F.tri (F.tMul (F.ofGood i) (F.ofGood i)) (F.S i * F.S i) 1; omega

theorem near_two_pow (hsmall : 24*F.b < Fintype.card I)
    (hinv : ∀ i : F.good, F.d (F.S i * F.S i) 1 ≤ F.e) :
    ∃ k : ℕ, Fintype.card I - F.b ≤ 2^k ∧ 2^k*(Fintype.card I - 2*F.b) ≤ (Fintype.card I)^2 := by
  classical
  let P : Finset F.Q := univ.image F.ofGoodQ
  have hc : P.card = F.good.card := by simp [P,card_image_of_injective _ F.ofGoodQ_injective]
  obtain ⟨k,hk⟩ := card_two_pow_of_manyInv P (by
    have h := F.qcard_le
    have hb := F.few_bad
    rw [hc]; by_contra hh; push Not at hh
    have hd : 2*F.b ≤ Fintype.card I := by omega
    have hgg : Fintype.card I ≤ F.good.card + F.b := by omega
    have h1 := Nat.mul_le_mul_left (Fintype.card I - 2*F.b) hh
    have hv := Nat.sub_add_cancel hd
    nlinarith [Nat.mul_self_le_mul_self hgg, Nat.mul_le_mul_left (4*Fintype.card I) hgg,
      Nat.mul_le_mul_right (Fintype.card I - 2*F.b) (show Fintype.card I - F.b ≤ F.good.card by omega),
      Nat.mul_self_le_mul_self (show 24*F.b+1 ≤ Fintype.card I by omega),
      Nat.mul_le_mul_right (Fintype.card I) hsmall, Nat.mul_pos (show 0 < Fintype.card I by omega) (show 0 < Fintype.card I - 12*F.b by omega)])
    (by intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact F.ofGoodQ_inv i (hinv i))
  refine ⟨k,?_,hk ▸ F.qcard_le⟩
  have := F.good_le_qcard; have := F.few_bad; omega
end Family
end Rigidity
