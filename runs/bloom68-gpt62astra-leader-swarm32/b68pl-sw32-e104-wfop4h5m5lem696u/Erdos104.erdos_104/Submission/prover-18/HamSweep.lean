import FormalConjecturesUtil

/-! # Parity of balanced rainbow transversals along a sweep

Each old transversal gives a line of candidate bisectors. At a crossing with the
new color the sign majority flips precisely at balance. At a crossing with another
representative of an old color, the change pairs with the opposite transversal.
-/

namespace Erdos104.HamSweep

open Finset
open scoped Classical
noncomputable section

abbrev Bit := ZMod 2

def bit (P : Prop) : Bit := if P then 1 else 0

@[simp] theorem bit_add_self (x : Bit) : x+x=0 := by
  rw [←two_mul, show (2 : Bit) = 0 by decide, zero_mul]

/-- Along a finite totally ordered list, inner endpoints cancel in F₂. -/
theorem prefix_sum {U : Type*} [DecidableEq U] (T : Finset U) (rank : U → ℝ)
    (hr : Set.InjOn rank T) (F : Finset U → Bit) :
    (∑ u ∈ T, (F (T.filter (fun j => rank j < rank u)) +
      F (T.filter (fun j => rank j ≤ rank u)))) = F ∅ + F T := by
  classical
  induction T using Finset.strongInductionOn
  rename_i T ih
  case _ =>
    rcases T.eq_empty_or_nonempty with hT | hT
    · simp [hT]
    obtain ⟨m,hm,hmax⟩ := exists_max_image T rank hT
    let R := T.erase m
    have hsub : R ⊆ T := erase_subset _ _
    have hs (i : U) (hi : i ∈ R) : rank i < rank m :=
      lt_of_le_of_ne (hmax i (hsub hi)) (fun hx => (mem_erase.mp hi).1 (hr (hsub hi) hm hx))
    have h1 (u : U) (hu : u ∈ R) : T.filter (fun j => rank j < rank u) =
        R.filter (fun j => rank j < rank u) := by
      ext j; simp only [mem_filter]; constructor
      · rintro ⟨hj,hv⟩; exact ⟨mem_erase.mpr ⟨fun he => (hv.trans (hs u hu)).ne (congrArg rank he),hj⟩,hv⟩
      · rintro ⟨hj,hv⟩; exact ⟨hsub hj,hv⟩
    have h2 (u : U) (hu : u ∈ R) : T.filter (fun j => rank j ≤ rank u) =
        R.filter (fun j => rank j ≤ rank u) := by
      ext j; simp only [mem_filter]; constructor
      · rintro ⟨hj,hv⟩; exact ⟨mem_erase.mpr ⟨fun he => (hv.trans_lt (hs u hu)).ne (congrArg rank he),hj⟩,hv⟩
      · rintro ⟨hj,hv⟩; exact ⟨hsub hj,hv⟩
    have hmin : T.filter (fun j => rank j < rank m) = R := by
      ext j; simp only [mem_filter]; constructor
      · rintro ⟨hj,hv⟩; exact mem_erase.mpr ⟨fun he => hv.ne (congrArg rank he),hj⟩
      · intro hj; exact ⟨hsub hj,hs j hj⟩
    have hfull : T.filter (fun j => rank j ≤ rank m) = T := filter_true_of_mem hmax
    rw [←sum_erase_add _ _ hm]
    change (∑ u ∈ R, _) + _ = _
    rw [sum_congr rfl (fun u hu => congrArg₂ (·+·) (congrArg F (h1 u hu)) (congrArg F (h2 u hu)))]
    rw [ih R (erase_ssubset hm) (hr.mono hsub),hmin,hfull]
    abel_nf; simp [show (2:Bit)=0 by decide]

/-- Signed values exactly *at* a crossing, zeroing the crossing label. Noncrossing
selected labels have starting sign zero, so their formal rank is immaterial. -/
def central {U : Type*} (s : U → ℤ) (rank : U → ℝ) (x z : U) : ℤ :=
  if x=z then 0 else if rank z < rank x then -(s z) else s z

@[simp] theorem central_self {U} (s : U → ℤ) (rank : U → ℝ) (x : U) :
    central s rank x x = 0 := by simp [central]

def jump {U : Type*} [DecidableEq U] (F : (U → ℤ) → Bit) (s : U → ℤ) (rank : U → ℝ) (x : U) : Bit :=
  F (Function.update (central s rank x) x (s x)) + F (Function.update (central s rank x) x (-(s x)))

theorem jump_sum {U : Type*} [Fintype U] [DecidableEq U] (F : (U → ℤ) → Bit)
    (s : U → ℤ) (rank : U → ℝ) (h : Set.InjOn rank {i | s i ≠ 0}) :
    (∑ x, jump F s rank x) = F s + F (-s) := by
  classical
  let T := univ.filter (fun x => s x ≠ 0)
  let state (X : Finset U) := F (fun z => if z ∈ X then -(s z) else s z)
  have hr : Set.InjOn rank T := fun _ hi _ hj hh => h (mem_filter.mp hi).2 (mem_filter.mp hj).2 hh
  have key := prefix_sum T rank hr state
  have hs : state ∅ = F s := by simp [state]
  have he : state T = F (-s) := by
    apply congrArg F; funext z
    by_cases h0 : s z = 0 <;> simp [T,h0]
  rw [hs,he] at key
  rw [←key]
  calc ∑ x, jump F s rank x = ∑ x ∈ T, jump F s rank x := by
         symm; apply sum_subset (subset_univ _); intro i _ hi
         have h0 : s i = 0 := by simpa [T] using hi
         simp [jump,h0]
       _ = _ := by
         apply sum_congr rfl; intro x hx
         dsimp only [jump,state]; congr 1 <;> apply congrArg F <;> funext z
         · by_cases hz : z=x
           · subst z; simp
           · by_cases hn : s z = 0 <;> simp [Function.update_of_ne hz,central,Ne.symm hz,T,hn]
         · by_cases hz : z=x
           · subst z; simp [hx]
           · by_cases hn : s z = 0
             · simp [Function.update_of_ne hz,central,Ne.symm hz,T,hn]
             · have hne : rank z ≠ rank x := fun he => hz (h hn (mem_filter.mp hx).2 he)
               simp [Function.update_of_ne hz,central,Ne.symm hz,T,hn,le_iff_lt_or_eq,hne]

section Colors

variable {R : Type*} {A : R → Type*} {N : Type*}
variable [Fintype R] [DecidableEq R] [∀ r, Fintype (A r)] [∀ r, DecidableEq (A r)]
variable [Fintype N] [DecidableEq N]

abbrev Lab (A : R → Type*) (N : Type*) := (Σ r, A r) ⊕ N
abbrev Old (A : R → Type*) := (r : R) → A r

def os (f : Lab A N → ℤ) (r : R) : ℤ := ∑ a, f (.inl ⟨r,a⟩)
def ns (f : Lab A N → ℤ) : ℤ := ∑ a, f (.inr a)
def bal (f : Lab A N → ℤ) : Prop := ∀ r, os f r = 0

def state (f : Lab A N → ℤ) : Bit := bit (bal f ∧ 0 < ns f)

theorem sum_sign_odd {J : Type*} [Fintype J] (f : J → ℤ) (h : ∀ j, f j = 1 ∨ f j = -1)
    (hc : Odd (Fintype.card J)) : Odd (∑ j, f j) := by
  apply ZMod.intCast_eq_one_iff_odd.mp
  have h1 (j : J) : ((f j : ℤ) : Bit) = 1 := by rcases h j with h | h <;> rw [h] <;> decide
  rw [Int.cast_sum]
  simp only [h1,sum_const,card_univ,nsmul_eq_mul,mul_one]
  exact ZMod.natCast_eq_one_iff_odd.mpr hc

private theorem upd (f : Lab A N → ℤ) (x : Lab A N) (z : ℤ) (h0 : f x = 0) :
    Function.update f x z = fun j => f j + if j=x then z else 0 := by
  funext j; by_cases he : j=x
  · subst j; simp [h0]
  · simp [Function.update_of_ne he,he]

private theorem old_new (f : Lab A N → ℤ) (x : N) (v : ℤ) (h0 : f (.inr x) = 0) (r : R) :
    os (Function.update f (.inr x) v) r = os f r := by simp [upd _ _ _ h0,os]

private theorem new_new (f : Lab A N → ℤ) (x : N) (v : ℤ) (h0 : f (.inr x) = 0) :
    ns (Function.update f (.inr x) v) = ns f + v := by rw [upd _ _ _ h0]; simp [ns,sum_add_distrib]

private theorem new_old (f : Lab A N → ℤ) (r : R) (x : A r) (v : ℤ) (h0 : f (.inl ⟨r,x⟩) = 0) :
    ns (Function.update f (.inl ⟨r,x⟩) v) = ns f := by simp [upd _ _ _ h0,ns]

private theorem old_old (f : Lab A N → ℤ) (r : R) (x : A r) (v : ℤ) (h0 : f (.inl ⟨r,x⟩) = 0)
    (t : R) : os (Function.update f (.inl ⟨r,x⟩) v) t = os f t + (if t=r then v else 0) := by
  rw [upd _ _ _ h0]; simp only [os,Sum.inl.injEq,sum_add_distrib]
  by_cases hr : t=r
  · subst t; simp
  · have hne (u : A t) : (⟨t,u⟩ : Sigma A) ≠ ⟨r,x⟩ := fun h => hr (congrArg Sigma.fst h)
    simp [hne,hr]

private theorem newJump (f : Lab A N → ℤ) (x : N) (v : ℤ) (hv : v=1 ∨ v = -1)
    (h0 : f (.inr x) = 0) (hn : ns f % 2=0) :
    state (Function.update f (.inr x) v) + state (Function.update f (.inr x) (-v)) =
      bit (bal f ∧ ns f = 0) := by
  simp only [state,bal,old_new _ _ _ h0,new_new _ _ _ h0]
  by_cases hb : ∀ r, os f r = 0
  · simp only [hb,true_and,bit]
    rcases hv with rfl | rfl <;> split_ifs <;> first | decide | omega | grind
  · simp [hb,bit]

private theorem oldJump (f : Lab A N → ℤ) (r : R) (x : A r) (v : ℤ) (hv : v=1 ∨ v = -1)
    (h0 : f (.inl ⟨r,x⟩) = 0) :
    state (Function.update f (.inl ⟨r,x⟩) v) + state (Function.update f (.inl ⟨r,x⟩) (-v)) =
      bit ((∀ t ≠ r, os f t = 0) ∧ 0 < ns f ∧ (os f r = 1 ∨ os f r = -1)) := by
  have ho (w : ℤ) : bal (Function.update f (.inl ⟨r,x⟩) w) ↔
      (∀ t ≠ r, os f t = 0) ∧ os f r + w = 0 := by
    simp only [bal,old_old _ _ _ _ h0]
    constructor
    · intro hh; exact ⟨fun t ht => by simpa [ht] using hh t,by simpa using hh r⟩
    · rintro ⟨ht,hs⟩ t; split_ifs with he
      · simpa [he] using hs
      · simp [ht t he]
  simp only [state,new_old _ _ _ _ h0,ho,bit]
  rcases hv with rfl | rfl <;> split_ifs <;> first | decide | omega | grind

private theorem endStates (f : Lab A N → ℤ) (h : ns f ≠ 0) :
    state f + state (-f) = bit (bal f) := by
  have hb : bal (-f) ↔ bal f := by simp [bal,os]
  have hn : ns (-f) = -ns f := by simp [ns]
  simp only [state,hb,hn,bit]; split_ifs <;> first | decide | omega | grind

/-- Unchanged parity when adding one more odd-size color. `rank` orders the
crossings on each old-transversal line. `hpair` says that at the common crossing,
swapping the selected site of an old color gives the same evaluations. -/
theorem sweep_step (s : Old A → Lab A N → ℤ) (rank : Old A → Lab A N → ℝ)
    (hodd : Odd (Fintype.card N))
    (hrank : ∀ h, Set.InjOn (rank h) {z | s h z ≠ 0})
    (hown : ∀ h r, s h (.inl ⟨r,h r⟩) = 0)
    (hother : ∀ h r (a : A r), a ≠ h r → s h (.inl ⟨r,a⟩) = 1 ∨ s h (.inl ⟨r,a⟩) = -1)
    (hn : ∀ h a, s h (.inr a) = 1 ∨ s h (.inr a) = -1)
    (hpair : ∀ h r (a : A r), a ≠ h r → central (s h) (rank h) (.inl ⟨r,a⟩) =
      central (s (Function.update h r a)) (rank (Function.update h r a)) (.inl ⟨r,h r⟩)) :
    (∑ h, bit (bal (s h))) = ∑ h, ∑ a : N, bit (bal (central (s h) (rank h) (.inr a)) ∧
      ns (central (s h) (rank h) (.inr a)) = 0) := by
  classical
  let J (h : Old A) (z : Lab A N) := jump state (s h) (rank h) z
  have h0 (h : Old A) : bit (bal (s h)) = ∑ z, J h z := by
    change _ = ∑ z, jump _ _ _ z
    rw [jump_sum _ _ _ (hrank h),endStates]
    have ho := sum_sign_odd (fun a => s h (.inr a)) (hn h) hodd
    exact fun he => by change (∑ a, s h (.inr a)) = 0 at he; rw [he] at ho; exact (by simpa using ho : False)
  have h1 (h : Old A) (a : N) : J h (.inr a) =
      bit (bal (central (s h) (rank h) (.inr a)) ∧ ns (central (s h) (rank h) (.inr a)) = 0) := by
    apply newJump _ _ _ (hn h a) (central_self ..)
    let f := central (s h) (rank h) (.inr a)
    have hh : ∀ z : N, Function.update f (.inr a) (s h (.inr a)) (.inr z) = 1 ∨
        Function.update f (.inr a) (s h (.inr a)) (.inr z) = -1 := by
      intro z; by_cases hz : a=z
      · subst z; simpa using hn h a
      · rw [Function.update_of_ne (by simpa using Ne.symm hz : (Sum.inr z : Lab A N) ≠ Sum.inr a)]
        simp only [f,central,Sum.inr.injEq,if_neg hz]
        split_ifs <;> rcases hn h z with h | h <;> simp [h]
    have ho := (Int.odd_iff.mp (sum_sign_odd _ hh hodd))
    change ns (Function.update f (.inr a) _) % 2 = 1 at ho
    rw [new_new _ _ _ (central_self ..)] at ho
    change ns (central (s h) (rank h) (.inr a)) % 2 = 0
    rcases hn h a with hh | hh <;> rw [hh] at ho <;> omega
  have h2 (h : Old A) (r : R) (a : A r) (ha : a ≠ h r) : J h (.inl ⟨r,a⟩) =
      J (Function.update h r a) (.inl ⟨r,h r⟩) := by
    change jump _ _ _ _ = jump _ _ _ _
    have hn' : h r ≠ Function.update h r a r := by simpa using ha.symm
    rw [jump,jump,oldJump _ _ _ _ (hother h r a ha) (central_self ..),
      oldJump _ _ _ _ (hother _ _ _ hn') (central_self ..),hpair h r a ha]
  have h3 (r : R) : ∑ h, ∑ a : A r, J h (.inl ⟨r,a⟩) = 0 := by
    rw [← Fintype.sum_prod_type']
    let sw (p : Old A × A r) := (Function.update p.1 r p.2,p.1 r)
    apply sum_ninvolution sw
    · rintro ⟨h,a⟩
      change J h (.inl ⟨r,a⟩) + J (Function.update h r a) (.inl ⟨r,h r⟩) = 0
      by_cases he : a=h r
      · subst a; simp [Function.update_eq_self]
      · rw [h2 h r a he,bit_add_self]
    · rintro ⟨h,a⟩ hd he
      have hp := congrArg Prod.snd he
      change h r=a at hp
      exact hd (by simp [←hp,J,jump,hown])
    · simp
    · rintro ⟨h,a⟩; simp [sw,Function.update_eq_self]
  simp_rw [h0,Fintype.sum_sum_type,Fintype.sum_sigma]
  rw [sum_add_distrib,sum_comm (f := fun h r => ∑ a : A r, J h (.inl ⟨r,a⟩))]
  simp only [h3,sum_const_zero,zero_add,h1]


end Colors
end
end Erdos104.HamSweep
