import FormalConjecturesUtil

/-! Finite vertical sweep decomposition into bounded-definer cells. -/
namespace Erdos104.Sweep
open Finset
set_option linter.unusedSectionVars false
variable {A : Type*} [DecidableEq A]

def btw (x : A → ℤ) (g : A×A) (a : A) : Prop := x g.1 < x a ∧ x a < x g.2
instance (x : A → ℤ) (g : A×A) (a : A) : Decidable (btw x g a) := inferInstanceAs (Decidable (_ ∧ _))

def gaps (S : Finset A) (x : A→ℤ) : Finset (A×A) :=
  (S ×ˢ S).filter fun g => x g.1 < x g.2 ∧ ∀ a ∈ S, ¬btw x g a

lemma mem_gaps {S : Finset A} {x : A→ℤ} {a b : A} : (a,b) ∈ gaps S x ↔
    a ∈ S ∧ b ∈ S ∧ x a < x b ∧ ∀ c ∈ S, ¬btw x (a,b) c := by
  simp [gaps,and_assoc]

lemma gaps_fst_inj {S : Finset A} {x : A→ℤ} (hx : Function.Injective x) : Set.InjOn Prod.fst (gaps S x : Set (A×A)) := by
  rintro ⟨a,b⟩ h₁ ⟨_,d⟩ h₂ rfl
  have h₁' := mem_gaps.mp h₁
  have h₂' := mem_gaps.mp h₂
  exact Prod.ext rfl <| hx <| le_antisymm (le_of_not_gt (fun h=>h₁'.2.2.2 d h₂'.2.1 ⟨h₂'.2.2.1,h⟩))
    (le_of_not_gt (fun h=>h₂'.2.2.2 b h₁'.2.1 ⟨h₁'.2.2.1,h⟩))

lemma gaps_snd_inj {S : Finset A} {x : A→ℤ} (hx : Function.Injective x) : Set.InjOn Prod.snd (gaps S x : Set (A×A)) := by
  rintro ⟨a,b⟩ h₁ ⟨d,_⟩ h₂ rfl
  have h₁' := mem_gaps.mp h₁
  have h₂' := mem_gaps.mp h₂
  exact Prod.ext (hx <| le_antisymm (le_of_not_gt (fun h=>h₂'.2.2.2 a h₁'.1 ⟨h,h₁'.2.2.1⟩))
    (le_of_not_gt (fun h=>h₁'.2.2.2 d h₂'.1 ⟨h,h₂'.2.2.1⟩))) rfl

lemma card_gaps_le (S : Finset A) {x : A→ℤ} (hx : Function.Injective x) : (gaps S x).card ≤ S.card := by
  apply card_le_card_of_injOn Prod.fst _ (gaps_fst_inj hx)
  rintro ⟨a,b⟩ hg; exact (mem_gaps.mp hg).1

/-- Ordered inversions list one representative for each pair reversed. -/
def invs (S : Finset A) (x y : A → ℤ) := (S ×ˢ S).filter fun g => x g.1 < x g.2 ∧ y g.2 < y g.1

lemma mem_invs {S : Finset A} {x y : A→ℤ} {a b : A} : (a,b) ∈ invs S x y ↔
    a ∈ S ∧ b ∈ S ∧ x a < x b ∧ y b < y a := by simp [invs,and_assoc]

def incident (S : Finset A) (x : A→ℤ) (p : A) := (gaps S x).filter fun g=>g.1=p ∨ g.2=p

lemma card_incident_le (S : Finset A) {x : A→ℤ} (hx : Function.Injective x) (p : A) : (incident S x p).card ≤ 2 := by
  rw [incident,Finset.filter_or]
  apply (card_union_le ..).trans
  suffices ∀ f : A×A → A, Set.InjOn f (gaps S x : Set _) → ((gaps S x).filter (fun g=>f g=p)).card ≤ 1 by
    have hf := this _ (gaps_fst_inj hx); have hs := this _ (gaps_snd_inj hx); omega
  intro f hf
  apply card_le_one.mpr
  intro a ha b hb
  exact hf (mem_filter.mp ha).1 (mem_filter.mp hb).1 ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

lemma card_gained_le (S : Finset A) {x y : A→ℤ} (hx : Function.Injective x) (hy : Function.Injective y) :
    ((gaps S y) \ (gaps S x)).card ≤ 4*(invs S x y).card := by
  let I := invs S x y
  let inc := incident S y
  have sub : (gaps S y) \ (gaps S x) ⊆ I.biUnion (fun h=>inc h.1 ∪ inc h.2) := by
    rintro ⟨a,b⟩ hg
    obtain ⟨hyab,hxab⟩ := mem_sdiff.mp hg
    obtain ⟨ha,hb,hab,hn⟩ := mem_gaps.mp hyab
    have hne : a ≠ b := fun e=> (ne_of_lt hab) (congrArg y e)
    have hh {u v} (hrev : (u,v) ∈ I) (hf : a=u ∨ b=u ∨ a=v ∨ b=v) : (a,b) ∈ I.biUnion (fun h=>inc h.1 ∪ inc h.2) := by
      apply mem_biUnion.mpr; refine ⟨(u,v),hrev,?_⟩
      simp only [mem_union,inc,incident,Finset.mem_filter,hyab,true_and]
      tauto
    by_cases horder : x a < x b
    · have hmore : ∃ c ∈ S, btw x (a,b) c := by simpa [mem_gaps,ha,hb,horder] using hxab
      obtain ⟨c,hc,hu,hv⟩ := hmore
      have hca : c ≠ a := fun e => (ne_of_lt hu) (congrArg x e.symm)
      have hcb : b ≠ c := fun e => (ne_of_lt hv) (congrArg x e.symm)
      rcases lt_or_gt_of_ne (hy.ne hca) with hleft | hright
      · exact hh (mem_invs.mpr ⟨ha,hc,hu,hleft⟩) (Or.inl rfl)
      · have h' : y b < y c := (lt_of_le_of_ne (le_of_not_gt (fun h=>hn c hc ⟨hright,h⟩)) (hy.ne hcb))
        exact hh (mem_invs.mpr ⟨hc,hb,hv,h'⟩) (Or.inr (Or.inr (Or.inr rfl)))
    · exact hh (mem_invs.mpr ⟨hb,ha,lt_of_le_of_ne (le_of_not_gt horder) (hx.ne hne.symm),hab⟩) (Or.inr (Or.inl rfl))
  apply (card_le_card sub).trans card_biUnion_le |>.trans
  calc ∑ i ∈ I, (inc i.1 ∪ inc i.2).card ≤ ∑ _ ∈ I, 4 := sum_le_sum fun i _ =>
             (card_union_le ..).trans (by have h := card_incident_le S hy i.1; have h' := card_incident_le S hy i.2; dsimp [inc]; omega)
       _ = _ := by simp [I,mul_comm]

def starts (S : Finset A) (x : ℕ → A → ℤ) (t : ℕ) :=
  if t=0 then gaps S (x t) else gaps S (x t) \ gaps S (x (t-1))

lemma sum_card_invs_le (S : Finset A) (x : ℕ → A → ℤ) (N D : ℕ)
    (hflip : ∀ a ∈ S, ∀ b ∈ S, ((range N).filter (fun k=>x k a < x k b ∧ x (k+1) b < x (k+1) a)).card ≤ D) :
    ∑ k ∈ range N, (invs S (x k) (x (k+1))).card ≤ S.card^2*D := by
  classical
  let R (k : ℕ) (g : A×A) := x k g.1 < x k g.2 ∧ x (k+1) g.2 < x (k+1) g.1
  change ∑ k ∈ range N, ((S×ˢS).bipartiteAbove R k).card ≤ _
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  apply (sum_le_sum (g := fun _=>D) (s:=S×ˢS) fun g hg=>?_).trans_eq
  · simp [pow_two]
  · exact hflip _ (mem_product.mp hg).1 _ (mem_product.mp hg).2

lemma card_starts_total_le (S : Finset A) (x : ℕ → A → ℤ) (N D : ℕ) (hx : ∀ t, Function.Injective (x t))
    (hflip : ∀ a ∈ S, ∀ b ∈ S, ((range N).filter (fun k=>x k a < x k b ∧ x (k+1) b < x (k+1) a)).card ≤ D) :
    ∑ k ∈ range (N+1), (starts S x k).card ≤ S.card + 4*S.card^2*D := by
  rw [sum_range_succ']
  simp only [starts,add_tsub_cancel_right,Nat.add_one_ne_zero,↓reduceIte]
  have step := sum_le_sum (s:=range N) fun t _ => card_gained_le S (hx t) (hx (t+1))
  rw [←mul_sum] at step
  linarith [Nat.mul_le_mul_left 4 (sum_card_invs_le S x N D hflip), card_gaps_le S (hx 0)]

section Keys
variable [Fintype A] [LinearOrder A]

def interior (x : A→ℤ) (g : A×A) : Finset A := univ.filter (btw x g)

def picked : Option A → Finset A
| none => ∅
| some a => {a}

/-- The labels forbidden so that the chosen member remains the first blocker. -/
def priorityAvoid (F : Finset A) : Option A → Finset A
| none => F
| some a => F.filter (· < a)

def isPick (R F : Finset A) : Option A → Prop
| none => Disjoint R F
| some a => a ∈ R ∧ a ∈ F ∧ ∀ b ∈ R, b ∈ F → a ≤ b

lemma isPick_iff (R F : Finset A) (o : Option A) : isPick R F o ↔
    picked o ⊆ R ∧ picked o ⊆ F ∧ Disjoint R (priorityAvoid F o) := by
  cases o with
  | none => simp [isPick,picked,priorityAvoid]
  | some a =>
    simp only [isPick,picked,priorityAvoid,singleton_subset_iff,disjoint_left,mem_filter]
    constructor
    · rintro ⟨ha,hf,h⟩; exact ⟨ha,hf,fun b hb hh=>(not_lt_of_ge (h b hb hh.1)) hh.2⟩
    · rintro ⟨ha,hf,h⟩; exact ⟨ha,hf,fun b hb hh=>le_of_not_gt (fun e=>h hb ⟨hh,e⟩)⟩

lemma isPick_unique {R F : Finset A} {a b : Option A} (h : isPick R F a) (h' : isPick R F b) : a=b := by
  cases a with
  | none => cases b with
    | none => rfl
    | some b => exact (Finset.disjoint_left.mp h h'.1 h'.2.1).elim
  | some a => cases b with
    | none => exact (Finset.disjoint_left.mp h' h.1 h.2.1).elim
    | some b => exact congrArg some (le_antisymm (h.2.2 b h'.1 h'.2.1) (h'.2.2 a h.1 h.2.1))

lemma exists_pick (R F : Finset A) : ∃ o, isPick R F o := by
  by_cases h : (R ∩ F).Nonempty
  · let a := (R ∩ F).min' h
    have ha : a ∈ R ∩ F := min'_mem ..
    exact ⟨some a,(mem_inter.mp ha).1,(mem_inter.mp ha).2,fun b hb hf=>min'_le _ _ (mem_inter.mpr ⟨hb,hf⟩)⟩
  · exact ⟨none,Finset.disjoint_left.mpr (fun _ ha hf=>h ⟨_,mem_inter.mpr ⟨ha,hf⟩⟩)⟩

structure Key (A : Type*) (N : ℕ) where
  g : A×A
  lo : Fin (N+1)
  hi : Fin (N+1)
  left : Option A
  right : Option A
  deriving DecidableEq,Fintype

namespace Key
variable {N : ℕ} (x : ℕ → A → ℤ) (t : Key A N)

def atInterval (k : ℕ) : Prop := (t.lo:ℕ) ≤ k ∧ k ≤ t.hi

def obstrL := if (t.lo:ℕ)=0 then ∅ else interior (x (t.lo-1 : ℕ)) t.g
def obstrR := if (t.hi:ℕ)=N then ∅ else interior (x (t.hi+1 : ℕ)) t.g

def D := ({t.g.1,t.g.2} : Finset A) ∪ picked t.left ∪ picked t.right

def L := (Finset.Icc (t.lo:ℕ) t.hi).biUnion (fun k=>interior (x k) t.g) ∪
  priorityAvoid (t.obstrL x) t.left ∪ priorityAvoid (t.obstrR x) t.right

def run (R : Finset A) : Prop := t.lo ≤ t.hi ∧
  (∀ k, t.atInterval k → t.g ∈ gaps R (x k)) ∧
  ((t.lo:ℕ)=0 ∨ t.g ∉ gaps R (x (t.lo-1 : ℕ))) ∧
  ((t.hi:ℕ)=N ∨ t.g ∉ gaps R (x (t.hi+1 : ℕ)))

def occurs (R : Finset A) : Prop := t.run x R ∧ isPick R (t.obstrL x) t.left ∧ isPick R (t.obstrR x) t.right

def valid := ∃ R, t.occurs x R

lemma card_D_le : t.D.card ≤ 4 := by
  have h (o : Option A) : (picked o).card ≤ 1 := by cases o <;> simp [picked]
  have h1 := card_union_le ({t.g.1,t.g.2}:Finset A) (picked t.left)
  have h2 := card_union_le (({t.g.1,t.g.2}:Finset A) ∪ picked t.left) (picked t.right)
  have h3 := Finset.card_le_two (a:=t.g.1) (b:=t.g.2)
  have hl := h t.left; have hr := h t.right
  dsimp [D]
  omega

lemma D_subset_iff (R : Finset A) : t.D ⊆ R ↔
  t.g.1 ∈ R ∧ t.g.2 ∈ R ∧ picked t.left ⊆ R ∧ picked t.right ⊆ R := by simp only [D, Finset.union_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff, and_assoc]

lemma disj_L_iff (R : Finset A) : Disjoint R (t.L x) ↔
  (∀ k, t.atInterval k → Disjoint R (interior (x k) t.g)) ∧
  Disjoint R (priorityAvoid (t.obstrL x) t.left) ∧ Disjoint R (priorityAvoid (t.obstrR x) t.right) := by
  simp [L, Finset.disjoint_biUnion_right, atInterval]

lemma mem_iff {R : Finset A} {g : A×A} {z : A→ℤ} : g ∈ gaps R z ↔
    g.1 ∈ R ∧ g.2 ∈ R ∧ z g.1 < z g.2 ∧ Disjoint R (interior z g) := by
  rcases g with ⟨a,b⟩; simp [mem_gaps,interior,Finset.disjoint_left]

lemma occurs_impl {R : Finset A} (h : t.occurs x R) : t.D ⊆ R ∧ Disjoint R (t.L x) := by
  obtain ⟨⟨hth,hts,_,_⟩,hl,hr⟩ := h
  have z0 := mem_iff.mp (hts t.lo ⟨le_rfl,hth⟩)
  rw [isPick_iff] at hl hr
  exact ⟨(t.D_subset_iff _).mpr ⟨z0.1,z0.2.1,hl.1,hr.1⟩,
    (t.disj_L_iff _ _).mpr ⟨fun k hk => (mem_iff.mp (hts k hk)).2.2.2,hl.2.2,hr.2.2⟩⟩

lemma disjoint_D_L (ht : t.valid x) : Disjoint t.D (t.L x) := by
  obtain ⟨R,hR⟩ := ht
  have h := t.occurs_impl x hR
  exact h.2.mono_left h.1

lemma eq_none_iff {R F : Finset A} {o : Option A} (ho : isPick R F o) : o=none ↔ Disjoint R F := by
  cases o with
  | none => exact ⟨fun _=>ho,fun _=>rfl⟩
  | some a => exact ⟨by simp,fun h=>(disjoint_left.mp h ho.1 ho.2.1).elim⟩

lemma occurs_iff {R : Finset A} (ht : t.valid x) : t.occurs x R ↔ t.D ⊆ R ∧ Disjoint R (t.L x) := by
  refine ⟨t.occurs_impl _,?_⟩
  obtain ⟨R₀,⟨⟨hle,hall,hlb,hrb⟩,hl₀,hr₀⟩⟩ := ht
  rintro ⟨hD,hL⟩
  obtain ⟨hl,hr,hsl,hsr⟩ := (t.D_subset_iff _).mp hD
  obtain ⟨hd,hdl,hdr⟩ := (t.disj_L_iff _ _).mp hL
  have hpl := (isPick_iff R _ _).mpr ⟨hsl,((isPick_iff ..).mp hl₀).2.1,hdl⟩
  have hpr := (isPick_iff R _ _).mpr ⟨hsr,((isPick_iff ..).mp hr₀).2.1,hdr⟩
  refine ⟨⟨hle,fun k hk=>mem_iff.mpr ⟨hl,hr,(mem_iff.mp (hall k hk)).2.2.1, hd k hk⟩,?_,?_⟩,hpl,hpr⟩
  · rcases hlb with he|hn
    · exact Or.inl he
    · by_cases hlo : (t.lo:ℕ)=0
      · exact Or.inl hlo
      · right; intro hg
        have he' : Disjoint R (t.obstrL x) := by simpa [obstrL,hlo] using (mem_iff.mp hg).2.2.2
        have hdis := (eq_none_iff hl₀).mp ((eq_none_iff hpl).mpr he')
        have hh := mem_iff.mp (hall t.lo ⟨le_rfl,hle⟩)
        apply hn <| mem_iff.mpr ⟨hh.1,hh.2.1,(mem_iff.mp hg).2.2.1,by simpa [obstrL,hlo] using hdis⟩
  · rcases hrb with he|hn
    · exact Or.inl he
    · by_cases htop : (t.hi:ℕ)=N
      · exact Or.inl htop
      · right; intro hg
        have he' : Disjoint R (t.obstrR x) := by simpa [obstrR,htop] using (mem_iff.mp hg).2.2.2
        have hdis := (eq_none_iff hr₀).mp ((eq_none_iff hpr).mpr he')
        have hh := mem_iff.mp (hall t.lo ⟨le_rfl,hle⟩)
        apply hn <| mem_iff.mpr ⟨hh.1,hh.2.1,(mem_iff.mp hg).2.2.1,by simpa [obstrR,htop] using hdis⟩

lemma mem_starts {R : Finset A} (ht : t.run x R) : t.g ∈ starts R x t.lo := by
  have hg := ht.2.1 t.lo ⟨le_rfl,ht.1⟩
  by_cases h : (t.lo:ℕ)=0
  · simpa [starts,h] using hg
  · simpa [starts,h] using mem_sdiff.mpr ⟨hg,ht.2.2.1.resolve_left h⟩

lemma start_inj {R : Finset A} {u v : Key A N} (hu : u.occurs x R) (hv : v.occurs x R)
    (hg : u.g=v.g) (hl : u.lo=v.lo) : u=v := by
  have aux {u v : Key A N} (hu : u.run x R) (hv : v.run x R) (hg : u.g=v.g) (hl : u.lo=v.lo) : v.hi ≤ u.hi := by
    by_contra! hh
    have hnot : (u.hi:ℕ) ≠ N := by have hh' : (u.hi:ℕ)<(v.hi:ℕ) := hh; omega
    apply (hu.2.2.2.resolve_left hnot)
    rw [hg]; apply hv.2.1
    constructor
    · rw [←hl]; exact Nat.le_succ_of_le hu.1
    · exact hh
  have hr := le_antisymm (aux hv.1 hu.1 hg.symm hl.symm) (aux hu.1 hv.1 hg hl)
  have l := isPick_unique hu.2.1 (show isPick R (u.obstrL x) v.left from (by simpa [obstrL,hg,hl] using hv.2.1))
  have r := isPick_unique hu.2.2 (show isPick R (u.obstrR x) v.right from (by simpa [obstrR,hg,hr] using hv.2.2))
  cases u; cases v; simp_all

/-- Every adjacent gap at every sweep position extends to a canonical present cell. -/
lemma extends_to_key (R : Finset A) {k : ℕ} (hk : k ≤ N) {g : A×A} (hg : g ∈ gaps R (x k)) :
    ∃ t : Key A N, t.occurs x R ∧ t.g=g ∧ t.atInterval k := by
  classical
  let G (j : ℕ) := g ∈ gaps R (x j)
  have existslo : ∃ i, i ≤ k ∧ ∀ j, i ≤ j → j ≤ k → G j := ⟨k,le_rfl,fun j a b=>by simpa [le_antisymm b a,G] using hg⟩
  let lo := Nat.find existslo
  obtain ⟨hlk,hleft⟩ := Nat.find_spec existslo
  have hstopl : lo=0 ∨ ¬G (lo-1) := by
    by_cases h : lo=0
    · exact Or.inl h
    · right; intro hbad; apply Nat.find_min existslo (show lo-1 < lo by omega)
      refine ⟨by omega,fun j hj hj' =>?_⟩
      by_cases hle : lo ≤ j
      · exact hleft j hle hj'
      · simpa [show j=lo-1 by omega] using hbad
  let B := (range (N+1)).filter fun i => k ≤ i ∧ ∀ j ∈ Icc k i, G j
  have hkin : k ∈ B := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk), le_rfl, ?_⟩
    intro j hj
    have e := le_antisymm (mem_Icc.mp hj).2 (mem_Icc.mp hj).1
    simpa [e,G] using hg
  let hi := B.max' ⟨k,hkin⟩
  have hhB : hi ∈ B := max'_mem ..
  have hihi : hi ≤ N := by have := mem_range.mp (mem_filter.mp hhB).1; omega
  have hkh : k ≤ hi := (mem_filter.mp hhB).2.1
  have hrj := (mem_filter.mp hhB).2.2
  have hstopr : hi=N ∨ ¬G (hi+1) := by
    by_cases h : hi=N
    · exact Or.inl h
    · right; intro hbad
      have hin : hi+1 ∈ B := by
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, fun j hj =>?_⟩
        have hj' := mem_Icc.mp hj
        by_cases hle : j ≤ hi
        · exact hrj _ (mem_Icc.mpr ⟨hj'.1,hle⟩)
        · rwa [show j=hi+1 by omega]
      have : hi+1 ≤ hi := le_max' _ _ hin; omega
  let base : Key A N := ⟨g,⟨lo,by omega⟩,⟨hi,by omega⟩,none,none⟩
  obtain ⟨l,hl⟩ := exists_pick R (base.obstrL x)
  obtain ⟨r,hr⟩ := exists_pick R (base.obstrR x)
  refine ⟨{base with left:=l, right:=r},⟨⟨?_,?_,hstopl,hstopr⟩,hl,hr⟩,rfl,hlk,hkh⟩
  · show lo ≤ hi; omega
  · rintro j ⟨(hj:lo≤j),(hj':j≤hi)⟩
    by_cases h : j ≤ k
    · exact hleft j hj h
    · exact hrj j (mem_Icc.mpr ⟨by omega,hj'⟩)

end Key
/-- Contiguous incident blocks at a marked crossing cannot be split by a sample
that misses all labels of the block. -/
lemma encloses (x : A→ℤ) (hx : Function.Injective x) (S H : Finset A) (p : A) (hp : p∈H)
    (hD : Disjoint S H) (hbelow : ∃ a ∈ S, x a < x p) (habove : ∃ a ∈ S, x p < x a)
    (hc : ∀ a ∈ H, ∀ b ∈ H, ∀ r, x a < x r → x r < x b → r ∈ H) :
    ∃ g ∈ gaps S x, ∀ r ∈ H, btw x g r := by
  let B := S.filter (fun a=>x a < x p)
  let C := S.filter (fun a=>x p < x a)
  obtain ⟨b,hb,hbm⟩ := exists_max_image B x (by obtain ⟨a,ha,h⟩:=hbelow; exact ⟨a,mem_filter.mpr ⟨ha,h⟩⟩)
  obtain ⟨c,hc',hcm⟩ := exists_min_image C x (by obtain ⟨a,ha,h⟩:=habove; exact ⟨a,mem_filter.mpr ⟨ha,h⟩⟩)
  obtain ⟨hbS,hbp⟩ := mem_filter.mp hb
  obtain ⟨hcS,hcp⟩ := mem_filter.mp hc'
  have hbn := Finset.disjoint_left.mp hD hbS
  have hcn := Finset.disjoint_left.mp hD hcS
  refine ⟨(b,c), mem_gaps.mpr ⟨hbS,hcS,hbp.trans hcp,?_⟩,?_⟩
  · rintro r hrS ⟨hbr,hrc⟩
    have hrne : x r ≠ x p := hx.ne (fun he=>Finset.disjoint_left.mp hD hrS (he ▸ hp))
    rcases lt_or_gt_of_ne hrne with h | h
    · exact hbr.not_ge (hbm r (mem_filter.mpr ⟨hrS,h⟩))
    · exact hrc.not_ge (hcm r (mem_filter.mpr ⟨hrS,h⟩))
  · intro r hr
    refine ⟨?_,?_⟩
    · by_contra! h
      have hne : x r ≠ x b := hx.ne (fun he=>hbn (he ▸ hr))
      exact hbn (hc r hr p hp b (lt_of_le_of_ne h hne) hbp)
    · by_contra! h
      have hne : x c ≠ x r := hx.ne (fun he=>hcn (he.symm ▸ hr))
      exact hcn (hc p hp r hr c hcp (lt_of_le_of_ne h hne))

/-- Cells reachable under some sample after fixed sentinel labels are always
added. Defined as a subtype of the finite key universe. -/
def Cell (N : ℕ) (x : ℕ→A→ℤ) (G : Finset A) :=
  {t : Key A N // ∃ R, G ⊆ R ∧ t.occurs x R}

noncomputable instance {N : ℕ} {x : ℕ→A→ℤ} {G : Finset A} : Fintype (Cell N x G) := by
  classical
  unfold Cell
  infer_instance

namespace Cell
variable {N : ℕ} {x : ℕ→A→ℤ} {G : Finset A}

def defs (t : Cell N x G) := t.1.D \ G
def conflicts (t : Cell N x G) := t.1.L x

def appears (t : Cell N x G) (R : Finset A) := t.defs ⊆ R ∧ Disjoint R t.conflicts
instance (t : Cell N x G) (R : Finset A) : Decidable (t.appears R) := inferInstanceAs (Decidable (_ ∧ _))

lemma defs_disjoint (t : Cell N x G) : Disjoint t.defs t.conflicts := by
  obtain ⟨S,_,hs⟩ := t.2
  exact (t.1.disjoint_D_L x ⟨S,hs⟩).mono_left (Finset.sdiff_subset)

lemma card_defs_le (t : Cell N x G) : t.defs.card ≤ 4 := (card_le_card sdiff_subset).trans t.1.card_D_le

lemma appears_iff (t : Cell N x G) (R : Finset A) : t.appears R ↔ t.1.occurs x (R ∪ G) := by
  obtain ⟨S,hs,ho⟩ := t.2
  have hL : Disjoint G (t.1.L x) := (t.1.occurs_impl x ho).2.mono_left hs
  rw [t.1.occurs_iff x ⟨S,ho⟩]
  classical
  simp [appears,defs,conflicts,Finset.disjoint_union_left,hL]; grind

lemma card_appears_le (R : Finset A) (D : ℕ) (hx : ∀ k, Function.Injective (x k))
    (hflip : ∀ a ∈ R ∪ G, ∀ b ∈ R ∪ G,
      ((range N).filter (fun k=>x k a < x k b ∧ x (k+1) b < x (k+1) a)).card ≤ D) :
    (univ.filter (fun t : Cell N x G=> t.appears R)).card ≤ (R∪G).card + 4*(R∪G).card^2*D := by
  classical
  let f : Cell N x G → Σ _ : ℕ, A×A := fun t=>⟨t.1.lo.val,t.1.g⟩
  have bound : (univ.filter (fun t : Cell N x G=> t.appears R)).card ≤
      ((range (N+1)).sigma (starts (R∪G) x)).card := by
    apply card_le_card_of_injOn f
    · intro t ht
      exact mem_sigma.mpr ⟨mem_range.mpr t.1.lo.isLt,t.1.mem_starts x ((t.appears_iff _).mp (mem_filter.mp ht).2).1⟩
    · intro t ht u hu h
      have h1 := congrArg Sigma.fst h
      have h2 := congrArg (fun p : Σ _ : ℕ, A×A => p.2) h
      apply Subtype.ext
      exact Key.start_inj x ((t.appears_iff _).mp (mem_filter.mp ht).2) ((u.appears_iff _).mp (mem_filter.mp hu).2) h2 (Fin.ext h1)
  rw [Finset.card_sigma] at bound
  exact bound.trans (card_starts_total_le _ x N D hx hflip)

/-- A marked block entirely inside this run contributes a local crossing mass. -/
def covers (t : Cell N x G) (k : ℕ) (H : Finset A) : Prop :=
  t.1.atInterval k ∧ ∀ p∈H, btw (x k) t.1.g p

lemma subset_conflicts {t : Cell N x G} {k : ℕ} {H : Finset A} (h : t.covers k H) : H ⊆ t.conflicts := by
  intro p hp
  apply mem_union_left
  apply mem_union_left
  exact mem_biUnion.mpr ⟨k,mem_Icc.mpr h.1, mem_filter.mpr ⟨mem_univ _,h.2 _ hp⟩⟩

lemma exists_cover (R H : Finset A) (k : ℕ) (hk : k ≤ N) (hx : Function.Injective (x k))
    (p : A) (hp : p ∈ H) (hD : Disjoint R H) (hG : Disjoint G H)
    (hbelow : ∃ a ∈ G, x k a < x k p) (habove : ∃ a ∈ G, x k p < x k a)
    (hc : ∀ a ∈ H, ∀ b ∈ H, ∀ r, x k a < x k r → x k r < x k b → r ∈ H) :
    ∃ t : Cell N x G, t.appears R ∧ t.covers k H := by
  obtain ⟨l,hl,hl'⟩ := hbelow; obtain ⟨r,hr,hr'⟩ := habove
  obtain ⟨g,hg,hg'⟩ := encloses _ hx (R∪G) H p hp (Finset.disjoint_union_left.mpr ⟨hD,hG⟩)
    ⟨l,mem_union_right _ hl,hl'⟩ ⟨r,mem_union_right _ hr,hr'⟩ hc
  obtain ⟨key,hkey,he,hj⟩ := Key.extends_to_key x (R∪G) hk hg
  let t : Cell N x G := ⟨key,R∪G,Finset.subset_union_right,hkey⟩
  exact ⟨t,(appears_iff t _).mpr hkey, hj,he ▸ hg'⟩

variable {Q : Type*} [Fintype Q]
noncomputable def marks (t : Cell N x G) (k : Q→ℕ) (H : Q→Finset A) : Finset Q := by
  classical
  exact univ.filter (fun q=> t.covers (k q) (H q))

lemma mem_marks {t : Cell N x G} {k : Q→ℕ} {H : Q→Finset A} {q : Q} : q ∈ t.marks k H ↔ t.covers (k q) (H q) := by
  classical
  simp [marks]

lemma marks_sq_le (t : Cell N x G) (k : Q→ℕ) (H : Q→Finset A)
    (hp : ∀ q, 2 ≤ (H q).card)
    (hcap : ∀ a b, a ≠ b → (univ.filter (fun q=>a∈H q ∧ b∈H q)).card ≤ 2) :
    (t.marks k H).card ≤ t.conflicts.card^2 := by
  classical
  let L := t.conflicts
  let M := t.marks k H
  let R (q : Q) (g : A×A) := g.1 ≠ g.2 ∧ g.1∈H q ∧ g.2∈H q
  have ha (q) (hq : q∈M) : 2 ≤ ((L ×ˢ L).bipartiteAbove R q).card := by
    obtain ⟨a,ha,b,hb,hne⟩ := Finset.one_lt_card.mp (hp q)
    have hu := subset_conflicts (mem_marks.mp hq)
    apply Finset.one_lt_card.mpr
    exact ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨hu ha,hu hb⟩,hne,ha,hb⟩,
      (b,a),mem_filter.mpr ⟨mem_product.mpr ⟨hu hb,hu ha⟩,hne.symm,hb,ha⟩,
      fun he => hne (congrArg Prod.fst he)⟩
  have hb (g : A×A) (_ : g∈L ×ˢ L) : (M.bipartiteBelow R g).card ≤ 2 := by
    by_cases hne : g.1=g.2
    · simp [bipartiteBelow, R, hne]
    · apply (Finset.card_le_card _).trans (hcap _ _ hne)
      intro q hq
      exact mem_filter.mpr ⟨mem_univ _, (show R q g from (mem_filter.mp hq).2).2⟩
  have h := card_mul_le_card_mul R ha hb
  rw [card_product] at h
  change M.card ≤ L.card^2
  rw [pow_two]
  omega

set_option maxHeartbeats 1500000 in
lemma sample_cover (k : Q→ℕ) (H : Q→Finset A) (hk : ∀ q,k q ≤ N)
    (hx : ∀ j, Function.Injective (x j)) (p : Q→A) (hp : ∀ q,p q ∈ H q) (hG : ∀ q, Disjoint G (H q))
    (hbelow : ∀ q, ∃ a ∈ G, x (k q) a < x (k q) (p q)) (habove : ∀ q,∃ a ∈ G, x (k q) (p q) < x (k q) a)
    (hc : ∀ q, ∀ a ∈ H q, ∀ b ∈ H q, ∀ r, x (k q) a < x (k q) r → x (k q) r < x (k q) b → r ∈ H q)
    (R : Finset A) : (∑ q : Q, if Disjoint R (H q) then 1 else 0 : ℝ) ≤
      ∑ t : Cell N x G, if t.appears R then ((t.marks k H).card:ℝ) else 0 := by
  classical
  let V := univ.filter (fun q:Q=>Disjoint R (H q))
  let T := univ.filter (fun t:Cell N x G=>t.appears R)
  have h : V ⊆ T.biUnion (fun t=>t.marks k H) := by
    intro q hq
    obtain ⟨t,ht,hcov⟩ := exists_cover R (H q) _ (hk q) (hx _) _ (hp q) (mem_filter.mp hq).2 (hG q) (hbelow q) (habove q) (hc q)
    exact mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩,mem_marks.mpr hcov⟩
  rw [Finset.sum_boole, ←Finset.sum_filter]
  exact_mod_cast (Finset.card_le_card h).trans (Finset.card_biUnion_le (s:=T) (t:=fun t : Cell N x G=>t.marks k H))

lemma sample_count (R : Finset A) (D : ℕ) (hx : ∀ k, Function.Injective (x k))
    (hflip : ∀ a ∈ R ∪ G, ∀ b ∈ R ∪ G,
      ((range N).filter (fun k=>x k a < x k b ∧ x (k+1) b < x (k+1) a)).card ≤ D)
    (hG : G.card ≤ 2) : (∑ t : Cell N x G, if t.appears R then 1 else 0 : ℝ) ≤
      (18:ℝ)*(D+1)*(1+R.card)^2 := by
  rw [Finset.sum_boole]
  have h₀ := card_appears_le (N:=N) R D hx hflip
  have h₁ := (card_union_le R G).trans (Nat.add_le_add_left hG _)
  have h₂ : (R∪G).card^2 ≤ (R.card+2)^2 := Nat.pow_le_pow_left h₁ _
  exact_mod_cast (show (univ.filter (fun t : Cell N x G=>t.appears R)).card ≤
      18*(D+1)*(1+R.card)^2 by
    apply h₀.trans
    calc _ ≤ (R.card+2) + 4*(R.card+2)^2 *D := by gcongr
         _ ≤ _ := by ring_nf; omega)

end Cell

end Keys
end Erdos104.Sweep

#print axioms Erdos104.Sweep.Cell.defs_disjoint
#print axioms Erdos104.Sweep.Cell.marks_sq_le
#print axioms Erdos104.Sweep.Cell.sample_cover
#print axioms Erdos104.Sweep.Cell.sample_count
