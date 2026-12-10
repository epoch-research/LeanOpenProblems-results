import Submission.Proof.F160Cleaning

/-! A globally injective ordered assembly, with one used-image set.
Two operation kinds: choose a compatible neighbor in a clean graph, or a
common neighbor in its frozen predecessor. Every prerequisite must already
be certified on earlier vertices. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
namespace F160.Assembly
open Finset Upper
open scoped Classical
attribute [local instance 2000] Upper.graphDecidable
universe u
variable {V : Type u} [Fintype V]

inductive Label where
  | e0 | e1 | e2 | r0 | r1
  deriving DecidableEq, Fintype

def edgeLabel (layer : Bool) : Label := if layer then .e1 else .e0
def nextLabel (layer : Bool) : Label := if layer then .e2 else .e1
def richLabel (layer : Bool) : Label := if layer then .r1 else .r0

noncomputable def relation (G0 G1 G2 : SimpleGraph V) : Label → V → V → Prop
  | .e0, a, b => G0.Adj a b
  | .e1, a, b => G1.Adj a b
  | .e2, a, b => G2.Adj a b
  | .r0, a, b => 160 ≤ codeg G0 a b
  | .r1, a, b => 160 ≤ codeg G1 a b

theorem relation_symm (G0 G1 G2 : SimpleGraph V) (l : Label) (a b : V) :
    relation G0 G1 G2 l a b → relation G0 G1 G2 l b a := by
  cases l <;> dsimp [relation]
  · exact SimpleGraph.Adj.symm
  · exact SimpleGraph.Adj.symm
  · exact SimpleGraph.Adj.symm
  · rw [codeg_comm G0 a b]; exact id
  · rw [codeg_comm G1 a b]; exact id

inductive Op (n : ℕ) where
  | common (layer : Bool) (a b : Fin n)
  | wedge (layer : Bool) (p a c : Fin n)
  deriving DecidableEq

def Op.Before {n : ℕ} : Op n → ℕ → Prop
  | .common _ a b, i => a.val < i ∧ b.val < i
  | .wedge _ p a c, i => p.val < i ∧ a.val < i ∧ c.val < i

def Op.Ready {n : ℕ} (req : Label → Fin n → Fin n → Prop) : Op n → Prop
  | .common layer a b => req (richLabel layer) a b
  | .wedge layer p a c => req (nextLabel layer) p a ∧ req (nextLabel layer) p c

def Op.Output {n : ℕ} : Op n → Label → Fin n → Prop
  | .common layer a b, l, j => l = edgeLabel layer ∧ (j = a ∨ j = b)
  | .wedge layer p a c, l, j =>
      (l = nextLabel layer ∧ j = p) ∨ (l = richLabel layer ∧ (j = a ∨ j = c))

instance {n : ℕ} (o : Op n) (i : ℕ) : Decidable (o.Before i) := by
  cases o <;> dsimp [Op.Before] <;> infer_instance
instance {n : ℕ} (req : Label → Fin n → Fin n → Prop) [∀ l, DecidableRel (req l)] (o : Op n) :
    Decidable (o.Ready req) := by cases o <;> dsimp [Op.Ready] <;> infer_instance
instance {n : ℕ} (o : Op n) (l : Label) (j : Fin n) : Decidable (o.Output l j) := by
  cases o <;> dsimp [Op.Output] <;> infer_instance

/-- Every dependency is checked earlier in a single global vertex ordering. -/
structure BuildPlan (n m : ℕ) (req : Label → Fin n → Fin n → Prop) where
  op : Fin n → Op n
  symmetric : ∀ l a b, req l a b → req l b a
  loopless : ∀ l a, ¬req l a a
  before : ∀ i, m ≤ i.val → (op i).Before i.val
  ready : ∀ i, m ≤ i.val → (op i).Ready req
  output : ∀ i, m ≤ i.val → ∀ l j, j.val < i.val → req l i j → (op i).Output l j

/-- The two genuine local extension operations; every pool has160 choices.
The same forbidden set S includes all previously used physical roles. -/
theorem choose_op {n : ℕ} {G0 G1 G2 : SimpleGraph V}
    (h1 : CleanLevel G0 G1 160 320) (h2 : CleanLevel G1 G2 160 320)
    (f : Fin n → V) (o : Op n)
    (hr : o.Ready (fun l a b => relation G0 G1 G2 l (f a) (f b)))
    (S : Finset V) (hS : S.card < 160) :
    ∃ x, x ∉ S ∧ ∀ l j, o.Output l j → relation G0 G1 G2 l x (f j) := by
  cases o with
  | common layer a b =>
    cases layer
    · change 160 ≤ codeg G0 (f a) (f b) at hr
      obtain ⟨x,hx,hfresh⟩ := fresh_of_card (Upper.common G0 (f a) (f b)) S hr hS
      have he := (mem_common _ _ _ _).1 hx
      refine ⟨x,hfresh,?_⟩
      intro l j hout
      rcases hout with ⟨rfl, rfl | rfl⟩
      · exact he.1.symm
      · exact he.2.symm
    · change 160 ≤ codeg G1 (f a) (f b) at hr
      obtain ⟨x,hx,hfresh⟩ := fresh_of_card (Upper.common G1 (f a) (f b)) S hr hS
      have he := (mem_common _ _ _ _).1 hx
      refine ⟨x,hfresh,?_⟩
      intro l j hout
      rcases hout with ⟨rfl, rfl | rfl⟩
      · exact he.1.symm
      · exact he.2.symm
  | wedge layer p a c =>
    cases layer
    · change G1.Adj (f p) (f a) ∧ G1.Adj (f p) (f c) at hr
      obtain ⟨x,hx,hfresh⟩ := fresh_of_card (compatiblePool G0 G1 160 (f p) (f a) (f c)) S
        (compatiblePool_card h1 le_rfl _ _ _ hr.1 hr.2) hS
      obtain ⟨hpx,hax,hcx⟩ := (mem_compatiblePool _ _ _ _ _ _ _).1 hx
      refine ⟨x,hfresh,?_⟩
      intro l j hout
      rcases hout with ⟨rfl,rfl⟩ | ⟨rfl,rfl | rfl⟩
      · exact hpx.symm
      · change 160 ≤ codeg G0 x _; rw [codeg_comm]; exact hax
      · change 160 ≤ codeg G0 x _; rw [codeg_comm]; exact hcx
    · change G2.Adj (f p) (f a) ∧ G2.Adj (f p) (f c) at hr
      obtain ⟨x,hx,hfresh⟩ := fresh_of_card (compatiblePool G1 G2 160 (f p) (f a) (f c)) S
        (compatiblePool_card h2 le_rfl _ _ _ hr.1 hr.2) hS
      obtain ⟨hpx,hax,hcx⟩ := (mem_compatiblePool _ _ _ _ _ _ _).1 hx
      refine ⟨x,hfresh,?_⟩
      intro l j hout
      rcases hout with ⟨rfl,rfl⟩ | ⟨rfl,rfl | rfl⟩
      · exact hpx.symm
      · change 160 ≤ codeg G1 x _; rw [codeg_comm]; exact hax
      · change 160 ≤ codeg G1 x _; rw [codeg_comm]; exact hcx

/-- General finite greedy realization theorem. The only extension premise is
one-step fresh choice; BuildPlan.realize below discharges it from actual pools. -/
theorem ordered_realization {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (req : Label → Fin n → Fin n → Prop)
    (hsym : ∀ l a b, req l a b → req l b a) (hloop : ∀ l a, ¬req l a a)
    (R : Label → V → V → Prop) (hRsym : ∀ l a b, R l a b → R l b a)
    (seed : Fin m → V) (hseed : Function.Injective seed)
    (hseedR : ∀ l a b, req l (a.castLE hmn) (b.castLE hmn) → R l (seed a) (seed b))
    (extend : ∀ i : Fin n, m ≤ i.val → ∀ f : Fin n → V,
      (∀ l a b, a.val < i.val → b.val < i.val → req l a b → R l (f a) (f b)) →
      ∀ S : Finset V, S.card ≤ i.val →
        ∃ x, x ∉ S ∧ ∀ l j, j.val < i.val → req l i j → R l x (f j)) :
    ∃ f : Fin n → V, Function.Injective f ∧
      (∀ l a b, req l a b → R l (f a) (f b)) ∧
      (∀ a : Fin m, f (a.castLE hmn) = seed a) := by
  let P (k : ℕ) : Prop := ∃ f : Fin n → V,
    (∀ a b, a.val < k → b.val < k → f a = f b → a = b) ∧
    (∀ l a b, a.val < k → b.val < k → req l a b → R l (f a) (f b)) ∧
    (∀ a : Fin m, f (a.castLE hmn) = seed a)
  have base : P m := by
    let f : Fin n → V := fun i => if h : i.val < m then seed ⟨i.val,h⟩ else seed ⟨0,hm⟩
    have hf (i : Fin n) (hi : i.val < m) : f i = seed ⟨i.val,hi⟩ := by simp [f,hi]
    refine ⟨f,?_,?_,?_⟩
    · intro a b ha hb he
      rw [hf a ha,hf b hb] at he
      exact Fin.ext (congrArg (fun z : Fin m => z.val) (hseed he))
    · intro l a b ha hb hreq
      rw [hf a ha,hf b hb]
      exact hseedR l ⟨a.val,ha⟩ ⟨b.val,hb⟩ hreq
    · intro a; exact hf _ a.isLt
  have step (k : ℕ) (hmk : m ≤ k) (hkn : k < n) (hPk : P k) : P (k+1) := by
    obtain ⟨f,hfi,hfr,hfs⟩ := hPk
    let i : Fin n := ⟨k,hkn⟩
    let S := (univ.filter (fun a : Fin n => a.val < k)).image f
    have hS : S.card ≤ i.val := by
      apply card_image_le.trans
      simp only [Fin.card_filter_val_lt]
      exact min_le_right _ _
    obtain ⟨x,hx,hnew⟩ := extend i hmk f hfr S hS
    let g := Function.update f i x
    have gi : g i = x := by simp [g]
    have go (a : Fin n) (ha : a ≠ i) : g a = f a := by simp [g,ha]
    have earlier (a : Fin n) (ha : a.val < k+1) (hne : a ≠ i) : a.val < k := by
      have hval : a.val ≠ k := fun h => hne (Fin.ext h)
      omega
    have memS (a : Fin n) (ha : a.val < k) : f a ∈ S :=
      mem_image_of_mem f (mem_filter.2 ⟨mem_univ a,ha⟩)
    refine ⟨g,?_,?_,?_⟩
    · intro a b ha hb he
      by_cases hai : a = i
      · subst a
        by_cases hbi : b = i
        · exact hbi.symm
        · rw [gi, go b hbi] at he
          exact (hx (he.symm ▸ memS b (earlier b hb hbi))).elim
      · by_cases hbi : b = i
        · subst b
          rw [go a hai,gi] at he
          exact (hx (he ▸ memS a (earlier a ha hai))).elim
        · rw [go a hai,go b hbi] at he
          exact hfi a b (earlier a ha hai) (earlier b hb hbi) he
    · intro l a b ha hb hreq
      by_cases hai : a = i
      · subst a
        by_cases hbi : b = i
        · subst b; exact (hloop l i hreq).elim
        · rw [gi,go b hbi]
          exact hnew l b (earlier b hb hbi) hreq
      · by_cases hbi : b = i
        · subst b
          rw [go a hai,gi]
          exact hRsym _ _ _ (hnew l a (earlier a ha hai) (hsym l a i hreq))
        · rw [go a hai,go b hbi]
          exact hfr l a b (earlier a ha hai) (earlier b hb hbi) hreq
    · intro a
      have hne : a.castLE hmn ≠ i := by intro he; have := congrArg Fin.val he; dsimp [i] at this; omega
      rw [go _ hne,hfs a]
  have all : ∀ k, m ≤ k → k ≤ n → P k := by
    intro k hmk
    induction k,hmk using Nat.le_induction with
    | base => intro _; exact base
    | succ k hmk ih => intro hkn; exact step k hmk (by omega) (ih (by omega))
  obtain ⟨f,hfi,hfr,hfs⟩ := all n hmn le_rfl
  exact ⟨f,fun a b he => hfi a b a.isLt b.isLt he,
    fun l a b h => hfr l a b a.isLt b.isLt h,hfs⟩

/-- Complete assembly from actual clean levels; no local extension or global
injectivity assumption remains here. -/
theorem BuildPlan.realize {n m : ℕ} {req : Label → Fin n → Fin n → Prop}
    (P : BuildPlan n m req) (hm : 0 < m) (hmn : m ≤ n) (hn : n ≤ 160)
    {G0 G1 G2 : SimpleGraph V}
    (h1 : CleanLevel G0 G1 160 320) (h2 : CleanLevel G1 G2 160 320)
    (seed : Fin m → V) (hseed : Function.Injective seed)
    (hseedR : ∀ l a b, req l (a.castLE hmn) (b.castLE hmn) →
      relation G0 G1 G2 l (seed a) (seed b)) :
    ∃ f : Fin n → V, Function.Injective f ∧
      (∀ l a b, req l a b → relation G0 G1 G2 l (f a) (f b)) ∧
      (∀ a : Fin m, f (a.castLE hmn) = seed a) := by
  apply ordered_realization hm hmn req P.symmetric P.loopless _ (relation_symm G0 G1 G2)
    seed hseed hseedR
  intro i hi f hfr S hS
  have hb := P.before i hi
  have hr := P.ready i hi
  have ready : (P.op i).Ready (fun l a b => relation G0 G1 G2 l (f a) (f b)) := by
    cases hop : P.op i with
    | common layer a b =>
      rw [hop] at hb hr
      exact hfr _ a b hb.1 hb.2 hr
    | wedge layer p a c =>
      rw [hop] at hb hr
      exact ⟨hfr _ p a hb.1 hb.2.1 hr.1,hfr _ p c hb.1 hb.2.2 hr.2⟩
  obtain ⟨x,hfresh,hout⟩ := choose_op h1 h2 f (P.op i) ready S (lt_of_le_of_lt hS (i.isLt.trans_le hn))
  exact ⟨x,hfresh,fun l j hj hreq => hout l j (P.output i hi l j hj hreq)⟩
end F160.Assembly
