import Submission.E713.LatinInput

/-! # Joins and meets of a quadrangle in the ordinary bipartite double cover

Labels 0–6 are points, 7–12 are sides, and 13–15 are diagonal joins. They
all take values in the *same* vertex type. In particular, projecting a copy
requires a freshness check across the two colors as well as within each color.
-/
namespace E713.Frame
open SimpleGraph
open scoped Classical
abbrev R := Fin 16
abbrev Base (V : Type*) := Fin 4 → V

def pt (i : Fin 7) : R := ⟨i, by omega⟩
def ln (j : Fin 9) : R := ⟨7 + j, by omega⟩
def bp (i : Fin 4) : R := ⟨i, by omega⟩
def lhs : Fin 12 → R := ![0,2,0,1,0,1,7,9,11,4,4,5]
def rhs : Fin 12 → R := ![1,3,2,3,3,2,8,10,12,5,6,6]
def out : Fin 12 → R := ![7,8,9,10,11,12,4,5,6,13,14,15]

def Link (k : ℕ) (x y : R) : Prop := ∃ t : Fin 12, t.val < k ∧
  ((x = out t ∧ (y = lhs t ∨ y = rhs t)) ∨ (y = out t ∧ (x = lhs t ∨ x = rhs t)))
instance (k : ℕ) (x y : R) : Decidable (Link k x y) := inferInstanceAs (Decidable (∃ _, _))

variable {V : Type*} (G : SimpleGraph V)
def Joined (x y : V) := x ≠ y ∧ ∃ z, G.Adj x z ∧ G.Adj y z
noncomputable def join (x y : V) := if h : ∃ z, G.Adj x z ∧ G.Adj y z then h.choose else x

theorem join_adj {x y : V} (h : Joined G x y) : G.Adj x (join G x y) ∧ G.Adj y (join G x y) := by
  simp only [join, dif_pos h.2]; exact h.2.choose_spec

noncomputable def label (b : Base V) : R → V :=
  let j := join G
  let u := j (b 0) (b 1); let v := j (b 2) (b 3)
  let w := j (b 0) (b 2); let t := j (b 1) (b 3)
  let s := j (b 0) (b 3); let r := j (b 1) (b 2)
  let x := j u v; let y := j w t; let z := j s r
  ![b 0,b 1,b 2,b 3,x,y,z,u,v,w,t,s,r,j x y,j x z,j y z]

@[simp] theorem label_base (b : Base V) (i : Fin 4) : label G b (bp i) = b i := by fin_cases i <;> rfl

theorem label_out (b : Base V) (t : Fin 12) :
    label G b (out t) = join G (label G b (lhs t)) (label G b (rhs t)) := by fin_cases t <;> rfl

def Valid (b : Base V) (k : ℕ) := ∀ t : Fin 12, t.val < k → Joined G (label G b (lhs t)) (label G b (rhs t))

theorem Valid.mono {b : Base V} {k k' : ℕ} (h : Valid G b k) (hle : k' ≤ k) : Valid G b k' :=
  fun t ht => h t (lt_of_lt_of_le ht hle)

theorem Valid.inc {b : Base V} {k : ℕ} (h : Valid G b k) {x y} (e : Link k x y) :
    G.Adj (label G b x) (label G b y) := by
  obtain ⟨t,ht,e⟩ := e
  have ha := join_adj G (h t ht)
  rw [← label_out] at ha
  rcases e with ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩
  exacts [ha.1.symm, ha.2.symm, ha.1, ha.2]

def SideDistinct (b : Base V) := ∀ i j : Fin 9, i.val < 6 → j.val < 6 → i ≠ j →
  label G b (ln i) ≠ label G b (ln j)

def Ready (b : Base V) := Valid G b 9 ∧ SideDistinct G b

def Fine (b : Base V) := Ready G b ∧ ∀ i j : Fin 7, i ≠ j →
  Joined G (label G b (pt i)) (label G b (pt j)) ∧ ¬ G.Adj (label G b (pt i)) (label G b (pt j))

variable {G} {b : Base V}
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private theorem side_link : ∀ (a : Fin 7) (l : Fin 9), l.val < 6 → incD a l → Link 9 (pt a) (ln l) := by decide

theorem Ready.inc (h : Ready G b) {a : Fin 7} {l : Fin 9} (hl : l.val < 6) (e : incD a l) :
    G.Adj (label G b (pt a)) (label G b (ln l)) := h.1.inc G (side_link a l hl e)

private theorem base_pairs : ∀ a c : Fin 7, a.val < 4 → c.val < 4 → a ≠ c →
    ∃ t : Fin 12, t.val < 6 ∧ ((lhs t = pt a ∧ rhs t = pt c) ∨ (lhs t = pt c ∧ rhs t = pt a)) := by decide

theorem Ready.base_ne (h : Ready G b) {a c : Fin 7} (ha : a.val < 4) (hc : c.val < 4) (hne : a ≠ c) :
    label G b (pt a) ≠ label G b (pt c) := by
  obtain ⟨t,ht,H⟩ := base_pairs a c ha hc hne
  have hn := (h.1 t (by omega)).1
  rcases H with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂] at hn
  exacts [hn, Ne.symm hn]

private theorem witness_base : ∀ (a : Fin 7) (l : Fin 9), a.val < 4 → l.val < 6 → ¬incD a l →
    ∃ (c : Fin 7) (k : Fin 9), c.val < 4 ∧ k.val < 6 ∧ a ≠ c ∧ l ≠ k ∧ incD c l ∧ incD c k ∧ incD a k := by decide

theorem Ready.base_off (h : Ready G b) (lin : Linear G) {a : Fin 7} {l : Fin 9} (ha : a.val < 4)
    (hl : l.val < 6) (he : ¬incD a l) : ¬G.Adj (label G b (pt a)) (label G b (ln l)) := by
  obtain ⟨c,k,hc,hk,hac,hlk,hcl,hck,hak⟩ := witness_base a l ha hl he
  intro e
  exact (lin e (h.inc hk hak) (h.inc hl hcl) (h.inc hk hck)).elim (h.base_ne ha hc hac) (h.2 l k hl hk hlk)

private theorem witness_diag_base : ∀ a x : Fin 7, a.val < 4 → 4 ≤ x.val →
    ∃ l : Fin 9, l.val < 6 ∧ incD x l ∧ ¬incD a l := by decide

theorem Ready.base_diag_ne (h : Ready G b) (lin : Linear G) {a x : Fin 7} (ha : a.val < 4) (hx : 4 ≤ x.val) :
    label G b (pt a) ≠ label G b (pt x) := by
  obtain ⟨l,hl,ex,ea⟩ := witness_diag_base a x ha hx
  intro he; exact h.base_off lin ha hl ea (he ▸ h.inc hl ex)

private theorem witness_diag : ∀ (x : Fin 7) (l : Fin 9), 4 ≤ x.val → l.val < 6 → ¬incD x l →
    ∃ (a : Fin 7) (k : Fin 9), a.val < 4 ∧ k.val < 6 ∧ l ≠ k ∧ incD a l ∧ incD a k ∧ incD x k := by decide

theorem Ready.off (h : Ready G b) (lin : Linear G) {x : Fin 7} {l : Fin 9}
    (hl : l.val < 6) (he : ¬incD x l) : ¬G.Adj (label G b (pt x)) (label G b (ln l)) := by
  by_cases hx : x.val < 4
  · exact h.base_off lin hx hl he
  obtain ⟨a,k,ha,hk,hlk,hal,hak,hxk⟩ := witness_diag x l (by omega) hl he
  intro e
  exact (lin (h.inc hl hal) (h.inc hk hak) e (h.inc hk hxk)).elim (h.base_diag_ne lin ha (by omega)) (h.2 l k hl hk hlk)

private theorem side_separates : ∀ a c : Fin 7, a ≠ c → ∃ l : Fin 9, l.val < 6 ∧ incD a l ∧ ¬incD c l := by decide

theorem Ready.point_inj (h : Ready G b) (lin : Linear G) : Function.Injective (fun a => label G b (pt a)) := by
  intro a c hac; by_contra hn
  obtain ⟨l,hl,ha,hc⟩ := side_separates a c hn
  change label G b (pt a) = label G b (pt c) at hac
  exact h.off lin hl hc (hac ▸ h.inc hl ha)

theorem Fine.valid (h : Fine G b) : Valid G b 12 := by
  intro t ht
  by_cases ht' : t.val < 9
  · exact h.1.1 t ht'
  have tab : ∀ t : Fin 12, 9 ≤ t.val → ∃ a c : Fin 7, a ≠ c ∧ lhs t = pt a ∧ rhs t = pt c := by decide
  obtain ⟨a,c,hac,h₁,h₂⟩ := tab t (by omega)
  rw [h₁,h₂]; exact (h.2 a c hac).1

private theorem all_link : ∀ (a : Fin 7) (l : Fin 9), incD a l → Link 12 (pt a) (ln l) := by decide

theorem Fine.inc (h : Fine G b) {a l} (e : incD a l) : G.Adj (label G b (pt a)) (label G b (ln l)) :=
  h.valid.inc G (all_link a l e)

private theorem extra_diag : ∀ k l : Fin 9, k.val < 6 → 6 ≤ l.val → ∃ x : Fin 7, incD x l ∧ ¬incD x k := by decide

theorem Fine.side_ne_join (h : Fine G b) (lin : Linear G) {k l : Fin 9} (hk : k.val < 6) (hl : 6 ≤ l.val) :
    label G b (ln k) ≠ label G b (ln l) := by
  obtain ⟨x,ex,nx⟩ := extra_diag k l hk hl
  intro he; exact h.1.off lin hk nx (he ▸ h.inc ex)

/-- A missing incidence between Z and XY would produce an ordinary *injective* copy. -/
theorem Fine.collinear (h : Fine G b) (lin : Linear G) (hf : D.Free G) :
    G.Adj (label G b (pt 6)) (label G b (ln 6)) := by
  by_contra nz
  let p := fun a => label G b (pt a)
  let l := fun k => label G b (ln k)
  have pi : Function.Injective p := h.1.point_inj lin
  have apart (k m : Fin 9) (hk : 6 ≤ k.val) (hm : 6 ≤ m.val) (ne : k ≠ m) : l k ≠ l m := by
    intro eq
    have cover : ∀ k m : Fin 9, 6 ≤ k.val → 6 ≤ m.val → k ≠ m → ∀ x : Fin 7, 4 ≤ x.val → incD x k ∨ incD x m := by decide
    have on (x : Fin 7) (hx : 4 ≤ x.val) : G.Adj (p x) (l k) := by
      rcases cover k m hk hm ne x hx with e|e
      · exact h.inc e
      · rw [eq]; exact h.inc e
    have ee : l k = l 6 := (lin (on 4 (by decide)) (h.inc (a := 4) (l := 6) (by decide))
      (on 5 (by decide)) (h.inc (a := 5) (l := 6) (by decide))).resolve_left (pi.ne (by decide))
    apply nz; change G.Adj (p 6) (l 6); rw [← ee]; exact on 6 (by decide)
  have li : Function.Injective l := by
    intro i j he; by_contra hn
    by_cases hi : i.val < 6 <;> by_cases hj : j.val < 6
    · exact h.1.2 i j hi hj hn he
    · exact h.side_ne_join lin hi (by omega) he
    · exact h.side_ne_join lin hj (by omega) he.symm
    · exact apart i j (by omega) (by omega) hn he
  have fresh (x k) : p x ≠ l k := by
    obtain ⟨a,ha⟩ := (show ∀ k : Fin 9, ∃ a, incD a k by decide) k
    intro he
    have e : G.Adj (p a) (p x) := he ▸ h.inc ha
    exact (h.2 a x (fun eq => e.ne (congrArg p eq))).2 e
  let f : Fin 7 ⊕ Fin 9 → V := Sum.elim p l
  apply hf
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · rintro (a|k) (c|j) e
    · exact False.elim e
    · exact h.inc e
    · exact (h.inc e).symm
    · exact False.elim e
  · rintro (a|k) (c|j) e
    exacts [congrArg Sum.inl (pi e), (fresh a j e).elim, (fresh c k e.symm).elim, congrArg Sum.inr (li e)]

end E713.Frame
