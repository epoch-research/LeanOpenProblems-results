import FormalConjecturesUtil

/-! # Shared-frame patterns for the compiler -/
namespace Erdos713.WPattern
open SimpleGraph Finset Function
open scoped Classical
abbrev Pt (F : Type*) := F × F
variable {F : Type*} [Field F]
private def ev (l x : Pt F) : F := l.1*x.1 - x.2 - l.2
private def ori (x y z : Pt F) : F := (y.1-x.1)*(z.2-x.2) - (y.2-x.2)*(z.1-x.1)
private lemma fst_ne {x y l : Pt F} (hxy : x ≠ y) (hx : ev l x = 0) (hy : ev l y = 0) : x.1 ≠ y.1 := by
  intro h; apply hxy; refine Prod.ext h ?_
  unfold ev at hx hy; rw [h] at hx; linear_combination hy - hx
private lemma slope_ne {a b o : Pt F} (hab : a ≠ b) (ha : ev a o = 0) (hb : ev b o = 0) : a.1 - b.1 ≠ 0 := by
  intro h; apply hab; have h' := sub_eq_zero.mp h; refine Prod.ext h' ?_
  unfold ev at ha hb; rw [h'] at ha; linear_combination hb - ha
private lemma collinear {l x y z : Pt F} (h₁ : ev l x = 0) (h₂ : ev l y = 0) (h₃ : ev l z = 0) : ori x y z = 0 := by
  unfold ori ev at *; linear_combination (y.1-z.1)*h₁ + (z.1-x.1)*h₂ + (x.1-y.1)*h₃
/-- In any concurrent frame a transversal line equates three suitably rescaled intercepts. -/
private lemma triad {a b c o x y z l : Pt F}
    (hao : ev a o = 0) (hbo : ev b o = 0) (hco : ev c o = 0)
    (hax : ev a x = 0) (hby : ev b y = 0) (hcz : ev c z = 0)
    (hx : x ≠ o) (hy : y ≠ o) (hz : z ≠ o)
    (h1 : ev l x = 0) (h2 : ev l y = 0) (h3 : ev l z = 0) :
    (c.1-b.1)/(x.1-o.1) + (a.1-c.1)/(y.1-o.1) + (b.1-a.1)/(z.1-o.1) = 0 := by
  have nx := sub_ne_zero.mpr <| fst_ne hx hax hao
  have ny := sub_ne_zero.mpr <| fst_ne hy hby hbo
  have nz := sub_ne_zero.mpr <| fst_ne hz hcz hco
  have ox : x.2 = o.2 + a.1*(x.1-o.1) := by unfold ev at hao hax; linear_combination hao - hax
  have oy : y.2 = o.2 + b.1*(y.1-o.1) := by unfold ev at hbo hby; linear_combination hbo - hby
  have oz : z.2 = o.2 + c.1*(z.1-o.1) := by unfold ev at hco hcz; linear_combination hco - hcz
  have h := collinear h1 h2 h3
  unfold ori at h; rw [ox, oy, oz] at h
  field_simp [nx,ny,nz]; linear_combination h
def baseInc (i : Fin 11) (j : Fin 9) : Prop := j ∈ ![({0,1,2} : Finset (Fin 9)), {0,3,7}, {0,4,5}, {0,6,8}, {1,4,7}, {1,3,6}, {1,5,8}, {2,3,4}, {2,5,6}, {2,7}, {2,8}] i
private instance (i j) : Decidable (baseInc i j) := by unfold baseInc; infer_instance

variable (F) in
def polarity : SimpleGraph (Pt F) where
  Adj x y := x ≠ y ∧ x.2 + y.2 = x.1*y.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (add_comm ..).trans (h.2.trans (mul_comm ..))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma impossible [CharP F 2] (P : Fin 11 → Pt F) (L : Fin 9 → Pt F)
    (hP : Injective P) (hne : L 1 ≠ L 0) (I : ∀ i j, baseInc i j → ev (L j) (P i) = 0) : False := by
  let S (j : Fin 9) := (L j).1
  let T (i : Fin 11) := (P i).1 - (P 0).1
  let X (i : Fin 11) := (S 2 - S 1) / T i
  let Y (i : Fin 11) := (S 0 - S 2) / T i
  let Z (i : Fin 11) := (S 1 - S 0) / T i
  have hh (i j k : Fin 11) (l : Fin 9) (hi : baseInc i 0) (hj : baseInc j 1) (hk : baseInc k 2)
      (hi' : i ≠ 0) (hj' : j ≠ 0) (hk' : k ≠ 0) (hi'' : baseInc i l) (hj'' : baseInc j l) (hk'' : baseInc k l) :
      X i + Y j + Z k = 0 :=
    triad (I 0 0 (by decide)) (I 0 1 (by decide)) (I 0 2 (by decide)) (I i 0 hi) (I j 1 hj) (I k 2 hk)
       (hP.ne hi') (hP.ne hj') (hP.ne hk') (I i l hi'') (I j l hj'') (I k l hk'')
  have hxc : Z 9 + Z 10 = 0 := by
    let n2 := CharTwo.two_eq_zero (R:=F)
    linear_combination (norm := ring) hh 1 5 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      + hh 2 4 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      + hh 2 6 8 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      + hh 3 5 8 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      + hh 1 4 9 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      + hh 3 6 10 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      - (X 1 + X 2 + X 3 + Y 4 + Y 5 + Y 6 + Z 7 + Z 8) * n2
  have eqZ := CharTwo.add_eq_zero.mp hxc
  have ns : S 1 - S 0 ≠ 0 := slope_ne hne (I 0 1 (by decide)) (I 0 0 (by decide))
  have nt9 : T 9 ≠ 0 := sub_ne_zero.mpr (fst_ne (hP.ne (show (9 : Fin 11) ≠ 0 by decide)) (I 9 2 (by decide)) (I 0 2 (by decide)))
  have nt10 : T 10 ≠ 0 := sub_ne_zero.mpr (fst_ne (hP.ne (show (10 : Fin 11) ≠ 0 by decide)) (I 10 2 (by decide)) (I 0 2 (by decide)))
  change (S 1 - S 0) / T 9 = (S 1 - S 0) / T 10 at eqZ
  have ht : T 10 = T 9 := mul_left_cancel₀ ns ((div_eq_div_iff nt9 nt10).mp eqZ)
  apply fst_ne (hP.ne (show (10 : Fin 11) ≠ 9 by decide)) (I 10 2 (by decide)) (I 9 2 (by decide))
  exact sub_left_inj.mp ht

/-- Shape of parallel copies of the six-line swap, with a common origin and three shared axes. -/
abbrev Point (M : ℕ) := Unit ⊕ Fin M × Fin 10
abbrev Line (M : ℕ) := Fin 3 ⊕ Fin M × Fin 6
variable {M : ℕ}

def locP : Point M → Fin 11
  | .inl _ => 0
  | .inr (_,i) => i.succ

def locL : Line M → Fin 9
  | .inl j => Fin.castAdd 6 j
  | .inr (_,j) => Fin.natAdd 3 j

def inPoint (r : Fin M) : Fin 11 → Point M := Fin.cases (.inl ()) (fun i ↦ .inr (r,i))

def inLine (r : Fin M) : Fin 9 → Line M := fun k ↦ Fin.addCases (m:=3) (n:=6) (motive:=fun _ ↦ Line M) Sum.inl (fun j ↦ .inr (r,j)) k

@[simp] theorem locP_inPoint (r : Fin M) (i : Fin 11) : locP (inPoint r i) = i := by
  induction i using Fin.cases <;> rfl

@[simp] theorem locL_inLine (r : Fin M) (i : Fin 9) : locL (inLine r i) = i := by
  induction i using Fin.addCases (m:=3) (n:=6) <;> simp [inLine, locL]

theorem inPoint_injective (r : Fin M) : Injective (inPoint r) :=
  (show LeftInverse locP (inPoint r) from locP_inPoint _).injective

theorem inLine_injective (r : Fin M) : Injective (inLine r) :=
  (show LeftInverse locL (inLine r) from locL_inLine _).injective

/-- Incidences are joined to their own copy, except on the shared frame. -/
def Inc (x : Point M) (y : Line M) : Prop := baseInc (locP x) (locL y) ∧
  match x,y with
  | .inr (r,_), .inr (s,_) => r = s
  | _,_ => True

@[simp] theorem inc_in (r : Fin M) (i : Fin 11) (j : Fin 9) :
    Inc (inPoint r i) (inLine r j) ↔ baseInc i j := by
  have hc : match inPoint r i, inLine r j with
    | .inr (a,_), .inr (b,_) => a = b
    | _,_ => True := by
      induction i using Fin.cases <;> induction j using Fin.addCases (m:=3) (n:=6) <;>
        simp [inPoint, inLine]
  simp [Inc, hc]

/-- Required neighbor of every point-role, on a shared axis. -/
theorem point_supported (x : Point M) : ∃ a : Fin 3, Inc x (.inl a) := by
  rcases x with _|⟨r,i⟩
  · exact ⟨0, by exact ⟨show baseInc 0 0 by decide, trivial⟩⟩
  · have h : ∀ i : Fin 10, ∃ a : Fin 3, baseInc i.succ (a.castAdd 6) := by decide
    obtain ⟨a,ha⟩ := h i
    exact ⟨a,ha,trivial⟩

/-- Required neighbor of every line-role. -/
theorem line_supported (l : Line M) : ∃ x, Inc x l := by
  rcases l with a|⟨r,j⟩
  · have h : ∀ a : Fin 3, baseInc 0 (a.castAdd 6) := by decide
    exact ⟨.inl (), h a,trivial⟩
  · have h : ∀ j : Fin 6, ∃ i : Fin 10, baseInc i.succ (Fin.natAdd 3 j) := by decide
    obtain ⟨i,hi⟩ := h j
    exact ⟨.inr (r,i),hi,rfl⟩

private def firstPlain : Fin 11 → Fin 9 := ![0,3,4,6,4,3,5,3,5,7,8]
private def localSlot (i : Fin 11) (j : Fin 9) : Fin 3 :=
  if i=0 then ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩ else
    if j.val<3 then 0 else if j = firstPlain i then 1 else 2

private theorem localSlot_eq : ∀ (i : Fin 11) (j k : Fin 9),
    baseInc i j → baseInc i k → localSlot i j = localSlot i k → j = k := by decide

private theorem nonInc_plain_origin : ∀ (j : Fin 6), ¬baseInc 0 (Fin.natAdd 3 j) := by decide

def slot {m : ℕ} (hm : 3 ≤ m) (x : Point M) (y : Line M) : Fin m :=
  (localSlot (locP x) (locL y)).castLE hm

theorem slot_eq {m : ℕ} (hm : 3 ≤ m) {x : Point M} {y z : Line M} (h : Inc x y) (h' : Inc x z)
    (heq : slot hm x y = slot hm x z) : y = z := by
  have hh := localSlot_eq _ _ _ h.1 h'.1 (Fin.castLE_injective hm heq)
  cases y with
  | inl i =>
    cases z with
    | inl j => exact congrArg Sum.inl (Fin.castAdd_injective _ _ hh)
    | inr a => exact False.elim (by have := congrArg Fin.val hh; dsimp [locL] at this; omega)
  | inr a =>
    cases z with
    | inl j => exact False.elim (by have := congrArg Fin.val hh; dsimp [locL] at this; omega)
    | inr b =>
      have he : a.2 = b.2 := Fin.natAdd_injective _ _ hh
      cases x with
      | inl _ => exact False.elim (nonInc_plain_origin _ h.1)
      | inr u =>
        exact congrArg Sum.inr (Prod.ext (h.2.symm.trans h'.2) he)

private theorem unique_line {u v x y : Pt F} (h : x ≠ y)
    (hu : ev u x = 0) (hv : ev u y = 0) (hw : ev v x = 0) (hz : ev v y = 0) : u = v := by
  have hne := sub_ne_zero.mpr (fst_ne h hu hv)
  have he : (u.1-v.1)*(x.1-y.1)=0 := by
    unfold ev at *; linear_combination hu - hv - hw + hz
  have h' := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hne)
  refine Prod.ext h' ?_
  unfold ev at hu hw; rw [h'] at hu; linear_combination hw - hu

private theorem ev_of_adj {v x : Pt F} (h : (polarity F).Adj x v) : ev v x = 0 := by
  unfold ev; linear_combination -h.2

/-- C₄-free uniqueness form (`u`,`v` are the two possible common neighbors). -/
theorem polarity_codeg {u v x y : Pt F} (hne : x ≠ y)
    (hxu : (polarity F).Adj x u) (hyu : (polarity F).Adj y u)
    (hxv : (polarity F).Adj x v) (hyv : (polarity F).Adj y v) : u = v :=
  unique_line hne (ev_of_adj hxu) (ev_of_adj hyu) (ev_of_adj hxv) (ev_of_adj hyv)

private theorem plainXY : ∀ (j : Fin 6), ∃ x y : Fin 11, x ≠ y ∧
  baseInc x 0 ∧ baseInc y 1 ∧ baseInc x (Fin.natAdd 3 j) ∧ baseInc y (Fin.natAdd 3 j) := by decide

/-- The incidence pattern has no point-injective representation with bounded line-fibers
in the characteristic-two polarity graph.  The ordinary witness lines are *not* assumed
injective; if the two first frame lines coalesce, all `6*M` transversal lines coalesce. -/
theorem projection_false [CharP F 2] {t : ℕ} (hM : 0 < M) (ht : t < 6*M)
    (p : Point M → Pt F) (l : Line M → Pt F) (hp : Injective p)
    (hl : ∀ v, (univ.filter fun j ↦ l j = v).card ≤ t)
    (h : ∀ x y, Inc x y → (polarity F).Adj (p x) (l y)) : False := by
  have I (r : Fin M) (i : Fin 11) (j : Fin 9) (hij : baseInc i j) : ev (l (inLine r j)) (p (inPoint r i)) = 0 :=
    ev_of_adj <| h _ _ ((inc_in r i j).2 hij)
  by_cases hf : l (.inl 1) = l (.inl 0)
  · have plain (r : Fin M) (j : Fin 6) : l (.inr (r,j)) = l (.inl 0) := by
      obtain ⟨x,y,hxy,hx,hy,hhx,hhy⟩ := plainXY j
      have hh := hp.ne ((inPoint_injective r).ne hxy)
      have h0 : l (inLine r 0) = l (.inl 0) := rfl
      have h1 : l (inLine r 1) = l (.inl 0) := hf
      have h2 : l (inLine r (Fin.natAdd 3 j)) = l (.inr (r,j)) := by simp [inLine]
      apply unique_line hh
      · rw [← h2]; exact I r x _ hhx
      · rw [← h2]; exact I r y _ hhy
      · rw [← h0]; exact I r x 0 hx
      · rw [← h1]; exact I r y 1 hy
    let verts := univ.filter (fun j ↦ l j = l (.inl 0))
    have hs : Set.MapsTo (@Sum.inr (Fin 3) (Fin M × Fin 6)) (↑(univ : Finset (Fin M × Fin 6))) (↑verts) := by
      intro a _; exact mem_filter.mpr ⟨mem_univ _,plain a.1 a.2⟩
    have c := card_le_card_of_injOn Sum.inr hs Sum.inr_injective.injOn
    have c' := hl (l (.inl 0)); change verts.card ≤ t at c'
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at c
    omega
  · let r : Fin M := ⟨0,hM⟩
    exact impossible (fun i ↦ p (inPoint r i)) (fun j ↦ l (inLine r j))
      (hp.comp (inPoint_injective r)) hf (I r)

/-- Minimum degree in the affine polarity model. -/
theorem polarity_min_degree [Fintype F] (v : Pt F) : Fintype.card F - 1 ≤ (polarity F).degree v := by
  let s := (univ : Finset F).erase v.1
  let f (x : F) : Pt F := (x, v.1*x - v.2)
  have h : s.image f ⊆ (polarity F).neighborFinset v := by
    rintro w hw; obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    rw [mem_neighborFinset]
    exact ⟨fun e ↦ (mem_erase.mp hx).1 (congrArg Prod.fst e).symm, by dsimp [f]; ring⟩
  have hi : Injective f := fun x y h ↦ congrArg Prod.fst h
  simpa [s,card_image_of_injective _ hi] using card_le_card h
end Erdos713.WPattern
#print axioms Erdos713.WPattern.projection_false
