import FormalConjecturesUtil
/-! # Extracting a clean Latin frame in a nearly linear incidence relation -/

noncomputable section
open Finset
open scoped BigOperators Classical
namespace Erdos713.AlmostLatin

variable {P L : Type*} [Fintype P] [Fintype L]

/-- A neighborhood in a finite incidence relation. -/
def nh {A B : Type*} [Fintype B] (R : A → B → Prop) (a : A) : Finset B :=
  univ.filter (R a)

@[simp] lemma mem_nh {A B : Type*} [Fintype B] {R : A → B → Prop} {x y} :
    y ∈ nh R x ↔ R x y := by simp [nh]

/-- Common-neighbor set. -/
def meet {A B : Type*} [Fintype B] (R : A → B → Prop) (x y : A) : Finset B :=
  (nh R x) ∩ (nh R y)

@[simp] lemma mem_meet {A B : Type*} [Fintype B] {R : A → B → Prop} {x y z} :
    z ∈ meet R x y ↔ R x z ∧ R y z := by simp [meet]

/-- Distinct pair with a unique common neighbor. -/
def Clean {A B : Type*} [Fintype B] (R : A → B → Prop) (x y : A) : Prop :=
  x ≠ y ∧ (meet R x y).card = 1

lemma Clean.eq_of_mem {A B : Type*} [Fintype B] {R : A → B → Prop} {x y} (h : Clean R x y)
    {a b} (hra : R x a ∧ R y a) (hrb : R x b ∧ R y b) : a = b :=
  Finset.card_le_one_iff.mp h.2.le (mem_meet.mpr hra) (mem_meet.mpr hrb)

/-- Total choice of a join, to be used only on clean pairs. -/
def jn {A B : Type*} [Fintype B] [Nonempty B] (R : A → B → Prop) (x y : A) : B :=
  if h : (meet R x y).Nonempty then h.choose else Classical.arbitrary B

lemma Clean.joins {A B : Type*} [Fintype B] [Nonempty B] {R : A → B → Prop} {x y} (h : Clean R x y) :
    R x (jn R x y) ∧ R y (jn R x y) := by
  have hn : (meet R x y).Nonempty := card_pos.mp (by rw [h.2]; norm_num)
  simpa [jn, hn] using mem_meet.mp hn.choose_spec

/-- Indicator, for finite counting. -/
def bt (p : Prop) : ℕ := if p then 1 else 0

lemma card_filter_bt {A : Type*} {s : Finset A} {p : A → Prop} :
    (s.filter p).card = ∑ x ∈ s, bt (p x) := by simp only [Finset.card_filter, bt]

lemma card_const_mul {A : Type*} [Fintype A] (a : ℕ) :
    (∑ _x : A, a) = Fintype.card A * a := by simp

/-- Sum a function of a neighbor in either order. -/
lemma incidence_sum {A B : Type*} [Fintype A] [Fintype B] (R : A → B → Prop) (w : B → ℕ) :
    (∑ a, ∑ b ∈ nh R a, w b) = ∑ b, (nh (flip R) b).card * w b := by
  simp only [nh, sum_filter]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ ↦ ?_
  simp only [card_filter, Finset.sum_mul]
  exact sum_congr rfl fun a _ ↦ by by_cases h : R a b <;> simp [flip, h]

lemma incidence_sum_le {A B : Type*} [Fintype A] [Fintype B] (R : A → B → Prop) (w : B → ℕ)
    {d : ℕ} (h : ∀ b, (nh (flip R) b).card ≤ d) :
    (∑ a, ∑ b ∈ nh R a, w b) ≤ d * ∑ b, w b := by
  simp only [incidence_sum, Finset.mul_sum]
  exact sum_le_sum fun b _ ↦ Nat.mul_le_mul_right _ (h b)

/-- Number of nonclean ordered pairs (holes included). -/
def defects (R : P → L → Prop) : ℕ := ∑ u, ∑ v, bt (¬Clean R u v)

/-- Wedges supported on nonclean ordered pairs. Includes the diagonal wedge mass. -/
def tail (R : P → L → Prop) : ℕ := ∑ u, ∑ v, if Clean R u v then 0 else (meet R u v).card

/-- A flag chosen between the origin and the support. The axis is `jn R o x`. -/
def ps [Nonempty L] (R : P → L → Prop) (o : P) (c : L) : Finset P :=
  (nh (flip R) c).filter (fun x ↦ Clean R o x ∧ Clean (flip R) (jn R o x) c)

@[simp] lemma mem_ps [Nonempty L] {R : P → L → Prop} {o c x} :
    x ∈ ps R o c ↔ R x c ∧ Clean R o x ∧ Clean (flip R) (jn R o x) c := by simp [ps, flip]

lemma ps_le [Nonempty L] (R : P → L → Prop) (o : P) (c : L) :
    (ps R o c).card ≤ (nh (flip R) c).card := card_filter_le ..

lemma ps_coverage [Nonempty L] (R : P → L → Prop) (o : P) (c : L) :
    (nh (flip R) c).card ≤ (ps R o c).card +
      (∑ x ∈ nh (flip R) c, bt (¬Clean R o x)) +
      ∑ a ∈ nh R o, if Clean (flip R) a c then 0 else (meet (flip R) a c).card := by
  let bad := (nh (flip R) c).filter (fun x ↦ ¬Clean R o x)
  let axes := (nh R o).filter (fun a ↦ ¬Clean (flip R) a c)
  have incl : nh (flip R) c ⊆ ((ps R o c) ∪ bad) ∪ axes.biUnion (fun a ↦ meet (flip R) a c) := by
    intro x hx
    have hc : R x c := (mem_nh (R := flip R)).mp hx
    by_cases hp : Clean R o x
    · by_cases hl : Clean (flip R) (jn R o x) c
      · exact mem_union_left _ (mem_union_left _ (mem_ps.mpr ⟨hc,hp,hl⟩))
      · refine mem_union_right _ (mem_biUnion.mpr ⟨jn R o x, ?_, mem_meet.mpr ⟨hp.joins.2,hc⟩⟩)
        exact mem_filter.mpr ⟨mem_nh.mpr hp.joins.1,hl⟩
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,hp⟩))
  calc
    _ ≤ _ := card_le_card incl
    _ ≤ ((ps R o c).card + bad.card) + ∑ a ∈ axes, (meet (flip R) a c).card :=
      (card_union_le ..).trans (Nat.add_le_add (card_union_le ..) card_biUnion_le)
    _ = _ := by
      simp [bad, axes, Finset.card_filter, bt, sum_filter, ite_not]
      apply sum_congr rfl
      intro x _
      by_cases hx : Clean R o x <;> simp [hx]

/-- Total number of clean paths relative to a cap on all degrees. -/
lemma paths_coverage [Nonempty L] (R : P → L → Prop) {N d : ℕ}
    (hP : Fintype.card P = N) (hL : Fintype.card L = N)
    (hp : ∀ x, (nh R x).card ≤ d) (hl : ∀ c, (nh (flip R) c).card ≤ d) :
    N ^ 2 * d ≤ (∑ o, ∑ c, (ps R o c).card) +
      N * (N * d - ∑ c, (nh (flip R) c).card) + d * (defects R + tail (flip R)) := by
  let e := ∑ c, (nh (flip R) c).card
  have he : e ≤ N*d := (sum_le_sum (fun c _ ↦ hl c)).trans_eq (by simp [hL])
  have H : N*e ≤ (∑ o, ∑ c, (ps R o c).card) +
        (∑ o, ∑ c, ∑ x ∈ nh (flip R) c, bt (¬Clean R o x)) +
        (∑ c, ∑ o, ∑ a ∈ nh R o, if Clean (flip R) a c then 0 else (meet (flip R) a c).card) := by
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun c o ↦ ∑ a ∈ nh R o, if Clean (flip R) a c then 0 else (meet (flip R) a c).card)]
    simpa only [← sum_add_distrib, e, sum_const, card_univ, nsmul_eq_mul, hP, Nat.cast_id] using
      sum_le_sum (fun o (_ : o ∈ univ) ↦ sum_le_sum (fun c (_ : c ∈ univ) ↦ ps_coverage R o c))
  have H1 : (∑ o, ∑ c, ∑ x ∈ nh (flip R) c, bt (¬Clean R o x)) ≤ d * defects R := by
    unfold defects
    rw [mul_sum]
    exact sum_le_sum fun o _ ↦ incidence_sum_le (flip R) _ hp
  have H2 : (∑ c, ∑ o, ∑ a ∈ nh R o, if Clean (flip R) a c then 0 else (meet (flip R) a c).card) ≤ d * tail (flip R) := by
    unfold tail
    rw [sum_comm (f:=fun a c ↦ if Clean (flip R) a c then 0 else (meet (flip R) a c).card), mul_sum]
    exact sum_le_sum fun c _ ↦ incidence_sum_le R _ hl
  change N^2*d ≤ _ + N*(N*d-e) + _
  calc
    _ = N*(e+(N*d-e)) := by rw [Nat.add_sub_of_le he]; ring
    _ ≤ _ := by rw [Nat.mul_add]; nlinarith [H.trans (Nat.add_le_add (Nat.add_le_add_left H1 _) H2)]


/-- Ordered triples with pairwise clean coordinates. -/
def clean3 {A : Type*} (C : A → A → Prop) (s : Finset A) : Finset (A × A × A) :=
  (s ×ˢ (s ×ˢ s)).filter fun t ↦ C t.1 t.2.1 ∧ C t.1 t.2.2 ∧ C t.2.1 t.2.2

def bad2 {A : Type*} (C : A → A → Prop) (s : Finset A) : ℕ :=
  ∑ x ∈ s, ∑ y ∈ s, bt (¬C x y)

lemma cube_clip {A : Type*} (C : A → A → Prop) (s : Finset A) :
    s.card ^ 3 ≤ (clean3 C s).card + 3 * s.card * bad2 C s := by
  let T := s ×ˢ (s ×ˢ s)
  let cs := fun t : A × A × A ↦ C t.1 t.2.1 ∧ C t.1 t.2.2 ∧ C t.2.1 t.2.2
  have v (t : A × A × A) : 1 ≤ bt (cs t) + bt (¬C t.1 t.2.1) + bt (¬C t.1 t.2.2) + bt (¬C t.2.1 t.2.2) := by
    by_cases h : C t.1 t.2.1 <;> by_cases j : C t.1 t.2.2 <;> by_cases k : C t.2.1 t.2.2 <;> simp [bt, cs, h, j, k]
  have H := Finset.sum_le_sum (s:=T) fun t _ ↦ v t
  simp only [sum_add_distrib] at H
  have h1 : (∑ t ∈ T, bt (¬C t.1 t.2.1)) = s.card * bad2 C s := by
    simp only [T, sum_product, sum_const, nsmul_eq_mul, Nat.cast_id, bad2, mul_sum]
  have h2 : (∑ t ∈ T, bt (¬C t.1 t.2.2)) = s.card * bad2 C s := by
    simp only [T, sum_product, sum_const, nsmul_eq_mul, Nat.cast_id, bad2, mul_sum]
  have h3 : (∑ t ∈ T, bt (¬C t.2.1 t.2.2)) = s.card * bad2 C s := by
    simp only [T, sum_product, sum_const, nsmul_eq_mul, Nat.cast_id, bad2]
  have h0 : (∑ t∈T, bt (cs t)) = (clean3 C s).card := by
    unfold clean3
    rw [Finset.card_filter]
    exact sum_congr rfl fun _ _ ↦ by simp [cs,bt]
  rw [h0,h1,h2,h3] at H
  simp only [T,sum_const,card_product, nsmul_eq_mul, Nat.cast_id, mul_one] at H
  nlinarith only [H]

lemma bad2_mono {A : Type*} (C : A → A → Prop) {s t : Finset A} (h : s ⊆ t) :
    bad2 C s ≤ bad2 C t := by
  unfold bad2
  exact (sum_le_sum (fun x _ ↦ sum_le_sum_of_subset h)).trans (sum_le_sum_of_subset h)

lemma tail_eq (R : P → L → Prop) :
    (∑ c, bad2 (Clean R) (nh (flip R) c)) = tail R := by
  calc
    _ = ∑ c, ∑ x, ∑ y, if R x c ∧ R y c then bt (¬Clean R x y) else 0 := by
      simp only [bad2, nh, sum_filter]
      refine sum_congr rfl fun c _ ↦ sum_congr rfl fun x _ ↦ ?_
      by_cases hx : R x c <;> simp [flip, hx]
      exact sum_congr rfl fun y _ ↦ by by_cases hy : R y c <;> simp [hy]
    _ = ∑ x, ∑ y, ∑ c, if R x c ∧ R y c then bt (¬Clean R x y) else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ = _ := by
      unfold tail
      refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
      by_cases hc : Clean R x y
      · simp [hc,bt]
      · have h : meet R x y = univ.filter (fun c ↦ R x c ∧ R y c) := by ext; simp
        rw [if_neg hc, h, card_filter]
        simp [bt,hc]

lemma cube_def {k d : ℕ} (hk : k ≤ d) : d^3 ≤ k^3 + 3*d^2*(d-k) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp
  ring_nf
  omega

/-- The main count before grouping by frame. The loss terms vanish on the `N²d³`
scale for `d ~ sqrt N`, `e ~ N*d`, `defects,tail=o(N²)`. -/
def loss (R : P → L → Prop) (N d : ℕ) : ℕ :=
  3 * d^2 * (N * (N*d - ∑ c, (nh (flip R) c).card) + d*(defects R + tail (flip R))) +
    3*N*d*tail R

lemma triple_coverage [Nonempty L] (R : P → L → Prop) {N d : ℕ}
    (hP : Fintype.card P = N) (hL : Fintype.card L = N)
    (hp : ∀ x, (nh R x).card ≤ d) (hl : ∀ c, (nh (flip R) c).card ≤ d) :
    N^2*d^3 ≤ (∑ o, ∑ c, (clean3 (Clean R) (ps R o c)).card) + loss R N d := by
  have hk (o c) : (ps R o c).card ≤ d := (ps_le R o c).trans (hl c)
  have hv (o c) := (cube_def (hk o c)).trans <| Nat.add_le_add_right (cube_clip (Clean R) (ps R o c)) _
  have H := Finset.sum_le_sum (s:=univ) (fun o _ ↦ Finset.sum_le_sum (s:=univ) fun c _ ↦ hv o c)
  have hD : (∑ o, ∑ c, (ps R o c).card) + (∑ o, ∑ c, (d - (ps R o c).card)) = N^2*d := by
    simp only [← sum_add_distrib, Nat.add_sub_of_le (hk ..), sum_const, card_univ, hP,hL,nsmul_eq_mul, Nat.cast_id]
    ring
  have hcov := paths_coverage R hP hL hp hl
  have hde : (∑ o, ∑ c, (d-(ps R o c).card)) ≤ N*(N*d-∑ c, (nh (flip R) c).card) + d*(defects R+tail (flip R)) := by omega
  have hb (o c) : 3 * (ps R o c).card * bad2 (Clean R) (ps R o c) ≤
      3*d*bad2 (Clean R) (nh (flip R) c) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (hk o c)) (bad2_mono _ (filter_subset ..))
  have hB : (∑ o : P, ∑ c, 3*(ps R o c).card * bad2 (Clean R) (ps R o c)) ≤ 3*N*d*tail R := by
    calc
      _ ≤ ∑ _o : P, ∑ c, 3*d*bad2 (Clean R) (nh (flip R) c) :=
        sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ hb ..
      _ = _ := by simp only [← mul_sum, sum_const, card_univ, hP, nsmul_eq_mul, Nat.cast_id,tail_eq]; ring
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, hP,hL,Nat.cast_id] at H
  unfold loss
  nlinarith only [H,hB,Nat.mul_le_mul_left (3*d^2) hde]

/-- Local coordinate order is row, column, label. -/
abbrev Triple (A : Type*) := A × A × A

abbrev Row (P L : Type*) := L × Triple P

def vec {A : Type*} (f : Triple A) : Fin 3 → A := ![f.1, f.2.1, f.2.2]

lemma vec_inj {A : Type*} {f g : Triple A} (h : ∀ i, vec f i = vec g i) : f = g := by
  exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))

/-- Rows with a given origin, before specifying axes. -/
def allRows [Nonempty L] (R : P → L → Prop) (o : P) : Finset (Row P L) :=
  univ.filter fun t ↦ t.2 ∈ clean3 (Clean R) (ps R o t.1)

lemma rows_card [Nonempty L] (R : P → L → Prop) (o : P) :
    (allRows R o).card = ∑ c, (clean3 (Clean R) (ps R o c)).card := by
  simp only [allRows, card_filter, Fintype.sum_prod_type (α₁:=L), sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id]

/-- Frame required by a particular row. -/
def axes [Nonempty L] (R : P → L → Prop) (o : P) (t : Row P L) : Triple L :=
  (jn R o t.2.1, jn R o t.2.2.1, jn R o t.2.2.2)

omit [Fintype P] in
@[simp] lemma vec_axes [Nonempty L] (R : P → L → Prop) (o : P) (t : Row P L) (i) :
    vec (axes R o t) i = jn R o (vec t.2 i) := by fin_cases i <;> rfl

/-- The actual clean table. Each row carries its own unique support line. -/
def table [Nonempty L] (R : P → L → Prop) (o : P) (f : Triple L) : Finset (Row P L) :=
  (allRows R o).filter fun t ↦ axes R o t = f

lemma mem_clean3_iff {A : Type*} {C : A → A → Prop} {s : Finset A} {v : Triple A} :
    v ∈ clean3 C s ↔ v.1∈s ∧ v.2.1∈s ∧ v.2.2∈s ∧ C v.1 v.2.1 ∧ C v.1 v.2.2 ∧ C v.2.1 v.2.2 := by
  simp [clean3, and_assoc]

lemma paths_of_row [Nonempty L] {R : P → L → Prop} {o : P} {t : Row P L} (h : t ∈ allRows R o) (i) :
    (vec t.2 i) ∈ ps R o t.1 := by
  obtain ⟨h0,h1,h2,_⟩ := mem_clean3_iff.mp (mem_filter.mp h).2
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma Clean.symm {A B : Type*} [Fintype B] {R : A → B → Prop} {x y : A} (h : Clean R x y) : Clean R y x :=
  ⟨h.1.symm, by simpa only [meet,inter_comm] using h.2⟩

lemma pair_of_row [Nonempty L] {R : P → L → Prop} {o : P} {t : Row P L} (h : t ∈ allRows R o)
    {i j} (hne : i ≠ j) : Clean R (vec t.2 i) (vec t.2 j) := by
  obtain ⟨_,_,_,h01,h02,h12⟩ := mem_clean3_iff.mp (mem_filter.mp h).2
  fin_cases i <;> fin_cases j <;> first | exact False.elim (hne rfl) | exact h01 | exact h02 | exact h12 | exact h01.symm | exact h02.symm | exact h12.symm

/-- Property of any entry of a row, in a form usable without unfolding the counting construction. -/
lemma row_entry [Nonempty L] {R : P → L → Prop} {o : P} {f : Triple L} {t : Row P L}
    (h : t ∈ table R o f) (i : Fin 3) : R (vec t.2 i) t.1 ∧
      Clean R o (vec t.2 i) ∧ (jn R o (vec t.2 i) = vec f i) ∧
      Clean (flip R) (vec f i) t.1 := by
  obtain ⟨h0,hf⟩ := mem_filter.mp h
  have hh := mem_ps.mp (paths_of_row h0 i)
  subst f
  simpa only [vec_axes, true_and] using hh

lemma row_pair [Nonempty L] {R : P → L → Prop} {o : P} {f : Triple L} {t : Row P L}
    (h : t ∈ table R o f) {i j : Fin 3} (hne : i ≠ j) : Clean R (vec t.2 i) (vec t.2 j) :=
  pair_of_row (mem_filter.mp h).1 hne

/-- The three axes are distinct and run through the origin, for any nonempty table. -/
lemma table_proper [Nonempty L] {R : P → L → Prop} {o : P} {f : Triple L}
    (h : (table R o f).Nonempty) : Function.Injective (vec f) ∧ ∀ i, R o (vec f i) := by
  obtain ⟨t,ht⟩ := h
  have h1 (i) := row_entry ht i
  have h2 (i) := (h1 i).2.1.joins
  refine ⟨?_, fun i ↦ (h1 i).2.2.1 ▸ (h2 i).1⟩
  intro i j hij
  by_contra hd
  apply (row_pair ht hd).1
  have hi := (h1 i).2.2.2
  have xi : R (vec t.2 i) (vec f i) := (h1 i).2.2.1 ▸ (h2 i).2
  have xj : R (vec t.2 j) (vec f i) := hij ▸ ((h1 j).2.2.1 ▸ (h2 j).2)
  exact hi.eq_of_mem (a:=vec t.2 i) (b:=vec t.2 j) ⟨xi,(h1 i).1⟩ ⟨xj,(h1 j).1⟩

/-- Each axis has a disjoint coordinate class, of at most its line degree. -/
def coords [Nonempty L] (R : P → L → Prop) (o : P) (a : L) : Finset P :=
  (nh (flip R) a).filter fun x ↦ Clean R o x ∧ jn R o x = a

lemma coords_le [Nonempty L] (R : P → L → Prop) (o : P) (a : L) :
    (coords R o a).card ≤ (nh (flip R) a).card := card_filter_le ..

lemma coords_disjoint [Nonempty L] (R : P → L → Prop) (o : P) {a b : L} (h : a ≠ b) :
    Disjoint (coords R o a) (coords R o b) := by
  refine disjoint_left.mpr fun x hx hy ↦ h ?_
  exact (mem_filter.mp hx).2.2.symm.trans (mem_filter.mp hy).2.2

lemma entry_coords [Nonempty L] {R : P → L → Prop} {o : P} {f : Triple L} {t : Row P L}
    (h : t ∈ table R o f) (i) : vec t.2 i ∈ coords R o (vec f i) := by
  obtain ⟨_,hg,hj,_⟩ := row_entry h i
  exact mem_filter.mpr ⟨mem_nh.mpr (hj ▸ hg.joins.2), hg,hj⟩

/-- A support line occurs at most once across all triples in this table. -/
lemma support_inj [Nonempty L] (R : P → L → Prop) (o : P) (f : Triple L) :
    Set.InjOn Prod.fst (↑(table R o f) : Set (Row P L)) := by
  intro t ht u hu htu
  apply Prod.ext htu (vec_inj ?_)
  intro i
  have h0 := row_entry ht i
  have h1 := row_entry hu i
  have h2 : R (vec t.2 i) (vec f i) := (h0.2.2.1) ▸ h0.2.1.joins.2
  have h3 : R (vec u.2 i) (vec f i) := (h1.2.2.1) ▸ h1.2.1.joins.2
  exact h0.2.2.2.eq_of_mem (a:=vec t.2 i) (b:=vec u.2 i) ⟨h2,h0.1⟩ ⟨h3,htu ▸ h1.1⟩

/-- All three coordinate-pair projections are injective. -/
lemma pair_inj [Nonempty L] (R : P → L → Prop) (o : P) (f : Triple L) {i j : Fin 3} (hij : i ≠ j) :
    Set.InjOn (fun t : Row P L ↦ (vec t.2 i, vec t.2 j)) (↑(table R o f) : Set (Row P L)) := by
  intro t ht u hu h
  apply support_inj R o f ht hu
  have h0 : vec t.2 i = vec u.2 i := congrArg Prod.fst h
  have h1 : vec t.2 j = vec u.2 j := congrArg Prod.snd h
  apply (row_pair ht hij).eq_of_mem ⟨(row_entry ht i).1,(row_entry ht j).1⟩
  exact ⟨h0 ▸ (row_entry hu i).1,h1 ▸ (row_entry hu j).1⟩

/-- Explicit near-square-order sharp counting bound. Row coordinates and support have the
incidence and injectivity properties `row_entry`, `row_pair`, `table_proper`, `pair_inj`,
`support_inj`. The frame need not be proper in the vacuous case of a zero-sized table. -/
theorem exists_table [Nonempty P] [Nonempty L] (R : P → L → Prop) {N d : ℕ}
    (hP : Fintype.card P = N) (hL : Fintype.card L = N)
    (hp : ∀ x, (nh R x).card ≤ d) (hl : ∀ c, (nh (flip R) c).card ≤ d) :
    ∃ (o : P) (f : Triple L), N^2*d^3 ≤ N*d^3*(table R o f).card + loss R N d := by
  let F := fun o : P ↦ nh R o ×ˢ (nh R o ×ˢ nh R o)
  have hm (o : P) : Set.MapsTo (axes R o) (↑(allRows R o) : Set (Row P L)) ↑(F o) := by
    intro t ht
    have H (i : Fin 3) := (mem_ps.mp (paths_of_row ht i)).2.1.joins.1
    exact mem_product.mpr ⟨mem_nh.mpr (H 0),mem_product.mpr ⟨mem_nh.mpr (H 1),mem_nh.mpr (H 2)⟩⟩
  have hrows (o : P) : (allRows R o).card = ∑ f ∈ F o, (table R o f).card := by
    simpa only [table] using card_eq_sum_card_fiberwise (hm o)
  obtain ⟨⟨o,f⟩,_,h⟩ := exists_max_image (univ : Finset (P × Triple L)) (fun v ↦ (table R v.1 v.2).card) univ_nonempty
  refine ⟨o,f,(triple_coverage R hP hL hp hl).trans (Nat.add_le_add_right ?_ _)⟩
  calc
    _ = ∑ p, (allRows R p).card := by simp only [rows_card]
    _ ≤ ∑ _p : P, d^3*(table R o f).card := by
      refine sum_le_sum fun p _ ↦ (hrows p).le.trans ?_
      calc
        _ ≤ ∑ _z ∈ F p, (table R o f).card := sum_le_sum fun z _ ↦ h (p,z) (mem_univ _)
        _ ≤ _ := by simpa [F, pow_succ, mul_assoc] using Nat.mul_le_mul_right (table R o f).card (Nat.pow_le_pow_left (hp p) 3)
    _ = _ := by simp [hP, mul_assoc]

end Erdos713.AlmostLatin
