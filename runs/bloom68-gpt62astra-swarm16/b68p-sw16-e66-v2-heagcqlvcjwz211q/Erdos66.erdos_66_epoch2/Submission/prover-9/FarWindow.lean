import Submission.FarGraph

/-! # Far raw-context relations for a mixed radix schedule

`edgeSet` is the relation obtained by mapping any chosen set of actual first summands into
two raw contexts, whose era indices are held fixed. `costs` bounds its cardinal and degrees
using only untrimmed digit support in the two non-overlapping seam segments. -/

namespace Erdos66.FarWindow
open Finset Erdos66.Digit

variable (b : ℕ → ℕ)

def per (i : ℕ) := ∏ k ∈ range i, b k

def width (i j : ℕ) := ∏ k ∈ Ico i j, b k

def dig (x k : ℕ) := x / per b k % b k

lemma per_mul {i j : ℕ} (h : i ≤ j) : per b i * width b i j = per b j := prod_range_mul_prod_Ico b h
lemma width_mul {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) : width b i j * width b j k = width b i k :=
  prod_Ico_consecutive _ h h'
lemma width_pos (hb : ∀k, 0 < b k) (i j : ℕ) : 0 < width b i j := prod_pos fun k _ ↦ hb k
lemma per_pos (hb : ∀k, 0 < b k) (i : ℕ) : 0 < per b i := prod_pos fun k _ ↦ hb k
@[simp] lemma width_of_le {i j : ℕ} (h : j ≤ i) : width b i j = 1 := by simp [width,Ico_eq_empty_of_le h]
lemma width_succ {i j : ℕ} (h : i ≤ j) : width b i (j+1) = width b i j * b j := prod_Ico_succ_top h _

def word (D : ℕ → Finset ℕ) (i : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | n+1 => stack (width b i (i+n)) (word D i n) (D (i+n))

lemma mem_stack_of {m l h : ℕ} {L H : Finset ℕ} (hl : l∈L) (hh : h∈H) : l + m*h ∈ stack m L H :=
  mem_biUnion.mpr ⟨h,hh,mem_image.mpr ⟨l,hl,rfl⟩⟩

lemma word_lt (D : ℕ→Finset ℕ) (hD : ∀ k x, x∈D k → x < b k) (i n : ℕ) :
    ∀ x ∈ word b D i n, x < width b i (i+n) := by
  induction n with
  | zero => simp [word,width]
  | succ n ih =>
    intro x hx
    obtain ⟨h,hh,hx⟩ := mem_biUnion.mp hx
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
    rw [← Nat.add_assoc i n 1,width_succ b (show i ≤ i+n by omega)]
    calc
      _ < width b i (i+n) + width b i (i+n)*h := Nat.add_lt_add_right (ih _ hl) _
      _ = width b i (i+n)*(h+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hD _ _ hh)

lemma take_mem_word (D : ℕ→Finset ℕ) (x i n : ℕ)
    (h : ∀k, i ≤ k → k < i+n → dig b x k ∈ D k) :
    x / per b i % width b i (i+n) ∈ word b D i n := by
  induction n with
  | zero => simp [word, Nat.mod_one]
  | succ n ih =>
    rw [←Nat.add_assoc i n 1,width_succ b (show i ≤ i+n by omega),Nat.mod_mul,Nat.div_div_eq_div_mul,per_mul b (by omega)]
    apply mem_stack_of
    · exact ih fun k h₁ h₂ ↦ h k h₁ (by omega)
    · exact h _ (by omega) (by omega)

lemma rootBound_one : RootBound {0} 1 := by
  intro a R
  by_cases hz : R=0
  · simp [hz,Digit.slice]
  · have h : (#(Digit.slice {0} a R):ℝ) ≤ 1 := by exact_mod_cast (by simpa [Digit.slice] using card_le_card (inter_subset_left : Digit.slice {0} a R ⊆ ({0}:Finset ℕ)) : #(Digit.slice {0} a R) ≤ 1)
    refine h.trans ?_; rw [one_mul]
    have hh : (1:ℝ) ≤ R := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    simpa using Real.sqrt_le_sqrt hh

def overhead (C : ℕ→ℝ) (i j : ℕ) := ∏ k ∈ Ico i j, (2*C k)

lemma overhead_one (C : ℕ→ℝ) {i j : ℕ} (h : ∀k, i ≤ k → k < j → 1 ≤ C k) :
    1 ≤ overhead C i j := Finset.one_le_prod (fun k hk ↦ by obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk; linarith [h k h₁ h₂])

lemma rootBound_word (hb : ∀k, 0 < b k) (D : ℕ→Finset ℕ) (hD : ∀k x, x∈D k → x < b k)
    (C : ℕ→ℝ) (i n : ℕ) (h : ∀k, i ≤ k → k < i+n → 1 ≤ C k ∧ RootBound (D k) (C k)) :
    RootBound (word b D i n) (overhead C i (i+n)) := by
  induction n with
  | zero => simpa [word,overhead] using rootBound_one
  | succ n ih =>
    rw [←Nat.add_assoc i n 1,overhead,prod_Ico_succ_top (by omega)]
    change RootBound (stack _ _ _) (overhead C i (i+n) * (2*C (i+n)))
    rw [← mul_assoc,mul_comm (overhead C i (i+n)) 2]
    exact rootBound_stack (width_pos b hb ..) (word_lt b D hD i n)
      (le_trans zero_le_one (overhead_one C (by intro k h₁ h₂; exact (h k h₁ (by omega)).1)))
      (h _ (by omega) (by omega)).1 (ih (by intro k h₁ h₂; exact h k h₁ (by omega)))
      (h _ (by omega) (by omega)).2

lemma card_word (hb : ∀k, 0 < b k) (D : ℕ→Finset ℕ) (hD : ∀k x, x∈D k → x < b k)
    (C : ℕ→ℝ) (i n : ℕ) (h : ∀k, i ≤ k → k < i+n → 1 ≤ C k ∧ RootBound (D k) (C k)) :
    (#(word b D i n):ℝ) ≤ overhead C i (i+n)*Real.sqrt (width b i (i+n)) := by
  have hf : Digit.slice (word b D i n) 0 (width b i (i+n)) = word b D i n := by
    ext x; simp; exact word_lt b D hD i n x
  simpa only [hf] using rootBound_word b hb D hD C i n h 0 (width b i (i+n))

/-- Cut positions for the small and large operand eras respectively, already ordered. -/
structure Cuts where
  a : ℕ
  A : ℕ
  d : ℕ
  D : ℕ
  haA : a ≤ A
  hdD : d ≤ D
  had : a ≤ d
  hAD : A ≤ D

variable (u : Cuts)
abbrev Cuts.lowEnd := min u.A u.d
abbrev Cuts.highStart := max u.A u.d

/-- Associate raw window cuts to the five factors in the structural `Far.Grid`. -/
def grid (u : Cuts) (hb : ∀k, 0 < b k) : Far.Grid where
  l := per b u.a
  p := width b u.a u.lowEnd
  c := width b u.d u.A
  g := width b u.A u.d
  q := width b u.highStart u.D
  hl := per_pos b hb _
  hp := width_pos b hb _ _
  hc := width_pos b hb _ _
  hg := width_pos b hb _ _
  hq := width_pos b hb _ _
  shape := Or.imp (width_of_le b) (width_of_le b) (le_total u.d u.A)

private lemma width_join_left : width b u.a u.lowEnd * width b u.d u.A = width b u.a u.A := by
  rcases le_total u.A u.d with h|h
  · simp [Cuts.lowEnd,min_eq_left h,width_of_le b h]
  · rw [Cuts.lowEnd,min_eq_right h,width_mul b u.had h]

private lemma width_join_right : width b u.d u.A * width b u.highStart u.D = width b u.d u.D := by
  rcases le_total u.A u.d with h|h
  · simp [Cuts.highStart,max_eq_right h,width_of_le b h]
  · rw [Cuts.highStart,max_eq_left h,width_mul b h u.hAD]

@[simp] lemma grid_smallU (hb : ∀k, 0 < b k) : (grid b u hb).smallU = per b u.A := by
  change per b u.a * width b u.a u.lowEnd * width b u.d u.A = _
  rw [mul_assoc,width_join_left,per_mul b u.haA]

@[simp] lemma grid_bigL (hb : ∀k, 0 < b k) : (grid b u hb).bigL = per b u.d := by
  change per b u.a * width b u.a u.lowEnd * width b u.A u.d = _
  rcases le_total u.A u.d with h|h
  · rw [Cuts.lowEnd,min_eq_left h,mul_assoc,width_mul b u.haA h,per_mul b u.had]
  · rw [Cuts.lowEnd,min_eq_right h,width_of_le b h,mul_one,per_mul b u.had]

@[simp] lemma grid_highUnit (hb : ∀k, 0 < b k) : (grid b u hb).highUnit = per b u.highStart := by
  rw [Far.Grid.highUnit,grid_smallU]
  change per b u.A * width b u.A u.d = _
  rcases le_total u.A u.d with h|h
  · simp [Cuts.highStart,max_eq_right h,per_mul b h]
  · simp [Cuts.highStart,max_eq_left h,width_of_le b h]

@[simp] lemma grid_bigU (hb : ∀k, 0 < b k) : (grid b u hb).bigU = per b u.D := by
  rw [Far.Grid.bigU,grid_highUnit]
  change per b u.highStart * width b u.highStart u.D = _
  rw [per_mul b (max_le u.hAD u.hdD)]

def edgeSet (n : ℕ) (P : Finset ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  P.image fun x ↦ ((x%per b u.a,x/per b u.A), ((n-x)%per b u.d,(n-x)/per b u.D))

/-- Output API: `P` may be any actually feasible first summands. Neither the remaining
common digit predicates nor the detailed dependence on earlier tags enters the estimate. -/
theorem costs (hb : ∀k, 0 < b k) (F : ℕ→Finset ℕ) (hF : ∀k x,x∈F k→x < b k)
    (C : ℕ→ℝ) (hC : ∀k, 1 ≤ C k ∧ RootBound (F k) (C k)) (n X : ℕ) (hx : per b u.A ≤ X)
    (P : Finset ℕ) (hp : ∀x∈P, x < X ∧ x ≤ n ∧ (∀k, u.a ≤ k → k < u.lowEnd → dig b x k∈F k) ∧
       (∀k,u.highStart ≤ k → k < u.D → dig b (n-x) k ∈ F k)) :
    let E := edgeSet b u n P
    let L := overhead C u.a u.lowEnd
    let H := overhead C u.highStart u.D
    (#E:ℝ)^2 * width b u.a u.A * width b u.d u.D ≤
        512*L^2*H^2*X*max (X:ℝ) (per b u.D) ∧
    (∀z, (#(E.filter (fun e↦e.1=z)) : ℝ)^2 * width b u.d u.D * per b u.a ≤ 4*L^2*per b u.D) ∧
    ∀z, (#(E.filter (fun e↦e.2=z)) : ℝ)^2 * width b u.a u.A * per b u.a ≤ 128*H^2*X := by
  let s := grid b u hb
  let lo := word b F u.a (u.lowEnd-u.a)
  let hi := word b F u.highStart (u.D-u.highStart)
  let E := edgeSet b u n P
  let E' := Far.graph s lo hi n X
  have ha : u.a ≤ u.lowEnd := le_min u.haA u.had
  have hd : u.highStart ≤ u.D := max_le u.hAD u.hdD
  have hl : u.a+(u.lowEnd-u.a)=u.lowEnd := by omega
  have hu : u.highStart+(u.D-u.highStart)=u.D := by omega
  have hsub : E ⊆ E' := by
    intro e he
    obtain ⟨x,hxp,rfl⟩ := mem_image.mp he
    obtain ⟨hxx,hxn,hlo,hhi⟩ := hp x hxp
    have ho := take_mem_word b F x u.a (u.lowEnd-u.a) (fun k hk hj ↦ hlo k hk (by omega))
    have hH := take_mem_word b F (n-x) u.highStart (u.D-u.highStart) (fun k hk hj ↦ hhi k hk (by omega))
    refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr hxx,hxn,?_,?_⟩,?_⟩
    · simpa only [hl,s,grid] using ho
    · change (n-x)/(grid b u hb).highUnit % width b u.highStart u.D ∈ word b F u.highStart (u.D-u.highStart)
      rw [grid_highUnit]; simpa only [hu] using hH
    · simp only [Far.akey,Far.bkey,s,grid_smallU,grid_bigL,grid_bigU]; rfl
  have hlo : ( #lo : ℝ) ≤ overhead C u.a u.lowEnd*Real.sqrt s.p := by
    simpa only [hl,lo,s,grid] using card_word b hb F hF C u.a (u.lowEnd-u.a) (fun k _ _ ↦ hC k)
  have hhi : RootBound hi (overhead C u.highStart u.D) := by
    simpa only [hi,hu] using rootBound_word b hb F hF C u.highStart (u.D-u.highStart) (fun k _ _ ↦ hC k)
  have hL : 0 ≤ overhead C u.a u.lowEnd := zero_le_one.trans (overhead_one C (fun k _ _ ↦ (hC k).1))
  have hH : 1 ≤ overhead C u.highStart u.D := overhead_one C (fun k _ _ ↦ (hC k).1)
  have hx' : s.smallU ≤ X := by simpa [s] using hx
  have hgl : (grid b u hb).l = per b u.a := rfl
  have h₁ := Far.cost_graph s lo hi n X hx' hL hH hlo hhi
  have h₂ := (Far.cost_row s lo hi n X · hL hlo)
  have h₃ := (Far.cost_col s lo hi n X · hx' (zero_le_one.trans hH) hhi)
  have hcA : (s.p:ℝ)*s.c = width b u.a u.A := by exact_mod_cast width_join_left b u
  have hcD : (s.c:ℝ)*s.q = width b u.d u.D := by exact_mod_cast width_join_right b u
  change (_:ℝ) ≤ _ ∧ (∀_, (_:ℝ) ≤ _) ∧ (∀_, (_:ℝ) ≤ _)
  constructor
  · have he : (#E:ℝ) ≤ #E' := by exact_mod_cast card_le_card hsub
    calc
      _ ≤ (#E':ℝ)^2 * width b u.a u.A * width b u.d u.D := by gcongr
      _ ≤ _ := by simpa only [←hcA,←hcD,s,grid_bigU] using h₁
  constructor
  · intro z
    have he : (#(E.filter (fun e↦e.1=z)):ℝ) ≤ #(E'.filter (fun e↦e.1=z)) := by exact_mod_cast card_le_card (filter_subset_filter _ hsub)
    calc
      _ ≤ (#(E'.filter (fun e↦e.1=z)):ℝ)^2*width b u.d u.D*per b u.a := by gcongr
      _ ≤ _ := by simpa only [hcD,E',s,grid_bigU,hgl] using h₂ z
  · intro z
    have he : (#(E.filter (fun e↦e.2=z)):ℝ) ≤ #(E'.filter (fun e↦e.2=z)) := by exact_mod_cast card_le_card (filter_subset_filter _ hsub)
    calc
      _ ≤ (#(E'.filter (fun e↦e.2=z)):ℝ)^2*width b u.a u.A*per b u.a := by gcongr
      _ ≤ _ := by simpa only [hcA,E',s,hgl] using h₃ z

end Erdos66.FarWindow
