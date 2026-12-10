import FormalConjecturesUtil

/-! Linear tripartite tables contain a pair of swaps on a common middle cell. -/
namespace Erdos713.W6Table

open Finset SimpleGraph TripartiteFromTriangles
open scoped Classical

set_option linter.unusedSectionVars false

variable {X Y D : Type*} [Fintype X] [Fintype Y] [Fintype D]

/-- Labels and memberships of the local six-triple pattern. The two terminal
labels are permitted to coincide. -/
structure Arrangement (t : Finset (X × Y × D)) where
  row : Fin 3 → X
  col : Fin 3 → Y
  row_injective : Function.Injective row
  col_injective : Function.Injective col
  dir₁ : D
  dir₂ : D
  term₁ : D
  term₂ : D
  dir_ne : dir₁ ≠ dir₂
  dir₁_ne_term₁ : dir₁ ≠ term₁
  dir₁_ne_term₂ : dir₁ ≠ term₂
  dir₂_ne_term₁ : dir₂ ≠ term₁
  dir₂_ne_term₂ : dir₂ ≠ term₂
  entry₀₁ : (row 0, col 1, dir₁) ∈ t
  entry₁₀ : (row 1, col 0, dir₁) ∈ t
  entry₁₂ : (row 1, col 2, dir₂) ∈ t
  entry₂₁ : (row 2, col 1, dir₂) ∈ t
  entry₀₀ : (row 0, col 0, term₁) ∈ t
  entry₂₂ : (row 2, col 2, term₂) ∈ t

noncomputable def shadows (t : Finset (X × Y × D)) : Finset (X × Y × D) :=
  univ.filter fun (x,y,d) ↦
    (∃ d', (x,y,d') ∈ t) ∧ (∃ y', (x,y',d) ∈ t) ∧ (∃ x', (x',y,d) ∈ t)

@[simp] lemma mem_shadows (t : Finset (X × Y × D)) (x : X) (y : Y) (d : D) :
    (x,y,d) ∈ shadows t ↔
    (∃ d', (x,y,d') ∈ t) ∧ (∃ y', (x,y',d) ∈ t) ∧ (∃ x', (x',y,d) ∈ t) := by
  simp [shadows]

lemma card_shadows (t : Finset (X × Y × D)) :
    #(shadows t) = #((graph t).cliqueFinset 3) := by
  classical
  rw [← card_map toTriangle]
  congr 1
  ext u
  simp only [mem_map, mem_cliqueFinset_iff]
  constructor
  · rintro ⟨⟨x,y,d⟩, h, rfl⟩
    simpa [toTriangle_apply, is3Clique_triple_iff] using h
  · intro h
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := SimpleGraph.is3Clique_iff.mp h
    obtain ⟨x',y',d',he,hab,hac,hbc⟩ := graph_triple hxy hxz hyz
    exact ⟨(x',y',d'), (mem_shadows ..).mpr ⟨Graph.in₀₁_iff.mp hab,
      Graph.in₀₂_iff.mp hac, Graph.in₁₂_iff.mp hbc⟩, he⟩

abbrev Shadow (t : Finset (X × Y × D)) := {u // u ∈ shadows t}

namespace Shadow
variable {t : Finset (X × Y × D)} (s : Shadow t)
abbrev x : X := s.1.1
abbrev y : Y := s.1.2.1
abbrev dir : D := s.1.2.2
private lemma spec : (∃ d, (s.x,s.y,d) ∈ t) ∧ (∃ y, (s.x,y,s.dir) ∈ t) ∧
    (∃ x, (x,s.y,s.dir) ∈ t) := (mem_shadows t s.x s.y s.dir).mp s.2
noncomputable def term : D := s.spec.1.choose
noncomputable def midY : Y := s.spec.2.1.choose
noncomputable def midX : X := s.spec.2.2.choose
noncomputable abbrev mid : X × Y := (s.midX, s.midY)
lemma terminal : (s.x, s.y, s.term) ∈ t := s.spec.1.choose_spec
lemma atRow : (s.x, s.midY, s.dir) ∈ t := s.spec.2.1.choose_spec
lemma atCol : (s.midX, s.y, s.dir) ∈ t := s.spec.2.2.choose_spec

variable [ExplicitDisjoint t] {s r : Shadow t}
lemma ext' (hx : s.x = r.x) (hy : s.y = r.y) (hd : s.dir = r.dir) : s = r := by
  exact Subtype.ext (Prod.ext hx (Prod.ext hy hd))
lemma ext_dir (hm : s.mid = r.mid) (h : s.dir = r.dir) : s = r := by
  obtain ⟨hi,hj⟩ := Prod.mk.inj hm
  exact ext' (ExplicitDisjoint.inj₀ s.atRow (hj ▸ h ▸ r.atRow))
    (ExplicitDisjoint.inj₁ s.atCol (hi ▸ h ▸ r.atCol)) h
lemma ext_x (hm : s.mid = r.mid) (h : s.x = r.x) : s = r := by
  obtain ⟨_,hj⟩ := Prod.mk.inj hm
  exact ext_dir hm (ExplicitDisjoint.inj₂ s.atRow (h ▸ hj ▸ r.atRow))
lemma ext_y (hm : s.mid = r.mid) (h : s.y = r.y) : s = r := by
  obtain ⟨hi,_⟩ := Prod.mk.inj hm
  exact ext_dir hm (ExplicitDisjoint.inj₂ s.atCol (hi ▸ h ▸ r.atCol))

lemma properly (h : s.dir ≠ s.term) : s.x ≠ s.midX ∧ s.y ≠ s.midY := by
  exact ⟨fun hx ↦ h (ExplicitDisjoint.inj₂ (hx ▸ s.atCol) s.terminal),
    fun hy ↦ h (ExplicitDisjoint.inj₂ (hy ▸ s.atRow) s.terminal)⟩
lemma mid_eq_of_triv (h : s.dir = s.term) : s.midX = s.x ∧ s.midY = s.y := by
  exact ⟨ExplicitDisjoint.inj₀ (h ▸ s.atCol) s.terminal,
    ExplicitDisjoint.inj₁ (h ▸ s.atRow) s.terminal⟩
end Shadow

private theorem injective_three {A : Type*} {x y z : A}
    (h : x ≠ y) (h' : y ≠ z) (h'' : x ≠ z) : Function.Injective (![x,y,z] : Fin 3 → A) := by
  intro i j eq
  fin_cases i <;> fin_cases j <;> simp_all

private theorem assemble {t : Finset (X × Y × D)} [ExplicitDisjoint t]
    {a b : Shadow t} (hm : a.mid = b.mid) (hab : a ≠ b)
    (h₁ : a.dir ≠ a.term) (h₂ : b.dir ≠ b.term)
    (h₃ : a.dir ≠ b.term) (h₄ : b.dir ≠ a.term) : Nonempty (Arrangement t) := by
  obtain ⟨hx,hy⟩ := Prod.mk.inj hm
  have ha := a.properly h₁; have hb := b.properly h₂
  refine ⟨{ row := ![a.x,a.midX,b.x], col := ![a.y,a.midY,b.y],
            row_injective := injective_three ha.1 (hx ▸ hb.1.symm) (hab ∘ Shadow.ext_x hm),
            col_injective := injective_three ha.2 (hy ▸ hb.2.symm) (hab ∘ Shadow.ext_y hm),
            dir₁ := a.dir, dir₂ := b.dir, term₁ := a.term, term₂ := b.term,
            dir_ne := hab ∘ Shadow.ext_dir hm,
            dir₁_ne_term₁ := h₁, dir₁_ne_term₂ := h₃,
            dir₂_ne_term₁ := h₄, dir₂_ne_term₂ := h₂,
            entry₀₁ := a.atRow, entry₁₀ := a.atCol,
            entry₁₂ := hx ▸ b.atCol, entry₂₁ := hy ▸ b.atRow,
            entry₀₀ := a.terminal, entry₂₂ := b.terminal }⟩

private lemma avoid_cross {A : Type*} (d t : Fin 4 → A) (hd : Function.Injective d) :
    ∃ i j, i ≠ j ∧ d i ≠ t j ∧ d j ≠ t i := by
  classical
  by_contra! h
  have hij (i j : Fin 4) (ne : i ≠ j) : d i = t j ∨ d j = t i :=
    or_iff_not_imp_left.mpr (h i j ne)
  have h01 := hij 0 1 (by decide)
  have h02 := hij 0 2 (by decide)
  have h03 := hij 0 3 (by decide)
  have h12 := hij 1 2 (by decide)
  have h13 := hij 1 3 (by decide)
  have h23 := hij 2 3 (by decide)
  have di (i j : Fin 4) : d i = d j → i = j := @hd i j
  grind

/-- A finite bound before invoking triangle removal. -/
theorem exists_of_large_shadow (t : Finset (X × Y × D)) [ExplicitDisjoint t]
    (h : Fintype.card X * Fintype.card Y * 4 < #(shadows t)) : Nonempty (Arrangement t) := by
  classical
  obtain ⟨m, hm⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
    (f := (Shadow.mid (t := t))) (n := 4) (by simpa [Shadow] using h)
  let U : Finset (Shadow t) := univ.filter fun s ↦ s.mid = m
  change 4 < U.card at hm
  have triv : #(U.filter fun s ↦ s.dir = s.term) ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    simp [U] at ha hb
    obtain ⟨h₁,h₂⟩ := a.mid_eq_of_triv ha.2
    obtain ⟨h₃,h₄⟩ := b.mid_eq_of_triv hb.2
    have hh := ha.1.trans hb.1.symm
    exact Shadow.ext_x hh <| h₁.symm.trans <| (congrArg Prod.fst hh).trans h₃
  let U' := U.filter fun s ↦ s.dir ≠ s.term
  have sz : 4 ≤ U'.card := by
    have := U.card_filter_add_card_filter_not (fun s ↦ s.dir = s.term)
    change _ + U'.card = U.card at this
    omega
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 4) (s := U')
    (by simpa using sz)
  have local_spec (i : Fin 4) : (e i).mid = m ∧ (e i).dir ≠ (e i).term := by
    simpa [U', U] using (Set.range_subset_iff.mp he i)
  have hh (i j : Fin 4) : (e i).mid = (e j).mid := (local_spec i).1.trans (local_spec j).1.symm
  have hd : Function.Injective (fun i ↦ (e i).dir) :=
    fun {i j} h ↦ e.injective (Shadow.ext_dir (hh i j) h)
  obtain ⟨i, j, ne, hi, hj⟩ := avoid_cross _ (fun i ↦ (e i).term) hd
  exact assemble (hh i j) (fun eq ↦ ne (e.injective eq)) (local_spec i).2 (local_spec j).2 hi hj

abbrev size (X Y D : Type*) [Fintype X] [Fintype Y] [Fintype D] : ℕ :=
  Fintype.card X + Fintype.card Y + Fintype.card D

/-- Dense linear tables on sufficiently many labels have the desired patch. -/
theorem exists_of_dense (t : Finset (X × Y × D)) [ExplicitDisjoint t] (ε : ℝ)
    (ht : ε * (size X Y D : ℝ)^2 ≤ #t)
    (hn : 4 < triangleRemovalBound ε * size X Y D) : Nonempty (Arrangement t) := by
  classical
  set N := size X Y D
  have hN : 0 < N := by
    by_contra! h; have h := Nat.le_zero.mp h; simp [h] at hn; linarith
  have htri := (farFromTriangleFree t (ε := ε) (by exact_mod_cast ht)).le_card_cliqueFinset
  rw [← card_shadows] at htri
  simp only [Fintype.card_sum] at htri
  rw [← add_assoc] at htri
  change triangleRemovalBound ε * (N : ℝ)^3 ≤ _ at htri
  apply exists_of_large_shadow
  have bound : Fintype.card X * Fintype.card Y * 4 ≤ N^2*4 := by
    unfold N size
    rw [sq]; gcongr <;> omega
  refine lt_of_le_of_lt bound ?_
  exact_mod_cast (calc
    (N : ℝ)^2 * 4 < (N:ℝ)^2 * (triangleRemovalBound ε * N) :=
      mul_lt_mul_of_pos_left hn (pow_pos (Nat.cast_pos.mpr hN) _)
    _ = triangleRemovalBound ε * (N : ℝ)^3 := by ring
    _ ≤ _ := htri)
namespace Arrangement
variable {t u : Finset (X × Y × D)}
noncomputable def rows (a : Arrangement t) : Finset X := univ.image a.row
noncomputable def cols (a : Arrangement t) : Finset Y := univ.image a.col
noncomputable def dirs (a : Arrangement t) : Finset D := {a.dir₁,a.dir₂,a.term₁,a.term₂}

def mono (a : Arrangement u) (h : u ⊆ t) : Arrangement t :=
  { a with
    entry₀₁ := h a.entry₀₁, entry₁₀ := h a.entry₁₀,
    entry₁₂ := h a.entry₁₂, entry₂₁ := h a.entry₂₁,
    entry₀₀ := h a.entry₀₀, entry₂₂ := h a.entry₂₂ }

/-- Disjoint row, column and direction labels. -/
def Separated (a : Arrangement t) (b : Arrangement u) : Prop :=
  Disjoint a.rows b.rows ∧ Disjoint a.cols b.cols ∧ Disjoint a.dirs b.dirs

lemma row_used (a : Arrangement t) {x} (hx : x ∈ a.rows) : ∃ y d, (x,y,d) ∈ t := by
  classical
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  fin_cases i
  · exact ⟨_,_,a.entry₀₁⟩
  · exact ⟨_,_,a.entry₁₀⟩
  · exact ⟨_,_,a.entry₂₁⟩
lemma col_used (a : Arrangement t) {y} (hy : y ∈ a.cols) : ∃ x d, (x,y,d) ∈ t := by
  classical
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  fin_cases i
  · exact ⟨_,_,a.entry₁₀⟩
  · exact ⟨_,_,a.entry₀₁⟩
  · exact ⟨_,_,a.entry₁₂⟩
lemma dir_used (a : Arrangement t) {d} (hd : d ∈ a.dirs) : ∃ x y, (x,y,d) ∈ t := by
  simp only [dirs, mem_insert, mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact ⟨_,_,a.entry₀₁⟩
  · exact ⟨_,_,a.entry₁₂⟩
  · exact ⟨_,_,a.entry₀₀⟩
  · exact ⟨_,_,a.entry₂₂⟩
end Arrangement

lemma ExplicitDisjoint_mono {s t : Finset (X × Y × D)} (h : s ⊆ t) [ExplicitDisjoint t] :
    ExplicitDisjoint s :=
  ⟨fun {_ _ _ _} ha hb ↦ ExplicitDisjoint.inj₀ (h ha) (h hb),
   fun {_ _ _ _} ha hb ↦ ExplicitDisjoint.inj₁ (h ha) (h hb),
   fun {_ _ _ _} ha hb ↦ ExplicitDisjoint.inj₂ (h ha) (h hb)⟩

private lemma card_bad_rows (t : Finset (X × Y × D)) [ExplicitDisjoint t] (B : Finset X) :
    #(t.filter fun z ↦ z.1 ∈ B) ≤ #B * Fintype.card Y := by
  classical
  rw [← @card_univ Y, ← card_product]
  apply card_le_card_of_injOn (fun z ↦ (z.1, z.2.1))
  · intro z hz; exact mem_product.mpr ⟨(mem_filter.mp hz).2, mem_univ _⟩
  · rintro ⟨a,b,c⟩ h ⟨x,y,d⟩ h' he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact Prod.ext rfl (Prod.ext rfl (ExplicitDisjoint.inj₂ (mem_filter.mp h).1 (mem_filter.mp h').1))

private lemma card_bad_cols (t : Finset (X × Y × D)) [ExplicitDisjoint t] (B : Finset Y) :
    #(t.filter fun z ↦ z.2.1 ∈ B) ≤ #B * Fintype.card X := by
  classical
  rw [← @card_univ X, ← card_product]
  apply card_le_card_of_injOn (fun z ↦ (z.2.1,z.1))
  · intro z hz; exact mem_product.mpr ⟨(mem_filter.mp hz).2, mem_univ _⟩
  · rintro ⟨a,b,c⟩ h ⟨x,y,d⟩ h' he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact Prod.ext rfl (Prod.ext rfl (ExplicitDisjoint.inj₂ (mem_filter.mp h).1 (mem_filter.mp h').1))

private lemma card_bad_dirs (t : Finset (X × Y × D)) [ExplicitDisjoint t] (B : Finset D) :
    #(t.filter fun z ↦ z.2.2 ∈ B) ≤ #B * Fintype.card X := by
  classical
  rw [← @card_univ X, ← card_product]
  apply card_le_card_of_injOn (fun z ↦ (z.2.2,z.1))
  · intro z hz; exact mem_product.mpr ⟨(mem_filter.mp hz).2, mem_univ _⟩
  · rintro ⟨a,b,c⟩ h ⟨x,y,d⟩ h' he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact Prod.ext rfl (Prod.ext (ExplicitDisjoint.inj₁ (mem_filter.mp h).1 (mem_filter.mp h').1) rfl)

noncomputable def restrictTable (t : Finset (X × Y × D))
    (A : Finset X) (B : Finset Y) (C : Finset D) : Finset (X × Y × D) :=
  t.filter fun z ↦ z.1 ∉ A ∧ z.2.1 ∉ B ∧ z.2.2 ∉ C

lemma loss (t : Finset (X × Y × D)) [ExplicitDisjoint t] (A : Finset X) (B : Finset Y) (C : Finset D) :
    #t ≤ #(restrictTable t A B C) + #A*Fintype.card Y + #B*Fintype.card X + #C*Fintype.card X := by
  classical
  let U := restrictTable t A B C
  let R := t.filter fun z ↦ z.1 ∈ A; let S := t.filter fun z ↦ z.2.1 ∈ B
  let T := t.filter fun z ↦ z.2.2 ∈ C
  have hcov : t ⊆ U ∪ R ∪ S ∪ T := by
    intro z hz; simp [U,R,S,T,restrictTable,hz]; tauto
  refine (card_le_card hcov).trans ?_
  have h1 := card_union_le U R; have h2 := card_union_le (U∪R) S; have h3 := card_union_le (U∪R∪S) T
  have hR := card_bad_rows t A; have hS := card_bad_cols t B; have hT := card_bad_dirs t C
  change #R ≤ _ at hR; change #S ≤ _ at hS; change #T ≤ _ at hT
  change _ ≤ #U + _ + _ + _
  omega

/-- We can extract arbitrary boundedly many open-or-closed patches at a quadratic entry count. -/
theorem exists_pack (ε : ℝ) (hn : 4 < triangleRemovalBound ε * size X Y D)
    (m : ℕ) (t : Finset (X × Y × D)) [ExplicitDisjoint t]
    (ht : ε * (size X Y D : ℝ)^2 + ((m*10*size X Y D:ℕ) : ℝ) ≤ #t) :
    ∃ P : List (Arrangement t), P.length = m ∧ P.Pairwise Arrangement.Separated := by
  classical
  set N := size X Y D
  induction m generalizing t with
  | zero => exact ⟨[], rfl, .nil⟩
  | succ m ih =>
    obtain ⟨a⟩ := exists_of_dense t ε (by dsimp [N] at ht; linarith only [ht, Nat.cast_nonneg (α:=ℝ) ((m + 1)*10*size X Y D)]) hn
    let u := restrictTable t a.rows a.cols a.dirs
    have hus : u ⊆ t := filter_subset ..
    letI := ExplicitDisjoint_mono hus
    have hlim : #t ≤ #u + 10 * N := by
      refine (loss t a.rows a.cols a.dirs).trans ?_
      have h1 : #a.rows ≤ 3 := by simpa [Arrangement.rows] using card_image_le (s := univ) (f := a.row)
      have h2 : #a.cols ≤ 3 := by simpa [Arrangement.cols] using card_image_le (s := univ) (f := a.col)
      have h3 : #a.dirs ≤ 4 := by
        unfold Arrangement.dirs
        calc
          _ ≤ _ := card_insert_le _ _
          _ ≤ 4 := by have h := card_insert_le a.dir₂ {a.term₁, a.term₂}; have h' := card_insert_le a.term₁ {a.term₂}; simp only [card_singleton] at h'; omega
      calc
        _ ≤ #u + 3 * N + 3 * N + 4 * N := by
          gcongr <;> simp only [N,size] <;> omega
        _ = _ := by omega
    have hreal : (#t : ℝ) ≤ #u + 10*(N:ℝ) := by exact_mod_cast hlim
    obtain ⟨P,hsize,hpair⟩ := ih u (by
      change ε * (N:ℝ)^2 + _ ≤ _ at ht ⊢
      push_cast at ht ⊢; nlinarith only [ht,hreal])
    let lift : Arrangement u → Arrangement t := fun b ↦ b.mono hus
    refine ⟨a :: P.map lift, by simp [hsize], List.pairwise_cons.mpr ⟨?_, ?_⟩⟩
    · intro c hc
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hc
      change a.Separated b
      refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_⟩
      · intro x hx hxx
        obtain ⟨y,d,hd⟩ := b.row_used hxx
        exact (mem_filter.mp hd).2.1 hx
      · intro y hy hyy
        obtain ⟨x,d,hd⟩ := b.col_used hyy
        exact (mem_filter.mp hd).2.2.1 hy
      · intro d hd hdd
        obtain ⟨x,y,h⟩ := b.dir_used hdd
        exact (mem_filter.mp h).2.2.2 hd
    · rw [List.pairwise_map]
      exact hpair
/-- Thin any list by a bounded-fiber projection at a controlled cost. -/
theorem thin_one {I K : Type*} [DecidableEq K] (t : Finset I) (s : Finset I) (hs : s ⊆ t) (f : I → K)
    (k : ℕ) (h : ∀ y, #(t.filter fun i ↦ f i = y) ≤ k) :
    ∃ u ⊆ s, #s ≤ k * #u ∧ Set.InjOn f u := by
  classical
  obtain ⟨V,hVs,hbij⟩ := Set.exists_subset_bijOn (s : Set I) f
  let u := s.filter fun i ↦ i ∈ V
  have hu : (u : Set I) = V := by
    ext i; change i ∈ s.filter _ ↔ i ∈ V
    exact mem_filter.trans ⟨And.right, fun hi ↦ ⟨hVs hi,hi⟩⟩
  have hii : Set.InjOn f u := hu.symm ▸ hbij.injOn
  have him : u.image f = s.image f := by
    apply coe_injective; simp only [coe_image,hu,hbij.image_eq]
  refine ⟨u, filter_subset .., ?_, hii⟩
  have hn : ∀ b ∈ s.image f, #(s.filter fun a ↦ f a = b) ≤ k := fun b _ ↦
    (card_le_card (filter_subset_filter _ hs)).trans (h b)
  have hc := card_le_mul_card_image s k hn
  rwa [← him, card_image_of_injOn hii] at hc

/-- Bounded pair fibers and bounded witness fibers allow a linear subtable in
which no two entries use the same witness. -/
theorem thin_table {W : Type*} (t : Finset (X × Y × D)) (w : X × Y × D → W) (b h : ℕ)
    (hXY : ∀ p : X × Y, #(t.filter fun v ↦ (v.1,v.2.1) = p) ≤ b)
    (hXD : ∀ p : X × D, #(t.filter fun v ↦ (v.1,v.2.2) = p) ≤ b)
    (hYD : ∀ p : Y × D, #(t.filter fun v ↦ v.2 = p) ≤ b)
    (hw : ∀ l, #(t.filter fun v ↦ w v = l) ≤ h) :
    ∃ u ⊆ t, #t ≤ (b^3*h) * #u ∧ ExplicitDisjoint u ∧ Set.InjOn w u := by
  classical
  obtain ⟨r,hr,hc₁,hi₁⟩ := thin_one t t (Subset.rfl) (fun v ↦ (v.1,v.2.1)) b hXY
  obtain ⟨s,hs,hc₂,hi₂⟩ := thin_one t r hr (fun v ↦ (v.1,v.2.2)) b hXD
  obtain ⟨v,hv,hc₃,hi₃⟩ := thin_one t s (hs.trans hr) (fun v ↦ v.2) b hYD
  obtain ⟨u,hu,hc₄,hi₄⟩ := thin_one t v ((hv.trans hs).trans hr) w h hw
  have hi₁ := Set.InjOn.mono (f := fun v : X × Y × D ↦ (v.1,v.2.1)) (show (u : Set _) ⊆ ↑r from (hu.trans hv).trans hs) hi₁
  have hi₂ := Set.InjOn.mono (f := fun v : X × Y × D ↦ (v.1,v.2.2)) (show (u : Set _) ⊆ ↑s from hu.trans hv) hi₂
  have hi₃ := Set.InjOn.mono (f := fun v : X × Y × D ↦ v.2) (show (u : Set _) ⊆ ↑v from hu) hi₃
  refine ⟨u, (((hu.trans hv).trans hs).trans hr), ?_, ?_, hi₄⟩
  · calc
      #t ≤ b*(b*(b*(h*#u))) := hc₁.trans <| Nat.mul_le_mul_left _ <| hc₂.trans <|
        Nat.mul_le_mul_left _ <| hc₃.trans <| Nat.mul_le_mul_left _ hc₄
      _ = _ := by ring
  · constructor
    · intro x y d x' ha hb; exact congrArg Prod.fst (hi₃ ha hb rfl)
    · intro x y d y' ha hb; exact congrArg (fun v ↦ v.2.1) (hi₂ ha hb rfl)
    · intro x y d d' ha hb; exact congrArg (fun v ↦ v.2.2) (hi₁ ha hb rfl)
end Erdos713.W6Table
#print axioms Erdos713.W6Table.exists_pack
#print axioms Erdos713.W6Table.thin_table
