import Submission.ShadowRepeatRamsey
import Submission.ShadowRepeatPool

/-! Ordered quadrangles inside a clean sample; closing a quadrangle either
entirely in the ten-set or with its last diagonal point outside. -/
namespace Shadow713.Trace.Repeat
open Finset Function LinearRemoval
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u v

variable {P B : Type*} [Fintype P] [Fintype B] (T : Trace P B)

/-- Both tests refer only to the points in this sample. -/
structure Clean (X : Finset P) : Prop where
  pairs : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ T.bad x y
  red : ∀ p : Fin 7 → P, Injective p → (∀ i, p i ∈ X) →
    ∃ i, H ≤ T.mult (tripleSet (p ∘ sideRows i))

def RedClique (L : Finset P) := ∀ t ⊆ L, t.card = 3 → H ≤ T.mult t

theorem pick {X : Type*} {s : Finset X} {n : ℕ} (h : n ≤ s.card) :
    ∃ f : Fin n ↪ X, ∀ i, f i ∈ s := by
  let e := (Fin.castLEEmb h).trans s.equivFin.symm.toEmbedding
  exact ⟨e.trans (Embedding.subtype _),fun i ↦ (e i).property⟩

theorem pick_off {X : Type*} {s e : Finset X} {n : ℕ} (h : e.card + n ≤ s.card) :
    ∃ f : Fin n ↪ X, ∀ i, f i ∈ s ∧ f i ∉ e := by
  have hc := le_card_sdiff e s
  obtain ⟨f,hf⟩ := pick (s := s \ e) (by omega : n ≤ _)
  exact ⟨f,fun i ↦ mem_sdiff.mp (hf i)⟩

omit [Fintype P] in
theorem side_sub {p : Fin 7 → P} {X : Finset P} (hp : ∀ j, p j ∈ X) (i : Fin 6) :
    tripleSet (p ∘ sideRows i) ⊆ X := by
  intro x hx; obtain ⟨a,_,rfl⟩ := mem_image.mp hx; apply hp

omit [Fintype P] in
theorem side_card {p : Fin 7 → P} (hp : Injective p) (i : Fin 6) :
    (tripleSet (p ∘ sideRows i)).card = 3 := card_tripleSet (hp.comp (sideRows_linear.1 i))

theorem seed_threshold : ∃ R : ℕ, ∀ (P : Type u) [Fintype P] (B : Type v) [Fintype B]
    (T : Trace P B) (X : Finset P), R ≤ X.card → Clean T X →
    ∃ L ⊆ X, L.card = 10 ∧ RedClique T L := by
  obtain ⟨R,hR⟩ := seed_ramsey.{u}; refine ⟨R,?_⟩
  intro P _ B _ T X hx hc
  rcases hR P X hx (fun t ↦ decide (H ≤ T.mult t)) with ⟨L,hL,hn,hm⟩ | ⟨L,hL,hn,hm⟩
  · exact ⟨L,hL,hn,fun t ht hd ↦ of_decide_eq_true (hm t ht hd)⟩
  · obtain ⟨p,hp⟩ := pick hn.ge
    obtain ⟨i,hi⟩ := hc.red p p.injective (fun j ↦ hL (hp j))
    exact (of_decide_eq_false (hm _ (side_sub hp i) (side_card p.injective i)) hi).elim

private def leftCorner : Fin 6 → Fin 4 := ![0,2,0,1,0,1]
private def rightCorner : Fin 6 → Fin 4 := ![1,3,2,3,3,2]
private def tip : Fin 6 → Fin 3 := ![0,0,1,1,2,2]

omit [Fintype P] in
private theorem side_eq (c : Fin 4 → P) (z : Fin 3 → P) (i : Fin 6) :
    tripleSet (Fin.append c z ∘ sideRows i) = {c (leftCorner i), c (rightCorner i), z (tip i)} := by
  rw [tripleSet_eq]; fin_cases i <;> rfl

omit [Fintype P] in
private theorem on_append {c : Fin 4 → P} {z : Fin 3 → P} {X : Finset P}
    (hc : ∀ i, c i ∈ X) (hz : ∀ i, z i ∈ X) : ∀ i, Fin.append c z i ∈ X := by
  exact Fin.addCases (fun i ↦ by simpa using hc i) (fun i ↦ by simpa using hz i)

private theorem force {k δ : ℝ} (h : T.AtScale k δ) {X : Finset P} (hc : Clean T X)
    {p : Fin 7 → P} (hp : Injective p) (hm : ∀ i, p i ∈ X)
    (hr : ∀ i, H ≤ T.mult (tripleSet (p ∘ sideRows i))) :
    (1-δ)*k ≤ (T.mult {p 4,p 5,p 6} : ℝ) :=
  h.closure p ⟨hp,fun i j hij ↦ hc.pairs _ (hm i) _ (hm j) (hp.ne hij)⟩ hr

private theorem force_append {k δ : ℝ} (h : T.AtScale k δ) {X : Finset P} (hc : Clean T X)
    (c : Fin 4 → P) (z : Fin 3 → P) (hp : Injective (Fin.append c z))
    (hm : ∀ i, Fin.append c z i ∈ X) (hr : ∀ i, H ≤ T.mult (tripleSet (Fin.append c z ∘ sideRows i))) :
    (1-δ)*k ≤ (T.mult {z 0,z 1,z 2} : ℝ) := by
  have hh := force T h hc (p := Fin.append c z) hp hm hr
  change (1-δ)*k ≤ (T.mult {Fin.append c z (Fin.natAdd 4 0),Fin.append c z (Fin.natAdd 4 1),Fin.append c z (Fin.natAdd 4 2)} : ℝ) at hh
  simpa only [Fin.append_right] using hh

/-- Any prescribed diagonal triple in a red ten-set is forced. -/
theorem clique_high {k δ : ℝ} (h : T.AtScale k δ) {X L : Finset P} (hc : Clean T X)
    (hl : L ⊆ X) (hn : L.card = 10) (hr : RedClique T L)
    (z : Fin 3 → P) (hz : Injective z) (hzL : ∀ i, z i ∈ L) :
    (1-δ)*k ≤ (T.mult {z 0,z 1,z 2} : ℝ) := by
  obtain ⟨c,hcL⟩ := pick_off (s := L) (e := tripleSet z) (n := 4) (by rw [card_tripleSet hz,hn]; decide)
  have hp : Injective (Fin.append c z) := Fin.append_injective_iff.mpr
    ⟨c.injective,hz,fun i j he ↦ (hcL i).2 (he ▸ mem_image_of_mem z (mem_univ j))⟩
  have hm := on_append (fun i ↦ (hcL i).1) hzL
  exact force_append T h hc c z hp (fun i ↦ hl (hm i)) (fun i ↦ hr _ (side_sub hm i) (side_card hp i))

omit [Fintype P] in
theorem inj_three {a b x : P} (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) :
    Injective ![a,b,x] := by
  simp only [Matrix.vecCons,Fin.cons_injective_iff]
  simp [hab,hax,hbx,Function.Injective,eq_iff_true_of_subsingleton]

/-- Two disjoint red pairs at an outsider put it on almost the whole seed pool.
The two edges must occupy exactly the opposite sides ending at slot six. -/
private theorem matched {k δ : ℝ} (h : T.AtScale k δ) {X L : Finset P} (hc : Clean T X)
    (hl : L ⊆ X) (hn : L.card = 10) (hr : RedClique T L) {x : P} (hx : x ∈ X) (hxl : x ∉ L)
    (c : Fin 4 → P) (hcj : Injective c) (hcL : ∀ i, c i ∈ L)
    (h03 : H ≤ T.mult {c 0,c 3,x}) (h12 : H ≤ T.mult {c 1,c 2,x}) :
    ((misses T (T.pool L) x).card : ℝ) ≤ 2*δ*k := by
  obtain ⟨u,hu⟩ := pick_off (s := L) (e := univ.image c) (n := 2)
    (by simp [card_image_of_injective _ hcj,hn])
  let z : Fin 3 → P := ![u 0,u 1,x]
  have huz (i : Fin 2) : u i ≠ x := fun he ↦ hxl (he ▸ (hu i).1)
  have hz : Injective z := inj_three (u.injective.ne (by decide)) (huz 0) (huz 1)
  have hcz (i j) : c i ≠ z j := by
    have hd (l : Fin 2) : c i ≠ u l := fun he ↦ (hu l).2 (he ▸ mem_image_of_mem c (mem_univ i))
    fin_cases j
    · exact hd 0
    · exact hd 1
    · change c i ≠ x; exact fun he ↦ hxl (he ▸ hcL i)
  have hp := Fin.append_injective_iff.mpr ⟨hcj,hz,hcz⟩
  have hzx (j) : z j ∈ X := by fin_cases j; exacts [hl (hu 0).1,hl (hu 1).1,hx]
  have red (i : Fin 6) : H ≤ T.mult (tripleSet (Fin.append c z ∘ sideRows i)) := by
    have aux (i : Fin 6) (ht : z (tip i) ∈ L) : H ≤ T.mult (tripleSet (Fin.append c z ∘ sideRows i)) :=
      hr _ (by rw [side_eq]; exact insert_subset (hcL _) (insert_subset (hcL _) (singleton_subset_iff.mpr ht))) (side_card hp i)
    fin_cases i
    · exact aux _ (hu 0).1
    · exact aux _ (hu 0).1
    · exact aux _ (hu 1).1
    · exact aux _ (hu 1).1
    · rw [side_eq]; exact h03
    · rw [side_eq]; exact h12
  exact misses_le T h (u.injective.ne (by decide : (0 : Fin 2) ≠ 1))
    (pool_anti T (insert_subset (hu 0).1 (singleton_subset_iff.mpr (hu 1).1))) (force_append T h hc c z hp (on_append (fun i ↦ hl (hcL i)) hzx) red)

/-- An outsider not inheriting the seed pool has a two-vertex cover of its red link. -/
theorem weak_cover {k δ : ℝ} (h : T.AtScale k δ) {X L : Finset P} (hc : Clean T X)
    (hl : L ⊆ X) (hn : L.card = 10) (hr : RedClique T L) {x : P} (hx : x ∈ X) (hxl : x ∉ L)
    (hw : 2*δ*k < ((misses T (T.pool L) x).card : ℝ)) : ∃ F : Finset P, F.card ≤ 2 ∧
      ∀ a ∈ L, ∀ b ∈ L, a ≠ b → a ∉ F → b ∉ F → ¬ H ≤ T.mult {a,b,x} := by
  by_cases he : ∃ a ∈ L, ∃ e ∈ L, a ≠ e ∧ H ≤ T.mult {a,e,x}
  · obtain ⟨a,ha,e,he,hae,hr₁⟩ := he
    refine ⟨{a,e},card_le_two,?_⟩
    intro b hb c hcm hbc hb' hc' hr₂
    simp only [mem_insert,mem_singleton,not_or] at hb' hc'
    let f : Fin 4 → P := ![a,b,c,e]
    have hfi : Injective f := by
      dsimp only [f]; simp only [Matrix.vecCons,Fin.cons_injective_iff]
      simp [Ne.symm hb'.1,Ne.symm hc'.1,hae,hbc,hb'.2,hc'.2,Function.Injective,eq_iff_true_of_subsingleton]
    have hfl (i) : f i ∈ L := by fin_cases i; exacts [ha,hb,hcm,he]
    exact hw.not_ge (matched T h hc hl hn hr hx hxl f hfi hfl hr₁ hr₂)
  · exact ⟨∅,by simp,fun a ha b hb hab _ _ hr ↦ he ⟨a,ha,b,hb,hab,hr⟩⟩

/-- Three disjointly chosen outsiders with covered links would yield six thin sides. -/
theorem no_three_weak {X L : Finset P} (hc : Clean T X) (hl : L ⊆ X) (hn : L.card = 10)
    (z : Fin 3 ↪ P) (hz : ∀ i, z i ∈ X) (hzL : ∀ i, z i ∉ L) (F : Fin 3 → Finset P)
    (hf : ∀ i, (F i).card ≤ 2) (hmiss : ∀ i, ∀ a ∈ L, ∀ b ∈ L, a ≠ b → a ∉ F i → b ∉ F i →
      ¬ H ≤ T.mult {a,b,z i}) : False := by
  let V := univ.biUnion F
  have hV : V.card ≤ 6 := (card_biUnion_le_card_mul _ _ 2 (fun i _ ↦ hf i)).trans (by simp)
  obtain ⟨c,hcL⟩ := pick_off (s := L) (e := V) (n := 4) (by omega)
  have hp := Fin.append_injective_iff.mpr ⟨c.injective,z.injective,fun i j he ↦ hzL j (he ▸ (hcL i).1)⟩
  obtain ⟨i,hi⟩ := hc.red _ hp (on_append (fun i ↦ hl (hcL i).1) hz)
  rw [side_eq] at hi
  have hne : ∀ i, leftCorner i ≠ rightCorner i := by decide
  have hoff (j t) : c j ∉ F t := fun hm ↦ (hcL j).2 (mem_biUnion.mpr ⟨t,mem_univ _,hm⟩)
  exact hmiss _ _ (hcL _).1 _ (hcL _).1 (c.injective.ne (hne i)) (hoff _ _) (hoff _ _) hi

end
end Shadow713.Trace.Repeat
