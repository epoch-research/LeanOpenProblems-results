import Submission.CapFertileCharge

/-! Local extension for fertile and open auxiliaries. We explicitly reserve the full
column, both distinct side columns and the auxiliary before taking the pure columns. -/
namespace Cap713.Sample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {G : Graph n} {p q l r : Fin n}

lemma code_pos_ne {x y : Fin n} (h : 0 < code G x y) : x ≠ y := by
  rintro rfl; simp [code] at h

/-- Either nonadjacent roots or an auxiliary missing both roots protects the side
columns from collisions with the opposite root. -/
def Protected (G : Graph n) (p q r : Fin n) := ¬ G.Adj p q ∨ (¬ G.Adj r p ∧ ¬ G.Adj r q)

/-- Four prescribed labels, plus an already screened reservoir for the pure columns. -/
lemma local_of_four {u v : Fin n} (F A : Finset (Fin n))
    (hl : l ∈ pool G p q) (hr : G.Adj r l) (hu : u ∈ pool G p r) (hv : v ∈ pool G q r)
    (hul : u ≠ l) (hvl : v ≠ l) (hvu : v ≠ u) (hrp : r ≠ p) (hrq : r ≠ q)
    (hsafe : Protected G p q r) (hF : l ∉ F ∧ u ∉ F ∧ v ∉ F ∧ r ∉ F)
    (ha : t-1 ≤ A.card)
    (hA : ∀ z ∈ A, z ∈ pool G p q ∧ z ∉ F ∧ z ≠ l ∧ z ≠ u ∧ z ≠ v ∧ z ≠ r) :
    ∃ w : Local G p q, w.label (.inr 0) = l ∧ w.label (.inr 3) = r ∧ ∀ i, w.label i ∉ F := by
  classical
  obtain ⟨hpl,hql⟩ := mem_pool_iff.mp hl
  obtain ⟨hpu,hru⟩ := mem_pool_iff.mp hu
  obtain ⟨hqv,hrv⟩ := mem_pool_iff.mp hv
  have huq : u ≠ q := by rintro rfl; rcases hsafe with h|h; exact h hpu; exact h.2 hru
  have hvp : v ≠ p := by rintro rfl; rcases hsafe with h|h; exact h hqv.symm; exact h.1 hrv
  let quad : Fin 4 ↪ Fin n := ⟨![l,u,v,r],by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [hr.ne,hru.ne,hrv.ne,Ne.symm hul,Ne.symm hvl,Ne.symm hvu,hr.ne',hru.ne',hrv.ne']⟩
  let pure := (takeMembers A (t-1) ha).trans (Function.Embedding.subtype _)
  have hhit (i) := hA (pure i) (takeMembers A (t-1) ha i).property
  let lab := joinLabels pure quad (fun i j => by
    obtain ⟨_,_,h₀,h₁,h₂,h₃⟩ := hhit i; fin_cases j <;> assumption)
  let w : Local G p q := {
    label := lab
    pureP := fun i => (mem_pool_iff.mp (hhit i).1).1
    pureQ := fun i => (mem_pool_iff.mp (hhit i).1).2
    fullP := hpl, fullQ := hql, leftP := hpu, rightQ := hqv
    auxF := hr, auxL := hru, auxR := hrv
    freshP := by rintro (i|j); exact (mem_pool_iff.mp (hhit i).1).1.ne'; fin_cases j <;> first | exact hpl.ne' | exact hpu.ne' | exact hvp | exact hrp
    freshQ := by rintro (i|j); exact (mem_pool_iff.mp (hhit i).1).2.ne'; fin_cases j <;> first | exact hql.ne' | exact huq | exact hqv.ne' | exact hrq }
  refine ⟨w,rfl,rfl,?_⟩; rintro (i|j)
  · exact (hhit i).2.1
  · obtain ⟨h₀,h₁,h₂,h₃⟩ := hF; fin_cases j <;> assumption

lemma rich_sides (h : r ∈ richAux G p q l) : ∃ u ∈ pool G p r, ∃ v ∈ pool G q r,
    u ≠ l ∧ v ≠ l ∧ v ≠ u := by
  obtain ⟨_,hp,hq⟩ := mem_filter.mp h
  have hP := hp.trans (pool_ge_code p r)
  have hQ := hq.trans (pool_ge_code q r)
  obtain ⟨u,hu,hu'⟩ := exists_mem_ne (by omega : 1 < (pool G p r).card) l
  have hbad : ({l,u} : Finset _).card ≤ 2 := card_le_two
  obtain ⟨v,hv⟩ := sdiff_nonempty_of_card_lt_card (hbad.trans_lt (by omega : 2 < (pool G q r).card))
  obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
  exact ⟨u,hu,v,hv,hu',fun he => hv' (he ▸ mem_insert_self ..),fun he => hv' (he ▸ mem_insert_of_mem (mem_singleton_self _))⟩

/-- A fertile-pool candidate outside the root pool works, even with a forbidden set,
provided its side columns cannot enter the forbidden set. Two surplus slots are used. -/
theorem local_of_rich (F : Finset (Fin n)) (hl : l ∈ pool G p q) (h : r ∈ richAux G p q l)
    (ho : r ∉ pool G p q) (hs : Protected G p q r) (hfl : l ∉ F) (hfr : r ∉ F)
    (hfa : ∀ z, G.Adj r z → z ∉ F) (hc : F.card + t + 2 ≤ (pool G p q).card) :
    ∃ w : Local G p q, w.label (.inr 0) = l ∧ w.label (.inr 3) = r ∧ ∀ i, w.label i ∉ F := by
  classical
  obtain ⟨u,hu,v,hv,hul,hvl,hvu⟩ := rich_sides h
  obtain ⟨ha,hpr,hqr⟩ := mem_filter.mp h
  have har := (G.mem_neighborFinset _ _).mp ha
  let A := (pool G p q \ F) \ {l,u,v}
  have h3 : ({l,u,v} : Finset _).card ≤ 3 := (card_insert_le ..).trans (Nat.add_le_add_right card_le_two _)
  have h₁ := card_le_card_sdiff_add_card (s:=pool G p q) (t:=F)
  have h₂ := card_le_card_sdiff_add_card (s:=pool G p q \ F) (t:={l,u,v})
  have hA : t-1 ≤ A.card := by dsimp only [A]; omega
  apply local_of_four F A hl har.symm hu hv hul hvl hvu
      (Ne.symm (code_pos_ne (by omega : 0 < code G p r))) (Ne.symm (code_pos_ne (by omega : 0 < code G q r))) hs
      ⟨hfl,hfa _ (mem_pool_iff.mp hu).2,hfa _ (mem_pool_iff.mp hv).2,hfr⟩ hA
  intro z hz
  obtain ⟨hz,hspec⟩ := mem_sdiff.mp hz
  obtain ⟨hz,hzF⟩ := mem_sdiff.mp hz
  simp only [mem_insert,mem_singleton,not_or] at hspec
  exact ⟨hz,hzF,hspec.1,hspec.2.1,hspec.2.2,ne_of_mem_of_not_mem hz ho⟩

lemma bounded_rich_valid (hl : l ∈ pool G p q) (hc : t+2 ≤ code G p q)
    (h : ¬ G.Adj p q) : richAux G p q l \ pool G p q ⊆ validAux G p q l := by
  intro r hr; obtain ⟨hr,ho⟩ := mem_sdiff.mp hr
  obtain ⟨w,hw₁,hw₂,_⟩ := local_of_rich ∅ hl hr ho (Or.inl h) (notMem_empty _) (notMem_empty _) (fun _ _ => notMem_empty _)
    (by simpa using hc.trans (pool_ge_code p q))
  exact mem_filter.mpr ⟨mem_univ _,w,hw₁,hw₂⟩

def OpenAux (G : Graph n) (p q r : Fin n) : Prop := r ≠ p ∧ r ≠ q ∧
  ¬ pool G p r ⊆ pool G p q ∧ ¬ pool G q r ⊆ pool G p q

def opens (G : Graph n) (p q l : Fin n) := (G.neighborFinset l).filter (OpenAux G p q)

/-- For open auxiliaries the two outside columns are automatically different.
No surplus slot in the root pool is needed. -/
lemma open_valid (hl : l ∈ pool G p q) (hc : t ≤ code G p q) (hn : ¬ G.Adj p q) :
    opens G p q l \ pool G p q ⊆ validAux G p q l := by
  classical
  intro r hr; obtain ⟨hr,hr'⟩ := mem_sdiff.mp hr
  obtain ⟨ha,hrp,hrq,hpr,hqr⟩ := mem_filter.mp hr
  obtain ⟨u,hu,hu'⟩ := Finset.not_subset.mp hpr
  obtain ⟨v,hv,hv'⟩ := Finset.not_subset.mp hqr
  have hvu : v ≠ u := by rintro rfl; exact hu' (mem_pool_iff.mpr ⟨(mem_pool_iff.mp hu).1,(mem_pool_iff.mp hv).1⟩)
  let A := pool G p q \ {l}
  have hA : t-1 ≤ A.card := by
    have h := card_le_card_sdiff_add_card (s:=pool G p q) (t:={l}); rw [card_singleton] at h
    have h' := hc.trans (pool_ge_code p q); dsimp only [A]; omega
  have hsafe := local_of_four (G:=G) ∅ A hl ((G.mem_neighborFinset _ _).mp ha).symm hu hv
    (Ne.symm (ne_of_mem_of_not_mem hl hu')) (Ne.symm (ne_of_mem_of_not_mem hl hv')) hvu hrp hrq (Or.inl hn) (by simp) hA
  obtain ⟨w,w₁,w₂,_⟩ := hsafe (by
    intro z hz; obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    exact ⟨hz,notMem_empty _,fun he => hz' (mem_singleton.mpr he),ne_of_mem_of_not_mem hz hu',ne_of_mem_of_not_mem hz hv',ne_of_mem_of_not_mem hz hr'⟩)
  exact mem_filter.mpr ⟨mem_univ _,w,w₁,w₂⟩

/-- Uniform relation used in the bounded-pool lemma. -/
def manyAux (G : Graph n) (K : ℕ) (η : ℝ) (p q : Fin n) : Prop :=
  t ≤ code G p q ∧ code G p q ≤ K ∧ ∃ l ∈ pool G p q, η*Real.sqrt n ≤ size (validAux G p q l)

lemma fertile_manyAux (K : ℕ) (η : ℝ) (hl : l ∈ pool G p q) (hc : t+2 ≤ code G p q)
    (hk : code G p q ≤ K) (hn : ¬ G.Adj p q) (hf : Fertile G p q l)
    (hd : η*Real.sqrt n + K ≤ (G.degree l : ℝ)/2) : manyAux G K η p q := by
  have hne := code_pos_ne (by omega : 0 < code G p q)
  have h₁ : size (pool G p q) ≤ (K:ℝ) := by simp only [code,if_neg hne] at hk; unfold size; exact_mod_cast hk
  have h₂ : (G.degree l : ℝ) ≤ 2*size (richAux G p q l) := by
    unfold size; exact_mod_cast (show G.degree l ≤ 2*(richAux G p q l).card from hf)
  refine ⟨by omega,hk,l,hl,le_trans ?_ (size_mono (bounded_rich_valid hl hc hn))⟩
  linarith [size_sdiff (S:=richAux G p q l) (T:=pool G p q)]

lemma open_manyAux (K : ℕ) (η : ℝ) (hl : l ∈ pool G p q) (hc : t ≤ code G p q)
    (hk : code G p q ≤ K) (hn : ¬ G.Adj p q)
    (hd : η*Real.sqrt n + K ≤ size (opens G p q l)) : manyAux G K η p q := by
  have ht : 0<t := by decide
  have hne := code_pos_ne (ht.trans_le hc)
  have h₁ : size (pool G p q) ≤ (K:ℝ) := by simp only [code,if_neg hne] at hk; unfold size; exact_mod_cast hk
  refine ⟨hc,hk,l,hl,le_trans ?_ (size_mono (open_valid hl hc hn))⟩
  linarith [size_sdiff (S:=opens G p q l) (T:=pool G p q)]

end
end Cap713.Sample
