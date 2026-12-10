import FormalConjecturesUtil

/-! ## Tail fans in a two-part minimum-degree core
All paths have vertex-disjoint fresh vertices, including their tips. This works
also for overlapping sides, since every new vertex is chosen avoiding *all*
previously embedded vertices. -/

namespace Erdos571.CK
open Finset Fintype Function
open scoped Classical

private theorem fan_grow {U V : Type*} [Fintype U] (G : SimpleGraph V)
    (z : U) (h : U → ℕ) (par : U → U) (hpar : ∀ i ≠ z, h (par i) < h i)
    (A : U → Finset V) (hz : (A z).Nonempty)
    (hdeg : ∀ i ≠ z, ∀ v ∈ A (par i), card U ≤ ((A i).filter (G.Adj v)).card) :
    ∃ f : U ↪ V, (∀ i, f i ∈ A i) ∧ (∀ i ≠ z, G.Adj (f (par i)) (f i)) := by
  classical
  let good (s : Finset U) (f : U → V) : Prop :=
    Set.InjOn f s ∧ (∀ i ∈ s, f i ∈ A i) ∧
      (∀ i ∈ s, i ≠ z → par i ∈ s ∧ G.Adj (f (par i)) (f i))
  let ok := (univ : Finset (Finset U)).filter (fun s ↦ ∃ f, good s f)
  obtain ⟨v,hv⟩ := hz
  have hn : ok.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_univ _, fun _ ↦ v, ?_⟩⟩
    simp [good]
  obtain ⟨s,hs,hmax⟩ := exists_max_image ok Finset.card hn
  obtain ⟨f,hinj,hmem,hadj⟩ := (mem_filter.mp hs).2
  by_cases hall : s = univ
  · subst s
    exact ⟨⟨f, by simpa using hinj⟩, fun i ↦ hmem i (mem_univ _),
      fun i hi ↦ (hadj i (mem_univ _) hi).2⟩
  have hlt : s.card < card U := by
    rw [← card_univ]
    exact card_lt_card <| Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hall⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image (univ \ s) h (by
    have hsnu : ¬ ((univ : Finset U) ⊆ s) := fun hh ↦ hall (subset_antisymm (subset_univ _) hh)
    obtain ⟨x,hxu,hxs⟩ := not_subset.mp hsnu
    exact ⟨_, mem_sdiff.mpr ⟨hxu,hxs⟩⟩)
  have hi' : i ∉ s := (mem_sdiff.mp hi).2
  have prev (hiz : i ≠ z) : par i ∈ s := by
    by_contra hc
    exact (Nat.not_le_of_lt (hpar i hiz)) (hmin _ (mem_sdiff.mpr ⟨mem_univ _,hc⟩))
  have add (w : V) (hw : w ∈ A i) (hfresh : w ∉ s.image f)
      (hstep : i ≠ z → G.Adj (f (par i)) w) : False := by
    let g : U → V := Function.update f i w
    have hgi : g i = w := Function.update_self ..
    have hgs {j : U} (hj : j ∈ s) : g j = f j :=
      by
        have hji : j ≠ i := by rintro rfl; exact hi' hj
        exact Function.update_of_ne hji ..
    have hg : good (insert i s) g := by
      refine ⟨?_,?_,?_⟩
      · rw [Finset.coe_insert, Set.injOn_insert (show i ∉ (s : Set U) from hi')]
        refine ⟨fun x hx y hy he ↦ hinj hx hy (by simpa only [hgs hx, hgs hy] using he), ?_⟩
        rintro ⟨j,hj,he⟩
        exact hfresh <| mem_image.mpr ⟨j,hj, by simpa only [hgs hj, hgi] using he⟩
      · intro j hj; rcases mem_insert.mp hj with rfl | hj
        · exact hgi.symm ▸ hw
        · exact (hgs hj).symm ▸ hmem _ hj
      · intro j hj hjz; rcases mem_insert.mp hj with rfl | hj
        · exact ⟨mem_insert_of_mem (prev hjz), by simpa only [hgs (prev hjz), hgi] using hstep hjz⟩
        · obtain ⟨hjs,hv⟩ := hadj _ hj hjz
          exact ⟨mem_insert_of_mem hjs, by simpa only [hgs hjs, hgs hj] using hv⟩
    have hle := hmax (insert i s) (mem_filter.mpr ⟨mem_univ _,g,hg⟩)
    rw [card_insert_of_notMem hi'] at hle
    omega
  by_cases hiz : i = z
  · -- If the root is not embedded, the parent-closed domain is empty.
    have hempty : s = ∅ := by
      by_contra hh
      obtain ⟨j,hj,hjmin⟩ := exists_min_image s h (nonempty_iff_ne_empty.mpr hh)
      have hjz : j ≠ z := fun h ↦ hi' (by simpa only [hiz, h] using hj)
      exact (Nat.not_le_of_lt (hpar j hjz)) (hjmin _ (hadj _ hj hjz).1)
    exact (add v (hiz.symm ▸ hv) (by simp [hempty]) (fun hh ↦ (hh hiz).elim)).elim
  · have hh : (s.image f).card < ((A i).filter (G.Adj (f (par i)))).card :=
      lt_of_lt_of_le (lt_of_le_of_lt card_image_le hlt) (hdeg i hiz _ (hmem _ (prev hiz)))
    obtain ⟨w,hw,hfresh⟩ := exists_mem_notMem_of_card_lt_card hh
    exact (add w (mem_filter.mp hw).1 hfresh (fun _ ↦ (mem_filter.mp hw).2)).elim

/-- All independently chosen vertices of a tail fan. -/
abbrev FanCode (B E : Type*) (r : ℕ) := Unit ⊕ B ⊕ E × Fin r

/-- The right labels, one step from a common anchor, with paths from each right label
indexed by edges incident there. Each path adds `r` distinct vertices. All tips land in `S`. -/
structure TailFan {V B E : Type*} (G : SimpleGraph V) (S W : Finset V)
    (right : E → B) (r : ℕ) where
  anchor : V
  branch : B → V
  path : E → Fin (r+1) → V
  zero (e) : path e 0 = branch (right e)
  adj (b) : G.Adj anchor (branch b)
  step (e) (i : Fin r) : G.Adj (path e i.castSucc) (path e i.succ)
  last_mem (e) : path e (Fin.last r) ∈ S
  inj : Function.Injective (Sum.elim (fun _ : Unit ↦ anchor)
    (Sum.elim branch (fun ij : E × Fin r ↦ path ij.1 ij.2.succ)))
  mem (i : FanCode B E r) : (Sum.elim (fun _ : Unit ↦ anchor)
    (Sum.elim branch (fun ij : E × Fin r ↦ path ij.1 ij.2.succ)) i) ∈ S ∪ W

namespace TailFan
variable {V B E : Type*} {G : SimpleGraph V} {S W : Finset V} {right : E → B} {r : ℕ}

def embed (F : TailFan G S W right r) : FanCode B E r ↪ V :=
  ⟨_, F.inj⟩

@[simp] theorem embed_anchor (F : TailFan G S W right r) (u : Unit) :
    F.embed (.inl u) = F.anchor := rfl
@[simp] theorem embed_branch (F : TailFan G S W right r) (b : B) :
    F.embed (.inr (.inl b)) = F.branch b := rfl
@[simp] theorem embed_step (F : TailFan G S W right r) (e : E) (i : Fin r) :
    F.embed (.inr (.inr (e,i))) = F.path e i.succ := rfl
theorem embed_mem (F : TailFan G S W right r) (n : FanCode B E r) : F.embed n ∈ S ∪ W :=
  F.mem n

theorem anchor_mem (F : TailFan G S W right r) : F.anchor ∈ S ∪ W := F.mem (.inl ())
theorem branch_mem (F : TailFan G S W right r) (b : B) : F.branch b ∈ S ∪ W :=
  F.mem (.inr (.inl b))
theorem path_mem (F : TailFan G S W right r) (e : E) (i : Fin (r+1)) : F.path e i ∈ S ∪ W := by
  cases i using Fin.cases with
  | zero => simpa only [F.zero] using F.branch_mem (right e)
  | succ i => exact F.mem (.inr (.inr (e,i)))

end TailFan

private def fanNode {B E : Type*} {r : ℕ} (right : E → B) (e : E) :
    Fin (r+1) → FanCode B E r :=
  Fin.cases (.inr (.inl (right e))) (fun i ↦ .inr (.inr (e,i)))

private def fanLevel {B E : Type*} {r : ℕ} : FanCode B E r → ℕ :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (fun ei ↦ ei.2.val + 2))

private theorem fanLevel_node {B E : Type*} {r : ℕ} (right : E → B) (e : E) (i : Fin (r+1)) :
    fanLevel (fanNode right e i) = i.val + 1 := by
  cases i using Fin.cases <;> rfl

private def fanPar {B E : Type*} {r : ℕ} (right : E → B) : FanCode B E r → FanCode B E r :=
  Sum.elim (fun _ ↦ .inl ()) (Sum.elim (fun _ ↦ .inl ()) (fun ei ↦ fanNode right ei.1 ei.2.castSucc))

private theorem fan_par_step {B E : Type*} {r : ℕ} (right : E → B) (i : FanCode B E r)
    (hi : i ≠ .inl ()) : fanLevel (fanPar right i) + 1 = fanLevel i := by
  obtain (⟨⟩ | b | ⟨e,j⟩) := i
  · exact (hi rfl).elim
  · rfl
  · change fanLevel (fanNode right e j.castSucc) + 1 = j.val + 2
    rw [fanLevel_node]; rfl

/-- Fit all the labelled branches and private tails into the core. Vertex types `B` and
`E` need not be nonempty, and the two sides `S` and `W` need not be disjoint. -/
theorem tailFan_exists {V B E : Type*} [Fintype B] [Fintype E] (G : SimpleGraph V)
    (S W : Finset V) (right : E → B) (r : ℕ) (hS : S.Nonempty) (hW : W.Nonempty)
    (hdegS : ∀ s ∈ S, 2 + card B + card E * r ≤ (W.filter (G.Adj s)).card)
    (hdegW : ∀ w ∈ W, 2 + card B + card E * r ≤ (S.filter (G.Adj w)).card) :
    Nonempty (TailFan G S W right r) := by
  classical
  let z : FanCode B E r := .inl ()
  let A (n : FanCode B E r) := if fanLevel n % 2 = (r+1) % 2 then S else W
  have cardCode : card (FanCode B E r) = 1 + card B + card E * r := by
    simp [FanCode, Nat.add_assoc]
  have hA : ∀ n ≠ z, ∀ v ∈ A (fanPar right n),
      card (FanCode B E r) ≤ ((A n).filter (G.Adj v)).card := by
    intro n hn v hv
    have h := fan_par_step right n hn
    rw [cardCode]
    apply le_trans (show 1 + card B + card E * r ≤ 2 + card B + card E * r by omega)
    by_cases hh : fanLevel n % 2 = (r+1) % 2
    · have hp : ¬ fanLevel (fanPar right n) % 2 = (r+1) % 2 := by omega
      simpa only [A, if_pos hh] using (hdegW v (by simpa only [A, if_neg hp] using hv))
    · have hp : fanLevel (fanPar right n) % 2 = (r+1) % 2 := by omega
      simpa only [A, if_neg hh] using (hdegS v (by simpa only [A, if_pos hp] using hv))
  obtain ⟨f,hmem,hadj⟩ := fan_grow G z fanLevel (fanPar right)
    (fun n hn ↦ by have h := fan_par_step right n hn; omega) A
    (by dsimp only [A]; split <;> assumption) hA
  have fmem (i) : f i ∈ S ∪ W := by
    have h := hmem i; dsimp only [A] at h
    split at h
    · exact mem_union_left _ h
    · exact mem_union_right _ h
  refine ⟨{anchor := f z, branch := fun b ↦ f (.inr (.inl b)), path := fun e i ↦ f (fanNode right e i),
           zero := fun _ ↦ rfl, adj := fun b ↦ hadj (.inr (.inl b)) (by simp [z]),
           step := fun e i ↦ hadj (.inr (.inr (e,i))) (by simp [z]), last_mem := ?_, inj := ?_, mem := ?_}⟩
  · intro e
    have hh := hmem (fanNode right e (Fin.last r))
    simpa [A, fanLevel_node] using hh
  · intro a b he
    apply f.injective
    obtain (u | b' | ⟨e,i⟩) := a <;> obtain (v | c | ⟨a,j⟩) := b <;> exact he
  · rintro (u | b | ⟨e,i⟩)
    · exact fmem (.inl u)
    · exact fmem (.inr (.inl b))
    · exact fmem (.inr (.inr (e,i)))

end Erdos571.CK
