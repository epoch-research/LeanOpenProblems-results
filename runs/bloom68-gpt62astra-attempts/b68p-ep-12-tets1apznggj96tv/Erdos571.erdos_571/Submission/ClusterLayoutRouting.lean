import Submission.ClusterLayoutCounting

/-!
# Routing the subdivided edges

A routable pair can be joined while avoiding a finite set on the interior.
The budget charges one unit per edge, so concatenation through a fresh
vertex pays for that vertex and for all the newly occupied interiors.
-/

namespace E571.ClusterLayoutAux

open Finset Route

variable {W : Type} {G : SimpleGraph W}

/-- The `n-1` interior vertices in their order along a connection. -/
def Connects (G : SimpleGraph W) (n : ℕ) (x y : W) (F : Finset W) : Prop :=
  ∃ l : List W, l.length + 1 = n ∧ l.Nodup ∧ (∀ w ∈ l, w ∉ F) ∧
    (x :: (l ++ [y])).IsChain G.Adj

/-- Endpoints may be reserved (in `F`); only interiors must be fresh. -/
def Routable (G : SimpleGraph W) (K n : ℕ) (x y : W) : Prop :=
  ∀ F : Finset W, F.card + n ≤ K → Connects G n x y F

private theorem routable_symm {K n : ℕ} {x y : W} (h : Routable G K n x y) : Routable G K n y x := by
  intro F hF
  obtain ⟨l, hl, hnd, hav, hc⟩ := h F hF
  refine ⟨l.reverse, by simpa using hl, List.nodup_reverse.mpr hnd,
    fun w hw => hav w (List.mem_reverse.mp hw), ?_⟩
  have hh : (x :: (l ++ [y])).reverse.IsChain G.Adj :=
    List.isChain_reverse.mpr (hc.imp (fun _ _ hxy => hxy.symm))
  simpa using hh

private theorem routable_one {K : ℕ} {x y : W} (h : G.Adj x y) : Routable G K 1 x y :=
  fun _ _ => ⟨[], rfl, .nil, by simp, by simpa using h⟩

/-- Glue at an as-yet unused join. After laying the left segment, protect it
(including the join) while laying the right segment. -/
private theorem via {K m n : ℕ} {x y : W} (hn : 0 < n)
    (pick : ∀ F : Finset W, F.card < K → ∃ z ∉ F, Routable G K m x z ∧ Routable G K n z y) :
    Routable G K (m+n) x y := by
  classical
  intro F hF
  obtain ⟨z, hz, h₁, h₂⟩ := pick F (by omega)
  let F₁ := insert z F
  have hc₁ : F₁.card ≤ F.card+1 := card_insert_le ..
  obtain ⟨l, hl, hnl, hal, hcl⟩ := h₁ F₁ (by omega)
  let F₂ := F₁ ∪ l.toFinset
  have hc₂ : F₂.card ≤ F₁.card + l.length := (card_union_le ..).trans
    (Nat.add_le_add_left l.toFinset_card_le _)
  obtain ⟨r, hr, hnr, har, hcr⟩ := h₂ F₂ (by omega)
  have nzl (w) (hw : w ∈ l) : w ≠ z := fun he => hal w hw (he ▸ mem_insert_self ..)
  have nzr : z ∉ r := fun hm => har z hm (mem_union_left _ (mem_insert_self ..))
  have sep (w) (hw : w ∈ l) : w ∉ r := fun hm => har w hm (mem_union_right _ (List.mem_toFinset.mpr hw))
  refine ⟨l ++ z :: r, by simp; omega, List.nodup_append.mpr
    ⟨hnl, List.nodup_cons.mpr ⟨nzr, hnr⟩, ?_⟩, ?_, ?_⟩
  · intro a ha b hb he; subst b
    rcases List.mem_cons.mp hb with h | h
    · exact nzl _ ha h
    · exact sep _ ha h
  · intro a ha hhit
    rcases List.mem_append.mp ha with h | h
    · exact hal _ h (mem_insert_of_mem hhit)
    rcases List.mem_cons.mp h with rfl | h
    · exact hz hhit
    · exact har _ h (mem_union_left _ (mem_insert_of_mem hhit))
  · simpa only [List.append_assoc, List.cons_append] using List.isChain_cons_split.mpr ⟨hcl, hcr⟩

variable [Fintype W]

private theorem routable_jump {K M j : ℕ} {x y : W} (hj : 0 < j) (hM : K ≤ M)
    (h : Jump G j M x y) : Routable G K j x y := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
  intro F hF
  obtain ⟨J, hJ, hc, hav⟩ := clean_jump h F
  obtain ⟨r, hr⟩ := card_pos.mp (show 0 < J.card by omega)
  obtain ⟨hp, hs, he⟩ : r ∈ paths G (k+1) ∧ r.start = x ∧ r.finish = y := mem_filter.mp (hJ hr)
  have hpath := mem_paths.mp hp
  let l := List.ofFn (fun i : Fin k => r i.castSucc.succ)
  have hd : List.ofFn r = x :: (l ++ [y]) := by
    rw [← hs, ← he, List.ofFn_succ, List.ofFn_succ' (fun i : Fin (k+1) => r i.succ), List.concat_eq_append]
    rfl
  refine ⟨l, by simp [l], List.nodup_ofFn.mpr (fun i b e => ?_), ?_, ?_⟩
  · exact Fin.castSucc_injective _ (Fin.succ_injective _ (hpath.2 e))
  · intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact hav r hr _ (by simp) (by simp)
  · rw [← hd]
    exact List.isChain_ofFn.mpr (fun i hi => hpath.1 ⟨i, by omega⟩)

/-- The side at `q` jumps' distance from an S tip. -/
def side (A S : Finset W) (q : ℕ) : Finset W := if q % 2 = 1 then A else S

private theorem alternating {K M j : ℕ} {A S : Finset W} (hj : 0 < j) (hM : K ≤ M)
    (hA : K ≤ A.card) (hS : K ≤ S.card) (hJ : ∀ a ∈ A, ∀ b ∈ S, Jump G j M a b)
    (q : ℕ) (hq : 0 < q) {x y : W} (hx : x ∈ side A S q) (hy : y ∈ S) :
    Routable G K (q*j) x y := by
  classical
  induction q generalizing x with
  | zero => omega
  | succ q ih =>
    rcases Nat.eq_zero_or_pos q with rfl | hq'
    · have hxa : x ∈ A := by simpa [side] using hx
      simpa using routable_jump hj hM (hJ x hxa y hy)
    rw [show (q+1)*j = j + q*j by ring]
    apply via (Nat.mul_pos hq' hj)
    intro F hF
    have hpool : K ≤ (side A S q).card := by unfold side; split <;> assumption
    obtain ⟨z, hz, hzF⟩ := exists_mem_notMem_of_card_lt_card (hF.trans_le hpool)
    refine ⟨z, hzF, ?_, ih hq' hz⟩
    by_cases ho : q % 2 = 1
    · have hnext : (q+1) % 2 ≠ 1 := by omega
      exact routable_symm (routable_jump hj hM
        (hJ z (by simpa [side, ho] using hz) x (by simpa [side, hnext] using hx)))
    · have hnext : (q+1) % 2 = 1 := by omega
      exact routable_jump hj hM
        (hJ x (by simpa [side, hnext] using hx) z (by simpa [side, ho] using hz))

/-- First select the remainder tail backwards from the Y core, then connect
its S tip by alternating jumps. At remainder zero the core itself is the tip. -/
theorem route_branch {K L M j q : ℕ} {A S : Finset W} (hj : 0 < j) (hq : 0 < q)
    (hM : K ≤ M) (hA : K ≤ A.card) (hS : K ≤ S.card) (hJ : ∀ a ∈ A, ∀ b ∈ S, Jump G j M a b)
    (Z : Finset W) (hL : K + Z.card ≤ L) {x : W} (hx : x ∈ side A S q)
    (t : ℕ) {y : W} (hy : Branch G S L t y) : Routable G K (q*j+t) x y := by
  classical
  induction t generalizing y with
  | zero => exact alternating hj hM hA hS hJ q hq hx hy
  | succ t ih =>
    apply via (n := 1) (by decide)
    intro F hF
    have hc := card_union_le F Z
    obtain ⟨z, hz, hyz, hb⟩ := hy (F ∪ Z) (by omega)
    exact ⟨z, fun hm => hz (mem_union_left _ hm), ih hb, routable_one hyz.symm⟩

end E571.ClusterLayoutAux
