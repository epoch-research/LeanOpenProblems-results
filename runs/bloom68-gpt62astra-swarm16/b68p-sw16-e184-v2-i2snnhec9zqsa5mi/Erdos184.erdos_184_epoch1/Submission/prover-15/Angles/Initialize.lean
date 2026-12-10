import Submission.TwoInvolutions

/-! # Orienting a graph and initializing transitions with at most one descent per vertex -/
namespace Erdos184.Angles
open SimpleGraph Function
open scoped Classical
variable {V : Type*} [Fintype V]

def lo {n : ℕ} (j : Fin (n / 2)) : Fin n := ⟨2 * j.val, by have := j.isLt; omega⟩
def hi {n : ℕ} (j : Fin (n / 2)) : Fin n := ⟨2 * j.val + 1, by have := j.isLt; omega⟩
private def adjacentSwap {n : ℕ} (i : Fin n) : Fin n :=
  if i.val % 2 = 0 then ⟨min (i.val+1) (n-1), by have := i.isLt; omega⟩
  else ⟨i.val - 1, by have := i.isLt; omega⟩
private theorem adjacentSwap_inv (n : ℕ) : Involutive (adjacentSwap (n := n)) := by
  intro i
  apply Fin.ext
  simp only [adjacentSwap]
  split_ifs <;> simp_all only <;> omega

variable (G : SimpleGraph V) (idx : ∀ v, Fin (G.degree v) ≃ G.neighborSet v)
noncomputable def dartAt (v : V) (i : Fin (G.degree v)) : G.Dart := G.dartOfNeighborSet v (idx v i)
private noncomputable def dartSlot (x : G.Dart) : Fin (G.degree x.fst) := (idx x.fst).symm ⟨x.snd, x.adj⟩
@[simp] theorem dartAt_fst (v : V) (i : Fin (G.degree v)) : (dartAt G idx v i).fst = v := rfl
@[simp] theorem dartAt_snd (v : V) (i : Fin (G.degree v)) : (dartAt G idx v i).snd = idx v i := rfl
private theorem dartAt_inj (v : V) : Injective (dartAt G idx v) :=
  (G.dartOfNeighborSet_injective v).comp (idx v).injective
@[simp] private theorem dartSlot_dartAt (v : V) (i : Fin (G.degree v)) :
    dartSlot G idx (dartAt G idx v i) = i := (idx v).symm_apply_apply _
@[simp] private theorem dartAt_dartSlot (x : G.Dart) : dartAt G idx x.fst (dartSlot G idx x) = x := by
  apply SimpleGraph.Dart.ext
  apply Prod.ext
  · rfl
  · exact congrArg Subtype.val ((idx x.fst).apply_symm_apply _)

theorem orient_pairs : ∃ c : G.Dart → Bool, (∀ x, c x.symm ≠ c x) ∧
    ∀ v (j : Fin (G.degree v / 2)), c (dartAt G idx v (lo j)) ≠ c (dartAt G idx v (hi j)) := by
  classical
  let s (x : G.Dart) := dartAt G idx x.fst (adjacentSwap (dartSlot G idx x))
  have hs : Involutive s := by
    intro x
    dsimp only [s]
    simp only [dartAt_fst, dartSlot_dartAt]
    change dartAt G idx x.fst (adjacentSwap (adjacentSwap (dartSlot G idx x))) = x
    rw [adjacentSwap_inv (G.degree x.fst) (dartSlot G idx x), dartAt_dartSlot]
  obtain ⟨c,hc,hd⟩ := Erdos184.exists_flip_coloring (SimpleGraph.Dart.symm (G := G)) s
    SimpleGraph.Dart.symm_involutive hs
  refine ⟨c, fun x => hc x x.symm_ne, fun v j => ?_⟩
  have hiLo : adjacentSwap (lo j) = hi j := by
    apply Fin.ext
    have := j.isLt
    simp [adjacentSwap, lo, hi, Nat.min_def]; omega
  have hs' : s (dartAt G idx v (lo j)) = dartAt G idx v (hi j) := by
    dsimp only [s]
    rw [dartSlot_dartAt]
    change dartAt G idx v (adjacentSwap (lo j)) = _
    rw [hiLo]
  have hne : s (dartAt G idx v (lo j)) ≠ dartAt G idx v (lo j) := by
    rw [hs']; intro h; have hh := congrArg Fin.val (dartAt_inj G idx v h)
    simp [hi, lo] at hh
  exact (hs' ▸ hd _ hne).symm

private def pick {n : ℕ} (c : Fin n → Bool) (b : Bool) (j : Fin (n/2)) : Fin n :=
  if c (lo j) = b then lo j else hi j
private lemma pick_div {n : ℕ} (c : Fin n → Bool) (b : Bool) (j : Fin (n/2)) : (pick c b j).val / 2 = j.val := by
  by_cases h : c (lo j) = b <;> simp only [pick, h, if_pos] <;> simp [lo, hi]
  omega
private lemma pick_bit {n : ℕ} (c : Fin n → Bool) (b : Bool) (j : Fin (n/2))
    (h : c (lo j) ≠ c (hi j)) : c (pick c b j) = b := by
  cases b <;> cases hd : c (lo j) <;> cases he : c (hi j) <;> simp_all [pick]
private lemma pick_eq {n : ℕ} (c : Fin n → Bool) (b : Bool) (j : Fin (n/2))
    (h : c (lo j) ≠ c (hi j)) (i : Fin n) (hi' : i.val/2 = j.val) (hc : c i = b) : pick c b j = i := by
  have hp : i = lo j ∨ i = hi j := by
    by_cases e : i.val = 2*j.val
    · exact Or.inl (Fin.ext e)
    · apply Or.inr <| Fin.ext ?_
      change i.val = 2*j.val+1
      omega
  rcases hp with rfl|rfl
  · simp [pick, hc]
  · simp [pick, ← hc, h]

variable (c : G.Dart → Bool)
variable (hc : ∀ v (j : Fin (G.degree v/2)), c (dartAt G idx v (lo j)) ≠ c (dartAt G idx v (hi j)))
variable (he : ∀ v, Even (G.degree v))
private noncomputable abbrev bits (v : V) (i : Fin (G.degree v)) := c (dartAt G idx v i)
private abbrev Rows := (v : V) × Fin (G.degree v / 2)
private noncomputable def chooseDart (b : Bool) (z : Rows G) : {d : G.Dart // c d = b} :=
  ⟨dartAt G idx z.1 (pick (bits G idx c z.1) b z.2), pick_bit (bits G idx c z.1) b z.2 (hc z.1 z.2)⟩
private noncomputable def readRow (d : G.Dart) : Rows G :=
  let i := (idx d.fst).symm ⟨d.snd, d.adj⟩
  ⟨d.fst, ⟨i.val / 2, by have hi := i.isLt; have hd := Nat.even_iff.mp (he d.fst); omega⟩⟩
@[simp] private lemma readRow_choose (b : Bool) (z : Rows G) :
    readRow G idx he (chooseDart G idx c hc b z) = z := by
  rcases z with ⟨v,j⟩
  dsimp only [readRow, chooseDart]
  apply congrArg (Sigma.mk v)
  apply Fin.ext
  change ((idx v).symm (idx v (pick (bits G idx c v) b j))).val / 2 = _
  rw [Equiv.symm_apply_apply, pick_div]
private lemma choose_readRow (b : Bool) (d : {d : G.Dart // c d = b}) :
    chooseDart G idx c hc b (readRow G idx he d) = d := by
  apply Subtype.ext
  apply SimpleGraph.Dart.ext
  apply Prod.ext
  · rfl
  · let v := d.val.fst
    let i : Fin (G.degree v) := (idx v).symm ⟨d.val.snd, d.val.adj⟩
    let j : Fin (G.degree v/2) := (readRow G idx he d).2
    have eq : pick (bits G idx c v) b j = i := by
      apply pick_eq _ _ _ (hc v j) _ rfl
      change c (G.dartOfNeighborSet v (idx v ((idx v).symm ⟨d.val.snd, d.val.adj⟩))) = b
      rw [Equiv.apply_symm_apply]
      exact d.prop
    change (idx v (pick (bits G idx c v) b j)).val = d.val.snd
    rw [eq]
    exact congrArg Subtype.val ((idx v).apply_symm_apply _)
private noncomputable def rowEquiv (b : Bool) : Rows G ≃ {d : G.Dart // c d = b} where
  toFun := chooseDart G idx c hc b
  invFun d := readRow G idx he d
  left_inv := readRow_choose G idx c hc he b
  right_inv := choose_readRow G idx c hc he b
omit [Fintype V] in
private lemma flip_bit (hrev : ∀ d, c d.symm ≠ c d) (d : G.Dart) : c d.symm = !(c d) := by
  have := hrev d
  cases h : c d <;> cases hr : c d.symm <;> simp_all
private def revEquiv (hrev : ∀ d, c d.symm ≠ c d) : {d : G.Dart // c d = false} ≃ {d : G.Dart // c d = true} where
  toFun d := ⟨d.val.symm, by simp [flip_bit G c hrev d.val, d.prop]⟩
  invFun d := ⟨d.val.symm, by simp [flip_bit G c hrev d.val, d.prop]⟩
  left_inv d := Subtype.ext d.val.symm_symm
  right_inv d := Subtype.ext d.val.symm_symm
private lemma rotate_le_only_last {n : ℕ} (j : Fin n) (h : (finRotate n j).val ≤ j.val) :
    j.val + 1 = n := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    by_cases hj : j = Fin.last n
    · simp [hj]
    · rw [coe_finRotate_of_ne_last hj] at h
      omega

theorem initial_system [LinearOrder V] (he : ∀ v, Even (G.degree v)) :
    ∃ (c : G.Dart → Bool) (s : Equiv.Perm {d : G.Dart // c d = true}),
      (∀ d, c d.symm ≠ c d) ∧ (∀ d, (s d).val.fst = d.val.snd) ∧
      ∀ v, (Finset.univ.filter (fun d : {d : G.Dart // c d = true} =>
        d.val.snd = v ∧ (s d).val.snd ≤ d.val.fst)).card ≤ 1 := by
  classical
  let e v := Fintype.orderIsoFinOfCardEq (G.neighborSet v) (G.card_neighborSet_eq_degree v)
  let idx' v := (e v).toEquiv
  obtain ⟨c,hr,hc⟩ := orient_pairs G idx'
  let enter := (rowEquiv G idx' c hc he false).trans (revEquiv G c hr)
  let leave := rowEquiv G idx' c hc he true
  let rot : Equiv.Perm (Rows G) := Equiv.sigmaCongrRight (fun v => finRotate (G.degree v/2))
  let s := (enter.symm.trans rot).trans leave
  have hs (x : Rows G) : s (enter x) = leave (rot x) := by simp only [s, Equiv.trans_apply, Equiv.symm_apply_apply]
  refine ⟨c, s, hr, ?_, ?_⟩
  · intro d
    obtain ⟨z,rfl⟩ := enter.surjective d
    rw [hs]
    rfl
  have last (v : V) (j : Fin (G.degree v/2)) (hdesc :
      (s (enter ⟨v,j⟩)).val.snd ≤ (enter ⟨v,j⟩).val.fst) : j.val + 1 = G.degree v / 2 := by
    rw [hs] at hdesc
    let bit := bits G idx' c v
    let j' := finRotate (G.degree v/2) j
    change (e v (pick bit true j') : G.neighborSet v) ≤ (e v (pick bit false j)) at hdesc
    have h := (e v).le_iff_le.mp hdesc
    have hdiv := Nat.div_le_div_right (c := 2) (show (pick bit true j').val ≤ (pick bit false j).val from h)
    rw [pick_div, pick_div] at hdiv
    exact rotate_le_only_last j hdiv
  intro v
  rw [Finset.card_le_one_iff]
  intro a b ha hb
  obtain ⟨⟨w,i⟩,rfl⟩ := enter.surjective a
  obtain ⟨⟨u,j⟩,rfl⟩ := enter.surjective b
  obtain ⟨hi,hi'⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨hj,hj'⟩ := (Finset.mem_filter.mp hb).2
  change w = v at hi
  change u = v at hj
  subst w; subst u
  apply congrArg enter
  apply congrArg (Sigma.mk v)
  apply Fin.ext
  have := last v i hi'
  have := last v j hj'
  omega
end Erdos184.Angles
