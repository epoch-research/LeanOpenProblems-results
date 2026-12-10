import FormalConjecturesUtil

/-! # Extracting a terminal broom from many simple paths

A noninitial vertex prescribed at a prescribed step saves one factor of the
maximum degree in the path count. We use this twice: first to pack arms at a
branch and then to pack entire branches at the center. All disjointness,
including that of terminal vertices, is encoded by one embedding.
-/

namespace Erdos571.Heavy

open Finset

variable {V : Type} {G : SimpleGraph V} {Y Z : Finset V} {q : V} {s t r h Δ : ℕ}

/-- Vertices in the abstract broom: center, branches, and private arm vertices. -/
abbrev BroomNode (s t r : ℕ) := Unit ⊕ (Fin t ⊕ Fin t × Fin s × Fin r)

/-- Step zero of an arm is its branch, not a private vertex. -/
def broomArmNode (i : Fin t) (a : Fin s) : Fin (r+1) → BroomNode s t r :=
  Fin.cons (.inr (.inl i)) (fun k => .inr (.inr (i, a, k)))

/-- A (not necessarily induced) terminal broom with all leaves in `Y`. -/
structure Broom (G : SimpleGraph V) (Y : Finset V) (s t r : ℕ) where
  emb : BroomNode s t r ↪ V
  spoke' : ∀ i, G.Adj (emb (.inl ())) (emb (.inr (.inl i)))
  arm_adj' : ∀ i a (k : Fin r),
    G.Adj (emb (broomArmNode i a k.castSucc)) (emb (broomArmNode i a k.succ))
  leaf_mem' : ∀ i a, emb (broomArmNode i a (Fin.last r)) ∈ Y

namespace Broom

variable (B : Broom G Y s t r)

abbrev center : V := B.emb (.inl ())
abbrev branch (i : Fin t) : V := B.emb (.inr (.inl i))
abbrev arm (i : Fin t) (a : Fin s) (k : Fin (r+1)) : V := B.emb (broomArmNode i a k)

@[simp] theorem arm_zero (i : Fin t) (a : Fin s) : B.arm i a 0 = B.branch i := rfl
@[simp] theorem arm_succ (i : Fin t) (a : Fin s) (k : Fin r) :
    B.arm i a k.succ = B.emb (.inr (.inr (i, a, k))) := rfl

theorem spoke (i : Fin t) : G.Adj B.center (B.branch i) := B.spoke' i
theorem arm_adj (i : Fin t) (a : Fin s) (k : Fin r) :
    G.Adj (B.arm i a k.castSucc) (B.arm i a k.succ) := B.arm_adj' i a k
theorem leaf_mem (i : Fin t) (a : Fin s) : B.arm i a (Fin.last r) ∈ Y := B.leaf_mem' i a

def footprint : Finset V := univ.map B.emb

@[simp] theorem mem_footprint (n : BroomNode s t r) : B.emb n ∈ B.footprint :=
  mem_map.mpr ⟨n, mem_univ _, rfl⟩

@[simp] theorem card_footprint : #B.footprint = 1 + t + t * (s * r) := by
  simp [footprint, BroomNode, Nat.add_assoc]

theorem branch_mem_zero (B : Broom G Y s t 0) (hs : 0 < s) (i : Fin t) : B.branch i ∈ Y :=
  B.leaf_mem i ⟨0, hs⟩

@[simp] theorem arm_trivial (B : Broom G Y s t 0) (i : Fin t) (a : Fin s) (k : Fin 1) :
    B.arm i a k = B.branch i := by rw [Subsingleton.elim k 0, B.arm_zero]

theorem branch_injective : Function.Injective B.branch := by
  intro i j he
  simpa [branch] using he

theorem arm_eq_arm_iff (i j : Fin t) (a b : Fin s) (k l : Fin (r+1)) :
    B.arm i a k = B.arm j b l ↔ i = j ∧ k = l ∧ (k = 0 ∨ a = b) := by
  have hn (u : Fin r) : 0 ≠ u.succ := u.succ_ne_zero.symm
  induction k using Fin.cases <;> induction l using Fin.cases <;> simp [arm, broomArmNode, hn]
  tauto

theorem arm_eq_branch_iff (i j : Fin t) (a : Fin s) (k : Fin (r+1)) :
    B.arm i a k = B.branch j ↔ i = j ∧ k = 0 := by
  simpa only [arm_zero, or_true, eq_self, and_true] using B.arm_eq_arm_iff i j a a k 0

theorem center_ne_arm (i : Fin t) (a : Fin s) (k : Fin (r+1)) : B.center ≠ B.arm i a k := by
  induction k using Fin.cases <;> exact B.emb.injective.ne Sum.inl_ne_inr

theorem arm_injective (i : Fin t) (a : Fin s) : Function.Injective (B.arm i a) :=
  fun {_ _} he => ((B.arm_eq_arm_iff ..).mp he).2.1

end Broom

/-- The path representation used in extraction. -/
abbrev BroomPathValid (G : SimpleGraph V) {h : ℕ} (p : Fin (h+1) → V) : Prop :=
  Function.Injective p ∧ ∀ k : Fin h, G.Adj (p k.castSucc) (p k.succ)

/-- Conditions on each member of the input family. Avoidance includes both endpoints. -/
structure BroomPathFrom (G : SimpleGraph V) (Y Z : Finset V) (q : V) {h : ℕ}
    (p : Fin (h+1) → V) : Prop where
  valid : BroomPathValid G p
  start : p 0 = q
  last_mem : p (Fin.last h) ∈ Y
  avoid : ∀ k, p k ∉ Z

/-- Cost per `Δ^r` paths; independent of the graph, root, and forbidden set. -/
def broomCost (s t r : ℕ) : ℕ := (r+1) * (t * (1+s*r)) + r * (s*r)

theorem broomCost_pos (ht : 0 < t) : 0 < broomCost s t r := by unfold broomCost; positivity

section Counting

variable [Fintype V] [DecidableRel G.Adj]

open scoped Classical in
/-- Prescribing one noninitial position saves one independent neighbor choice.
This estimate only uses adjacency, not simplicity. -/
theorem card_paths_at_step_le (hΔ : 1 ≤ Δ) (hd : ∀ v, G.degree v ≤ Δ)
    (P : Finset (Fin (h+1) → V)) (hroot : ∀ p ∈ P, p 0 = q)
    (hadj : ∀ p ∈ P, ∀ k : Fin h, G.Adj (p k.castSucc) (p k.succ)) (i : Fin h) (z : V) :
    #(P.filter fun p => p i.succ = z) ≤ Δ ^ (h-1) := by
  classical
  cases h with
  | zero => exact i.elim0
  | succ n =>
    let e (v : V) : G.neighborSet v ↪ Fin Δ := (Fintype.equivFin _).toEmbedding.trans
      (Fin.castLEEmb (by rw [G.card_neighborSet_eq_degree]; exact hd v))
    let code (v w : V) : Fin Δ := if ha : G.Adj v w then e v ⟨w, ha⟩ else ⟨0, hΔ⟩
    have decode {v w w' : V} (a : G.Adj v w) (a' : G.Adj v w')
        (he : code v w = code v w') : w = w' := by
      have hsame : e v ⟨w, a⟩ = e v ⟨w', a'⟩ := by simpa only [code, dif_pos a, dif_pos a'] using he
      exact congrArg Subtype.val ((e v).injective hsame)
    let f (p : Fin ((n+1)+1) → V) (k : Fin n) :=
      code (p (i.succAbove k).castSucc) (p (i.succAbove k).succ)
    suffices #(P.filter fun p => p i.succ = z) ≤ #(univ : Finset (Fin n → Fin Δ)) by
      simpa using this
    apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
    intro p hp p' hp' he
    obtain ⟨hpP, hpz⟩ := mem_filter.mp hp
    obtain ⟨hpP', hpz'⟩ := mem_filter.mp hp'
    funext j
    refine Fin.induction ((hroot _ hpP).trans (hroot _ hpP').symm) ?_ j
    intro k hk
    by_cases hi : k = i
    · subst k; exact hpz.trans hpz'.symm
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hi
    have hc := congrFun he l
    dsimp [f] at hc
    rw [hk] at hc
    exact decode (hk ▸ hadj _ hpP _) (hadj _ hpP' _) hc

open scoped Classical in
/-- Union bound over the position and its value in a set of forbidden vertices. -/
theorem card_paths_hitting_le (hΔ : 1 ≤ Δ) (hd : ∀ v, G.degree v ≤ Δ)
    (P : Finset (Fin (h+1) → V)) (hroot : ∀ p ∈ P, p 0 = q)
    (hadj : ∀ p ∈ P, ∀ k : Fin h, G.Adj (p k.castSucc) (p k.succ)) (S : Finset V) :
    #(P.filter fun p => ∃ k : Fin h, p k.succ ∈ S) ≤ h * #S * Δ ^ (h-1) := by
  classical
  let I := (univ : Finset (Fin h)) ×ˢ S
  let T := fun w : Fin h × V => P.filter fun p => p w.1.succ = w.2
  calc
    _ ≤ #(I.biUnion T) := by
      apply card_le_card
      intro p hp
      obtain ⟨hpP, k, hk⟩ := mem_filter.mp hp
      exact mem_biUnion.mpr ⟨(k, p k.succ), mem_product.mpr ⟨mem_univ _, hk⟩,
        mem_filter.mpr ⟨hpP, rfl⟩⟩
    _ ≤ #I * Δ ^ (h-1) := card_biUnion_le_card_mul _ _ _ fun w _ =>
      card_paths_at_step_le hΔ hd P hroot hadj w.1 w.2
    _ = _ := by simp [I]

/-- Pigeonhole the first neighbor and forget the fixed head. Recording `Fin.cons q p ∈ P`
keeps the suffixes in the original family, without multiplicities. -/
private theorem many_tails (hd : ∀ v, G.degree v ≤ Δ) {N : ℕ}
    (P : Finset (Fin ((h+1)+1) → V)) (hroot : ∀ p ∈ P, p 0 = q)
    (hfirst : ∀ p ∈ P, G.Adj (p 0) (p (0 : Fin (h+1)).succ)) (hlarge : Δ*N < #P) :
    ∃ b, G.Adj q b ∧ ∃ T : Finset (Fin (h+1) → V),
      N < #T ∧ ∀ p ∈ T, p 0 = b ∧ Fin.cons q p ∈ P := by
  classical
  let first := fun p : Fin ((h+1)+1) → V => p (0 : Fin (h+1)).succ
  have hm : ∀ p ∈ P, first p ∈ G.neighborFinset q := fun p hp =>
    (G.mem_neighborFinset _ _).mpr (hroot p hp ▸ hfirst p hp)
  obtain ⟨b, hb, hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hm
    ((Nat.mul_le_mul_right N (hd q)).trans_lt hlarge)
  let F := P.filter fun p => first p = b
  have restore (p) (hp : p ∈ F) : Fin.cons q (Fin.tail p) = p := by
    funext j
    exact Fin.cases (hroot p (mem_filter.mp hp).1).symm (fun _ => rfl) j
  refine ⟨b, (G.mem_neighborFinset _ _).mp hb, F.image Fin.tail, ?_, ?_⟩
  · rw [card_image_of_injOn]; exact hc
    intro p hp p' hp' he
    rw [← restore p hp, ← restore p' hp', he]
  · intro p hp
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hp
    exact ⟨(mem_filter.mp hp').2, restore p' hp' ▸ (mem_filter.mp hp').1⟩

end Counting

/-- A greedy packing principle with a fixed finite shape `A`. Every fresh copy is an
embedding avoiding the old image, so the packed product is itself embedded. -/
private theorem pack {A : Type} [Fintype A] (P : (A → V) → Prop) (n : ℕ)
    (pick : ∀ S : Finset V, #S ≤ n * Fintype.card A →
      ∃ e : A ↪ V, P e ∧ ∀ a, e a ∉ S) :
    ∃ e : (Fin n × A) ↪ V, ∀ i, P (fun a => e (i, a)) := by
  induction n with
  | zero => exact ⟨⟨fun x => x.1.elim0, fun {x} => x.1.elim0⟩, fun i => i.elim0⟩
  | succ n ih =>
    have hle := Nat.mul_le_mul_right (Fintype.card A) (Nat.le_succ n)
    obtain ⟨f, hf⟩ := ih fun S hS => pick S (hS.trans hle)
    obtain ⟨g, hg, hn⟩ := pick (univ.map f) (by simpa using hle)
    have hne (a i b) : g a ≠ f (i,b) := fun he =>
      hn a (he ▸ mem_map.mpr ⟨_, mem_univ _, rfl⟩)
    let fs : Fin (n+1) → A → V := Fin.cons g (fun i a => f (i,a))
    refine ⟨⟨fun x => fs x.1 x.2, ?_⟩, Fin.cases hg hf⟩
    rintro ⟨i,a⟩ ⟨j,b⟩
    induction i using Fin.cases <;> induction j using Fin.cases
    · intro h; exact congrArg (fun x => (0, x)) (g.injective h)
    · exact fun h => (hne _ _ _ h).elim
    · exact fun h => (hne _ _ _ h.symm).elim
    · intro h; exact congrArg (fun x : Fin n × A => (x.1.succ, x.2)) (f.injective h)

open scoped Classical in
private lemma uncons_from {p : Fin (h+1) → V} (hp : BroomPathFrom G Y Z q (Fin.cons q p)) :
    BroomPathFrom G Y (insert q Z) (p 0) p where
  valid := ⟨fun {i j} he => Fin.succ_injective _ (hp.valid.1 (a₁ := i.succ) (a₂ := j.succ) he),
    fun k => hp.valid.2 k.succ⟩
  start := rfl
  last_mem := hp.last_mem
  avoid k hk := (mem_insert.mp hk).elim
    (fun he => k.succ_ne_zero (hp.valid.1 (a₁ := k.succ) (a₂ := 0) he)) (hp.avoid k.succ)

/-- Add a new distinguished vertex outside the image. -/
private def addHead {A : Type} (v : V) (f : A ↪ V) (hn : ∀ a, f a ≠ v) : (Unit ⊕ A) ↪ V where
  toFun := Sum.elim (fun _ => v) f
  inj' := by
    rintro (⟨⟩|a) (⟨⟩|b) h
    · rfl
    · exact (hn b h.symm).elim
    · exact (hn a h).elim
    · exact congrArg Sum.inr (f.injective h)

private abbrev Slot (s r : ℕ) := Unit ⊕ Fin s × Fin r

private def slotArm (a : Fin s) : Fin (r+1) → Slot s r :=
  Fin.cons (.inl ()) (fun k => .inr (a,k))

/-- A packed branch remembers actual witnesses, not just its edges. -/
private structure BranchOK (G : SimpleGraph V) (q : V) (Z : Finset V)
    (F : Finset (Fin ((r+1)+1) → V)) (f : Slot s r → V) : Prop where
  spoke : G.Adj q (f (.inl ()))
  avoid : ∀ u, f u ≠ q ∧ f u ∉ Z
  via : ∀ a, Fin.cons q (fun k => f (slotArm a k)) ∈ F

section Extraction

variable [Fintype V] [DecidableRel G.Adj]

private theorem pack_arms (hΔ : 1 ≤ Δ) (hd : ∀ v, G.degree v ≤ Δ) {b : V}
    (T : Finset (Fin (r+1) → V)) (hb : ∀ p ∈ T, p 0 = b) (hv : ∀ p ∈ T, BroomPathValid G p)
    (hbig : r * (s*r) * Δ^(r-1) < #T) :
    ∃ e : (Fin s × Fin r) ↪ V, ∀ a, Fin.cons b (fun k => e (a,k)) ∈ T := by
  classical
  apply pack (fun f => Fin.cons b f ∈ T)
  intro S hS
  have hS' : #S ≤ s*r := by simpa using hS
  have hhit := card_paths_hitting_le hΔ hd T hb (fun p hp => (hv p hp).2) S
  have hlt := (hhit.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left r hS'))).trans_lt hbig
  obtain ⟨p, hp, hf⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨⟨Fin.tail p, (hv p hp).1.comp (Fin.succ_injective _)⟩, ?_, ?_⟩
  · change Fin.cons b (Fin.tail p) ∈ T
    rwa [← hb p hp, Fin.cons_self_tail]
  · exact fun k hk => hf (mem_filter.mpr ⟨hp, k, hk⟩)

private theorem pick_branch (hΔ : 1 ≤ Δ) (hd : ∀ v, G.degree v ≤ Δ)
    (F : Finset (Fin ((r+1)+1) → V)) (hF : ∀ p ∈ F, BroomPathFrom G Y Z q p)
    (hbig : broomCost s t r * Δ^r < #F) (S : Finset V) (hS : #S ≤ t * (1+s*r)) :
    ∃ e : Slot s r ↪ V, BranchOK G q Z F e ∧ ∀ u, e u ∉ S := by
  classical
  let hit := fun p : Fin ((r+1)+1) → V => ∃ k : Fin (r+1), p k.succ ∈ S
  let Q := F.filter fun p => ¬hit p
  have hhit := card_paths_hitting_le hΔ hd F (fun p hp => (hF p hp).start)
    (fun p hp => (hF p hp).valid.2) S
  have hbad : #(F.filter hit) ≤ (r+1) * (t * (1+s*r)) * Δ^r :=
    hhit.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS))
  have hsum : #(F.filter hit) + #Q = #F := card_filter_add_card_filter_not hit
  have hlarge : Δ * (r * (s*r) * Δ^(r-1)) < #Q := by
    have he : Δ * (r * (s*r) * Δ^(r-1)) = r * (s*r) * Δ^r := by
      cases r <;> simp [pow_succ]; ring
    rw [he]
    rw [broomCost, Nat.add_mul] at hbig
    omega
  obtain ⟨b, hqb, T, hTbig, hT⟩ := many_tails hd Q
    (fun p hp => (hF p (mem_filter.mp hp).1).start)
    (fun p hp => (hF p (mem_filter.mp hp).1).valid.2 0) hlarge
  have hsuf (p) (hp : p ∈ T) : BroomPathFrom G Y (insert q Z) b p := by
    rw [← (hT p hp).1]
    exact uncons_from (hF _ (mem_filter.mp (hT p hp).2).1)
  obtain ⟨e, he⟩ := pack_arms hΔ hd T (fun p hp => (hT p hp).1)
    (fun p hp => (hsuf p hp).valid) hTbig
  have hn (u : Fin s × Fin r) : e u ≠ b := by
    obtain ⟨a,k⟩ := u
    exact fun hb => k.succ_ne_zero ((hsuf _ (he a)).valid.1 (a₁ := k.succ) (a₂ := 0) hb)
  let E := addHead b e hn
  have cover (u : Slot s r) : ∃ p ∈ T, ∃ k, E u = p k := by
    rcases u with ⟨⟩ | ⟨a,k⟩
    · obtain ⟨p,hp⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hTbig)
      exact ⟨p, hp, 0, (hT p hp).1.symm⟩
    · exact ⟨_, he a, k.succ, rfl⟩
  have outside (u : Slot s r) : (E u ≠ q ∧ E u ∉ Z) ∧ E u ∉ S := by
    obtain ⟨p,hp,k,eq⟩ := cover u
    rw [eq]
    exact ⟨by simpa using (hsuf p hp).avoid k,
      fun hk => (mem_filter.mp (hT p hp).2).2 ⟨k,hk⟩⟩
  refine ⟨E, ⟨hqb, fun u => (outside u).1, ?_⟩, fun u => (outside u).2⟩
  intro a
  have eq : (fun k => E (slotArm a k)) = Fin.cons b (fun k => e (a,k)) :=
    funext (Fin.cases rfl (fun _ => rfl))
  rw [eq]
  exact (mem_filter.mp (hT _ (he a)).2).1

/-- Regroup the abstract vertices by branch (without changing their public names). -/
private def regroup : BroomNode s t r ≃ Unit ⊕ (Fin t × Slot s r) :=
  (Equiv.refl Unit).sumCongr
    (((Equiv.prodUnique (Fin t) Unit).symm.sumCongr (Equiv.refl _)).trans
      (Equiv.prodSumDistrib _ _ _).symm)

/-- Fixed-center extraction, retaining each complete root-to-leaf path in the given family.
For `r = 0` the arm has only its branch, and the same root-to-branch path serves all `a`. -/
theorem extract_broom_paths (hΔ : 1 ≤ Δ) (hd : ∀ v, G.degree v ≤ Δ)
    (F : Finset (Fin ((r+1)+1) → V)) (hF : ∀ p ∈ F, BroomPathFrom G Y Z q p)
    (hbig : broomCost s t r * Δ^r < #F) :
    ∃ B : Broom G Y s t r, B.center = q ∧ Disjoint B.footprint Z ∧
      ∀ i a, Fin.cons q (B.arm i a) ∈ F := by
  obtain ⟨f, hf⟩ := pack (BranchOK (s := s) G q Z F) t fun S hS =>
    pick_branch hΔ hd F hF hbig S (by simpa [Slot] using hS)
  let g := regroup.toEmbedding.trans (addHead q f (fun u => ((hf u.1).avoid u.2).1))
  have hvia (i : Fin t) (a : Fin s) : Fin.cons q (fun k => g (broomArmNode i a k)) ∈ F := by
    have he : (fun k => g (broomArmNode i a k)) = fun k => f (i, slotArm a k) :=
      funext (Fin.cases rfl (fun _ => rfl))
    rw [he]
    exact (hf i).via a
  let B : Broom G Y s t r := {
    emb := g
    spoke' := fun i => (hf i).spoke
    arm_adj' := fun i a k => (hF _ (hvia i a)).valid.2 k.succ
    leaf_mem' := fun i a => (hF _ (hvia i a)).last_mem }
  refine ⟨B, rfl, disjoint_left.mpr ?_, hvia⟩
  intro v hv
  obtain ⟨u, _, rfl⟩ := mem_map.mp hv
  rcases u with ⟨⟩ | i | ⟨i,a,k⟩
  · obtain ⟨p,hp⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hbig)
    change q ∉ Z
    exact (hF p hp).start ▸ (hF p hp).avoid 0
  · exact ((hf i).avoid (.inl ())).2
  · exact ((hf i).avoid (.inr (a,k))).2

/-- More than `broomCost s t r * Δ^r` rooted simple paths suffice for a terminal broom
avoiding all of `Z`. No bound on the size of `Z` is required. -/
theorem extract_broom (hΔ : 1 ≤ Δ) (hd : ∀ v, G.degree v ≤ Δ)
    (F : Finset (Fin ((r+1)+1) → V)) (hF : ∀ p ∈ F, BroomPathFrom G Y Z q p)
    (hbig : broomCost s t r * Δ^r < #F) :
    ∃ B : Broom G Y s t r, B.center = q ∧ Disjoint B.footprint Z := by
  obtain ⟨B, hc, hZ, _⟩ := extract_broom_paths hΔ hd F hF hbig
  exact ⟨B, hc, hZ⟩

/-- With a longer path family, fix successive initial steps by pigeonholing. Each
step costs at most a factor `Δ`, and its old head is put in the forbidden set.
Thus if any prefix is removed even the spare starting vertex stays outside the broom. -/
theorem extract_broom_from_long (hΔ : 1 ≤ Δ) (hd : ∀ v, G.degree v ≤ Δ) (hh : r+1 ≤ h)
    {x : V} (F : Finset (Fin (h+1) → V)) (hF : ∀ p ∈ F, BroomPathFrom G Y Z x p)
    (hbig : broomCost s t r * Δ^(h-1) < #F) :
    ∃ B : Broom G Y s t r, Disjoint B.footprint Z ∧
      (h = r+1 → B.center = x) ∧ (r+1 < h → x ∉ B.footprint) := by
  classical
  obtain ⟨k,rfl⟩ := Nat.le.dest hh
  clear hh
  induction k generalizing x Z with
  | zero =>
    obtain ⟨B,hc,hZ⟩ := extract_broom hΔ hd F hF (by simpa using hbig)
    exact ⟨B, hZ, fun _ => hc, by omega⟩
  | succ k ih =>
    have he : Δ * (broomCost s t r * Δ^(r+1+k-1)) = broomCost s t r * Δ^(r+1+(k+1)-1) := by
      rw [show r+1+(k+1)-1 = (r+1+k-1)+1 by omega, pow_succ]; ring
    obtain ⟨b, _, T, hTb, hT⟩ := many_tails hd F (fun p hp => (hF p hp).start)
      (fun p hp => (hF p hp).valid.2 0) (he ▸ hbig)
    have hsuf (p) (hp : p ∈ T) : BroomPathFrom G Y (insert x Z) b p := by
      rw [← (hT p hp).1]
      exact uncons_from (hF _ (hT p hp).2)
    obtain ⟨B,hZ,_⟩ := ih T hsuf hTb
    exact ⟨B, (disjoint_insert_right.mp hZ).2, by omega, fun _ => (disjoint_insert_right.mp hZ).1⟩

end Extraction

end Erdos571.Heavy
