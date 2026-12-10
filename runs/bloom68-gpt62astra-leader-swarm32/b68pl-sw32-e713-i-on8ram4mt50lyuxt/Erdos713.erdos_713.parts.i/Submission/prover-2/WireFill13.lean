import FormalConjecturesUtil
import Submission.Gadget22

/-! # Assembly of wires for the collared diamond graph

The vertex set of a packet is small, but its internal conflicts are arbitrary.
We avoid all conflicts *between* packets and with a previously selected core.
- an admissible packet is available after up to `L` arbitrary forbidden vertices;
- each forbidden vertex creates at most `D` conflicts.
This combines adaptively for a fixed finite list of wires. -/

open Finset Function
open scoped Classical

namespace Erdos713.WireFill

variable {V E J : Type*} [Fintype E] [Fintype J]

/-- `Far C x y` expresses both inequality and nonconflict; `C` is symmetric. -/
def Far (C : V → Finset V) (x y : V) : Prop := x ≠ y ∧ y ∉ C x

theorem far_symm {C : V → Finset V} (cs : ∀ x y, x ∈ C y → y ∈ C x) {x y : V}
    (h : Far C x y) : Far C y x := ⟨h.1.symm, fun hy => h.2 (cs _ _ hy)⟩

/-- A family of mutually separated packets. Within the same packet we only require
injectivity; its two collared posts may have conflicting hard reserves. -/
structure Pick (C : V → Finset V) (fix : Finset V) (ok : E → (J → V) → Prop)
    (f : E → J → V) (S : Finset E) : Prop where
  valid : ∀ e ∈ S, ok e (f e)
  inj : ∀ e ∈ S, Injective (f e)
  core : ∀ e ∈ S, ∀ j, ∀ v ∈ fix, Far C v (f e j)
  other : ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → ∀ j j', Far C (f e j) (f e' j')

/-- Quantitative greedy packing. The entire graph can serve as the label type `V`,
including collisions between labels on the two sides of the bipartite core. -/
theorem choose_packets (C : V → Finset V) (cs : ∀ x y, x ∈ C y → y ∈ C x)
    {D L : ℕ} (hc : ∀ v, (C v).card ≤ D) (fix : Finset V)
    (ok : E → (J → V) → Prop)
    (budget : (fix.card + Fintype.card E * Fintype.card J) * (1 + D) ≤ L)
    (flex : ∀ e (U : Finset V), U.card ≤ L →
      ∃ p : J → V, ok e p ∧ Injective p ∧ ∀ j, p j ∉ U) :
    ∃ f : E → J → V, Pick C fix ok f univ := by
  classical
  obtain ⟨g,hg⟩ : ∃ g : E → J → V, ∀ e, ok e (g e) := by
    choose g hg using fun e => flex e ∅ (by simp)
    exact ⟨g, fun e => (hg e).1⟩
  suffices h : ∀ S : Finset E, ∃ f : E → J → V, Pick C fix ok f S by exact h _
  intro S
  induction S using Finset.induction with
  | empty => exact ⟨g, by constructor <;> simp⟩
  | @insert e S he ih =>
    obtain ⟨f,hf⟩ := ih
    let U := fix ∪ S.biUnion (fun a => univ.image (f a))
    let Z := U ∪ U.biUnion C
    have huc : U.card ≤ fix.card + Fintype.card E * Fintype.card J := by
      apply (card_union_le _ _).trans
      apply Nat.add_le_add_left
      exact (card_biUnion_le_card_mul _ _ _ (fun i _ => card_image_le.trans_eq card_univ)).trans
        (Nat.mul_le_mul_right _ (S.card_le_univ))
    have hzc : Z.card ≤ L := calc
      Z.card ≤ U.card + (U.biUnion C).card := card_union_le _ _
      _ ≤ U.card + U.card * D := Nat.add_le_add_left (card_biUnion_le_card_mul _ _ _ (fun i _ => hc i)) _
      _ = U.card * (1 + D) := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ huc).trans budget
    obtain ⟨p,hp,ip,hout⟩ := flex e Z hzc
    have hz (v : V) (hv : v ∈ U) (j : J) : Far C v (p j) := by
      refine ⟨fun h => hout j (mem_union_left _ (h ▸ hv)), ?_⟩
      exact fun h => hout j (mem_union_right _ (mem_biUnion.mpr ⟨v,hv,h⟩))
    have hcore (v : V) (hv : v ∈ fix) (j : J) : Far C v (p j) := hz _ (mem_union_left _ hv) _
    have hother (i : E) (hi : i ∈ S) (j k : J) : Far C (f i j) (p k) :=
      hz _ (mem_union_right _ (mem_biUnion.mpr ⟨i, hi, mem_image_of_mem _ (mem_univ _)⟩)) _
    let f' : E → J → V := fun i => if i = e then p else f i
    have fnew : f' e = p := by simp [f']
    have fold {i : E} (hi : i ∈ S) : f' i = f i := by
      have h : i ≠ e := fun h => he (h ▸ hi)
      simp [f', h]
    refine ⟨f', ⟨?_,?_,?_,?_⟩⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · simpa only [fnew] using hp
      · simpa only [fold hi] using hf.valid i hi
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · simpa only [fnew] using ip
      · simpa only [fold hi] using hf.inj i hi
    · intro i hi j v hv
      rcases mem_insert.mp hi with rfl|hi
      · simpa only [fnew] using hcore _ hv j
      · simpa only [fold hi] using hf.core i hi j v hv
    · intro i hi i' hi' hn j k
      rcases mem_insert.mp hi with hei|hiS
      · subst i
        have hi'S := (mem_insert.mp hi').resolve_left (Ne.symm hn)
        simpa only [fnew, fold hi'S] using far_symm cs (hother _ hi'S k j)
      · rcases mem_insert.mp hi' with hei'|hi'S
        · subst i'
          simpa only [fold hiS, fnew] using hother _ hiS j k
        · simpa only [fold hiS, fold hi'S] using hf.other i hiS i' hi'S hn j k

/- Public finite wire interface. -/

/-- Availability of a diamond-plus-tail from `x` to `y` against any two
bounded lists of forbidden labels on the two sides. -/
abbrev Flexible {X Y : Type*} (R : X → Y → Prop) (K : ℕ) (x : X) (y : Y) : Prop :=
  ∀ (A : Finset X) (B : Finset Y), A.card ≤ K → B.card ≤ K →
    ∃ (p : X) (u w : Y), p ∉ A ∧ u ∉ B ∧ w ∉ B ∧ u ≠ w ∧
      R x u ∧ R x w ∧ R p u ∧ R p w ∧ R p y

open Erdos713.Collar (Ctr)
variable {X Y P K I Z : Type*}

/-- The end that can conflict with a collared root. At ordinary branch roots it is that
root itself; at a post it is the opposite post on the same wire. -/
def mate : Ctr P K I → Ctr P K I
  | .point x => .point x
  | .line y => .line y
  | .post e h => .post e (!h)

@[simp] theorem mate_mate (c : Ctr P K I) : mate (mate c) = c := by
  cases c with
  | point p | line p => rfl
  | post e h => cases h <;> rfl

@[simp] theorem mate_ne_iff (c : Ctr P K I) : mate c ≠ c ↔ ∃ e h, c = .post e h := by
  cases c with
  | point _ | line _ => simp [mate]
  | post e h => cases h <;> simp [mate]

/-- The physical label of a branch root or of a witness post. -/
def rootLabel (xv : X → Z) (yv : Y → Z) (a : P → X) (b : K → Y) (post : I → Bool → Y) :
    Ctr P K I → Z
  | .point p => xv (a p)
  | .line l => yv (b l)
  | .post e h => yv (post e h)

private def coreIndex : Ctr P K I ⊕ I → (P ⊕ K) ⊕ (I × Option Bool)
  | .inl (.point p) => .inl (.inl p)
  | .inl (.line l) => .inl (.inr l)
  | .inl (.post e h) => .inr (e, some h)
  | .inr e => .inr (e,none)

private theorem coreIndex_injective : Injective (@coreIndex P K I) := by
  rintro (c|i) (c'|i') h
  · cases c <;> cases c' <;> simp_all [coreIndex]
  · cases c <;> simp_all [coreIndex]
  · cases c' <;> simp_all [coreIndex]
  · simpa [coreIndex] using h

private def key {M E J : Type*} : M ⊕ (E × J) → M ⊕ E
  | .inl m => .inl m
  | .inr p => .inr p.1

private theorem key_ne_of_nonmates (c c' : Ctr P K I) (hn : c' ≠ c) (hnm : c' ≠ mate c) :
    key (coreIndex (.inl c)) ≠ key (coreIndex (.inl c')) := by
  cases c with
  | point x | line x => cases c' <;> simp_all [key, coreIndex, mate, ne_comm]
  | post e h => cases c' with
    | point _ | line _ => simp [key, coreIndex]
    | post f h' => cases h <;> cases h' <;> simp_all [key,coreIndex,mate,ne_comm]

private theorem label_constraints {M E J Z : Type*} [Fintype M] [Fintype E]
    (C : Z → Finset Z) (cs : ∀ x y, x ∈ C y → y ∈ C x) (a : M → Z)
    (far : ∀ i j, i ≠ j → Far C (a i) (a j))
    {ok : E → (J → Z) → Prop} {f : E → J → Z}
    (hf : Pick C (univ.image a) ok f univ) :
    let lab := Sum.elim a (fun q : E × J => f q.1 q.2)
    Injective lab ∧ ∀ i j, key i ≠ key j → Far C (lab i) (lab j) := by
  classical
  let lab := Sum.elim a (fun q : E × J => f q.1 q.2)
  have sep : ∀ i j : M ⊕ (E × J), key i ≠ key j → Far C (lab i) (lab j) := by
    rintro (i|⟨e,k⟩) (i'|⟨e',k'⟩) h
    · exact far _ _ (fun he => h (congrArg Sum.inl he))
    · exact hf.core e' (mem_univ _) k' (a i) (mem_image_of_mem _ (mem_univ _))
    · exact far_symm cs (hf.core e (mem_univ _) k (a i') (mem_image_of_mem _ (mem_univ _)))
    · exact hf.other e (mem_univ _) e' (mem_univ _) (fun he => h (congrArg Sum.inr he)) k k'
  refine ⟨?_,sep⟩
  intro i j hij
  have hkey : key i = key j := by by_contra hk; exact (sep i j hk).1 hij
  rcases i with i|⟨e,k⟩ <;> rcases j with j|⟨e',k'⟩ <;> simp [key] at hkey ⊢
  · exact hkey
  · subst e'
    exact ⟨rfl, hf.inj e (mem_univ _) hij⟩

/-- Simultaneous injective, conflict-controlled embedding of the entire diamond core
on disjoint physical color classes. Incidences are indexed by `I` (possibly with
parallel edges); each consumes a fresh `port`, and two fresh light `post` labels.
The ordered relation `R` is on the bipartite trimmed rich graph, not the ambient graph.
- `Far` on the sum of initial branch roots supplies both injectivity and separation.
- `separation` for the collared centers is only waived on `c, mate c`, as required
  by paired-palette trimming.
- `xv`, `yv` embed *both* sides into the same physical palette label type `Z`. -/
theorem assemble [Fintype P] [Fintype K] [Fintype I]
    (Xend : I → P) (Yend : I → K) (R : X → Y → Prop)
    (xv : X ↪ Z) (yv : Y ↪ Z) (sides : ∀ x y, xv x ≠ yv y)
    (C : Z → Finset Z) (cs : ∀ x y, x ∈ C y → y ∈ C x) {D L : ℕ}
    (deg : ∀ v, (C v).card ≤ D)
    (budget : (Fintype.card P + Fintype.card K + Fintype.card I * 3) * (1+D) ≤ L)
    (a : P → X) (b : K → Y)
    (sep : ∀ i j : P ⊕ K, i ≠ j →
      Far C (Sum.elim (xv ∘ a) (yv ∘ b) i) (Sum.elim (xv ∘ a) (yv ∘ b) j))
    (flex : ∀ e, Flexible R L (a (Xend e)) (b (Yend e))) :
    ∃ (port : I → X) (post : I → Bool → Y),
      Injective (Sum.elim (rootLabel xv yv a b post) (xv ∘ port)) ∧
      (∀ e h, R (a (Xend e)) (post e h)) ∧
      (∀ e h, R (port e) (post e h)) ∧
      (∀ e, R (port e) (b (Yend e))) ∧
      ∀ c c', c' ≠ c → c' ≠ mate c →
        Far C (rootLabel xv yv a b post c) (rootLabel xv yv a b post c') := by
  classical
  let br : P ⊕ K → Z := Sum.elim (xv ∘ a) (yv ∘ b)
  let ok (e : I) (f : Option Bool → Z) := ∃ (p : X) (u : Bool → Y),
    f none = xv p ∧ (∀ h, f (some h) = yv (u h)) ∧
    (∀ h, R (a (Xend e)) (u h)) ∧ (∀ h, R p (u h)) ∧ R p (b (Yend e))
  have hx (U : Finset Z) (f : X ↪ Z) : (U.preimage f f.injective.injOn).card ≤ U.card := by
    rw [card_preimage]; exact card_filter_le ..
  have hy (U : Finset Z) (f : Y ↪ Z) : (U.preimage f f.injective.injOn).card ≤ U.card := by
    rw [card_preimage]; exact card_filter_le ..
  have avail (e : I) (U : Finset Z) (hU : U.card ≤ L) :
      ∃ f : Option Bool → Z, ok e f ∧ Injective f ∧ ∀ j, f j ∉ U := by
    obtain ⟨p,u,w,hp,hu,hw,hw',hxu,hxw,hpu,hpw,hy'⟩ :=
      flex e (U.preimage xv xv.injective.injOn) (U.preimage yv yv.injective.injOn)
        ((hx U _).trans hU) ((hy U _).trans hU)
    simp only [mem_preimage] at hp hu hw
    let post : Bool → Y := fun t => if t then w else u
    let f : Option Bool → Z := fun j => j.elim (xv p) (yv ∘ post)
    refine ⟨f,⟨p,post,rfl,fun h => rfl,?_,?_,hy'⟩,?_,?_⟩
    · intro h; cases h <;> assumption
    · intro h; cases h <;> assumption
    · rintro (_|t) (_|t') he
      · rfl
      · exact False.elim (sides p (post _) he)
      · exact False.elim (sides p (post _) he.symm)
      · apply congrArg some
        replace he : post t = post t' := yv.injective he
        cases t <;> cases t' <;> simp_all [post]
    · rintro (_|t)
      · exact hp
      · cases t
        · exact hu
        · exact hw
  have hbudget : ((univ.image br).card + Fintype.card I * Fintype.card (Option Bool)) * (1+D) ≤ L := by
    refine le_trans ?_ budget
    apply Nat.mul_le_mul_right
    have hbr : (univ.image br).card ≤ (univ : Finset (P ⊕ K)).card := card_image_le
    simpa using Nat.add_le_add_right hbr (Fintype.card I * 3)
  obtain ⟨f,hf⟩ := choose_packets C cs deg (univ.image br) ok hbudget avail
  choose port post hp hs h₁ h₂ h₃ using fun e => hf.valid e (mem_univ _)
  refine ⟨port,post,?_,h₁,h₂,h₃,?_⟩
  · let lab := Sum.elim br (fun q : I × Option Bool => f q.1 q.2)
    have heq : Sum.elim (rootLabel xv yv a b post) (xv ∘ port) = lab ∘ coreIndex := by
      funext c
      rcases c with c|e
      · cases c with
        | point _ | line _ => rfl
        | post e h => exact (hs e h).symm
      · exact (hp e).symm
    rw [heq]
    exact (label_constraints C cs br sep hf).1.comp coreIndex_injective
  · intro c c' hc hm
    have h := (label_constraints C cs br sep hf).2 _ _ (key_ne_of_nonmates c c' hc hm)
    cases c <;> cases c' <;> simpa only [rootLabel,coreIndex,Sum.elim_inl,Sum.elim_inr,
      hs,Function.comp_apply,br] using h

end Erdos713.WireFill
