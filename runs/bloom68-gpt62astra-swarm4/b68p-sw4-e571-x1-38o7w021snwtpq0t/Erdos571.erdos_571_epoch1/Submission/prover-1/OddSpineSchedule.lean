import Submission.OddSpineGrow
import Submission.OddSpineThin

/-! # Relative local offers and the deterministic backward odd-spine schedule

Only a local operation at one rooted star is requested of a refinement. The
star is in `H`, the extracted tile in `K`, where `H ≤ K`. `Needs` runs the
width/host requests **backward**; `Needs.run` then builds the spine forward.
No premise quantifies over a partial target or assumes that one exists.
-/

namespace Erdos571.OddSpine
open Function Finset SimpleGraph OddStep
noncomputable section
variable {V : Type*}

/-- One closing move on the active L. `W` includes even the discarded layers. -/
def NakedOracle (H K : SimpleGraph V) (S : Finset V) (R : V → V → Prop) (r M t cap : ℕ) : Prop :=
  ∀ (w : V) (p : Fin M ↪ V), (∀ i, H.Adj w (p i)) → (∀ i, p i ∈ S) →
    ∀ W : Finset V, W.card ≤ cap → w ∈ W → (∀ i, p i ∈ W) →
      ∃ ι : Fin t ↪ Fin M, Nonempty (Naked K W (fun i => p (ι i)) R r)

/-- Cross one R and expose the next L in the less restricted graph `K`. -/
def PairOracle (H K : SimpleGraph V) (S : Finset V) (R : V → V → Prop) (r q M t cap : ℕ) : Prop :=
  ∀ (w : V) (p : Fin M ↪ V), (∀ i, H.Adj w (p i)) → (∀ i, p i ∈ S) →
    ∀ W : Finset V, W.card ≤ cap → w ∈ W → (∀ i, p i ∈ W) →
      ∃ ι : Fin t ↪ Fin M, Nonempty (Pair K S W (fun i => p (ι i)) R r q)

variable {H K G : SimpleGraph V} {S : Finset V} {R R' : V → V → Prop}
variable {b d q M t r cap cap' : ℕ}

/-- Stage-specific relations (in particular, richness in `K`) may be
weakened to a single promised relation in the final host. -/
theorem NakedOracle.weaken (h : NakedOracle H K S R r M t cap)
    (hcap : cap' ≤ cap) (hr : ∀ a y, R a y → R' a y) : NakedOracle H K S R' r M t cap' := by
  intro w p hp hs W hc hw hm
  obtain ⟨ι,⟨N⟩⟩ := h w p hp hs W (hc.trans hcap) hw hm
  exact ⟨ι,⟨{ N with red := fun i => hr _ _ (N.red i) }⟩⟩

theorem PairOracle.weaken (h : PairOracle H K S R r q M t cap)
    (hcap : cap' ≤ cap) (hr : ∀ a y, R a y → R' a y) : PairOracle H K S R' r q M t cap' := by
  intro w p hp hs W hc hw hm
  obtain ⟨ι,⟨P⟩⟩ := h w p hp hs W (hc.trans hcap) hw hm
  exact ⟨ι,⟨{ P with red := fun z => hr _ _ (P.red z) }⟩⟩

theorem rich_mono {j A A' : ℕ} (sub : K ≤ G) (amp : A ≤ A') (a y : V) :
    SP.Rich K j A' a y → SP.Rich G j A a y := by
  intro hr D hd
  obtain ⟨p,hx,hy,hp⟩ := hr D (hd.trans amp)
  exact ⟨⟨p.val,fun i => sub (p.prop i)⟩,hx,hy,hp⟩

open scoped Classical in
/-- The bottom condition is just one degree bound on the designated shore;
no already-embedded spine, path, or promise is part of the input. -/
def Seed (G : SimpleGraph V) (S : Finset V) (M : ℕ) : Prop :=
  ∃ w : V, M ≤ (S.filter (G.Adj w)).card

theorem Seed.of_star (w : V) (p : Fin M ↪ V) (edges : ∀ i, G.Adj w (p i))
    (phase : ∀ i, p i ∈ S) : Seed G S M := by
  classical
  refine ⟨w,?_⟩
  let f : Fin M ↪ ↥(S.filter (G.Adj w)) := ⟨fun i => ⟨p i,mem_filter.mpr ⟨phase i,edges i⟩⟩,
    fun _ _ e => p.injective (congrArg Subtype.val e)⟩
  simpa using Fintype.card_le_of_injective _ f.injective

theorem Seed.start (h : Seed G S M) (q r : ℕ) (R : V → V → Prop) :
    Nonempty (Partial G S R 0 0 q M r) := by
  classical
  obtain ⟨w,h⟩ := h
  let A := S.filter (G.Adj w)
  have size : Fintype.card (Fin M) ≤ Fintype.card ↥A := by simpa only [Fintype.card_fin,Fintype.card_coe] using h
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le size
  let reps := p.trans (Function.Embedding.subtype (· ∈ A))
  have spec (i : Fin M) : reps i ∈ S ∧ G.Adj w (reps i) := mem_filter.mp (p i).property
  let f := Fin.Embedding.cons reps (a := w) (by rintro ⟨i,hi⟩; exact (spec i).2.ne hi.symm)
  let T : Table 0 0 q M r V := ⟨f,Fin.elim0,Fin.elim0,Fin.elim0⟩
  refine ⟨⟨T,?_,⟨fun i => (spec i).2,fun i => (spec i).1⟩,fun k => k.elim0,fun k => k.elim0,fun a => a.elim0⟩⟩
  rintro (i|⟨k,z⟩|⟨a,y⟩) (j|⟨l,z'⟩|⟨a',y'⟩) e <;> first | exact congrArg Sum.inl (f.injective e) | exact k.elim0 | exact l.elim0 | exact a.elim0 | exact a'.elim0

namespace Partial
variable (P : Partial H S R b d q M r)

/-- Actual stem enumeration passed to the oracle. -/
def parents : Fin M ↪ V := (Fin.succEmb M).trans (P.star (Fin.last b))
@[simp] theorem parents_apply (i) : P.parents i = P.tab.left (Fin.last b) i.succ := P.star_apply ..

theorem offerN (P : Partial H S R b d q M r) (h : H ≤ K) (op : NakedOracle H K S R r M t (budget b d q M r)) :
    Nonempty (Partial K S R b (d+1) q t r) := by
  let k := Fin.last b
  obtain ⟨ι,⟨N⟩⟩ := op (P.tab.left k 0) P.parents
    (fun i => by simpa using (P.fits k).adj i) (fun i => by simpa using (P.fits k).phase i)
    P.used P.card_used (P.left_used k 0) (fun i => by simpa using P.left_used k i.succ)
  let T := P.thin ι h (fun _ _ => id)
  apply Nonempty.intro (T.extendN (P.used_thin ι h _) ?_)
  change Naked K P.used (fun i : Fin t => (P.tab.thin ι).left k i.succ) R r
  simpa only [Table.left_thin,comp_apply,thinStar_succ,parents_apply] using N

theorem offerP (P : Partial H S R b q q M r) (h : H ≤ K)
    (op : PairOracle H K S R r q M t (budget b q q M r)) :
    Nonempty (Partial K S R (b+1) 0 q t r) := by
  let k := Fin.last b
  obtain ⟨ι,⟨N⟩⟩ := op (P.tab.left k 0) P.parents
    (fun i => by simpa using (P.fits k).adj i) (fun i => by simpa using (P.fits k).phase i)
    P.used P.card_used (P.left_used k 0) (fun i => by simpa using P.left_used k i.succ)
  let T := P.thin ι h (fun _ _ => id)
  apply Nonempty.intro (T.extendP (P.used_thin ι h _) ?_)
  change Pair K S P.used (fun i : Fin t => (P.tab.thin ι).left k i.succ) R r q
  simpa only [Table.left_thin,comp_apply,thinStar_succ,parents_apply] using N
end Partial

/-- Backward schedule, from desired output width `t` in `K`. Every successor
clause chooses the deeper graph and its requested input width *before* any
vertices have been placed. No clause assumes an embedding. `Needs S R q r B q`
executes `(Naked^q; Pair)^B; Naked^q`, giving arms even on the last L. -/
def Needs (S : Finset V) (R : V → V → Prop) (q r : ℕ) : ℕ → ℕ → ℕ → SimpleGraph V → Prop
  | 0, 0, M, H => Seed H S M
  | b+1, 0, t, K => ∃ (M : ℕ) (H : SimpleGraph V), H ≤ K ∧
      PairOracle H K S R r q M t (budget b q q M r) ∧ Needs S R q r b q M H
  | b, d+1, t, K => ∃ (M : ℕ) (H : SimpleGraph V), H ≤ K ∧
      NakedOracle H K S R r M t (budget b d q M r) ∧ Needs S R q r b d M H
termination_by b d _ _ => (b,d)

theorem Needs.run (need : Needs S R q r b d t K) : Nonempty (Partial K S R b d q t r) := by
  induction b generalizing d t K with
  | zero =>
    induction d generalizing t K with
    | zero => rw [Needs] at need; exact need.start q r R
    | succ d ih =>
      rw [Needs] at need
      obtain ⟨_,_,sub,op,prev⟩ := need
      obtain ⟨P⟩ := ih prev
      exact P.offerN sub op
  | succ b prevBlock =>
    induction d generalizing t K with
    | zero =>
      rw [Needs] at need
      obtain ⟨_,_,sub,op,prev⟩ := need
      obtain ⟨P⟩ := prevBlock prev
      exact P.offerP sub op
    | succ d ih =>
      rw [Needs] at need
      obtain ⟨_,_,sub,op,prev⟩ := need
      obtain ⟨P⟩ := ih prev
      exact P.offerN sub op

/-- Chronological stage number at `(b,d)`. Stage zero is the deepest graph. -/
def tick (q b d : ℕ) := b*(q+1)+d

/-- Adapter for an actual array of nested graphs and widths. The offers are
requested exactly `B` times at pair stages and `(B+1)*q` times at naked
stages, always at their own input widths. Values of `H` and `width` after
`tick q B q` are irrelevant; there is no all-widths oracle at one graph. -/
theorem Needs.of_stages {B : ℕ} (H : ℕ → SimpleGraph V) (width : ℕ → ℕ)
    (seed : Seed (H 0) S (width 0))
    (naked : ∀ (i : Fin (B+1)) (a : Fin q), let z := tick q i.val a.val
      H z ≤ H (z+1) ∧ NakedOracle (H z) (H (z+1)) S R r (width z) (width (z+1))
        (budget i.val a.val q (width z) r))
    (pair : ∀ i : Fin B, let z := tick q i.val q
      H z ≤ H (z+1) ∧ PairOracle (H z) (H (z+1)) S R r q (width z) (width (z+1))
        (budget i.val q q (width z) r)) :
    Needs S R q r B q (width (tick q B q)) (H (tick q B q)) := by
  let goal (b d : ℕ) := Needs S R q r b d (width (tick q b d)) (H (tick q b d))
  have advance (i a : ℕ) (hi : i ≤ B) (ha : a < q) (prev : goal i a) : goal i (a+1) := by
    obtain ⟨sub,op⟩ := naked ⟨i,by omega⟩ ⟨a,ha⟩
    unfold goal; rw [Needs]; exact ⟨_,_,sub,op,prev⟩
  have rows (i : ℕ) (hi : i ≤ B) : ∀ a ≤ q, goal i a := by
    induction i with
    | zero =>
      intro a; induction a with
      | zero => intro _; simpa only [goal,Needs,tick,Nat.zero_mul,Nat.zero_add] using seed
      | succ a ih => intro ha; exact advance 0 a hi (by omega) (ih (by omega))
    | succ i ih =>
      intro a; induction a with
      | zero =>
        intro _; obtain ⟨sub,op⟩ := pair ⟨i,by omega⟩
        have z : tick q (i+1) 0 = tick q i q + 1 := by simp [tick,Nat.add_mul,Nat.add_assoc]
        unfold goal; rw [Needs,z]; exact ⟨_,_,sub,op,ih (by omega) q le_rfl⟩
      | succ a ih' => intro ha; exact advance (i+1) a hi (by omega) (ih' (by omega))
  exact rows B le_rfl q le_rfl

end
end Erdos571.OddSpine
