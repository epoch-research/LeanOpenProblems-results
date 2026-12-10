import Submission.E713.FrameGeometry
/-! # Counting by reconstructing a tuple from a short code

A free label costs `|V|`, a neighbor of a known label costs `h`, and a
common neighbor of two known *distinct* labels costs nothing. `run_bound`
checks reconstruction programs using just these three rules.
-/
namespace E713.Frame
open SimpleGraph Finset
open scoped Classical
variable {V A : Type*} [Fintype V] {G : SimpleGraph V} {h : ℕ}

abbrev Capped (G : SimpleGraph V) (h : ℕ) := ∀ x, G.degree x ≤ h

noncomputable def slots (cap : Capped G h) (p : V) : G.neighborSet p ↪ Fin h :=
  (Function.Embedding.nonempty_iff_card_le.mpr (by rw [Fintype.card_fin]; exact (G.card_neighborSet_eq_degree p).le.trans (cap p))).some

noncomputable def slot (cap : Capped G h) {p x : V} (e : G.Adj p x) : Fin h := slots cap p ⟨x,e⟩

theorem slot_unique (cap : Capped G h) {p x p' x' : V} {e : G.Adj p x} {e' : G.Adj p' x'}
    (hp : p = p') (he : slot cap e = slot cap e') : x = x' := by
  subst p'; exact congrArg Subtype.val ((slots cap p).injective he)

def Keys (v : A → R → V) (K : List R) (n : ℕ) : Prop :=
  ∃ c : A → Fin n, ∀ a b, c a = c b → ∀ r ∈ K, v a r = v b r

variable {v : A → R → V} {K : List R} {n : ℕ} {r p q : R}

theorem keys_one (r : R) : Keys v [r] (Fintype.card V) := by
  refine ⟨fun a => Fintype.equivFin V (v a r), ?_⟩
  intro a b he i hi; obtain rfl : i = r := by simpa using hi
  exact (Fintype.equivFin V).injective he

theorem keys_eq (he : ∀ a, v a r = v a p) : Keys v [r,p] (Fintype.card V) := by
  obtain ⟨c,hc⟩ := keys_one (v := v) r
  refine ⟨c, fun a b e i hi => ?_⟩
  have H := hc a b e r (by simp)
  rcases (show i = r ∨ i = p by simpa using hi) with rfl|rfl
  · exact H
  · simpa only [← he] using H

omit [Fintype V] in
theorem keys_pair (s : Finset (V × V)) (he : ∀ a, (v a r, v a p) ∈ s) : Keys v [r,p] s.card := by
  let toS := fun a : A => (⟨_,he a⟩ : s)
  let e := Fintype.equivFinOfCardEq (show Fintype.card s = s.card by simp)
  refine ⟨fun a => e (toS a), fun a b ha i hi => ?_⟩
  have H : (v a r, v a p) = (v b r, v b p) := congrArg Subtype.val (e.injective ha)
  rcases (show i = r ∨ i = p by simpa using hi) with rfl|rfl
  exacts [congrArg Prod.fst H, congrArg Prod.snd H]

omit [Fintype V] in
theorem Keys.more {t : ℕ} (H : Keys v K n) (extra : A → Fin t)
    (determ : ∀ a b, (∀ i ∈ K, v a i = v b i) → extra a = extra b → v a r = v b r) :
    Keys v (r :: K) (n*t) := by
  obtain ⟨c,hc⟩ := H
  refine ⟨fun a => finProdFinEquiv (c a, extra a), fun a b eq i hi => ?_⟩
  have he := Prod.mk.inj (finProdFinEquiv.injective eq)
  have hk := hc a b he.1
  rcases List.mem_cons.mp hi with rfl|hi
  exacts [determ a b hk he.2, hk i hi]

theorem Keys.any (H : Keys v K n) (r : R) : Keys v (r :: K) (n*Fintype.card V) :=
  H.more (fun a => Fintype.equivFin V (v a r)) (fun _ _ _ e => (Fintype.equivFin V).injective e)

theorem Keys.near (cap : Capped G h) (H : Keys v K n) (hp : p ∈ K) (e : ∀ a, G.Adj (v a p) (v a r)) :
    Keys v (r :: K) (n*h) := H.more (fun a => slot cap (e a)) (fun _ _ hk => slot_unique cap (hk _ hp))

omit [Fintype V] in
theorem Keys.cross (lin : Linear G) (H : Keys v K n) (hp : p ∈ K) (hq : q ∈ K)
    (ep : ∀ a, G.Adj (v a p) (v a r)) (eq : ∀ a, G.Adj (v a q) (v a r))
    (hn : ∀ a, v a p ≠ v a q) : Keys v (r :: K) n := by
  obtain ⟨c,hc⟩ := H
  refine ⟨c, fun a b e i hi => ?_⟩
  have hk := hc a b e
  rcases List.mem_cons.mp hi with rfl|hi
  · exact (lin (ep a) (hk _ hp ▸ ep b) (eq a) (hk _ hq ▸ eq b)).resolve_left (hn a)
  · exact hk i hi

inductive Move where
  | any (r : R) | near (r p : R) | cross (r p q : R)
  deriving DecidableEq

namespace Move
variable (edge diff : R → R → Bool)
def check (K : List R) : List Move → Bool
  | [] => (List.finRange 4).all (fun i => K.contains (bp i))
  | .any r :: tail => check (r::K) tail
  | .near r p :: tail => K.contains p && edge p r && check (r::K) tail
  | .cross r p q :: tail => K.contains p && K.contains q && edge p r && edge q r && diff p q && check (r::K) tail

def nf : List Move → ℕ
  | [] => 0 | .any _ :: t => nf t + 1 | _ :: t => nf t
def nn : List Move → ℕ
  | [] => 0 | .near _ _ :: t => nn t + 1 | _ :: t => nn t
end Move

theorem run_bound [Fintype A] (G : SimpleGraph V) (lin : Linear G) (cap : Capped G h)
    (base : A → Base V) (inj : Function.Injective base) (v : A → R → V)
    (hb : ∀ a i, v a (bp i) = base a i) (edge diff : R → R → Bool)
    (he : ∀ p r, edge p r → ∀ a, G.Adj (v a p) (v a r)) (hd : ∀ p q, diff p q → ∀ a, v a p ≠ v a q)
    (ms : List Move) {K : List R} {n : ℕ} (hk : Keys v K n) (hc : Move.check edge diff K ms) :
    Fintype.card A ≤ n * Fintype.card V ^ Move.nf ms * h ^ Move.nn ms := by
  induction ms generalizing K n with
  | nil =>
    obtain ⟨c,hc'⟩ := hk
    have hi : Function.Injective c := by
      intro a b e; apply inj; funext i; rw [← hb, ← hb]; apply hc' a b e
      simpa using (List.all_eq_true.mp hc i (List.mem_finRange i))
    simpa [Move.nf,Move.nn] using Fintype.card_le_of_injective c hi
  | cons o t ih =>
    cases o with
    | any r => simpa [Move.nf,Move.nn,pow_succ,mul_assoc,mul_left_comm,mul_comm] using ih (hk.any r) hc
    | near r p =>
      obtain ⟨⟨hp,ep⟩,hc⟩ := (show (p ∈ K ∧ edge p r = true) ∧ Move.check edge diff (r::K) t by simpa [Move.check] using hc)
      simpa [Move.nf,Move.nn,pow_succ,mul_assoc,mul_left_comm,mul_comm] using ih (hk.near cap hp (he _ _ ep)) hc
    | cross r p q =>
      obtain ⟨⟨⟨⟨⟨hp,hq⟩,ep⟩,eq⟩,hn⟩,hc⟩ := (show ((((p ∈ K ∧ q ∈ K) ∧ edge p r) ∧ edge q r) ∧ diff p q) ∧ Move.check edge diff (r::K) t by simpa [Move.check] using hc)
      exact ih (hk.cross lin hp hq (he _ _ ep) (he _ _ eq) (hd _ _ hn)) hc
end E713.Frame
