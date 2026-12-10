import FormalConjecturesUtil

/-! Finite incidence schemes and their two-apex augmentations. -/

open SimpleGraph
namespace Erdos571.Work

/-- A finite bipartite graph given by its directed (false side to true side) incidence lists. -/
structure Scheme where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  src : E → V
  dst : E → V
  side : V → Bool
  src_side : ∀ e, side (src e) = false
  dst_side : ∀ e, side (dst e) = true
  simple : Function.Injective (fun e => (src e, dst e))

attribute [instance] Scheme.fv Scheme.fe

variable (J : Scheme)
def Scheme.graph : SimpleGraph J.V where
  Adj u v := ∃ e, (J.src e = u ∧ J.dst e = v) ∨ (J.src e = v ∧ J.dst e = u)
  symm := ⟨by rintro u v ⟨e, h⟩; exact ⟨e, h.symm⟩⟩
  loopless := ⟨by
    rintro u ⟨e, h⟩
    have hh : J.src e = J.dst e := by rcases h with ⟨h1,h2⟩|⟨h1,h2⟩ <;> exact h1.trans h2.symm
    simpa [J.src_side, J.dst_side] using congrArg J.side hh⟩

theorem Scheme.graph_adj_src_dst (e : J.E) : J.graph.Adj (J.src e) (J.dst e) := ⟨e, .inl ⟨rfl,rfl⟩⟩

/-- Uniqueness (up to swapping) of the indicated bipartition. -/
def Scheme.Rigid : Prop := ∀ c : J.V → Bool, (∀ e, c (J.src e) ≠ c (J.dst e)) →
  (∀ v, c v = J.side v) ∨ (∀ v, c v = !(J.side v))

/-- `Upper H x` bounds ex(n,H) by a constant times n^(1+x), including the finite prefix. -/
def Upper {V : Type} (H : SimpleGraph V) (x : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ (1+x)

/-- Nodes of the two-apex augmentation, where m is the number of internal vertices per old edge. -/
abbrev AugV (m : ℕ) := Bool ⊕ (J.V ⊕ (J.E × Fin m))

abbrev apex (m : ℕ) (b : Bool) : AugV J m := Sum.inl b
abbrev old (m : ℕ) (v : J.V) : AugV J m := Sum.inr (.inl v)
abbrev mid (m : ℕ) (e : J.E) (i : Fin m) : AugV J m := Sum.inr (.inr (e,i))

def pt (m : ℕ) (e : J.E) (i : Fin (m+2)) : AugV J m :=
  Fin.cases (old J m (J.src e)) (Fin.lastCases (old J m (J.dst e)) (mid J m e)) i

@[simp] theorem pt_zero (m : ℕ) (e : J.E) : pt J m e 0 = old J m (J.src e) := rfl
@[simp] theorem pt_last (m : ℕ) (e : J.E) : pt J m e (Fin.last (m+1)) = old J m (J.dst e) := by
  change pt J m e (Fin.last m).succ = _
  simp only [pt, Fin.cases_succ, Fin.lastCases_last]
@[simp] theorem pt_mid (m : ℕ) (e : J.E) (i : Fin m) : pt J m e i.castSucc.succ = mid J m e i := by simp [pt]

/-- A simple graph freely specified by an edge list. Loops in a list, if any, are ignored. -/
def listed {A I : Type} (s t : I → A) : SimpleGraph A where
  Adj u v := u ≠ v ∧ ∃ i, (s i = u ∧ t i = v) ∨ (s i = v ∧ t i = u)
  symm := ⟨by rintro u v ⟨h, i, hi⟩; exact ⟨h.symm, i, hi.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def augSrc (m : ℕ) : (J.V ⊕ (J.E × Fin (m+1))) → AugV J m
  | .inl v => apex J m (J.side v)
  | .inr (e,i) => pt J m e i.castSucc

def augDst (m : ℕ) : (J.V ⊕ (J.E × Fin (m+1))) → AugV J m
  | .inl v => old J m v
  | .inr (e,i) => pt J m e i.succ

def aug (m : ℕ) : SimpleGraph (AugV J m) := listed (augSrc J m) (augDst J m)

theorem aug_contained_of_routing {W : Type} {G : SimpleGraph W} {m : ℕ}
    (f : AugV J m ↪ W)
    (ha : ∀ v, G.Adj (f (apex J m (J.side v))) (f (old J m v)))
    (hp : ∀ e (i : Fin (m+1)), G.Adj (f (pt J m e i.castSucc)) (f (pt J m e i.succ))) :
    aug J m ⊑ G := by
  refine ⟨{ toHom := ⟨f, ?_⟩, injective' := f.injective }⟩
  intro u v huv
  obtain ⟨_, i, h⟩ := huv
  have hi : G.Adj (f (augSrc J m i)) (f (augDst J m i)) := by
    rcases i with w|⟨e,i⟩
    · exact ha w
    · exact hp e i
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hi
  · exact hi.symm

structure Rooted extends Scheme where
  root : V → Bool
  independent : ∀ e, root (src e) = false ∨ root (dst e) = false

variable (F : Rooted)
abbrev Roots := {v : F.V // F.root v = true}
abbrev Inside := {v : F.V // F.root v = false}
abbrev PowV (p : ℕ) := Roots F ⊕ (Inside F × Fin p)

def liftV {p : ℕ} (i : Fin p) (v : F.V) : PowV F p :=
  if h : F.root v = true then .inl ⟨v,h⟩ else .inr (⟨v,Bool.eq_false_iff.mpr h⟩, i)

def forgetV {p : ℕ} : PowV F p → F.V
  | .inl v => v.val
  | .inr (v,_) => v.val

@[simp] theorem forgetV_liftV {p : ℕ} (i : Fin p) (v : F.V) : forgetV F (liftV F i v) = v := by
  by_cases h : F.root v = true <;> simp [forgetV, liftV, h]

def powScheme (p : ℕ) : Scheme where
  V := PowV F p
  E := F.E × Fin p
  src := fun (e,i) => liftV F i (F.src e)
  dst := fun (e,i) => liftV F i (F.dst e)
  side := fun v => F.side (forgetV F v)
  src_side := by rintro ⟨e,i⟩; simp [F.src_side]
  dst_side := by rintro ⟨e,i⟩; simp [F.dst_side]
  simple := by
    rintro ⟨e,i⟩ ⟨d,j⟩ h
    have hs := Prod.mk.inj h
    have he : e = d := F.simple (Prod.ext (by simpa using congrArg (forgetV F) hs.1) (by simpa using congrArg (forgetV F) hs.2))
    subst d
    have hi : i = j := by
      rcases F.independent e with hh|hh
      · have := hs.1; simpa [liftV,hh] using this
      · have := hs.2; simpa [liftV,hh] using this
    subst j; rfl

noncomputable abbrev a := Fintype.card (Inside F)
noncomputable abbrev b := Fintype.card F.E

end Erdos571.Work
