import Submission.CoalescentFrame

/-! A minimal-prime model in rational seed coordinates for pinned circle patterns. -/
namespace Erdos104.SeedSnapModel
open Filter Topology MvPolynomial CoalescentFrame GenericSnap
noncomputable section

/-- A literal fractional expression, keeping track of the chosen denominator even if its
reduced representative could be simpler. -/
structure Expr (R : Type*) where
  num : R
  den : R

namespace Expr
variable {R K : Type*} [CommRing R] [Field K]
def val (a : Expr R) (φ : R →+* K) := φ a.num / φ a.den
def valid (a : Expr R) (φ : R →+* K) := φ a.den ≠ 0
def sub (a b : Expr R) : Expr R := ⟨a.num*b.den-b.num*a.den,a.den*b.den⟩
def mul (a b : Expr R) : Expr R := ⟨a.num*b.num,a.den*b.den⟩
lemma sub_valid {a b : Expr R} {φ : R →+* K} (ha : a.valid φ) (hb : b.valid φ) : (a.sub b).valid φ := by
  simpa only [sub,valid,map_mul] using mul_ne_zero ha hb
lemma mul_valid {a b : Expr R} {φ : R →+* K} (ha : a.valid φ) (hb : b.valid φ) : (a.mul b).valid φ := by
  simpa only [mul,valid,map_mul] using mul_ne_zero ha hb
lemma val_sub {a b : Expr R} {φ : R →+* K} (ha : a.valid φ) (hb : b.valid φ) :
    (a.sub b).val φ = a.val φ - b.val φ := by
  simp only [val,sub,map_sub,map_mul]; rw [div_sub_div _ _ ha hb, mul_comm (φ b.num) (φ a.den)]
lemma val_mul (a b : Expr R) (φ : R →+* K) : (a.mul b).val φ = a.val φ*b.val φ := by
  simp [val,mul,div_mul_div_comm]
lemma val_zero_iff {a : Expr R} {φ : R →+* K} (ha : a.valid φ) : a.val φ = 0 ↔ φ a.num = 0 := by
  dsimp [valid] at ha; simp only [val,div_eq_zero_iff,ha,or_false]
lemma val_one_iff {a : Expr R} {φ : R →+* K} (ha : a.valid φ) : a.val φ = 1 ↔ φ (a.num-a.den) = 0 := by
  rw [val, div_eq_iff ha,map_sub,one_mul,sub_eq_zero]
end Expr

variable {I J σ : Type*} {inc : I → J → Prop}
abbrev Poly (σ : Type*) := MvPolynomial σ ℂ
abbrev Chart (σ I J : Type*) := I ⊕ J → Split (Expr (Poly σ))

def value {L : Type*} [Field L] (d : Chart σ I J) (φ : Poly σ →+* L) (l : I ⊕ J) : Split L :=
  ⟨(d l).z.val φ,(d l).w.val φ⟩

def valid {L : Type*} [Field L] (d : Chart σ I J) (φ : Poly σ →+* L) :=
  ∀ l, (d l).z.valid φ ∧ (d l).w.valid φ

def chordRat (d : Chart σ I J) (l m : I ⊕ J) : Expr (Poly σ) :=
  ((d l).z.sub (d m).z).mul ((d l).w.sub (d m).w)
lemma chordRat_valid {L : Type*} [Field L] {d : Chart σ I J} {φ : Poly σ →+* L} (h : valid d φ) (l m) :
    (chordRat d l m).valid φ := Expr.mul_valid (Expr.sub_valid (h l).1 (h m).1) (Expr.sub_valid (h l).2 (h m).2)
lemma val_chordRat {L : Type*} [Field L] {d : Chart σ I J} {φ : Poly σ →+* L} (h : valid d φ) (l m) :
    (chordRat d l m).val φ = chord (value d φ l) (value d φ m) := by
  simp only [chordRat,Expr.val_mul,Expr.val_sub (h l).1 (h m).1,Expr.val_sub (h l).2 (h m).2]; rfl

/-- Index for the actual unit constraints, origin pin, and spoke direction pin. -/
abbrev Constraint (inc : I → J → Prop) := {e : I × J // inc e.1 e.2} ⊕ Bool ⊕ Unit

variable (i₀ i₁ : I) (j₁ : J)
def row (d : Chart σ I J) : Constraint inc → Poly σ
  | .inl e => let a := chordRat d (.inl e.val.1) (.inr e.val.2); a.num-a.den
  | .inr (.inl false) => (d (.inl i₀)).z.num
  | .inr (.inl true) => (d (.inl i₀)).w.num
  | .inr (.inr _) => let a := (d (.inl i₁)).z.sub (d (.inr j₁)).z; a.num-a.den

/-- `aux` can include the rank-testing circumradius numerators, open-chart certificates etc.
Pin and unit rows have bounded arity in the coordinate expressions, regardless of site count. -/
def system (inc : I → J → Prop) (d : Chart σ I J) (aux : Set (Poly σ)) : Ideal (Poly σ) :=
  Ideal.span (aux ∪ Set.range (row (inc:=inc) i₀ i₁ j₁ d))

/-- Algebraic facts imposed at each point of the proper locus of the system. -/
structure Pinned {L : Type*} [Field L] (inc : I → J → Prop) (v : I ⊕ J → Split L) : Prop where
  incidences : ∀ i j, inc i j → chord (v (.inl i)) (v (.inr j)) = 1
  zero_z : (v (.inl i₀)).z = 0
  zero_w : (v (.inl i₀)).w = 0
  one_spoke : (v (.inl i₁)).z - (v (.inr j₁)).z = 1

lemma row_iff {L : Type*} [Field L] {d : Chart σ I J} {φ : Poly σ →+* L} (hd : valid d φ) :
    (∀ r : Constraint inc, φ (row i₀ i₁ j₁ d r) = 0) ↔ Pinned i₀ i₁ j₁ inc (value d φ) := by
  have pin := hd (.inl i₀)
  have sp := Expr.sub_valid (hd (.inl i₁)).1 (hd (.inr j₁)).1
  have ch (i : I) (j : J) := Expr.val_one_iff (chordRat_valid hd (.inl i) (.inr j))
  simp only [val_chordRat hd] at ch
  have hs := Expr.val_one_iff sp
  rw [Expr.val_sub (hd (.inl i₁)).1 (hd (.inr j₁)).1] at hs
  constructor
  · intro h
    exact ⟨fun i j e => (ch i j).mpr (h (.inl ⟨(i,j),e⟩)),(Expr.val_zero_iff pin.1).mpr (h (.inr (.inl false))),
      (Expr.val_zero_iff pin.2).mpr (h (.inr (.inl true))),(hs.mpr (h (.inr (.inr ()))))⟩
  · intro h r
    rcases r with e|(_|_)|_
    · exact (ch _ _).mp (h.incidences _ _ e.property)
    · exact (Expr.val_zero_iff pin.1).mp h.zero_z
    · exact (Expr.val_zero_iff pin.2).mp h.zero_w
    · exact hs.mp h.one_spoke

variable (A : RealFamily inc) (d : Chart σ I J) (x : ℕ → σ → ℂ)

def matchesAt (t : ℕ) := valid d (eval (x t)) ∧ value d (eval (x t)) = A.snap i₀ i₁ j₁ t

theorem regular_pinned (h : inc i₁ j₁) (t : ℕ) (ht : matchesAt i₀ i₁ j₁ A d x t) :
    Pinned i₀ i₁ j₁ inc (value d (eval (x t))) := by
  rw [ht.2]
  exact ⟨fun i j hij => A.snap_unit _ _ _ h _ hij,by simp,by simp,A.pinned_spoke _ _ _ h t⟩

/-- Generic variables will never require ordering or conjugation. Only ordinary snapshots
are declared real, as above. -/
structure Separate {L : Type*} (v : I ⊕ J → Split L) : Prop where
  zp : Function.Injective (fun i => (v (.inl i)).z)
  wp : Function.Injective (fun i => (v (.inl i)).w)
  zq : Function.Injective (fun j => (v (.inr j)).z)
  wq : Function.Injective (fun j => (v (.inr j)).w)

theorem snap_separate (h : inc i₁ j₁) (t : ℕ) : Separate (A.snap i₀ i₁ j₁ t) := by
  constructor
  · intro a b hab; by_contra hn; exact A.distinct_z _ _ _ h t (A.siteZ t hn) hab
  · intro a b hab; by_contra hn; exact A.distinct_w _ _ _ h t (A.siteZ t hn) hab
  · intro a b hab; by_contra hn; exact A.distinct_z _ _ _ h t (A.centerZ t hn) hab
  · intro a b hab; by_contra hn; exact A.distinct_w _ _ _ h t (A.centerZ t hn) hab

theorem transfer_separation {t : ℕ} {P : Ideal (Poly σ)} [P.IsPrime] (hp : P ≤ RingHom.ker (eval (x t)))
    (hdom : valid d (eval (x t))) (hsep : Separate (value d (eval (x t)))) : Separate (value d (image P)) := by
  have H (a b : Expr (Poly σ)) (ha : a.valid (eval (x t))) (hb : b.valid (eval (x t)))
      (he : a.val (image P) = b.val (image P)) : a.val (eval (x t)) = b.val (eval (x t)) :=
    rational_specializes x hp a.num a.den b.num b.den ha hb he
  exact ⟨fun i j he => hsep.zp (H _ _ (hdom (.inl i)).1 (hdom (.inl j)).1 he),
    fun i j he => hsep.wp (H _ _ (hdom (.inl i)).2 (hdom (.inl j)).2 he),
    fun i j he => hsep.zq (H _ _ (hdom (.inr i)).1 (hdom (.inr j)).1 he),
    fun i j he => hsep.wq (H _ _ (hdom (.inr i)).2 (hdom (.inr j)).2 he)⟩

variable (u : Ultrafilter ℕ)

/-- The minimal component retains literal proper real snapshots, all incidences and both
pins, separately injective split coordinates in each role, and nonconstant distances between
EVERY pair of distinct centers. Only polynomial numerator constraints have been added. -/
theorem exists_model [Finite σ] (hu : (u : Filter ℕ) ≤ atTop) (hsp : inc i₁ j₁)
    (hmatch : ∀ᶠ t in u, matchesAt i₀ i₁ j₁ A d x t) (aux : Set (Poly σ))
    (haux : ∀ᶠ t in u, ∀ f ∈ aux, eval (x t) f = 0) :
    ∃ P : Ideal (Poly σ), ∃ hP : P.IsPrime,
      P ∈ (system i₀ i₁ j₁ inc d aux).minimalPrimes ∧
      (∀ᶠ t in u, P ≤ RingHom.ker (eval (x t)) ∧ matchesAt i₀ i₁ j₁ A d x t) ∧
      valid d (image P) ∧ Pinned i₀ i₁ j₁ inc (value d (image P)) ∧ Separate (value d (image P)) ∧
      ∀ j j' : J, j ≠ j' → ∀ a : ℂ, chord (value d (image P) (.inr j)) (value d (image P) (.inr j')) ≠ algebraMap ℂ _ a := by
  classical
  have hs : system i₀ i₁ j₁ inc d aux ≤ vanishing u x := by
    apply Ideal.span_le.mpr; intro f hf; apply (GenericSnap.mem_ker (u : Filter ℕ) (fun t => eval (x t))).mpr
    rcases hf with ha|⟨r,rfl⟩
    · exact haux.mono (fun _ ht => ht f ha)
    · filter_upwards [hmatch] with t ht
      exact (row_iff _ _ _ ht.1).mpr (regular_pinned i₀ i₁ j₁ A d x hsp t ht) r
  obtain ⟨P,hP,hv,hp⟩ := component u x hs
  letI := hP.isPrime
  have hd : valid d (image P) := fun l =>
    ⟨denominator u x hv (hmatch.mono (fun _ ht => (ht.1 l).1)),denominator u x hv (hmatch.mono (fun _ ht => (ht.1 l).2))⟩
  refine ⟨P,hP.isPrime,hP,hp.and hmatch,hd,(row_iff _ _ _ hd).mp ?_,?_,?_⟩
  · intro r; apply (image_eq_zero P _).mpr; apply hP.le; exact Ideal.subset_span (Or.inr ⟨r,rfl⟩)
  · obtain ⟨t,ht,hm⟩ := (hp.and hmatch).exists
    apply transfer_separation d x ht hm.1; rw [hm.2]; exact snap_separate _ _ _ A hsp t
  · intro j j' hj
    let a := chordRat d (.inr j) (.inr j')
    rw [← val_chordRat hd]; apply ratio_nonconstant u x hv a.num a.den
    · exact hmatch.mono (fun _ ht => chordRat_valid ht.1 _ _)
    · intro c
      apply Eventually.frequently
      filter_upwards [hmatch,(A.chord_avoids i₀ i₁ j₁ hsp hj c).filter_mono hu] with t ht hn
      change a.val (eval (x t)) ≠ c
      simpa only [a,val_chordRat ht.1,ht.2] using hn

/-- Varying finite combinatorial gate witnesses are allowed. A single chart, with actual
seeds at every index, works on filter-many times. -/
theorem choose_template {B : Type*} [Finite B] (u : Ultrafilter ℕ) (Test : B → ℕ → (σ → ℂ) → Prop)
    (h : ∀ᶠ t in u, ∃ b y, Test b t y) : ∃ b, ∃ (x : ℕ → σ → ℂ), ∀ᶠ t in u, Test b t (x t) := by
  classical
  obtain ⟨b,hb⟩ := Ultrafilter.eventually_exists_iff.mp h
  let x t := if he : ∃ y, Test b t y then he.choose else 0
  exact ⟨b,x,hb.mono (fun t ht => by simpa [x,dif_pos ht] using ht.choose_spec)⟩

end
end Erdos104.SeedSnapModel
