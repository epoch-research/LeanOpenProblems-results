import Submission.AffinePrefix
import Submission.SlopeCut

/-! # Global slope separation and hereditary rosters

Transversality initially means that each *individual* mark has unequal A- and B-slopes;
other labels across the roles may share a slope. One directed cut of the actual slope
set retains at least one fourth of the marks with globally disjoint slope sets. It is
fixed before any child or roster is selected.
-/
noncomputable section
namespace Erdos104.PrefixRosters
open Finset ModalExtraction AffinePrefix

open scoped Classical

/-- One finite input with two pointwise transverse line roles and one vertical role. -/
structure Row (E A B C K : Type*) where
  M : Finset E
  a : E→A
  b : E→B
  c : E→C
  sA : A→K
  sB : B→K
  transverse : ∀i∈M,sA (a i)≠sB (b i)

namespace Row
variable {E A B C K : Type*} (R : Row E A B C K)
def n (S : Finset E) := sites S R.a R.b R.c

def Sep (S : Finset E) := ∀i∈S,∀j∈S, R.sA (R.a i)≠R.sB (R.b j)

def profile (S : Finset E) (hS : S.Nonempty) : Profile := {
  A := (S.image R.a).card,B := (S.image R.b).card,C := (S.image R.c).card,marks:=S.card,
  ap:=by exact_mod_cast card_pos.mpr (hS.image R.a),bp:=by exact_mod_cast card_pos.mpr (hS.image R.b),
  cp:=by exact_mod_cast card_pos.mpr (hS.image R.c),mp:=card_pos.mpr hS }

lemma match_profile (S : Finset E) (h : S.Nonempty) : Matches (R.profile S h) S R.a R.b R.c := ⟨rfl,rfl,rfl,rfl⟩

lemma n_mono {S H : Finset E} (sub : S⊆H) : R.n S≤R.n H := by
  unfold n sites
  exact Nat.add_le_add (Nat.add_le_add (card_le_card (image_subset_image sub)) (card_le_card (image_subset_image sub))) (card_le_card (image_subset_image sub))

/-- Data of *one* actual position split, written in an arbitrary residue field. The
only quantitative hypothesis concerns the clipped position list, not local child masses. -/
structure Split [Field K] (R : Row E A B C K) (S : Finset E) (J h : ℕ) where
  pos : E→K×K
  iA : A→K
  iB : B→K
  x : C→K
  hitA : ∀i∈S, (pos i).1*R.sA (R.a i)+iA (R.a i)=(pos i).2
  hitB : ∀i∈S, (pos i).1*R.sB (R.b i)+iB (R.b i)=(pos i).2
  hitC : ∀i∈S, x (R.c i)=(pos i).1
  positions : Finset (K×K)
  held : positions⊆S.image pos
  short : positions.card≤J
  proper : ∀z∈positions, (S.filter (fun i=>pos i=z)).card < S.card
  tight : h*(S.filter (fun i=>pos i∉positions)).card ≤ (R.n S)^2

namespace Split
variable [Field K] {R} {S : Finset E} {J h : ℕ} (s : Split (K:=K) (A:=A) (B:=B) (C:=C) R S J h)
def chart (sep : R.Sep S) : Table S R.a R.b R.c K := {
  pos:=s.pos,la:=fun a=>(R.sA a,s.iA a),lb:=fun b=>(R.sB b,s.iB b),tag:=s.x,aHit:=s.hitA,bHit:=s.hitB,cHit:=s.hitC,
  apart:=fun e he f hf eq => sep e he f hf (congrArg Prod.fst eq) }
end Split
end Row

lemma cap_mono {E A B : Type*} {S M : Finset E} {a : E→A} {b : E→B} {d : ℕ}
    (sub : S⊆M) (cap : PairCap M a b d) : PairCap S a b d := fun x y => (card_le_card (filter_subset_filter _ sub)).trans (cap x y)

variable {T : Type*} {E A B C K : T→Type*} [∀t,Field (K t)]

structure Node (R : ∀t : T, Row (E t) (A t) (B t) (C t) (K t)) where
  t : T
  S : Finset (E t)
  sub : S⊆(R t).M
  ne : S.Nonempty
  sep : (R t).Sep S

/-- One-fixed-role prefix theorem for the original, *not* previously separated family:
for every saving `h`, all large proper, slope-separated subpatterns admit a clipped list
of uniformly bounded size covering all but `n²/h` marks at their split; independently,
every fixed slope pair contributes at most `n²/g` true marks on each large subpattern.
These two hypotheses and bounded codegrees give uniform little-o on the original marks. -/
theorem sparse (R : ∀t : T, Row (E t) (A t) (B t) (C t) (K t)) {d : ℕ} (hd : 0 < d)
    (caps : ∀t, PairCap (R t).M (R t).a (R t).b d ∧ PairCap (R t).M (R t).a (R t).c d ∧ PairCap (R t).M (R t).b (R t).c d)
    (split : ∀h : ℕ,∃J N : ℕ,∀t,∀S⊆(R t).M,S.Nonempty→(R t).Sep S→N≤(R t).n S→Nonempty (Row.Split (R t) S J h))
    (fixed : ∀g : ℕ,∃N : ℕ,∀t,∀S⊆(R t).M,S.Nonempty→(R t).Sep S→N≤(R t).n S→
      ∃m : ℕ, PairCap S ((R t).sA∘(R t).a) ((R t).sB∘(R t).b) m ∧ g*m≤((R t).n S)^2) :
    ∀ε : ℝ,0 < ε → ∃N : ℕ,∀t, N≤(R t).n (R t).M → ((R t).M.card:ℝ)<ε*((R t).n (R t).M:ℝ)^2 := by
  classical
  let p (n : Node R) := (R n.t).profile n.S n.ne
  have geometry (h : ℕ) : ∃J : ℕ,∀g : ℕ,∃N : ℕ,∀ n : Node R, N≤(R n.t).n n.S →
      Nonempty (Issued p n.S (R n.t).a (R n.t).b (R n.t).c (K n.t) J h g) := by
    obtain ⟨J,N,hN⟩ := split h
    refine ⟨J,fun g=>?_⟩
    obtain ⟨B,hB⟩ := fixed g
    refine ⟨max N B,fun n hn=>?_⟩
    obtain ⟨s⟩ := hN n.t n.S n.sub n.ne n.sep ((le_max_left ..).trans hn)
    obtain ⟨m,hm,small⟩ := hB n.t n.S n.sub n.ne n.sep ((le_max_right ..).trans hn)
    let L := s.chart n.sep
    refine ⟨{chart:=L,positions:=s.positions,held:=s.held,short:=s.short,small:=s.proper,inside:=?_,tight:=s.tight,m:=m,fixed:=hm,sparse:=small}⟩
    intro z hz
    let U := L.cell z
    have sub : U⊆n.S := filter_subset ..
    obtain ⟨i,hi,he⟩ := mem_image.mp (s.held hz)
    have hU : U.Nonempty := ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
    let w : Node R := ⟨n.t,U,sub.trans n.sub,hU,fun j hj k hk => n.sep j (sub hj) k (sub hk)⟩
    exact ⟨w,(R n.t).match_profile U hU⟩
  intro ε hε
  obtain ⟨B,hB⟩ := AffinePrefix.sparse p (K:=fun n => K n.t) (fun n=>n.S)
    (fun n=>(R n.t).a) (fun n=>(R n.t).b) (fun n=>(R n.t).c)
    (fun n=>(R n.t).match_profile n.S n.ne) hd (fun n=>cap_mono n.sub (caps n.t).1)
    (fun n=>cap_mono n.sub (caps n.t).2.1) (fun n=>cap_mono n.sub (caps n.t).2.2) geometry (ε/8) (by positivity)
  obtain ⟨Z,hZ⟩ := exists_nat_gt (4*(d:ℝ)*B^2/ε)
  refine ⟨max 1 Z,fun t ht=>?_⟩
  let D := R t
  obtain ⟨S,sub,many,sep⟩ := orient D.M (D.sA∘D.a) (D.sB∘D.b) D.transverse
  have many' : (D.M.card:ℝ) ≤ 4*(S.card:ℝ) := by exact_mod_cast many
  have u : 0 < (D.n D.M:ℝ) := by exact_mod_cast (le_max_left ..).trans ht
  have ur : 1≤(D.n D.M:ℝ) := by exact_mod_cast (le_max_left ..).trans ht
  have subset : (D.n S:ℝ)≤D.n D.M := by exact_mod_cast D.n_mono sub
  change (D.M.card:ℝ)<ε*(D.n D.M:ℝ)^2
  by_cases big : B≤D.n S
  · by_cases ne : S.Nonempty
    · let w : Node R := ⟨t,S,sub,ne,sep⟩
      have v : (S.card:ℝ)<(ε/8)*(D.n S:ℝ)^2 := hB w big
      have hpow := pow_le_pow_left₀ (by positivity) subset 2
      nlinarith only [many',v,mul_le_mul_of_nonneg_left hpow hε.le,mul_pos hε (sq_pos_of_pos u)]
    · have hh : S=∅ := not_nonempty_iff_eq_empty.mp ne
      have q0 : (D.M.card:ℝ)≤0 := by simpa [hh] using many'
      exact q0.trans_lt (mul_pos hε (sq_pos_of_pos u))
  · have nsmall := (not_le.mp big).le
    have ab := Table.base D.a D.b (cap_mono sub (caps t).1)
    have ka : (S.image D.a).card≤D.n S := by dsimp [Row.n,sites]; omega
    have kb : (S.image D.b).card≤D.n S := by dsimp [Row.n,sites]; omega
    have z : (S.card:ℝ)≤(d:ℝ)*(B:ℝ)^2 := by
      exact_mod_cast ab.trans (show d*(S.image D.a).card*(S.image D.b).card ≤ d*B^2 by rw [sq,←Nat.mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (ka.trans nsmall)) (kb.trans nsmall))
    have l : (Z:ℝ)≤D.n D.M := by exact_mod_cast (le_max_right ..).trans ht
    have z' := (div_lt_iff₀ hε).mp (hZ.trans_le l)
    nlinarith only [z',many',z,mul_le_mul_of_nonneg_left (le_mul_of_one_le_right u.le ur) hε.le]
end Erdos104.PrefixRosters
