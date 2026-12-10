import Submission.PeakRoots

/-! # Uniform elimination of fixed-median alternatives on actual subrosters

The thresholds in the bulk branches can be chosen *after* the cutoff for
the concentration branch. No precision or local width is assumed common to
different residue levels. On a peak of possibly small width we apply its
sparse quota with ambient width enlarged to its supplied threshold.
-/
namespace Erdos104.FixedQuota
open Finset PolarScores FixedScores FixedSpokes
attribute [local instance] Classical.decEq Classical.propDecidable
noncomputable section

/-- Ambient finite marked diagram in a selected slot order, with arbitrary
label universes. The original Euclidean snapshot need not use these same
coordinates; it is only used to furnish subfamily quotas. -/
structure Row (F I A B C : Type*) where
  E : Finset I
  a : I→A
  b : I→B
  c : I→C
  x : A→F×F
  y : B→F×F
  z : C→F×F
  q : I→F×F

namespace Row
variable {F Γ I A B C : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
variable (P : Row F I A B C)

abbrev w (M : Finset I) := width M P.b P.c P.a

omit [Field F] in
theorem w_mono {M S:Finset I} (h:M⊆S) : P.w M ≤ P.w S :=
  max_le_max (card_le_card (image_subset_image h)) (max_le_max (card_le_card (image_subset_image h)) (card_le_card (image_subset_image h)))

/-- A linear upper bound at all sufficiently large ambient widths, using
only the chosen true marks. -/
def Bound (f : Finset I→Prop) (j N : ℕ) :=
  ∀ M⊆P.E, ∀n≥N, P.w M ≤ n → f M → j*M.card≤n^2

/-- Subsets carrying an actual bounded-multiplicity rational chart; the
control level is not presumed to be original-site-field-valued. -/
def Scalar (v:Valuation F Γ) (T:ℕ) (M:Finset I) :=
  ∃t:A→Residue v, Nonempty (ScalarRoster M P.b P.c P.a t T)

def coords (s o w:F) : Row F I A B C :=
  {P with x:=frame s o w ∘ P.x, y:=frame s o w ∘ P.y, z:=frame s o w ∘ P.z, q:=frame s o w ∘ P.q}

def Norm (v:Valuation F Γ) (M:Finset I) := ∀e∈M,Normalized v (P.x (P.a e)) (P.y (P.b e)) (P.z (P.c e)) (P.q e)

def AllAlike (v:Valuation F Γ) (M:Finset I) := ∀e∈M,Alike v (P.y (P.b e)) (P.z (P.c e))

def Common (v:Valuation F Γ) (M:Finset I) :=
  ∃ χ p, ∀e∈M,point v (P.y (P.b e))=χ ∧ point v (P.z (P.c e))=χ ∧ point v (P.q e)=p

/-- Positive-profile case prior to its site-pair prefix extraction. -/
def Aligned (v:Valuation F Γ) (M:Finset I) :=
  ∃ s o w:F,s≠0 ∧ (P.coords s o w).Norm v M ∧ (P.coords s o w).AllAlike v M

/-- Positive-profile single-root case after the site-pair prefix extraction.
Integral last sites and all true normalized-circle identities are preserved. -/
def Same (v:Valuation F Γ) (M:Finset I) :=
  ∃s o w:F,s≠0 ∧ (P.coords s o w).Norm v M ∧ (P.coords s o w).AllAlike v M ∧ (P.coords s o w).Common v M

def Opposite (v:Valuation F Γ) (M:Finset I) :=
  ∃s o w:F,s≠0 ∧ OpposedRoot v M P.a P.b P.c (P.coords s o w).x (P.coords s o w).y (P.coords s o w).z (P.coords s o w).q

def Crossed (v:Valuation F Γ) (M:Finset I) := ∃ q:I→F×F,CrossedRoot v M P.a P.b P.c q

omit [LinearOrderedCommGroupWithZero Γ] in
theorem frame_injective {s:F} (hs:s≠0) (o w:F) : Function.Injective (frame s o w) := by
  intro p q hh
  have hx := congrArg Prod.fst hh; have hy := congrArg Prod.snd hh
  simp [frame, hs] at hx hy
  exact Prod.ext hx hy

omit [Field F] in
/-- No exceptional width smaller than the quota threshold can survive a
sufficiently high peak: enlarge the ambient width to `max N width`. -/
theorem forbid_peak {M:Finset I} (sub:M⊆P.E) {h D L N:ℕ} (cut:N≤h)
    (big:h^2<L*M.card) (controlled:(P.w M)^2≤D*M.card) {f:Finset I→Prop}
    (quota:P.Bound f (max L D+1) N) (hf:f M) : False := by
  have hpos : 0<M.card := by by_contra! hz; simp [Nat.le_zero.mp hz] at big
  have hW := quota M sub _ (le_max_left N (P.w M)) (le_max_right _ _) hf
  have hR : (max N (P.w M))^2 ≤ max L D * M.card := by
    rcases le_total N (P.w M) with h|h
    · rw [max_eq_right h]; exact controlled.trans (Nat.mul_le_mul_right _ (le_max_right ..))
    · rw [max_eq_left h]; exact ((Nat.pow_le_pow_left cut 2).trans big.le).trans (Nat.mul_le_mul_right _ (le_max_left ..))
  have hbad := hW.trans hR
  rw [add_mul,one_mul] at hbad; omega

omit [Field F] in
/-- Degree-independent criterion for the bulk branch. -/
theorem forbid_bulk {M:Finset I} (sub:M⊆P.E) {n j N:ℕ} (npos:0<n) (enough:N≤n)
    (hw:P.w M≤n) (rich:n^2≤j*M.card) {f:Finset I→Prop} (quota:P.Bound f (j+1) N) (hf:f M) : False := by
  have hm : 0<M.card := by by_contra! hz; exact (by simp [Nat.le_zero.mp hz,npos.ne'] at rich)
  have hh := (quota M sub n enough hw hf).trans rich
  rw [add_mul,one_mul] at hh; omega

variable {P}
/-- Numeric factor from normalizing the fixed median and splitting off
identical records. This matches the frame extraction definitionally. -/
def normalCost (k s:ℕ) := 2*(2*s*(8*k*s)^2)

def positionCost (k s:ℕ) := peakDensity (normalCost k s) k

def loss (k s:ℕ) := peakLoss k (positionCost k s)

def peakPrec (k s:ℕ) := max (loss k s) ((positionCost k s)*(loss k s))+1

def size (k s alikeN scalarN:ℕ) := max (4*k*s) (max alikeN scalarN)

/-- Fixed-median bound at a uniform threshold, reduced only to subfamily
bounds on three geometric configurations and one rational-control chart.
`h := max crossN oppN` is selected *before* the scalar fiber cap and its
threshold. The trichotomy retains the original marks throughout.
-/
theorem fixed_at (P : Row F I A B C) (v:Valuation F Γ) {k s n QA QR QC QO:ℕ}
    (hk:0<k) (hs:0<s) (enough:size k s QA QR≤n) (wn:P.w P.E≤n) (inj:Set.InjOn P.q (P.E:Set I))
    (bc:Cap P.E P.b P.c k) (ca:Cap P.E P.c P.a k) (ba:Cap P.E P.b P.a k)
    (R:Γ) (hits:∀e∈P.E,AtScale v R (P.x (P.a e)) (P.y (P.b e)) (P.z (P.c e)) (P.q e))
    (alike:P.Bound (P.Aligned v) (normalCost k s+1) QA)
    (scalar:P.Bound (P.Scalar v (testBound (normalCost k s) k (max QC QO))) (8*normalCost k s+1) QR)
    (cross:P.Bound (P.Crossed v) (peakPrec k s) QC)
    (opp:P.Bound (P.Opposite v) (peakPrec k s) QO) : s*P.E.card≤n^2 := by
  classical
  obtain ⟨h0,hA,hR⟩ := (show 4*k*s≤n ∧ QA≤n ∧ QR≤n by simpa [size] using enough)
  have npos:0<n := (Nat.mul_pos (Nat.mul_pos (by decide) hk) hs).trans_le h0
  by_contra! hd
  obtain ⟨u,hu,i,_,l,_,M,hM,hn,H⟩ := fixed_case v P.E P.a P.b P.c P.x P.y P.z P.q R (max QC QO)
    hk hs h0 wn hd.le bc ca ba hits
  let r:=P.coords u (P.x i).1 (P.z l).2
  have hu0:u≠0 := by
    have he:=card_pos.mp (show 0<P.E.card by by_contra! hz; simp [Nat.le_zero.mp hz] at hd)
    obtain ⟨e,he⟩ := he
    exact v.pos_iff.mp (hu ▸ (hits e he).positive v)
  have hmn : P.w M≤n := (P.w_mono hM).trans wn
  rcases H with (⟨hr,ha⟩|⟨hne,(peak | ⟨hr,chart⟩)⟩)
  · apply P.forbid_bulk hM npos hA hmn hr alike; exact ⟨u,(P.x i).1,(P.z l).2,hu0,hn,ha⟩
  · have inj':Set.InjOn r.q (M:Set I) := (frame_injective hu0 _ _).injOn.comp (inj.mono hM) (Set.mapsTo_univ ..)
    obtain ⟨U,hU,_,big,hw,cr|op⟩ := peak_case v M P.a P.b P.c r.x r.y r.z r.q (cap_restrict bc hM) inj' hn hne peak
    · exact P.forbid_peak (hU.trans hM) (le_max_left QC QO) big hw cross ⟨r.q,cr⟩
    · exact P.forbid_peak (hU.trans hM) (le_max_right QC QO) big hw opp ⟨u,(P.x i).1,(P.z l).2,hu0,op⟩
  · exact P.forbid_bulk hM npos hR hmn hr scalar ⟨_,chart⟩

/-- The three true pair bounds, center injectivity and genuinely fixed radius
needed at the beginning of a fixed-median proof. -/
def At (P:Row F I A B C) (v:Valuation F Γ) (k:ℕ) :=
  Cap P.E P.b P.c k ∧ Cap P.E P.c P.a k ∧ Cap P.E P.b P.a k ∧ Set.InjOn P.q (P.E:Set I) ∧
  ∃ R:Γ,∀e∈P.E,AtScale v R (P.x (P.a e)) (P.y (P.b e)) (P.z (P.c e)) (P.q e)

end Row
universe u g i α β γ τ

set_option linter.checkUnivs false in
/-- Type-indexed row bundle for a varying family; all geometric
calculations use the actual field, valuation, and mark/label domains here. -/
structure Fiber where
  F : Type u
  Γ : Type g
  I : Type i
  A : Type α
  B : Type β
  C : Type γ
  [fld : Field F]
  [valueGroup : LinearOrderedCommGroupWithZero Γ]
  v : Valuation F Γ
  P : Row F I A B C
attribute [instance] Fiber.fld Fiber.valueGroup

variable {ι : Type τ} (r : ι → Fiber.{u,g,i,α,β,γ})

/-- Hereditary sparsity with a uniform threshold, across all source rows,
submasks, ambient widths and valuations in the family. -/
def Law (f:(t:ι)→Finset (r t).I→Prop) :=
  ∀ s:ℕ,∃N:ℕ,∀t:ι, (r t).P.Bound (f t) s N

/-- True hereditary large-peak versus low-test extraction. `D` is chosen
before the cutoff; the bounded-control multiplicity and its relative size
constant may depend on both `D` and the cutoff. -/
def Split (source high:(t:ι)→Finset (r t).I→Prop) (low : ℕ→(t:ι)→Finset (r t).I→Prop) :=
  ∀j:ℕ,0<j → ∃D:ℕ,∀h:ℕ,0<h → ∃J T N:ℕ,∀t:ι,∀S⊆(r t).P.E,∀n≥N,
    (r t).P.w S≤n → n^2≤j*S.card → source t S → ∃M⊆S,
      (h^2<D*M.card ∧ ((r t).P.w M)^2≤D*M.card ∧ high t M) ∨ (n^2≤J*M.card ∧ low T t M)

theorem law_of_split (source high:(t:ι)→Finset (r t).I→Prop) (low:ℕ→(t:ι)→Finset (r t).I→Prop)
    (split:Split r source high low) (bound:Law r high) (late:∀T,Law r (low T)) : Law r source := by
  classical
  intro s
  by_cases hz:s=0
  · refine ⟨0,fun t M _ n _ _ _=>?_⟩; simp [hz]
  obtain ⟨D,Dspec⟩ := split s (Nat.pos_of_ne_zero hz)
  obtain ⟨U,H⟩ := bound (max D D+1)
  obtain ⟨J,T,N,hN⟩ := Dspec (U+1) (Nat.zero_lt_succ _)
  obtain ⟨V,L⟩ := late T (J+1)
  refine ⟨max (max N V) 1,fun t S hs n hn hw src=>?_⟩
  by_contra! hbad
  have npos:0<n := (le_max_right ..).trans hn
  obtain ⟨M,hm,(⟨big,close,Ht⟩ | ⟨rich,Lt⟩)⟩ := hN t S hs n ((le_max_left ..).trans ((le_max_left ..).trans hn)) hw hbad.le src
  · exact (r t).P.forbid_peak (hm.trans hs) (Nat.le_succ U) big close (H t) Ht
  · exact (r t).P.forbid_bulk (hm.trans hs) npos ((le_max_right ..).trans ((le_max_left ..).trans hn))
      (((r t).P.w_mono hm).trans hw) rich (L t) Lt

/-- Uniform fixed-median quota for an arbitrary *family* with varying
fields and role types. The order of threshold selection is explicit. -/
theorem fixed_sparse_of_aligned {k:ℕ} (hk:0<k)
    (aligned:Law r (fun t=>(r t).P.Aligned (r t).v))
    (scalar:∀T,Law r (fun t=>(r t).P.Scalar (r t).v T))
    (cross:Law r (fun t=>(r t).P.Crossed (r t).v)) (opp:Law r (fun t=>(r t).P.Opposite (r t).v)) :
    ∀ s:ℕ,∃N:ℕ,∀t, ∀n≥N,(r t).P.w (r t).P.E ≤ n → (r t).P.At (r t).v k → s*(r t).P.E.card≤n^2 := by
  intro s
  by_cases hz:s=0
  · refine ⟨0,fun t n _ _ _=>?_⟩; simp [hz]
  obtain ⟨QA,HA⟩ := aligned (Row.normalCost k s+1)
  obtain ⟨QC,HC⟩ := cross (Row.peakPrec k s)
  obtain ⟨QO,HO⟩ := opp (Row.peakPrec k s)
  obtain ⟨QR,HR⟩ := scalar (testBound (Row.normalCost k s) k (max QC QO)) (8*Row.normalCost k s+1)
  refine ⟨Row.size k s QA QR,fun t n hn hw ⟨bc,ca,ba,inj,R,Ht⟩=>?_⟩
  exact (r t).P.fixed_at (r t).v hk (Nat.pos_of_ne_zero hz) hn hw inj bc ca ba R Ht (HA t) (HR t) (HC t) (HO t)

/-- Global four-branch elimination on fixed medians. A diffuse identical-BC
chart may have low control at different levels on different rows, while
its large branch has both actual sites and actual center residues fixed. -/
theorem fixed_sparse {k:ℕ} (hk:0<k)
    (sitecut:Split r (fun t=>(r t).P.Aligned (r t).v) (fun t=>(r t).P.Same (r t).v) (fun b t=>(r t).P.Scalar (r t).v b))
    (same:Law r (fun t=>(r t).P.Same (r t).v)) (scalar:∀T,Law r (fun t=>(r t).P.Scalar (r t).v T))
    (cross:Law r (fun t=>(r t).P.Crossed (r t).v)) (opp:Law r (fun t=>(r t).P.Opposite (r t).v)) :
    ∀ s:ℕ,∃N:ℕ,∀t,∀n≥N,(r t).P.w (r t).P.E≤n → (r t).P.At (r t).v k → s*(r t).P.E.card≤n^2 :=
  fixed_sparse_of_aligned r hk (law_of_split r _ _ _ sitecut same scalar) scalar cross opp

end
end Erdos104.FixedQuota
