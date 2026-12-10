import Submission.R970.BoxMass12
import Submission.R970.BoxScale12

/-! # Phase-blind Cartesian extraction on genuine integer Rosser moduli

`Config.extract_routed` is the end-to-end finite theorem. Input: distinct complete
prefix products with p12 physical seed/mark/steering witnesses, and the harmonic
mass of the evaluated terminal intervals. Output: a disjoint family of FULL boxes
with actual `cubeCut` moduli, productive axes, roughness, dyadic bounds and mass.
Nothing in the construction takes residue labels or site data as arguments.
-/
namespace MarkedBox12
open Finset Real Forced12 PhysicalRosser Erdos970.Rosser
open scoped Classical
noncomputable section

/-- The last selected short prime is `r`, the first `s` are the small `pᵢ`. -/
lemma split_r {s : ℕ} {u : List ℕ} (h : u.length=s+1) :
    u.prod = u[s]'(by omega) * (u.take s).prod := by
  have he := List.take_succ_eq_append_getElem (show s<u.length by omega)
  rw [←h,List.take_length] at he
  simpa only [List.prod_append,List.prod_singleton,mul_comm] using congrArg List.prod he

namespace Config
variable (C : Config)

/-- Observable, word-independent properties of an ACTUAL parent `d`, including
membership in the recursion over every prime through the integer square root. -/
structure Actual (w : ℝ) (d : ℕ) : Prop where
  dyad : (11/10)*C.X ≤ (d:ℝ) ∧ (d:ℝ)<2*C.X
  squarefree : Squarefree d
  odd : Odd d.primeFactorsList.length
  rough : ∀p∈d.primeFactorsList, w<(p:ℝ)
  legal : Legal C.D d.primeFactorsList.reverse
  strict : ∀ (a : List ℕ) (p : ℕ) (t : List ℕ), d.primeFactorsList.reverse=a++p::t → Even (a.length+1) → (a.prod:ℝ)*(p:ℝ)^3 < C.D
  recursive : d∈moduli (cubeCut C.D) (primesDescending (C.D.sqrt+1)) 1 false

/-- Once per dyad. Indices are distinct literal tags, `C.parents` are images of
`C.terms T ×ˢ grid C.η T.axes`, and `C.family S` is their literal biUnion. -/
structure Certified (S : Finset (List ℕ)) (w W : ℝ) : Prop where
  shape : ∀ T∈C.tags S, Shape C.s C.η C.lo C.hi (ids C.η T.pre) T.axes (ids C.η T.post)
  radius : ∀ T∈C.tags S, (C.D:ℝ)^(37/100:ℝ) ≤ T.R C.η C.X ∧ T.R C.η C.X ≤ (C.D:ℝ)^(43/100:ℝ)
  inj : ∀ T∈C.tags S, Set.InjOn (fun l : ℕ × List ℕ => T.parent l.1 l.2) ↑(C.terms T ×ˢ grid C.η T.axes)
  apart : ∀ T∈C.tags S, ∀ U∈C.tags S, T≠U → Disjoint (C.parents T) (C.parents U)
  decode : ∀ T∈C.tags S, ∀P∈C.terms T, ∀u∈grid C.η T.axes,
    (T.parent P u).primeFactorsList=T.lower u++[P] ∧ C.owner (T.parent P u)=T
  actual : ∀ d∈C.family S, C.Actual w d
  weight : W ≤ harmonic (C.family S)

/-- Extraction when upstream already holds the complete chronological words.
`hf` is OLD roughness; every new variable is handled via the actual full cell. -/
theorem extract {S : Finset (List ℕ)} (hS : ∀v∈S, C.Seed v) (hL : 100≤C.L) (hsteer : ∀v∈S, C.Steered v)
    {w M β : ℝ} (hf : ∀v∈S, ∀p∈v, w<(p:ℝ)) (hw : w < exp ((39/100)*C.lo))
    (hM : M ≤ harmonic (S.image List.prod)) (hβ : 0≤β) (hterm : ∀T∈C.tags S, β ≤ harmonic (C.terms T)) :
    C.Certified S w (M*β) := by
  refine ⟨?_,?_,fun _ hT => C.leaf_injective hS hT,fun _ hT _ hU hne => C.apart hS hT hU hne,?_,?_,C.transfer hS hM hβ hterm⟩
  · intro T hT; obtain ⟨v,hv,rfl⟩ := mem_image.mp hT; exact (hS v hv).shape C
  · intro T hT; obtain ⟨v,hv,rfl⟩ := mem_image.mp hT; exact (hS v hv).macro_radius C hL (hsteer v hv)
  · intro T hT P hP u hu; obtain ⟨v,hv,rfl⟩ := mem_image.mp hT
    exact ⟨(hS v hv).factors C hu hP,(hS v hv).owner_eq C hu hP⟩
  · intro d hd; obtain ⟨T,hT,h⟩ := mem_biUnion.mp hd; obtain ⟨P,hP,u,hu,rfl⟩ := C.mem_parents.mp h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hT; have hs := hS v hv
    obtain ⟨ho,hstrict⟩ := hs.physical C hu hP
    refine ⟨hs.dyad C hu hP,hs.squarefree C hu hP,?_,?_,?_,?_,hs.in_moduli C hu hP (Nat.lt_succ_of_le (hs.terminal_cap C hL (hsteer v hv) hP))⟩
    all_goals rw [hs.factors C hu hP]
    · exact ho
    · exact hs.rough C (hf v hv) hw hu hP
    · exact hs.legal C hu hP
    · exact hstrict

/-- Arithmetic payload of a finished prefix product, BEFORE forming boxes.
The probability or multiplicity by which upstream produced this witness is irrelevant. -/
def Routed {c : ℝ} (hc : 0≤c) (hM : Flow6.MassError c) (cut : ℝ) (d : ℕ) : Prop :=
  ∃ (x : Flow6.Reg c) (init w steer : List Forced12.Pair) (t : ℝ),
    let v := init++(w++steer)
    LowerFlow12.Pairs.product v=d ∧
    (Flow6.primeFlow hc hM).Occurs (steps C.s) (mark C.s C.η) C.lo C.hi x w ∧
    (∀p∈LowerFlow12.Pairs.primes init, p.Prime ∧ Flow6.ell p ≤ x.t) ∧ Physical C.Y₀ t v ∧
    C.Steered (LowerFlow12.Pairs.primes v) ∧ cut ≤ exp t

lemma Routed.unpack {c cut : ℝ} {hc : 0≤c} {hM : Flow6.MassError c} {d : ℕ} (h : C.Routed hc hM cut d)
    (hs : Odd C.s) (hL : 100≤C.L) : 0<d ∧ C.Seed d.primeFactorsList ∧ C.Steered d.primeFactorsList ∧
    ∀p∈d.primeFactorsList, cut<(p:ℝ) := by
  obtain ⟨x,i,w,s,t,he,hm,hi,hp,hst,hcut⟩ := h
  have hseed := C.seed_at_height hc hM hs hL hm hi hp hst
  let v := LowerFlow12.Pairs.primes (i++(w++s))
  change v.prod=d at he
  have hrec : d.primeFactorsList=v := (Nat.primeFactorsList_unique he hseed.prime).symm.eq_of_pairwise'
    (Nat.primeFactorsList_sorted d).pairwise (hseed.sorted.imp fun hh => hh.le)
  rw [hrec]; refine ⟨he ▸ List.prod_pos (fun q hq => (hseed.prime q hq).pos),hseed,hst,?_⟩
  intro p hmem; obtain ⟨hpp,htt⟩ := (physical_order hp).1 p hmem
  exact hcut.trans_lt ((exp_lt_exp.mpr htt).trans_eq (exp_log (Nat.cast_pos.mpr hpp.pos)))

/-- Phase-blind Cartesian extraction from DISTINCT routed products of mass `M`.
The only terminal distribution premise is reciprocal mass ON THE RADII ACTUALLY
EVALUATED; no assertion of a prime-number estimate per narrow window. -/
theorem extract_routed {c cut M β : ℝ} {hc : 0≤c} {hM : Flow6.MassError c}
    (I : Finset ℕ) (hs : Odd C.s) (hL : 100≤C.L) (hI : ∀d∈I, C.Routed hc hM cut d)
    (hcut : cut < exp ((39/100)*C.lo)) (hMass : M≤harmonic I) (hβ : 0≤β)
    (hterm : ∀T∈C.tags (I.image Nat.primeFactorsList), β≤harmonic (C.terms T)) :
    C.Certified (I.image Nat.primeFactorsList) cut (M*β) := by
  let S := I.image Nat.primeFactorsList
  have hdata (v) (hv : v∈S) : C.Seed v ∧ C.Steered v ∧ ∀p∈v, cut<(p:ℝ) := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hv; exact ((hI d hd).unpack C hs hL).2
  apply C.extract (fun v hv => (hdata v hv).1) hL (fun v hv => (hdata v hv).2.1) (fun v hv => (hdata v hv).2.2) hcut _ hβ hterm
  apply hMass.trans (harmonic_mono _); intro d hd
  exact mem_image.mpr ⟨d.primeFactorsList,mem_image_of_mem _ hd,Nat.prod_primeFactorsList ((hI d hd).unpack C hs hL).1.ne'⟩

end Config
end
end MarkedBox12
