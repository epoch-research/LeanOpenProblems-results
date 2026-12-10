import Submission.RawPointer27
import Submission.OrbitRows12

/-! Construct the actual fixed-world row package from finite chart hypotheses. No
identity, order-coherence or path matching condition on the resulting process is assumed. -/
namespace Erdos101.RawOrbit27
open MeasureTheory Filter Set Topology
open RankLaw27 StationaryLimit27 RawPointer27 RankRows12 ShearedWeb12
noncomputable section
variable {A D K : Type*} [TopologicalSpace A] [T2Space A] [SecondCountableTopology A] [MeasurableSpace A] [CompactSpace A] [BorelSpace A] [Countable D] [Countable K]
variable (side : ℕ → ℕ) (c : (j : ℕ) → Chart A D K (side j))
variable (ax : Fin 4 → Fin 2 → K) (dir : Fin 4 → Bool → D)
abbrev code (ω : World A D K) := Board12.rowCode ax (dir · true) (dir · false) ω
local notation "laws" => (μ side c : Measure (World A D K))

theorem ae_legal (hs : Tendsto side atTop atTop) (W : ℕ → Web)
    (len : ∀ n, (W n).S.card ≤ side n)
    (reads : ∀ j r S, Board12.Reads (W j) (side j) r S (code ax dir (states side c j r))) :
    ∀ᵐ ω ∂laws, Codes.Legal Web.time (code ax dir ω) P P := by
  filter_upwards [safe_laws side c hs] with ω hw
  apply Board12.legal_inside ax (dir · true) (dir · false) W side len (states side c)
    (fun s j r => r ∉ collar (side j) s) _ reads ω hw
  intro S
  obtain ⟨s,h⟩ := Board12.collar_cert side S
  refine ⟨s,0,fun j _ r hr => h j r ?_⟩
  simpa [collar,collar1,or_assoc] using hr

variable {law : Measure (World A D K)} {rev : D → D}
variable (H : Data law rev) (flip : ∀ i b, rev (dir i b) = dir i (!b))
local notation "Pₚ" => reader H dir flip

abbrev Accurate (ω : World A D K) := ∀ z i b, tagHot ω z = 1 →
  (ptr ω z (dir i b)).2.2 ((Pₚ).read i b ((Pₚ).shift z ω)) = 1

theorem ae_accurate : ∀ᵐ ω ∂law, Accurate dir H flip ω := by
  filter_upwards [exact_bit H dir flip] with ω hh z i b ho
  exact (hh z i b ho _).2 rfl

theorem covered {ω : World A D K} (h : Accurate dir H flip ω) : Codes.Covered (code ax dir ω) :=
  Board12.read_covered Pₚ ax dir ω h

/-- `site`, `perm`, and `row` are the literal subtype projection, coherent permutation and
coherent quotient map. This is important when using simultaneously the physical row coordinates. -/
def orbit {ω : World A D K} (h : Accurate dir H flip ω)
    (l : Codes.Legal Web.time (code ax dir ω) P P) (b : Codes.Covered (code ax dir ω)) :
    Seed.Ordinal.OrbitBase Pₚ ω {a // Codes.hot (code ax dir ω) a} (Codes.coherent_decode l b).Row :=
  Board12.orbit_base Pₚ ax dir ω (fun z => shift_hot H dir flip z ω) h l b

@[simp] theorem site {ω : World A D K} (h : Accurate dir H flip ω)
    (l : Codes.Legal Web.time (code ax dir ω) P P) (b : Codes.Covered (code ax dir ω)) (e) :
    (orbit ax dir H flip h l b).site e = e.val := rfl
@[simp] theorem row {ω : World A D K} (h : Accurate dir H flip ω)
    (l : Codes.Legal Web.time (code ax dir ω) P P) (b : Codes.Covered (code ax dir ω)) i e :
    (orbit ax dir H flip h l b).row i e = (Codes.coherent_decode l b).row i e := rfl

end
end Erdos101.RawOrbit27
#print axioms Erdos101.RawOrbit27.ae_legal
#print axioms Erdos101.RawOrbit27.ae_accurate
#print axioms Erdos101.RawOrbit27.orbit
