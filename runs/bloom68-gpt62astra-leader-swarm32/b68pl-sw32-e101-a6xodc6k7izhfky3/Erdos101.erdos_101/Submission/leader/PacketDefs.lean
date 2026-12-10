import Submission.Prune1
import Submission.CompGeo

/-! Shared finite counting definitions for a two-packet degree/energy increment. -/
namespace Erdos101.Packet
open Finset CompGeo Prune1
noncomputable section
open Classical
variable {A E C : Type*}

/-- An edge is determined by each pair of its slots. -/
def Simple (v : E → Fin 4 → A) (T : Finset E) : Prop :=
  ∀ i j : Fin 4, i ≠ j → Set.InjOn (fun e => (v e i, v e j)) (T : Set E)

/-- First two slots are red; last two are blue. -/
def packetOf (i : Fin 4) : Bool := decide (2 ≤ i.val)
@[simp] theorem packetOf_slot (k j : Bool) : packetOf (slot k j) = k := by cases k <;> cases j <;> rfl

def which (d : C × C) (k : Bool) : C := cond k d.2 d.1
@[simp] theorem which_false (d : C × C) : which d false = d.1 := rfl
@[simp] theorem which_true (d : C × C) : which d true = d.2 := rfl

def colorPair (v : E → Fin 4 → A) (c : Fin 4 → A → C) (e : E) : C × C :=
  (c 0 (v e 0), c 2 (v e 2))

def subpart [DecidableEq C] (S : Fin 4 → Finset A) (c : Fin 4 → A → C) (d : C × C) : Fin 4 → Finset A :=
  fun i => cell S c i (which d (packetOf i))

def subedges [DecidableEq C] (v : E → Fin 4 → A) (T : Finset E) (c : Fin 4 → A → C) (d : C × C) : Finset E :=
  T.filter fun e => colorPair v c e = d

/-- Row density in a mixed pair shadow (target denominator is the size of a single opposite slot). -/
def rate [DecidableEq A] (v : E → Fin 4 → A) (S : Fin 4 → Finset A) (T : Finset E)
    (i l : Fin 4) (x : A) : ℝ := (degree v T i x : ℝ) / (S l).card

/-- Squared density, with target-column weighting. -/
def energy [DecidableEq A] (v : E → Fin 4 → A) (S : Fin 4 → Finset A) (T : Finset E)
    (i l : Fin 4) : ℝ := (S l).card * ∑ x ∈ S i, (rate v S T i l x)^2

/-- Potential is the mass plus the average of its eight directed mixed shadow energies. -/
def score [DecidableEq A] (v : E → Fin 4 → A) (S : Fin 4 → Finset A) (T : Finset E) : ℝ :=
  T.card + (∑ k : Bool, ∑ j : Bool, ∑ h : Bool, energy v S T (slot k j) (slot (!k) h)) / 8

/-- Column-weighted squared deviations for one mixed shadow upon restriction to `d`. -/
def term [DecidableEq A] [DecidableEq C] (v : E → Fin 4 → A) (S : Fin 4 → Finset A) (T : Finset E)
    (c : Fin 4 → A → C) (d : C × C) (i l : Fin 4) : ℝ :=
  (subpart S c d l).card * ∑ x ∈ subpart S c d i,
    (rate v (subpart S c d) (subedges v T c d) i l x - rate v S T i l x)^2

/-- Raw (unaveraged) sum of all positive weights in the variance decomposition. -/
def totalGain [DecidableEq A] [DecidableEq C] [Fintype C] (v : E → Fin 4 → A)
    (S : Fin 4 → Finset A) (T : Finset E) (c : Fin 4 → A → C) : ℝ :=
  ∑ d, ∑ k : Bool, ∑ j : Bool, ∑ h : Bool, term v S T c d (slot k j) (slot (!k) h)

def gainFloor (K : ℕ) : ℝ := (1 / (K : ℝ))^13 / 1024

theorem out_ne (k j h : Bool) : slot k j ≠ slot (!k) h := by cases k <;> cases j <;> cases h <;> decide

theorem sub_support [DecidableEq C] {v : E → Fin 4 → A} {S : Fin 4 → Finset A} {T : Finset E}
    {N K : ℕ} {c : Fin 4 → A → C} (hs : Supported v T S) (sp : Split S T v N K c)
    (d : C × C) : Supported v (subedges v T c d) (subpart S c d) := by
  intro e he i
  obtain ⟨ht,hc⟩ := Finset.mem_filter.mp he
  have sel : ∃ k j, i = slot k j := by
    fin_cases i
    · exact ⟨false,false,rfl⟩
    · exact ⟨false,true,rfl⟩
    · exact ⟨true,false,rfl⟩
    · exact ⟨true,true,rfl⟩
  obtain ⟨k,j,rfl⟩ := sel
  refine Finset.mem_filter.mpr ⟨hs e ht _,?_⟩
  simp only [packetOf_slot,←hc]
  cases j
  · cases k <;> rfl
  · rw [←sp.same e ht k]
    cases k <;> rfl

end
end Erdos101.Packet
