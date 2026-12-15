import FormalConjecturesUtil

/-! # Geometry of regular covers -/
namespace Erdos508.Geom
open Set Metric Filter Topology

abbrev Hue := Fin 5

structure Cover where
  Q : Hue → Set ℂ
  closed : ∀ i, IsClosed (Q i)
  reg : ∀ i, Q i = closure (interior (Q i))
  cover : ∀ x, ∃ i, x ∈ Q i
  avoid : ∀ i x y, x ∈ Q i → y ∈ interior (Q i) → dist x y ≠ 1

namespace Cover
variable (C : Cover)

def L (x : ℂ) : Set Hue := {i | x ∈ C.Q i}

def Strong (I : Set Hue) (x : ℂ) := ∀ y : ℂ, dist x y = 1 → ¬C.L y ⊆ I

def Hard (x : ℂ) := ∀ i ∈ C.L x, ∃ y : ℂ, y ∈ C.Q i ∧ dist x y = 1

def Maximal := ∀ i x, x ∈ interior (C.Q i) ↔ ¬∃ y : ℂ, y ∈ C.Q i ∧ dist x y = 1

def Thin := ∀ x, (C.L x).ncard ≤ 3

def Linked := ∀ x (T : Set Hue) (i j : Hue), i ∈ C.L x → j ∈ C.L x → i ∈ T → j ∉ T →
  ∃ a ∈ C.L x, ∃ b ∈ C.L x, a ∈ T ∧ b ∉ T ∧ C.Strong {a,b} x

lemma mem {i x} : i ∈ C.L x ↔ x ∈ C.Q i := Iff.rfl

lemma upper (x : ℂ) : ∀ᶠ y in 𝓝 x, C.L y ⊆ C.L x := by
  change ∀ᶠ y in 𝓝 x, ∀ ⦃i⦄, i ∈ C.L y → i ∈ C.L x
  apply eventually_all.mpr
  intro i
  by_cases h : x ∈ C.Q i
  · exact Eventually.of_forall fun _ _ => h
  · filter_upwards [(C.closed i).isOpen_compl.mem_nhds h] with y hy he
    exact False.elim (hy he)

lemma monoStrong {I J : Set Hue} {x} (h : C.Strong J x) (s : I ⊆ J) : C.Strong I x :=
  fun y d h' => h y d (h'.trans s)

lemma closedStrong (I) : IsClosed {x | C.Strong I x} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro p h
  change ¬ C.Strong I p at h
  unfold Strong at h
  push Not at h
  obtain ⟨y,d,s⟩ := h
  have t : ContinuousAt (fun z : ℂ => y-p+z) p := by fun_prop
  have u := t.eventually (by simpa using C.upper y : ∀ᶠ z in 𝓝 (y-p+p), C.L z ⊆ C.L y)
  filter_upwards [u] with z hz he
  exact he (y-p+z) (by simpa [dist_eq_norm_sub] using d) (hz.trans s)

lemma singleton (i : Hue) {x} (hi : i ∈ C.L x) : C.Strong {i} x := by
  intro y d e
  apply C.avoid i x y hi _ d
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [C.upper y] with z hz
  obtain ⟨j,hj⟩ := C.cover z
  obtain rfl : j = i := e (hz hj)
  exact hj

end Cover
end Erdos508.Geom
