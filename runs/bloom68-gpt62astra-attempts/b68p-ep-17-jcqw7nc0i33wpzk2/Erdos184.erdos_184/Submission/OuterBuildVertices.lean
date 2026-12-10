import Submission.OuterData

/-!
# Vertices of the exterior quotient

A class is represented by its least vertex. In particular no fresh names or
renumbering of the vertices outside the classes is needed.
-/

namespace EG184.OuterBuild
noncomputable section
variable (g : Region)

def proxy (U : Finset ℕ) : ℕ := if h : U.Nonempty then U.min' h else 0

theorem class_nonempty {U : Finset ℕ} (hU : U ∈ g.us) : U.Nonempty := by
  have hm := Finset.card_pos.mpr (g.core.W_nonempty.mono g.core.W_sub)
  exact Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hm.trans_le (g.cls.class_size_mul U hU)))

theorem proxy_mem {U : Finset ℕ} (hU : U ∈ g.us) : proxy U ∈ U := by
  rw [proxy, dif_pos (class_nonempty g hU)]; exact Finset.min'_mem ..

theorem proxy_inj : Set.InjOn proxy g.us := by
  intro U hU V hV he
  exact (g.part_eq hU (proxy_mem g hU)).symm.trans (he ▸ g.part_eq hV (proxy_mem g hV))

/-- All literal vertices, including the shell. -/
def literal := (g.S \ g.W) ∪ g.T

def vertices := literal g ∪ g.us.image proxy

theorem literal_form {v : ℕ} (hv : v ∈ literal g) : v ∉ g.W ∨ v ∈ g.T := by
  rcases Finset.mem_union.mp hv with h | h
  · exact Or.inl (Finset.mem_sdiff.mp h).2
  · exact Or.inr h

theorem literal_not_class {v : ℕ} (hv : v ∈ literal g) : v ∉ g.W \ g.T := by
  have h := literal_form g hv
  simp only [Finset.mem_sdiff]; tauto

theorem mem_literal {v : ℕ} (hv : v ∈ g.S) (h : v ∉ g.W \ g.T) : v ∈ literal g := by
  by_cases hw : v ∈ g.W
  · exact Finset.mem_union_right _ (by by_contra nt; exact h (Finset.mem_sdiff.mpr ⟨hw,nt⟩))
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv,hw⟩)

/-- Projection from real vertices to quotient vertices. -/
def key (x : ℕ) := if x ∈ g.W \ g.T then proxy (g.part x) else x

def fiber (v : ℕ) := if v ∈ g.W \ g.T then g.part v else {v}

theorem key_class {U : Finset ℕ} (hU : U ∈ g.us) {x : ℕ} (hx : x ∈ U) : key g x = proxy U := by
  rw [key, if_pos (g.cls.class_sub hU hx), g.part_eq hU hx]

theorem key_outside {b : ℕ} (hb : b ∉ g.W) : key g b = b := by simp [key, hb]

theorem key_exception {v : ℕ} (hv : v ∈ g.T) : key g v = v := by simp [key, hv]

theorem key_mem {x : ℕ} (hx : x ∈ g.S) : key g x ∈ vertices g := by
  by_cases h : x ∈ g.W \ g.T
  · obtain ⟨hu, hxU⟩ := g.part_spec h
    rw [key_class g hu hxU]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)
  · rw [key, if_neg h]; exact Finset.mem_union_left _ (mem_literal g hx h)

theorem fiber_proxy {U : Finset ℕ} (hU : U ∈ g.us) : fiber g (proxy U) = U := by
  have hx := proxy_mem g hU
  rw [fiber, if_pos (g.cls.class_sub hU hx), g.part_eq hU hx]

theorem fiber_literal {v : ℕ} (hv : v ∈ literal g) : fiber g v = {v} := if_neg (literal_not_class g hv)

theorem mem_fiber_key (x : ℕ) : x ∈ fiber g (key g x) := by
  by_cases h : x ∈ g.W \ g.T
  · obtain ⟨hu, hx⟩ := g.part_spec h
    rwa [key_class g hu hx, fiber_proxy g hu]
  · simp [key, fiber, h]

theorem fiber_form {v : ℕ} (hv : v ∈ vertices g) :
    (fiber g v = {v} ∧ (v ∉ g.W ∨ v ∈ g.T)) ∨ fiber g v ∈ g.us := by
  rcases Finset.mem_union.mp hv with h | h
  · exact Or.inl ⟨fiber_literal g h, literal_form g h⟩
  · obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp h
    exact Or.inr (by rwa [fiber_proxy g hU])

theorem key_of_mem_fiber {v : ℕ} (hv : v ∈ vertices g) {x : ℕ} (hx : x ∈ fiber g v) : key g x = v := by
  rcases Finset.mem_union.mp hv with h | h
  · rw [fiber_literal g h, Finset.mem_singleton] at hx
    rw [hx, key, if_neg (literal_not_class g h)]
  · obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp h
    rw [fiber_proxy g hU] at hx
    exact key_class g hU hx

theorem fiber_disjoint {v w : ℕ} (hv : v ∈ vertices g) (hw : w ∈ vertices g) (hne : v ≠ w) :
    Disjoint (fiber g v) (fiber g w) := Finset.disjoint_left.mpr fun _ hx hy =>
  hne ((key_of_mem_fiber g hv hx).symm.trans (key_of_mem_fiber g hw hy))

theorem same_key {x y : ℕ} (hx : x ∈ g.S) (he : key g x = key g y) :
    x = y ∨ ∃ U ∈ g.us, x ∈ U ∧ y ∈ U := by
  have hx' := mem_fiber_key g x
  have hy' := mem_fiber_key g y
  rw [← he] at hy'
  rcases fiber_form g (key_mem g hx) with ⟨h, _⟩ | h
  · rw [h, Finset.mem_singleton] at hx' hy'
    exact Or.inl (hx'.trans hy'.symm)
  · exact Or.inr ⟨_, h, hx', hy'⟩

theorem vertices_card : (vertices g).card = g.m - g.s + g.T.card + g.us.card := by
  have h₁ : Disjoint (g.S \ g.W) g.T := Finset.disjoint_left.mpr fun _ hx ht =>
    (Finset.mem_sdiff.mp hx).2 (g.cls.T_sub ht)
  have h₂ : Disjoint (literal g) (g.us.image proxy) := by
    apply Finset.disjoint_left.mpr
    intro x hx hp
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hp
    exact literal_not_class g hx (g.cls.class_sub hU (proxy_mem g hU))
  rw [vertices, Finset.card_union_of_disjoint h₂, literal, Finset.card_union_of_disjoint h₁,
    Finset.card_image_of_injOn (proxy_inj g), Finset.card_sdiff_of_subset g.core.W_sub]

set_option exponentiation.threshold 10000 in
/-- The proxies and the exception together take at most half the old core,
with all divisions in the input bounds interpreted as natural-number floors. -/
theorem representatives_small : 2 * (g.T.card + g.us.card) ≤ g.s := by
  have hp := g.hp
  have hp0 : 0 < g.p := by omega
  have hp2 : 0 < 2 * g.p := by omega
  have hpow : 16 * g.p ≤ g.p^5 := calc
    16 * g.p ≤ g.p * g.p := Nat.mul_le_mul_right _ (by omega)
    _ = g.p^2 := (pow_two _).symm
    _ ≤ g.p^5 := Nat.pow_le_pow_right hp0 (by decide)
  have ht : 4 * g.T.card ≤ g.m / (2*g.p) := by
    apply (Nat.le_div_iff_mul_le hp2).mpr
    have hbound := (Nat.le_div_iff_mul_le (pow_pos hp0 5)).mp g.cls.T_card
    have : 2 * ((4 * g.T.card) * (2*g.p)) ≤ 2*g.m := calc
      _ = g.T.card * (16*g.p) := by ring
      _ ≤ g.T.card * g.p^5 := Nat.mul_le_mul_left _ hpow
      _ ≤ _ := hbound
    omega
  have hu : 4 * g.us.card ≤ g.m / (2*g.p) := by
    apply (Nat.le_div_iff_mul_le hp2).mpr
    calc
      _ ≤ (4 * g.p^7) * (2*g.p) := by gcongr; exact g.cls.class_count
      _ = 8 * g.p^8 := by ring
      _ ≤ g.p * g.p^8 := Nat.mul_le_mul_right _ (by omega)
      _ = g.p^9 := by ring
      _ ≤ g.p^10000 := Nat.pow_le_pow_right hp0 (by decide)
      _ ≤ g.m := g.core.p_upper
  have hw := g.core.W_card
  change g.m / (2*g.p) ≤ g.s at hw
  omega

theorem vertices_loss : g.s ≤ 2 * (g.m - (vertices g).card) := by
  have hs : g.s ≤ g.m := Finset.card_le_card g.core.W_sub
  have hh := representatives_small g
  rw [vertices_card]; omega

theorem vertices_le : (vertices g).card ≤ g.m - g.s/2 := by
  have hs : g.s ≤ g.m := Finset.card_le_card g.core.W_sub
  have hh := representatives_small g
  rw [vertices_card]; omega

theorem vertices_smaller : (vertices g).card < g.m := by
  have h := vertices_loss g
  have hs : 0 < g.s := Finset.card_pos.mpr g.core.W_nonempty
  omega

end
end EG184.OuterBuild
