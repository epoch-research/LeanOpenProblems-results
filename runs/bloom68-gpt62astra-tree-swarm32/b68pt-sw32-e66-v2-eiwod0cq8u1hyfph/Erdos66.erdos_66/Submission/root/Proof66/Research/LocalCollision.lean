import FormalConjecturesUtil

/-! # From scalar colors to regular parabola representations

Any representation of a fixed target by two curves with coefficient sum `s` gives
a normalized root of a single quadratic. Within each class of coefficients, the
normalized differences have the form `±θᵤ*V`, with `V` common to the whole class.
Thus injectivity on the roots fails only where the scalar hash collides on that line.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66.LocalCollision

open Finset

variable {K : Type*} [Field K]

/-- The two parabola equations after subtracting their common center. -/
theorem normalized_sq {d e s X Y x y : K} (hd : d ≠ 0) (he : e ≠ 0)
    (hs : s ≠ 0) (hds : d+e=s) (hx : x+y=X) (hy : x^2/d + y^2/e = Y) :
    (x/d-X/s)^2 = e/d * ((s*Y-X^2)/s^2) := by
  subst X Y s
  field_simp
  ring

/-- The cleared multiplier `θ` is nonzero and after dividing by it the quadratic
value is independent of the particular coefficients within the class. -/
theorem divided_sq {d e s X Y x y θ C : K} (hd : d ≠ 0) (he : e ≠ 0)
    (hs : s ≠ 0) (hds : d+e=s) (hx : x+y=X) (hy : x^2/d + y^2/e = Y)
    (hC : C ≠ 0) (hθ : θ^2*d=C*e) :
    θ ≠ 0 ∧ ((x/d-X/s)/θ)^2 = (s*Y-X^2)/(s^2*C) := by
  have hθ' : θ ≠ 0 := fun h ↦ by subst θ; simp [he,hC] at hθ
  refine ⟨hθ', ?_⟩
  rw [div_pow, normalized_sq hd he hs hds hx hy]
  field_simp
  linear_combination - (s * Y - X^2) * hθ

/-- Points solving the parabola equations in the field. -/
def roots (d e X Y : K) : Set (K × K) := {xy | xy.1 + xy.2 = X ∧ xy.1^2/d + xy.2^2/e = Y}

/-- Projecting to the first normalized coordinate is injective on the full set
of roots, since the second coordinate is determined by the target sum. -/
theorem injOn_root {d : K} (hd : d ≠ 0) (e X Y : K) :
    Set.InjOn (fun xy : K × K ↦ xy.1/d) (roots d e X Y) := by
  rintro ⟨x,y⟩ hx ⟨x',y'⟩ hy hxx
  have h1 : x=x' := (div_left_inj' hd).mp hxx
  apply Prod.ext h1
  have hx' : x+y=X := hx.1
  have hy' : x'+y'=X := hy.1
  simp only
  linear_combination hx' - hy' - h1

theorem branch_of_sq {z μ θ V : K} (hθ : θ ≠ 0)
    (hsq : ((z-μ)/θ)^2 = V^2) : z=μ+θ*V ∨ z=μ-θ*V := by
  obtain hp | hn := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  · left; have h := (div_eq_iff hθ).mp hp; linear_combination h
  · right; have h := (div_eq_iff hθ).mp hn; linear_combination h

/-- Regularity for one parabola-root fiber follows from the two-colored branch
values being unequal. -/
theorem injOn_of_color_ne {Z T : Type*} {R : Set Z} {v : Z → K} {H : K → T}
    {μ θ V : K} (h : ∀ x ∈ R, v x = μ+θ*V ∨ v x = μ-θ*V)
    (hv : Set.InjOn v R) (hc : H (μ+θ*V) ≠ H (μ-θ*V)) : Set.InjOn (H ∘ v) R := by
  intro x hx y hy he
  change H (v x) = H (v y) at he
  apply hv hx hy
  rcases h x hx with h1|h1 <;> rcases h y hy with h2|h2 <;> simp_all

section Finset

variable {U T : Type*} {Z : U → Type*} (I : Finset U)
    (R : ∀ u, Set (Z u)) (v : ∀ u, Z u → K) (H : K → T) (θ : U → K)

/-- Bad indices in a finite family of parabola pairs. -/
noncomputable def bad : Finset U := by
  classical
  exact I.filter fun u ↦ ¬Set.InjOn (H ∘ v u) (R u)

/-- The scalar-hash collision set at an affine line of radii. -/
noncomputable def colliding (μ V : K) : Finset U := by
  classical
  exact I.filter fun u ↦ H (μ+θ u*V) = H (μ-θ u*V)

/-- All elements of one class of indices have the same divided squared root
coordinate `W`. Uniformly at most `k` indices are bad if the line collision
count for `μ` is at most `k` in every nonzero direction. -/
theorem card_bad_le {μ W : K} {k : ℕ} (hθ : ∀ u ∈ I, θ u ≠ 0)
    (hv : ∀ u ∈ I, Set.InjOn (v u) (R u))
    (hn : ∀ u ∈ I, ∀ x ∈ R u, ((v u x-μ)/θ u)^2 = W)
    (hH : ∀ V : K, V ≠ 0 → (colliding I H θ μ V).card ≤ k) :
    (bad I R v H).card ≤ k := by
  classical
  by_cases hV : ∃ V : K, V ≠ 0 ∧ V^2 = W
  · obtain ⟨V, hV0, hV2⟩ := hV
    apply le_trans ?_ (hH V hV0)
    apply card_le_card
    intro u hu
    obtain ⟨hu,hbad⟩ := mem_filter.mp (show u ∈ I.filter _ from hu)
    apply mem_filter.mpr ⟨hu, ?_⟩
    by_contra hc
    exact hbad <| injOn_of_color_ne (fun x hx ↦ branch_of_sq (hθ u hu) ((hn u hu x hx).trans hV2.symm)) (hv u hu) hc
  · suffices bad I R v H = ∅ by simp [this]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hu,hbad⟩ := mem_filter.mp (show u ∈ I.filter _ from hu)
    have hconst (x : Z u) (hx : x ∈ R u) : v u x = μ := by
      have hh : (v u x-μ)/θ u = 0 := by
        by_contra hN; exact hV ⟨_, hN, hn u hu x hx⟩
      exact sub_eq_zero.mp <| (div_eq_zero_iff.mp hh).resolve_right (hθ u hu)
    apply hbad
    intro x hx y hy _
    exact hv u hu hx hy ((hconst x hx).trans (hconst y hy).symm)

/-- Split an index set according to the relative character class of its curve
coefficients. -/
def classSet (I : Finset U) (χ : U → Bool) (b : Bool) : Finset U := I.filter fun u ↦ χ u = b

theorem card_bad_le_two {μ : K} (χ : U → Bool) (W : Bool → K) {k : ℕ}
    (hθ : ∀ u ∈ I, θ u ≠ 0) (hv : ∀ u ∈ I, Set.InjOn (v u) (R u))
    (hn : ∀ u ∈ I, ∀ x ∈ R u, ((v u x-μ)/θ u)^2 = W (χ u))
    (hH : ∀ (b : Bool) V, V ≠ 0 → (colliding (classSet I χ b) H θ μ V).card ≤ k) :
    (bad I R v H).card ≤ 2*k := by
  classical
  have hc (b : Bool) : (bad (classSet I χ b) R v H).card ≤ k := by
    apply card_bad_le _ _ _ _ _ (W := W b)
      (fun u hu ↦ hθ u (mem_filter.mp hu).1) (fun u hu ↦ hv u (mem_filter.mp hu).1)
    · intro u hu x hx
      obtain ⟨hu,hb⟩ := mem_filter.mp hu
      simpa [hb] using hn u hu x hx
    · exact hH b
  have hu : bad I R v H ⊆ bad (classSet I χ false) R v H ∪ bad (classSet I χ true) R v H := by
    intro u h
    obtain ⟨h1,h2⟩ := mem_filter.mp (show u ∈ I.filter _ from h)
    cases h : χ u <;> simp [bad, classSet, h, h1, h2]
  exact (card_le_card hu).trans ((card_union_le _ _).trans (by simpa [two_mul] using add_le_add (hc false) (hc true)))

end Finset

section RootFamily

variable {U T : Type*} (I : Finset U) (d e : U → K) (H : K → T) (θ : U → K)
    (χ : U → Bool) (C : Bool → K)

/-- Abstract root family with a faithful map into the field roots. The allowance
of arbitrary source types means that bounded representatives and restricted slots
can be used directly: only injectivity and the two moment equations are required. -/
theorem root_family {Z : U → Type*} (R : ∀ u, Set (Z u)) (xy : ∀ u, Z u → K × K)
    (X Y s : K) {k : ℕ} (hxy : ∀ u ∈ I, Set.InjOn (xy u) (R u))
    (hm : ∀ u ∈ I, ∀ z ∈ R u, xy u z ∈ roots (d u) (e u) X Y)
    (hs : s ≠ 0) (hd : ∀ u ∈ I, d u ≠ 0) (he : ∀ u ∈ I, e u ≠ 0)
    (hds : ∀ u ∈ I, d u + e u = s) (hC : ∀ u ∈ I, C (χ u) ≠ 0)
    (hθ : ∀ u ∈ I, θ u ^ 2 * d u = C (χ u) * e u)
    (hH : ∀ (b : Bool) V, V ≠ 0 → (colliding (classSet I χ b) H θ (X/s) V).card ≤ k) :
    (bad I R (fun u z ↦ (xy u z).1 / d u) H).card ≤ 2*k := by
  refine card_bad_le_two _ _ _ _ _ χ (fun b ↦ (s*Y-X^2)/(s^2 * C b)) ?_ ?_ ?_ hH
  · intro u hu h0
    have h := hθ u hu
    simp [h0, hC u hu, he u hu] at h
  · intro u hu
    exact (injOn_root (hd u hu) (e u) X Y).comp (hxy u hu) (hm u hu)
  · intro u hu z hz
    obtain ⟨h1,h2⟩ := hm u hu z hz
    exact (divided_sq (hd u hu) (he u hu) hs (hds u hu) h1 h2 (hC u hu) (hθ u hu)).2

/-- In particular this applies to the complete natural field-root family. -/
theorem field_family (X Y s : K) {k : ℕ} (hs : s ≠ 0)
    (hd : ∀ u ∈ I, d u ≠ 0) (he : ∀ u ∈ I, e u ≠ 0)
    (hds : ∀ u ∈ I, d u + e u = s) (hC : ∀ u ∈ I, C (χ u) ≠ 0)
    (hθ : ∀ u ∈ I, θ u ^ 2 * d u = C (χ u) * e u)
    (hH : ∀ (b : Bool) V, V ≠ 0 → (colliding (classSet I χ b) H θ (X/s) V).card ≤ k) :
    (bad I (fun u ↦ roots (d u) (e u) X Y) (fun u z ↦ z.1 / d u) H).card ≤ 2*k := by
  exact root_family I d e H θ χ C _ (fun _ ↦ id) X Y s (fun _ _ ↦ Set.injOn_id _)
    (fun _ _ _ hx ↦ hx) hs hd he hds hC hθ hH

end RootFamily

section NatRootFamily

variable {U T : Type*} {p : ℕ} [Fact p.Prime] (I : Finset U)
    (d e : U → ZMod p) (H : ZMod p → T) (θ : U → ZMod p)
    (χ : U → Bool) (C : Bool → ZMod p)

/-- The map into field coordinates is faithful on bounded natural pairs. -/
theorem bounded_pair_injOn {R : Set (ℕ × ℕ)} (hR : ∀ z ∈ R, z.1 < p ∧ z.2 < p) :
    Set.InjOn (fun z : ℕ × ℕ ↦ ((z.1 : ZMod p), (z.2 : ZMod p))) R := by
  intro x hx y hy he
  obtain ⟨h1,h2⟩ := (Prod.ext_iff.mp he)
  apply Prod.ext
  · have h := congr_arg ZMod.val h1
    simpa [ZMod.val_natCast_of_lt (hR _ hx).1, ZMod.val_natCast_of_lt (hR _ hy).1] using h
  · have h := congr_arg ZMod.val h2
    simpa [ZMod.val_natCast_of_lt (hR _ hx).2, ZMod.val_natCast_of_lt (hR _ hy).2] using h

/-- Natural slots may use truncated pairs or extra range cuts; it suffices to
supply the modular addition laws for the two coordinates and the range `x,y<p`. -/
theorem nat_family (R : U → Set (ℕ×ℕ)) {X Y : ℕ} {s : ZMod p} {k : ℕ}
    (hr : ∀ u ∈ I, ∀ z ∈ R u, z.1 < p ∧ z.2 < p)
    (hx : ∀ u ∈ I, ∀ z ∈ R u, (z.1 + z.2) % p = X)
    (hy : ∀ u ∈ I, ∀ z ∈ R u,
      (((z.1 : ZMod p)^2 / d u).val + ((z.2 : ZMod p)^2 / e u).val) % p = Y)
    (hs : s ≠ 0) (hd : ∀ u ∈ I, d u ≠ 0) (he : ∀ u ∈ I, e u ≠ 0)
    (hds : ∀ u ∈ I, d u + e u = s) (hC : ∀ u ∈ I, C (χ u) ≠ 0)
    (hθ : ∀ u ∈ I, θ u ^ 2 * d u = C (χ u) * e u)
    (hH : ∀ (b : Bool) V, V ≠ 0 → (colliding (classSet I χ b) H θ (X/s) V).card ≤ k) :
    (bad I R (fun u z ↦ (z.1 : ZMod p) / d u) H).card ≤ 2*k := by
  apply root_family I d e H θ χ C R (fun _ z ↦ ((z.1:ZMod p),(z.2:ZMod p))) X Y s
    (fun u hu ↦ bounded_pair_injOn (hr u hu)) _ hs hd he hds hC hθ hH
  intro u hu z hz
  constructor
  · simpa using congr_arg (Nat.cast : ℕ → ZMod p) (hx u hu z hz)
  · simpa using congr_arg (Nat.cast : ℕ → ZMod p) (hy u hu z hz)

end NatRootFamily

end Erdos66.LocalCollision
