import Submission.E101.Weld.TileEndpoint

/-! # Local arithmetic handoff after the weld

If the client has selected reference representatives primitive off an enlarged
`S`, its wire multipliers on a matched tile have the same valuation there.
This does not select a global primitive section or pigeonhole `S`-units. -/
namespace E101.Weld.Local
open Matrix Function
open scoped Classical
noncomputable section
variable {K Γ J : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {m : ℕ}

private theorem unit_entry {x : Vec m (O v)} (surv : red v ∘ x ≠ 0) : ∃ i, v (x i:K) = 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp surv
  change red v (x i) ≠ 0 at hi
  rw [ne_eq,IsLocalRing.residue_eq_zero_iff,v.mem_maximalIdeal_iff] at hi
  exact ⟨i,le_antisymm (x i).property (le_of_not_gt hi)⟩

theorem primitive_multiplier {x y : Vec m (O v)} (hx : red v ∘ x ≠ 0) (hy : red v ∘ y ≠ 0)
    {d : K} (h : ∀ i, (y i:K) = d*(x i:K)) : v d = 1 := by
  obtain ⟨i,hi⟩ := unit_entry hx; obtain ⟨j,hj⟩ := unit_entry hy
  have lo := (y i).property; change v (y i:K) ≤ 1 at lo; rw [h i,map_mul,hi,mul_one] at lo
  rw [h j,map_mul] at hj
  exact le_antisymm lo (hj ▸ ((mul_le_mul_of_nonneg_left (show v (x j:K) ≤ 1 from (x j).property) zero_le).trans_eq (mul_one _)))

/-- `d_i` is the scalar between the reference primitive representative and
`M u_i`, with `u_i` a primitive template column. No assumption that `M` is
integral, has determinant one, or maps primitives to primitives as written. -/
theorem Match.unit_ratios {M : Mat m K} (hm : Match v M) (x y : J → Vec m (O v)) (d : J → K)
    (hx : ∀ i, red v ∘ x i ≠ 0) (hy : ∀ i, red v ∘ y i ≠ 0)
    (place : ∀ i, inc v ∘ y i = d i • M.mulVec (inc v ∘ x i)) (i j : J) : v (d i / d j) = 1 := by
  obtain ⟨c,hc,U,hu,hU⟩ := hm
  have eq (k : J) : v (d k) = v c := by
    let X := U.mulVec (x k)
    have eX : inc v ∘ X = c • M.mulVec (inc v ∘ x k) := by
      rw [← smul_mulVec,← hU]; exact funext fun l => (inc v).map_mulVec _ _ l
    have ex : red v ∘ X ≠ 0 := by
      have uu : IsUnit (U.map (red v)) := hu.map (red v).mapMatrix
      intro e; apply hx k; apply Matrix.mulVec_injective_of_isUnit uu
      rw [mulVec_zero,← e]; exact funext fun l => ((red v).map_mulVec _ _ l).symm
    have he := primitive_multiplier ex (hy k) (d := d k/c) (fun l => by
      have a := congrFun (place k) l; have b := congrFun eX l
      change (y k l:K) = d k * _ at a; change (X l:K) = c * _ at b
      rw [a,b]; field_simp [hc])
    simpa [map_div₀,div_eq_one_iff_eq ((v.ne_zero_iff).2 hc)] using he
  rw [map_div₀,eq,eq,div_self ((v.ne_zero_iff).2 hc)]

/-- Standard local lattice in rational coordinates, inside the valued field. -/
def lattice (v : Valuation K Γ) (m : ℕ) : Set (Vec m K) := Set.range fun x : Vec m (O v) => inc v ∘ x

/-- Equality of actual lattice sets after one local homothety. -/
theorem Match.same_lattice {M : Mat m K} (h : Match v M) :
    ∃ c : K, c ≠ 0 ∧ (c • M).mulVec '' lattice v m = lattice v m := by
  obtain ⟨c,hc,U,hu,e⟩ := h
  refine ⟨c,hc,?_⟩; rw [← e]; ext x; constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩; exact ⟨U.mulVec a,funext fun i => (inc v).map_mulVec _ _ i⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu a
    exact ⟨inc v ∘ b,⟨b,rfl⟩,hb ▸ funext fun i => ((inc v).map_mulVec U b i).symm⟩

end
end E101.Weld.Local

namespace E101.Weld
open Filter IsDedekindDomain
open scoped NumberField Classical
noncomputable section
variable {K I τ : Type*} [Field K] [NumberField K] {m : ℕ}

/-- If the template menu carries finitely many triple coefficients as
well, invert their supports *now*, not after the crop is selected. -/
theorem Catalogue.with_coefficients (C : Catalogue τ I K m) (coeff : Finset K) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), C.exceptions ⊆ S ∧
      ∀ p ∉ S, ∀ a ∈ coeff, a ≠ 0 → p.valuation K a = 1 := by
  have ev : ∀ᶠ p : HeightOneSpectrum (𝓞 K) in cofinite, ∀ a ∈ coeff, a ≠ 0 → p.valuation K a = 1 := by
    apply coeff.eventually_all.mpr; intro a _; by_cases h : a = 0
    · simp [h]
    · simpa [h] using cofinite_unit (𝓞 K) a h
  obtain ⟨T,hT⟩ := (eventually_cofinite.mp ev).exists_finset
  refine ⟨C.exceptions ∪ T,Finset.subset_union_left,fun p hp => ?_⟩
  by_contra h; exact hp (Finset.mem_union_right _ ((hT p).mpr h))

end
end E101.Weld
