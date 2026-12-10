import Submission.E101.Model.SceneSampleKernel

/-! # Reselecting the old representative in a frozen sampler -/
namespace E101.Model
open Process Stationary MeasureTheory ProbabilityTheory E101.Bundle Radial Filter Set
open scoped ENNReal Topology Classical
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω}
  {X : Ω → Code} {gap : ℝ} {r : ℕ} {A : Role → Type*} [∀ i, MeasurableSpace (A i)]

private def roleRepEquiv (x : Code) (i : Role) : RoleRep x i ≃ {p : Rep x // p.1.2 = i} where
  toFun p := ⟨⟨(p,i),p.2⟩,rfl⟩
  invFun p := ⟨p.1.1.1, by obtain ⟨⟨⟨q,k⟩,h⟩,rfl⟩ := p; exact h⟩
  left_inv _ := rfl
  right_inv p := by obtain ⟨⟨⟨q,k⟩,h⟩,rfl⟩ := p; rfl

private theorem reselect (x : Code) (H : NameLaw x) (role : ∀ i j, x.same i j = true → i.2 = j.2)
    (g : Cell) (i : Role) : ∃ e : RoleRep (Code.shift g x) i ≃ RoleRep x i,
      ∀ p : RoleRep (Code.shift g x) i, x.same (Code.moveFlag g (p,i)) (e p,i) = true := by
  let t := H.shiftRepEquiv g
  have he (p : Rep (Code.shift g x)) : p.1.2 = (t p).1.2 := role (Code.moveFlag g p) _ (H.shiftRepEquiv_same g p)
  let t' := t.subtypeEquiv (p := fun p => p.1.2 = i) (q := fun p => p.1.2 = i) (fun p => by rw [he])
  let e := ((roleRepEquiv _ i).trans t').trans (roleRepEquiv _ i).symm
  refine ⟨e,fun p => ?_⟩
  let a : Rep (Code.shift g x) := ⟨(p,i),p.2⟩
  have h : ((e p:Cell),i) = (t a).val := Prod.ext rfl (he a)
  rw [h]; exact H.shiftRepEquiv_same g a

abbrev RepPair (x : Code) (i j : Role) := RoleRep x i × RoleRep x j

def repPoint {x : Code} {i j : Role} (p : RepPair x i j) := flagPoint x (p.1,i) (p.2,j)

def repOutput (M : StaticMarks μ X A) (F : ProfileFrame Ω r) (z : Ω) (c : Coeff r) (i j : Role)
    (p : RepPair (X z) i j) := pairOutput M i j (p.1,p.2) (z,actualSeed F X z c)

def frozenAt (F : ProfileFrame Ω r) (X : Ω → Code) (z : Ω) (c : Coeff r) (g : Cell) : Ω × Probed r :=
  (g +ᵥ z,(probedCocycle F).transport g z (actualSeed F X z c))

/-- The equivalence can change *both* indices. The location is translated,
whereas the scalar and static data of reidentified names agree exactly. -/
theorem ae_reindex_pairs (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (F : ProfileFrame Ω r) (phys : F.Physical μ X) :
    ∀ᵐ z ∂μ, ∀ g i j, i ≠ j → ∃ e : RepPair (X (g +ᵥ z)) i j ≃ RepPair (X z) i j, ∀ p,
      repPoint p = repPoint (e p) - ((g.1:ℝ),(g.2:ℝ)) ∧ ∀ c,
      pairOutput M i j (p.1,p.2) (frozenAt F X z c g) = repOutput M F z c i j (e p) := by
  filter_upwards [D.valid,ae_all_iff.mpr D.equivariant,M.ae_role_of_same D,phys.named,M.speed_eq,M.named,ae_all_iff.mpr M.covariant]
    with z v hx hr hn hs hm hc g i j hij
  have get (k : Role) : ∃ e : RoleRep (X (g +ᵥ z)) k ≃ RoleRep (X z) k,
      ∀ p : RoleRep (X (g +ᵥ z)) k, (X z).same (Code.moveFlag g (p,k)) (e p,k) = true := by
    rw [hx]; exact reselect (X z) v.nameLaw hr g k
  obtain ⟨a,ha⟩ := get i; obtain ⟨b,hb⟩ := get j
  refine ⟨a.prodCongr b,fun p => ?_⟩
  let u := (Code.moveFlag g (p.1,i)); let w := (Code.moveFlag g (p.2,j))
  have hu := v.same_data (ha p.1); have hw := v.same_data (hb p.2)
  have ne : (X z).vel u ≠ (X z).vel w := by
    rw [hu.2.2.1,hw.2.2.1,← hs _ _ hu.2.1,← hs _ _ hw.2.1]; exact M.transverse_of_ne i j hij _ _
  have pt : flagPoint (X z) u w = flagPoint (X z) (a p.1,i) (b p.2,j) := by
    unfold flagPoint; rw [hu.2.2.1,hw.2.2.1,hu.2.2.2,hw.2.2.2]
  constructor
  · change flagPoint (X (g +ᵥ z)) _ _ = flagPoint (X z) (a p.1,i) (b p.2,j) - _
    exact (congrArg (fun x => flagPoint x (p.1,i) (p.2,j)) (hx g)).trans ((flagPoint_shift _ _ _ _ ne).trans (congrArg (· - ((g.1:ℝ),(g.2:ℝ))) pt))
  · intro c
    have read (s t : Flag) (he : (X z).same s t = true) (T : ℝ) : F.atTime z c s T = F.atTime z c t T := by
      unfold ProfileFrame.atTime; rw [hn c s t he 0,hn c s t he 1]
    change ((M.mark (g +ᵥ z) p.1 i,M.mark (g +ᵥ z) p.2 j),finite (F.atTime z c u (flagPoint (X z) u w).1),finite (F.atTime z c w (flagPoint (X z) u w).1)) = _
    rw [hc g _ _ hu.1,hc g _ _ hw.1,hm _ _ _ (ha p.1),hm _ _ _ (hb p.2),read _ _ (ha p.1),read _ _ (hb p.2),pt]; rfl

end
end E101.Model
