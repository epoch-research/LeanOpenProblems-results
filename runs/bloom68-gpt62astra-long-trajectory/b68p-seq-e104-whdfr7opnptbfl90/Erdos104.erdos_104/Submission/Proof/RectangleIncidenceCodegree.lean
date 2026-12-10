import Submission.Proof.RectangleIncidenceProjection
import Submission.Proof.RectangleIncidenceTwins
import Submission.Proof.RectangleIncidenceFiber

/-! # Uniform continuum codegree outside the rank-two column locus

Encode the four successful ternary readings by four copies of their actual
lifts. There is no bounded-complexity hypothesis on an already-eliminated
common-neighbor relation. -/
namespace Audit104.RectangleIncidence
noncomputable section
open Set IntermediateField MvPolynomial PacketBlock
open scoped Classical
variable {k ι : Type} [Field k] [Algebra k ℝ] [Fintype ι] {S : ℝ → ℝ → ℝ → Prop}

abbrev Copies := Fin 2 × Fin 2
private abbrev Test (A : Type) := (Copies × A) ⊕ (Copies ⊕ (Copies ⊕ Fin 2))
private abbrev view (w : Pt (Copies × ι)) (a b : Fin 2) : ι → ℝ := fun i ↦ w ((a,b),i)

/-- The square is for the two planar coordinates; both are bounded in the
continuum. `v` counts all slots of one lift and `A` counts its sign tests. -/
def codegreePrice (v A d : ℕ) := projectionPrice (4*v) (4*A+10) (max d 1) ^ 2

/-- Measured-neighbor bound using the section 3 rank statement, not the
stronger assumption that sampled grids are generic. The output is an
`encard` bound on the actual real pair set. -/
theorem Presentation.good_codegree [Countable k] (P : Presentation k ι S) (hp : FinitePairs S)
    (hr : RankFour k S) (d : ℕ) (hd : ∀ p ∈ P.tests, p.totalDegree ≤ d)
    {y y' : Fin 2 → ℝ} (hy : AlgebraicIndependent k y) {l : Fin 2} (hl : y' l ∉ acl k (range y)) :
    (Common S y y').encard ≤ codegreePrice (Fintype.card ι) P.tests.card d := by
  classical
  let N := Common S y y'
  have c₁ : (Prod.fst '' N).Countable := twin_projection_countable (fun _ _ _ h ↦ (P.corner hp h).out) hr hy hl
  let s := insert (y' 0) (insert (y 0) (Prod.fst '' N))
  have c₂ : (Prod.snd '' N).Countable := by
    apply (acl_countable (K := k) (s := s) ((c₁.insert _).insert _)).mono
    rintro _ ⟨p,hp',rfl⟩; obtain ⟨z,hz,hz'⟩ := hp' 0
    have hx : p.1 ∈ acl k s := subset_acl _ (Or.inr (Or.inr ⟨p,hp',rfl⟩))
    have h₁ : y 0 ∈ acl k s := subset_acl _ (Or.inr (Or.inl rfl))
    have h₂ : y' 0 ∈ acl k s := subset_acl _ (Or.inl rfl)
    have hZ := acl_le (insert_subset hx (singleton_subset_iff.mpr h₁)) (P.corner hp hz).out
    exact acl_le (insert_subset h₂ (singleton_subset_iff.mpr hZ)) (P.corner hp hz').left
  let Y := ![y,y']
  let R (w : Pt (Copies × ι)) := (∀ a j, P.Lift (view w a j)) ∧
    (∀ a j, view w a j P.X = view w a 0 P.X) ∧ (∀ a j, view w a j P.Y = Y a j) ∧
    ∀ j, view w 1 j P.Z = view w 0 j P.Z
  let out (a : Fin 2) := (fun w : Pt (Copies × ι) ↦ view w a 0 P.X) '' {w | R w}
  have inside (w) (hw : R w) : (view w 0 0 P.X,view w 1 0 P.X) ∈ N := by
    intro j; refine ⟨view w 0 j P.Z,(P.presents ..).mpr ⟨_,hw.1 0 j,hw.2.1 0 j,hw.2.2.1 0 j,rfl⟩,
      (P.presents ..).mpr ⟨_,hw.1 1 j,hw.2.1 1 j,hw.2.2.1 1 j,hw.2.2.2 j⟩⟩
  have covered : N ⊆ out 0 ×ˢ out 1 := by
    intro p hh
    choose z hz using hh
    choose u hu using fun j ↦ (P.presents ..).mp (hz j).1
    choose v hv using fun j ↦ (P.presents ..).mp (hz j).2
    let w (s : Copies × ι) := (![u,v] s.1.1) s.1.2 s.2
    have hw : R w := by
      refine ⟨fun a j ↦ ?_,fun a j ↦ ?_,fun a j ↦ ?_,fun j ↦ (hv j).2.2.2.trans (hu j).2.2.2.symm⟩
      · fin_cases a; exact (hu j).1; exact (hv j).1
      · fin_cases a; exact (hu j).2.1.trans (hu 0).2.1.symm; exact (hv j).2.1.trans (hv 0).2.1.symm
      · fin_cases a; exact (hu j).2.2.1; exact (hv j).2.2.1
    exact ⟨⟨w,hw,(hu 0).2.1⟩,⟨w,hw,(hv 0).2.1⟩⟩
  have cnt (a : Fin 2) : (out a).Countable := by
    fin_cases a
    · apply c₁.mono; rintro _ ⟨w,hw,rfl⟩; exact ⟨_,inside w hw,rfl⟩
    · apply c₂.mono; rintro _ ⟨w,hw,rfl⟩; exact ⟨_,inside w hw,rfl⟩
  let g (a : Copies) (i : ι) : Pol (Copies × ι) := MvPolynomial.X (a,i)
  let p : Test P.tests → Pol (Copies × ι) := Sum.elim
    (fun (a : Copies × P.tests) ↦ rename (Prod.mk a.1) (a.2.val.map (algebraMap k ℝ))) <| Sum.elim
    (fun a ↦ g a P.X-g (a.1,0) P.X) <| Sum.elim
    (fun a ↦ g a P.Y-C (Y a.1 a.2)) (fun j ↦ g (1,j) P.Z-g (0,j) P.Z)
  have dp (i) : (p i).totalDegree ≤ max d 1 := by
    rcases i with ⟨a,u⟩ | a
    · exact (totalDegree_rename_le ..).trans ((show (u.val.map (algebraMap k ℝ)).totalDegree ≤ u.val.totalDegree from
        Finset.sup_mono (support_map_subset ..)).trans ((hd u u.2).trans (le_max_left ..)))
    · rcases a with a | a | j <;> apply (totalDegree_sub ..).trans <;> simp [g]
  have stable (u w) (hw : R u) (h : ∀ a, SignType.sign (eval w (p a)) = SignType.sign (eval u (p a))) : R w := by
    have eq (i : Test P.tests) (e : eval u (p i) = 0) : eval w (p i) = 0 := sign_eq_zero_iff.mp ((h i).trans (sign_eq_zero_iff.mpr e))
    refine ⟨fun a j ↦ P.stable _ _ (hw.1 a j) (fun q hq ↦ ?_),fun a j ↦ ?_,fun a j ↦ ?_,fun j ↦ ?_⟩
    · exact (by simpa only [p,Sum.elim_inl,eval_rename,eval_map,aeval_def,view,Function.comp_def] using h (.inl ((a,j),⟨q,hq⟩)))
    · simpa [p,g,view,sub_eq_zero] using eq (.inr (.inl (a,j))) (by simpa [p,g,view,sub_eq_zero] using hw.2.1 a j)
    · simpa [p,g,view,sub_eq_zero] using eq (.inr (.inr (.inl (a,j)))) (by simpa [p,g,view,sub_eq_zero] using hw.2.2.1 a j)
    · simpa [p,g,view,sub_eq_zero] using eq (.inr (.inr (.inr j))) (by simpa [p,g,view,sub_eq_zero] using hw.2.2.2 j)
  let C₀ := projectionPrice (4*Fintype.card ι) (4*P.tests.card+10) (max d 1)
  have cap (a : Fin 2) : (out a).encard ≤ C₀ := by
    apply encard_of_samples; intro T sub
    choose w hw using fun i : T ↦ sub i.2
    have h := countable_projection p _ dp R stable ((a,0),P.X) (cnt a) w (fun i ↦ (hw i).1)
      (fun i j e ↦ Subtype.ext (((hw i).2.symm.trans e).trans (hw j).2))
    simpa [Test,Copies,C₀] using h
  have ht := (Set.encard_mono covered).trans Set.encard_prod.le
  exact ht.trans (by simpa only [codegreePrice,sq,Nat.cast_mul] using mul_le_mul (cap 0) (cap 1) zero_le zero_le)

theorem common_encard_swap (S : ℝ → ℝ → ℝ → Prop) (y y' : Fin 2 → ℝ) :
    (Common S y y').encard = (Common S y' y).encard := by
  have e : Prod.swap '' Common S y y' = Common S y' y := by
    ext p; constructor
    · rintro ⟨p,h,rfl⟩ j; obtain ⟨z,ha,hb⟩ := h j; exact ⟨z,hb,ha⟩
    · intro h; refine ⟨p.swap,fun j ↦ ?_,rfl⟩; obtain ⟨z,ha,hb⟩ := h j; exact ⟨z,hb,ha⟩
  rw [← e,Prod.swap_injective.encard_image]

private theorem extra_clock {a b t : ℝ} (h : AlgebraicIndependent k ![a,b]) (hm : t ∉ acl k {a,b}) :
    AlgebraicIndependent k ![a,t] ∧ b ∉ acl k (range ![a,t]) := by
  let v (i : Option (Fin 2)) := i.elim t ![a,b]
  have hr (x y : ℝ) : range ![x,y] = {x,y} := by ext; simp [or_comm]
  have hv : AlgebraicIndependent k v := (h.option_iff_transcendental _).mpr fun he ↦
    hm (mem_acl.mpr (hr a b ▸ IntermediateField.isAlgebraic_adjoin_iff.mpr he))
  let m : Fin 2 → Option (Fin 2) := ![some 0,none]
  have e : v ∘ m = ![a,t] := by funext j; fin_cases j <;> rfl
  refine ⟨e ▸ hv.comp m (by decide),?_⟩
  obtain ⟨d,hd⟩ := unit_direction hv (some 1)
  intro H
  rw [hr] at H
  have hd₀ : d a = 0 := hd (some 0)
  have hd₁ : d t = 0 := hd none
  exact one_ne_zero ((show d b = 1 from hd (some 1)).symm.trans
    (stationary d (s := {a,t}) (by simpa using And.intro hd₀ hd₁) H))

/-- For an independent fixed column `q=(a,b)`, **both** coordinates of every
partner exceeding the explicit codegree threshold are algebraic over `k(a,b)`.
The pairs here are columns of the graph, not input pairs of a single corner. -/
theorem Presentation.bad_partner_clocks [Countable k] (P : Presentation k ι S) (hp : FinitePairs S)
    (hr : RankFour k S) (d : ℕ) (hd : ∀ p ∈ P.tests, p.totalDegree ≤ d) {a b c e : ℝ}
    (hab : AlgebraicIndependent k ![a,b])
    (hbig : codegreePrice (Fintype.card ι) P.tests.card d < (Common S ![a,c] ![b,e]).encard) :
    c ∈ acl k {a,b} ∧ e ∈ acl k {a,b} := by
  constructor
  · by_contra hc; obtain ⟨h,h'⟩ := extra_clock hab hc
    exact hbig.not_ge (P.good_codegree hp hr d hd (y' := ![b,e]) h (l := 0) h')
  · by_contra he
    have he' : e ∉ acl k {b,a} := by rwa [pair_comm]
    have hba : AlgebraicIndependent k ![b,a] := by
      have eq : ![a,b] ∘ Equiv.swap (0 : Fin 2) 1 = ![b,a] := by funext j; fin_cases j <;> simp
      exact eq ▸ hab.comp _ (Equiv.swap (0 : Fin 2) 1).injective
    obtain ⟨h,h'⟩ := extra_clock hba he'
    rw [common_encard_swap] at hbig
    exact hbig.not_ge (P.good_codegree hp hr d hd (y' := ![a,c]) h (l := 0) h')

end
end Audit104.RectangleIncidence
